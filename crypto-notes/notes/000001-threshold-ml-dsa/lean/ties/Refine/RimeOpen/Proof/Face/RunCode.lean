import Refine.RimeOpen.Statement.FaceRun
import Refine.RimeOpen.Proof.Face.After
/-! # What a call that returned has run -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
variable {α β : Type}

theorem branch_ok (z : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok z : Res α) = ok (.Continue z) := by
  simp [core.result.Result.Insts.CoreOpsTry.branch]
theorem branch_err (e : rime.Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res α) = ok (.Break (.Err e)) := by
  simp [core.result.Result.Insts.CoreOpsTry.branch]
/-- A step with the operator ? whose call returned. -/
theorem tried {γ : Type} {a : Result (Res α)} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible rime.Abort) α → Result γ} {b}
    (h : (a >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f) = ok b) :
    (∃ z, a = ok (.Ok z) ∧ f (.Continue z) = ok b) ∨ ∃ e, a = ok (.Err e) ∧ f (.Break (.Err e)) = ok b := by
  obtain ⟨r, e, h⟩ := of_bind h
  cases r with
  | Ok z => rw [branch_ok, bind_tc_ok] at h; exact .inl ⟨z, e, h⟩
  | Err z => rw [branch_err, bind_tc_ok] at h; exact .inr ⟨z, e, h⟩
variable [X : rime.Ext]

/-! ## The signer -/
theorem framed_ran {a : Array U8 64#usize} {m r : Text} (h : link.framed a m = ok r) : r.val = a.val ++ m.val := by
  have room : m.length + 64 ≤ Usize.max := by
    unfold link.framed at h
    obtain ⟨v, e, h'⟩ := of_bind h
    obtain rfl := at_ok (wiped_spec _ m) e
    simp only [lift, bind_tc_ok] at h'
    unfold pack.join at h'
    obtain ⟨n, e', -⟩ := of_bind h'
    have := UScalar.add_equiv a.to_slice.len (alloc.vec.Vec.deref v).len
    rw [e'] at this
    simp at this
    scalar_tac
  exact at_ok (Host.framed_spec a m room) h
variable {x : OpenSigner}
/-- The reply m holds the value v behind the head that x formed. -/
def Framed (x : OpenSigner) (step : host.Step) (q : Slice U8) (v m : Text) : Prop := ∃ a, x.head step q = ok a ∧ m.val = a.val ++ v.val
theorem Framed.drop {step q v m} (h : Framed x step q v m) : (bytes m.val).drop 64 = bytes v.val := by
  obtain ⟨a, -, h⟩ := h
  rw [h, bytes_append, List.drop_left' (by simp)]
theorem offer_ran {q f o m} (h : x.offer q f = ok (.Ok (o, m))) :
    ∃ v, open.Signer.open_offer x.x f = ok (.Ok (o, v)) ∧ Framed x .Offer q v m := by
  unfold OpenSigner.offer at h
  dsimp only at h
  split at h
  · cases ok_injective h
  rcases tried h with ⟨⟨o', v⟩, e, h⟩ | ⟨_, -, h⟩
  · obtain ⟨a, ea, h⟩ := of_bind h
    obtain ⟨r, e', h⟩ := of_bind h
    cases ok_injective h; exact ⟨v, e, a, ea, framed_ran e'⟩
  · dsimp only at h; rw [Sess.residual] at h; cases ok_injective h
theorem commit_ran {o q f c o' m} (h : x.commit o q f = ok (.Ok (c, o', m))) :
    ∃ v, open.Signer.open_commit x.x o q f = ok (.Ok (c, o', v)) ∧ Framed x .Commit q v m := by
  unfold OpenSigner.commit at h
  rcases tried h with ⟨⟨c', o'', v⟩, e, h⟩ | ⟨_, -, h⟩
  · obtain ⟨a, ea, h⟩ := of_bind h
    obtain ⟨r, e', h⟩ := of_bind h
    cases ok_injective h; exact ⟨v, e, a, ea, framed_ran e'⟩
  · dsimp only at h; rw [Sess.residual] at h; cases ok_injective h
theorem read_ran {c q p} (h : x.read_reveal c q = ok (.Ok p)) : open.Signer.read_open_reveal x.x c q = ok (.Ok p.q) ∧ x.head .Reveal q = ok p.head := by
  unfold OpenSigner.read_reveal at h
  rcases tried h with ⟨z, e, h⟩ | ⟨_, -, h⟩
  · obtain ⟨a, ea, h⟩ := of_bind h
    cases ok_injective h; exact ⟨e, ea⟩
  · dsimp only at h; rw [Sess.residual] at h; cases ok_injective h
theorem reveal_ran {p id n c e w m} (h : x.reveal p id n c e = ok (.Ok (w, m))) :
    ∃ v, open.Signer.open_reveal x.x p.q id n c e = ok (.Ok (w, v)) ∧ m.val = p.head.val ++ v.val := by
  unfold OpenSigner.reveal at h
  rcases tried h with ⟨⟨w', v⟩, e, h⟩ | ⟨_, -, h⟩
  · obtain ⟨r, e', h⟩ := of_bind h
    cases ok_injective h; exact ⟨v, e, framed_ran e'⟩
  · dsimp only at h; rw [Sess.residual] at h; cases ok_injective h
theorem read_pair_ran {c q p} (h : x.read_pair c q = ok (.Ok p)) :
    open.Signer.read_open_pair x.x c q = ok (.Ok (p.r.q, p.other)) ∧ x.head .Pair q = ok p.r.head := by
  unfold OpenSigner.read_pair at h
  rcases tried h with ⟨⟨z, o⟩, e, h⟩ | ⟨_, -, h⟩
  · obtain ⟨a, ea, h⟩ := of_bind h
    cases ok_injective h; exact ⟨e, ea⟩
  · dsimp only at h; rw [Sess.residual] at h; cases ok_injective h
theorem both_ran {p id n c e m} (h : x.reveal_and_sign p id n c e = ok (.Ok m)) :
    ∃ v, open.Signer.open_reveal_and_sign x.x p.r.q id n c e p.other.deref = ok (.Ok v) ∧ m.val = p.r.head.val ++ v.val := by
  unfold OpenSigner.reveal_and_sign at h
  rcases tried h with ⟨v, e, h⟩ | ⟨_, -, h⟩
  · obtain ⟨r, e', h⟩ := of_bind h
    cases ok_injective h; exact ⟨v, e, framed_ran e'⟩
  · dsimp only at h; rw [Sess.residual] at h; cases ok_injective h
theorem sign_ran {w q m} (h : x.sign w q = ok (.Ok m)) :
    ∃ v, open.Signer.open_sign x.x w q = ok (.Ok v) ∧ Framed x .Sign q v m := by
  unfold OpenSigner.sign at h
  rcases tried h with ⟨v, e, h⟩ | ⟨_, -, h⟩
  · obtain ⟨a, ea, h⟩ := of_bind h
    obtain ⟨r, e', h⟩ := of_bind h
    cases ok_injective h; exact ⟨v, e, a, ea, framed_ran e'⟩
  · dsimp only at h; rw [Sess.residual] at h; cases ok_injective h
theorem offers_offered {o} (h : Offers x o) : ∃ b, Offered x.x o b := by
  induction h with
  | first e => obtain ⟨v, e, -⟩ := offer_ran e; exact ⟨_, .first e⟩
  | next _ e ih => obtain ⟨v, e, -⟩ := commit_ran e; exact ih.elim fun _ h => ⟨_, h.next e⟩
theorem recover_ran {s d b} (h : OpenSigner.recover s d b = ok (.Ok x)) : session.Signer.recover s d b = ok (.Ok x.x) := by
  unfold OpenSigner.recover at h
  rcases tried h with ⟨z, e, h⟩ | ⟨_, -, h⟩
  · obtain ⟨f, -, h⟩ := of_bind h
    obtain ⟨c, -, h⟩ := of_bind h
    split at h <;> cases ok_injective h
    exact e
  · dsimp only at h; rw [Sess.residual] at h; cases ok_injective h

/-! ## The session -/
/-- A refusal that changes nothing, a conviction, or Abort::Nobody. -/
def Ends (e : rime.Abort) (z z' : OpenSession) : Prop := e = .Refused ∧ z' = z ∨ (∃ j, e = .Party j) ∨ e = .Nobody
variable {z z' : OpenSession} {y : group.Group} {e : rime.Abort}
theorem turn_err {k n} (h : OpenSession.turn z y k n = ok (.Err e, z')) : e = .Refused ∧ z' = z := by
  unfold OpenSession.turn at h
  rw [array_ne, bind_tc_ok] at h
  dsimp only at h
  split_ifs at h <;> try (cases ok_injective h; exact ⟨rfl, rfl⟩)
  obtain ⟨_, -, h⟩ := of_bind h
  cases ok_injective h
theorem turn_on_err {k v} (h : OpenSession.turn_on z y k v = ok (.Err e, z')) : e = .Refused ∧ z' = z := by
  unfold OpenSession.turn_on at h
  obtain ⟨⟨r, z₁⟩, e₁, h⟩ := of_bind h
  obtain ⟨_, c, h⟩ := of_bind h
  cases r <;> cases ok_injective c <;> dsimp only at h
  · iterate 2 obtain ⟨_, -, h⟩ := of_bind h
    cases ok_injective h
  · rw [Sess.residual, bind_tc_ok] at h; cases ok_injective h; exact turn_err e₁
theorem judge_err {f} (h : OpenSession.judge z f = ok (.Err e)) : (∃ j, e = .Party j) ∨ e = .Nobody := by
  unfold OpenSession.judge at h
  rcases tried h with ⟨_, -, h⟩ | ⟨a, c, h⟩ <;> dsimp only at h
  · split at h <;> cases ok_injective h
    exact .inr rfl
  · rw [Sess.residual] at h; cases ok_injective h
    unfold judge.convict at c
    split at c <;> cases ok_injective c
    exact .inl ⟨_, rfl⟩
theorem committed_err {v} (h : OpenSession.committed z y v = ok (.Err e, z')) : Ends e z z' := by
  unfold OpenSession.committed at h
  obtain ⟨⟨r, z₁⟩, e₁, h⟩ := of_bind h
  obtain ⟨_, c, h⟩ := of_bind h
  cases r <;> cases ok_injective c <;> dsimp only at h
  · obtain ⟨⟨_, _, _⟩, -, h⟩ := of_bind h
    rcases tried h with ⟨_, -, h⟩ | ⟨a, e₂, h⟩ <;> dsimp only at h
    · cases ok_injective h
    · rw [Sess.residual, bind_tc_ok] at h; cases ok_injective h; exact .inr (judge_err e₂)
  · rw [Sess.residual, bind_tc_ok] at h; cases ok_injective h; exact .inl (turn_on_err e₁)
theorem revealed_err {v} (h : OpenSession.revealed z y v = ok (.Err e, z')) : Ends e z z' := by
  unfold OpenSession.revealed at h
  obtain ⟨⟨r, z₁⟩, e₁, h⟩ := of_bind h
  obtain ⟨_, c, h⟩ := of_bind h
  cases r <;> cases ok_injective c <;> dsimp only at h
  · obtain ⟨⟨_, _, _⟩, -, h⟩ := of_bind h
    rcases tried h with ⟨_, -, h⟩ | ⟨a, e₂, h⟩ <;> dsimp only at h
    · iterate 2 obtain ⟨_, -, h⟩ := of_bind h
      split at h
      · obtain ⟨_, -, h⟩ := of_bind h; cases ok_injective h
      · cases ok_injective h; exact .inr (.inr rfl)
    · rw [Sess.residual, bind_tc_ok] at h; cases ok_injective h; exact .inr (judge_err e₂)
  · rw [Sess.residual, bind_tc_ok] at h; cases ok_injective h; exact .inl (turn_on_err e₁)
theorem signed_err {v} (h : OpenSession.signed z y v = ok (.Err e, z')) : Ends e z z' := by
  unfold OpenSession.signed at h
  obtain ⟨⟨r, z₁⟩, e₁, h⟩ := of_bind h
  obtain ⟨_, c, h⟩ := of_bind h
  cases r <;> cases ok_injective c <;> dsimp only at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := of_bind h
    rcases tried h with ⟨_, -, h⟩ | ⟨a, e₂, h⟩ <;> dsimp only at h
    · obtain ⟨_, -, h⟩ := of_bind h; cases ok_injective h
    · rw [Sess.residual, bind_tc_ok] at h; cases ok_injective h; exact .inr (judge_err e₂)
  · rw [Sess.residual, bind_tc_ok] at h; cases ok_injective h; exact .inl (turn_on_err e₁)
theorem reveal_err {c m a} (h : OpenSession.reveal z y c m a = ok (.Err e, z')) : Ends e z z' := by
  unfold OpenSession.reveal at h
  dsimp only at h
  split at h
  · cases ok_injective h; exact .inl ⟨rfl, rfl⟩
  obtain ⟨⟨r, z₁⟩, e₁, h⟩ := of_bind h
  obtain ⟨_, c, h⟩ := of_bind h
  cases r <;> cases ok_injective c <;> dsimp only at h
  · iterate 15 obtain ⟨_, -, h⟩ := of_bind h
    cases ok_injective h
  · rw [Sess.residual, bind_tc_ok] at h; cases ok_injective h; exact .inl (turn_err e₁)
end Rime.Tie.OpenTie.Face
