import Nunatak.Engine.Witness.Reaches.Seeds
import Nunatak.Engine.Witness.Reaches.Signing
import Nunatak.Engine.Proof.Delivers.Top
/-! # One batch, then signing

A function in place of the PRF whose seeds hold given pieces at every name, and a path of the honest schedule and the five steps
on which the signers' fresh bytes differ. On seeds that pass, this path ends with the signature, logged, and with no slip. -/
noncomputable section
namespace Nunatak.Engine.Reaches
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- Nine strings of 32 bytes that differ. -/
def mark (p : Party) (i : Fin 3) : B32 := Pi.single ⟨3 * p.val + i.val, by omega⟩ 1
theorem mark_inj {p p' : Party} {i i' : Fin 3} (e : mark p i = mark p' i') : p = p' ∧ i = i' := by
  by_contra n
  have := congrFun e ⟨3 * p.val + i.val, by omega⟩
  rw [mark, mark, Pi.single_eq_same, Pi.single_eq_of_ne fun e => n (by
    simp only [Fin.mk.injEq] at e; constructor <;> ext <;> omega)] at this
  exact one_ne_zero this
/-- Under three pair keys that differ, some function gives seeds that hold the pieces `X` and `P` at every name. -/
theorem exists_prf {key : Party → PairKey} (hk : Injective key) (roles : Roles) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) : ∃ Fpr : PairKey → Sid → Seed F M, ∀ sd,
      (fun K => (seedOf F M Fpr key roles K sd).nonce 0) = X ∧ (fun K => (seedOf F M Fpr key roles K sd).attempt 0) = P ∧
        Apart fun q => Fpr (key q) sd := by
  let v (q : Party) : Seed F M := { Classical.arbitrary (Seed F M) with
    nonce := fun _ => X (pieceLackedBy roles q), attempt := fun _ => P (pieceLackedBy roles q),
    linkMac := mark q 0, salt := mark q 1, exchangeMac := mark q 2 }
  have ne {p p' : Party} {i i' : Fin 3} (h : p ≠ p' ∨ i ≠ i') : mark p i ≠ mark p' i' := fun e => by
    have := mark_inj e; tauto
  refine ⟨fun k _ => v (invFun key k), fun sd => ⟨?_, ?_, fun q => ?_, fun q q' h k => ?_⟩⟩
  · funext K; simp [seedOf, leftInverse_invFun hk _, v, pieceLackedBy]
  · funext K; simp [seedOf, leftInverse_invFun hk _, v, pieceLackedBy]
  · simp [leftInverse_invFun hk _, v, allKeys, ne]
  · simp only [leftInverse_invFun hk _, v, allKeys, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl) (e | e | e) <;> exact h (mark_inj e).1

section Only
variable {W : World} {α β : Type}
theorem only_bind {p : Net W F M α} {f : α → Net W F M β} (hp : Only p) (hf : ∀ a, Only (f a)) : Only (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem only_relays (n i j : ℕ) (other : Bool) : Only (relays (W := W) (F := F) (M := M) n i j other) := by
  induction n generalizing i j other with
  | zero => trivial
  | succ n ih =>
    refine ⟨trivial, ?_⟩
    rintro (_ | ⟨_, done⟩)
    · trivial
    · show Only (if _ then _ else _)
      split
      exacts [trivial, ih ..]
theorem only_schedule (plan : Plan) (base : ℕ) : Only (schedule (W := W) (F := F) (M := M) askDealer plan base) := by
  refine ⟨trivial, ?_⟩
  rintro (_ | n₁)
  · trivial
  refine ⟨trivial, ?_⟩
  rintro (_ | ⟨n₂, t₂⟩)
  · trivial
  refine ⟨trivial, ?_⟩
  rintro (_ | t₁)
  · trivial
  refine ⟨trivial, fun sd => ⟨trivial, ?_⟩⟩
  rintro (_ | ⟨one, two⟩)
  · trivial
  exact ⟨trivial, fun _ => ⟨trivial, fun _ => only_bind (p := relays 43 (base + 1) base false) (only_relays ..) fun _ => trivial⟩⟩
theorem only_deliver (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) :
    Only (Net.signing (F := F) (deliver W msg m₁ m₂ m₃)) := by
  repeat refine ⟨trivial, fun _ => ?_⟩
  trivial
end Only

variable [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey)
  (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M)
  (m₃ : Msg3) (o : (x : Call F M) → Call.Reply F M x)
/-- The schedule on one nonce and one attempt, then the five steps, against the honest parties. -/
abbrev whole := (do pure (← schedule askDealer ⟨roles, 1, [], [0]⟩ 0, ← Net.signing (deliver (.plain H expandA) msg m₁ m₂ m₃)) :
    Net (.plain H expandA) F M _).serve
  (engine (Hook.real (.plain H expandA) ⟨p, false⟩ a s piece Fpr key) a.2 ⟨p, false⟩ piece) (RState.init F M, ⟨[], [], [], []⟩)

/-- On every path the batch is delivered, with no slip if the fresh bytes differ, and a signature that comes out is logged. -/
theorem on_whole : On o (fun r => ∃ rq sd, r.1.1 = some (rq, sd, true) ∧ (rq.n₁ ≠ rq.n₂ → r.2.1.slips = []) ∧
    (r.1.2.isSome → Logged H a s (fun K => (seedOf F M Fpr key roles K sd).nonce 0)
      (fun K => (seedOf F M Fpr key roles K sd).attempt 0) msg r.2.2.log ∧ ∃ mu w, Whole (cOf H mu w)))
    (whole H expandA Fpr key p a s piece roles msg m₁ m₂ m₃) := by
  rw [whole, serve_seq]
  refine on_seq o (Ctx.on_honest (G := ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩) (z := RState.init F M) o _ known
    (fun _ _ => (not_at _ _ _).1) (by simp [Plan.Ok, Plan.nonces]) (by simp)) ?_
  rintro ⟨x, z', st'⟩ ⟨⟨plan, n₁, n₂⟩, sd, b, rfl, rfl, hd⟩
  obtain ⟨rfl, d⟩ := hd (unused_init sd)
  obtain rfl : st' = _ := d.delivered.records
  dsimp only
  rw [serve_seq, serve_deliver ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩, bind_map_left]
  refine on_seq o (on_left (Track.deliver (X := fun K => (seedOf F M Fpr key roles K sd).nonce 0)
    (P := fun K => (seedOf F M Fpr key roles K sd).attempt 0) p piece
    ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun _ e => (Option.some_ne_none _ e.symm).elim,
      fun _ e => (Option.some_ne_none _ e.symm).elim, fun _ e => (Option.some_ne_none _ e.symm).elim⟩ m₁ m₂ m₃)) ?_
  exact fun r h => ⟨_, sd, rfl, d.delivered.slips (by simp [RState.init]), h⟩

variable (g : (y : (World.plain H expandA).Q) → (World.plain H expandA).R y)
/-- The signers can draw fresh bytes that differ. -/
theorem path_fresh : Path (both g o) (fun r => ∀ rq sd ok, r.1.1 = some (rq, sd, ok) → rq.n₁ ≠ rq.n₂)
    (whole H expandA Fpr key p a s piece roles msg m₁ m₂ m₃) := by
  have ok : (⟨roles, 1, [], [0]⟩ : Plan).Ok := by simp [Plan.Ok, Plan.nonces]
  rw [whole, serve_seq, path_bind]
  rw [show (schedule askDealer ⟨roles, 1, [], [0]⟩ 0).serve _ _ = _ from Ctx.serve_head
    ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩ (.plain H expandA) askDealer (z := RState.init F M) _ (not_at _ _ _).1 (not_at _ _ _).1
    ⟨ok, by simp⟩ ⟨ok, by simp⟩]
  refine ⟨mark 0 0, by simp, mark 0 1, by simp, All.path (all_of_on
    ((on_bind o).2 ((on_call o).2 ((on_bind o).2 ((on_call o).2 ((on_bind o).2 ((on_call o).2 ?_)))))))⟩
  unfold afterName
  rw [serve_seq]
  refine on_seq o (on_true o _) ?_
  have tail (x : Option (Request × Sid × Bool)) (hx : ∀ rq sd ok, x = some (rq, sd, ok) → rq.n₁ ≠ rq.n₂) (u) :
      Path (both g o) (fun r => ∀ rq sd ok, r.1.1 = some (rq, sd, ok) → rq.n₁ ≠ rq.n₂)
        ((do pure (x, ← Net.signing (deliver (.plain H expandA) msg m₁ m₂ m₃)) : Net (.plain H expandA) F M _).serve
          (engine (Hook.real (.plain H expandA) ⟨p, false⟩ a s piece Fpr key) a.2 ⟨p, false⟩ piece) u) := by
    rw [serve_seq]
    exact All.path ((all_true _ _).seq fun _ _ => by exact hx)
  rintro ⟨_ | m, u⟩ -
  · exact tail none (fun _ _ _ e => nomatch e) u
  · refine on_mono o (Ctx.on_afterDeal_some o _ _ _ _ _ _) fun r ⟨ok, e⟩ => tail _ (fun _ _ _ e' => ?_) _
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
    exact fun e => absurd (mark_inj e).2 (by decide)

/-- **A path that signs.** On seeds that pass at every name, some path ends with the signature, which is logged, and with
no slip. -/
theorem path_signs (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (h3 : ∑ p, piece p = (modq s.1, modq s.2)) {J : Piece} {σ : Sig}
    {X : Piece → NoncePiece} {P : Piece → AttemptPiece}
    (hX : ∀ sd, (fun K => (seedOf F M Fpr key roles K sd).nonce 0) = X)
    (hP : ∀ sd, (fun K => (seedOf F M Fpr key roles K sd).attempt 0) = P)
    (pass : PassesBoth E H a s piece roles J X P msg σ)
    (hw : Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P))) :
    Path (both g o) (fun r => (r.1.2 = some σ ∧ accepts (World.plain H expandA).hash 55 (.of a (image a.2 s)) msg σ = pure True ∧
      (msg, some σ) ∈ r.2.2.log) ∧ r.2.1.slips = []) (whole H expandA Fpr key p a s piece roles msg m₁ m₂ m₃) := by
  refine (((path_fresh H expandA Fpr key p a s piece roles msg m₁ m₂ m₃ o g).and (all_of_on (on_whole ..))).and
    (all_of_aside (deliversAndSigns_holds H expandA F M Fpr key p a s piece roles msg m₁ m₂ m₃ h1 h2 h3))).mono ?_
  rintro r ⟨⟨fresh, rq, sd, e, quiet, log⟩, rq', sd', -, signs⟩
  obtain ⟨e₁, e₂⟩ := signs J σ (by rw [hX, hP]; exact pass) (by rw [hX, hP]; exact hw)
  obtain ⟨x, hx⟩ := pass.2
  rw [hX, hP] at log
  exact ⟨⟨e₁, e₂, (log (by simp [e₁])).1 J σ (congrArg Prod.snd (Prog.ret.inj hx))⟩, quiet (fresh _ _ _ e)⟩
end Nunatak.Engine.Reaches
