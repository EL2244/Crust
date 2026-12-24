import Refine.Nunatak.Proof.Whole.RunBytes
import Refine.Nunatak.Proof.Whole.StartBase
/-! # How a call of dealt or exchange ends, short of a delivery -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Request Sid RState Plan)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Quiet Shrinks after)
open nunatak (Abort)

variable {Y : Scene} {z z' z'' : Z} {p : Party} {sd : Sid} {sent : Prop} {D : Party × Sid × ℕ → Prop}
/-- The run of p named sd moves, short of its delivery. It has sent a body only if sent, and what is dropped meets D. -/
structure Moved (p : Party) (sd : Sid) (sent : Prop) (D : Party × Sid × ℕ → Prop) (z z' : Z) : Prop where
  frame : Frame p z z'
  done : ∀ sid, Done z' p sid ↔ Done z p sid
  len : z'.runs.length = z.runs.length
  back : ∀ a ∈ z'.runs, a ∈ z.runs ∨ a.sid = some sd ∧ (a.st.mine ≠ [] → sent)
  dropped : ∀ y ∈ z'.dropped, y ∈ z.dropped ∨ D y
theorem Moved.trans (a : Moved p sd sent D z z') (b : Moved p sd sent D z' z'') : Moved p sd sent D z z'' :=
  ⟨a.frame.trans b.frame, fun s => (b.done s).trans (a.done s), b.len.trans a.len,
    fun r h => (b.back r h).elim (a.back r) .inr, fun y h => (b.dropped y h).elim (a.dropped y) .inr⟩
theorem Moved.alike (a : Alike z z') : Moved p sd sent D z z' :=
  ⟨.alike a, fun _ => by unfold Done; rw [a.runs], by rw [a.runs], fun _ h => .inl (a.runs ▸ h), fun _ h => .inl (a.dropped ▸ h)⟩
theorem Moved.named (rq s) : Moved p sd sent D z (withName z rq s) :=
  ⟨.named rq s, fun _ => .rfl, rfl, fun _ => .inl, fun _ => .inl⟩
theorem Moved.steps {i r st' gs'} (S : Steps z i r st' gs' z') (hp : r.party = p) (hs : r.sid = some sd)
    (h : st'.mine ≠ [] → sent) (d : z'.dropped = z.dropped ∨ ∀ o ∈ r.plan.old, D (p, o.1, o.2.val)) : Moved p sd sent D z z' := by
  refine ⟨⟨fun j a e ne => ?_, fun a m ne => (S.back m).resolve_left fun e => ne (by rw [e]; exact hp), fun _ m => S.fixed.2.1 ▸ m,
    fun y m ne => (S.dropped y m).resolve_right fun ⟨_, _, e⟩ => ne (by rw [e]; exact hp)⟩, fun _ => S.done, S.length,
    fun a m => (S.back m).symm.imp_right fun e => by rw [e]; exact ⟨hs, h⟩, fun y m => ?_⟩
  · refine (S.other fun w => ne ?_).trans e
    subst w; rw [S.run.1] at e; cases e; exact hp
  · rcases d with d | d
    · exact .inl (d ▸ m)
    · exact (S.dropped y m).imp_right fun ⟨o, ho, e⟩ => e ▸ hp ▸ d o ho

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') {j : ℕ} {b} (e : l'[j]? = some b) :
    ∃ a, l[j]? = some a ∧ R a b := by
  induction h generalizing j with
  | nil => cases e
  | cons r _ ih => cases j with
    | zero => cases e; exact ⟨_, rfl, r⟩
    | succ j => exact ih e

variable {x x' : nunatak.party.Party} {B B' : Books} {n : ℕ} {s : Code.State} {u u' : U}
theorem tracks_seen {O K N st} (T : Tracks O K p x N st) (v) : Tracks O K p { x with seen := v } N st := by
  obtain ⟨M, S⟩ := T
  refine ⟨⟨M.number, M.pieces, M.key, M.marks, M.batches, M.nonces, M.attempts, ?_⟩, S⟩
  have := M.session
  revert this
  show (match x.signing, (N.party p).session with | some y, some z => _ | none, none => True | _, _ => False) →
    match x.signing, (N.party p).session with | some y, some z => _ | none, none => True | _, _ => False
  split
  · exact fun h => { h with }
  all_goals exact id
variable (J : Joint Y n s B u) (hp : Honest Y.c p) (hx : s.party p = some x)
include J hp hx
/-- **The end of a call** that changes p's note by f, its stage to σ and its names seen to l. -/
theorem Joint.ends {f : Note → Note} {σ l} (m : Moved p sd sent D u.1.1 u'.1.1) (proto : u'.1.2.proto = u.1.2.proto)
    (G : Ground Y u'.1.1 s.names s.link u.1.2.proto) (R : Runs Y u'.1.1) (full : ∀ r ∈ u'.1.1.runs, Full r)
    (hn : B'.notes = B.notes.upd p f) (hσ : B'.stage = update B.stage p σ) (hl : B'.seen = update B.seen p l)
    (hr : B'.runs = B.runs) (T : Tracks Y.C.O Y.K p x' (B.notes.upd p f) u.1.2.proto) (Q : Quiet p B.notes (B.notes.upd p f))
    (batches : ∀ b ∈ (f (B.notes.party p)).batches, b ∈ (B.notes.party p).batches)
    (ids : ∀ m' ∈ (f (B.notes.party p)).nonces, ∃ m ∈ (B.notes.party p).nonces, m.id = m'.id)
    (nonces : ∀ m ∈ (f (B.notes.party p)).nonces, m.spent = false → m ∈ (B.notes.party p).nonces ∧
      ∀ sid, m.id.1 = b64Bytes sid → ¬ D (p, sid, m.id.2))
    (stage : AtStage Y p x' u'.1.1 x'.preparing σ) (seen : x'.seen.val.map (bytes ·.val) = l.map b64Bytes)
    (more : l = B.seen p ∨ l = B.seen p ++ [sd]) (new : sent → sd ∈ l) (reached : Reached Y.calling x') :
    Joint Y (n + 1) (after s p [] [] x x' (s.approvals p) s.signs) B' u' := by
  have L := J.place hp hx
  have sub : ∀ a ∈ B.seen p, a ∈ l := fun a h => by rcases more with e | e <;> simp [e, h]
  have kept : B'.notes.kept = B.notes.kept := by rw [hn]; rfl
  refine J.quiet hp hx (hn ▸ T) (hn ▸ Q) (by rw [hn]; rfl) (by
      rw [hn]; exact ⟨⟨rfl, rfl⟩, rfl, by rw [upd_party]; exact batches, by rw [upd_party]; exact ids⟩) proto G R
    (hr.trans (J.runs.2.trans m.len.symm)) full m.frame (fun q d => by rw [hσ, hl]; exact ⟨update_of_ne d .., update_of_ne d ..⟩)
    ⟨by rw [hσ, update_self]; exact stage, by rw [hl, update_self]; exact seen, fun a ha e sid hs => ?_, fun y hy e => ?_,
      fun k hk sp => ?_⟩ ?_ reached
  · rw [hl, update_self, kept]
    refine ⟨fun ne => ?_, Iff.trans ⟨fun h => ?_, fun ⟨a₀, h₀, e₀, s₀, d₀⟩ => (L.runs a₀ h₀ e₀ sid s₀).2.2 ⟨a₀, h₀, e₀, s₀, d₀⟩⟩
      (m.done sid).symm⟩
    · rcases m.back a ha with h | ⟨h, k⟩
      · exact sub _ ((L.runs a h e sid hs).1 ne)
      · obtain rfl : sd = sid := Option.some.inj (h.symm.trans hs)
        exact new (k ne)
    · obtain ⟨sid', -, e', d⟩ := L.kept _ h rfl
      exact Y.h.1 e' ▸ d
  · obtain ⟨sid, a, b, c⟩ := L.kept y (kept ▸ hy) e
    exact ⟨sid, by rw [hl, update_self]; exact sub _ a, b, (m.done sid).2 c⟩
  · rw [hn, upd_party] at hk
    obtain ⟨a, b⟩ := nonces k hk sp
    obtain ⟨sid, ρ, g, k₁, k₂, k₃, k₄⟩ := L.takes k a sp
    exact ⟨sid, ρ, g, k₁, k₂, m.frame.kept _ k₃, fun w => (m.dropped _ w).elim k₄ (b sid k₁)⟩
  · rw [hl, update_self]
    have := J.count.2 p
    rcases more with e | e <;> simp [e] <;> omega
/-- The keys and the old roundings from which the party begins its run. -/
theorem Joint.starts (F : Y.Fair) {plan l} {r : ERun} {rq : Request} (hr : r ∈ u.1.1.runs) (own : r.party = p)
    (hq : r.request = some rq) (i : IsPlan plan rq.plan) (h : olds x plan = .ok l) :
    Starts (Y.setup rq r.me) (Y.inputs r rq (Y.name' rq)) (keysIn x) l := by
  have T := J.tracks hp hx
  have pl := request_plan hq
  obtain ⟨role, -, ok⟩ := J.runs.1.honest r hr
  rw [← pl] at role ok
  have apart (k : Role) (d : k ≠ roleOf r.me) : rq.plan.roles k ≠ p := fun e => d (rq.plan.roles.injective (e.trans (own.symm.trans role)))
  refine ⟨⟨J.tr hp hx, rfl, ok⟩, ⟨T.1.number.trans (congrArg Fin.val (own.symm.trans role)), T.1.key.1.2.2,
    J.pair hp hx F (apart _ ((by decide : ∀ a : Signer, lacking (pieceOf a) ≠ roleOf a) _)),
    J.pair hp hx F (apart _ (by generalize r.me = a; revert a; decide))⟩, ?_, i.once⟩
  unfold olds at h
  obtain ⟨ks, e, rfl⟩ : ∃ ks, (plan.old.val.map oldName).mapM (findNonce (noteIn x) plan.roles) = .ok ks ∧
      l = ks.filterMap fun k => (x.nonces.val[k]?).map (·.rounding) := by
    revert h; cases (plan.old.val.map oldName).mapM (findNonce (noteIn x) plan.roles) <;> intro h <;> cases h
    exact ⟨_, rfl, rfl⟩
  have names : plan.old.val.map oldName = rq.plan.old.map fun o => (b64Bytes o.1, o.2.val) := i.old
  rw [names] at e
  have each : List.Forall₂ (fun (o : Sid × Fin Nunatak.Engine.cap) g => ∃ m ∈ x.nonces.val, oldName m.name = (b64Bytes o.1, o.2.val) ∧
      g = m.rounding) rq.plan.old (ks.filterMap fun k => (x.nonces.val[k]?).map (·.rounding)) := by
    clear h names
    generalize rq.plan.old = os at e
    induction os generalizing ks with
    | nil => cases e; exact .nil
    | cons o os ih =>
      rw [List.map_cons, List.mapM_cons] at e
      cases f₁ : findNonce (noteIn x) plan.roles (b64Bytes o.1, o.2.val) <;> rw [f₁] at e
      · cases e
      cases f₂ : (os.map fun o => (b64Bytes o.1, o.2.val)).mapM (findNonce (noteIn x) plan.roles) <;> rw [f₂] at e <;> cases e
      obtain ⟨m, hm, a, -⟩ := findNonce_ok f₁
      obtain ⟨k, hk, rfl⟩ : ∃ k ∈ x.nonces.val[_]?, _ = m := by simpa [noteIn, marks] using hm
      rw [List.filterMap_cons, show x.nonces.val[_]? = some k from hk]
      exact .cons ⟨k, List.mem_of_getElem? hk, a, rfl⟩ (ih _ f₂)
  refine ⟨each.length_eq.symm, fun j g hg => ?_⟩
  obtain ⟨o, ho, m, hm, a, rfl⟩ := forall₂_right each hg
  obtain ⟨k, hk, _, H⟩ := T.1.nonces m hm
  obtain ⟨-, k', hk', -, b⟩ := J.ground.old r hr j o (pl ▸ ho)
  rw [(J.signing.holds p hp).names.1, a, show _ = some k' from hk'] at hk
  cases hk
  show Below 8 _ (r.gOld (rq.plan.fresh + j))
  rw [pl, ← b]; exact H.rounding

end Refine.Nunatak.Whole
