import GyreHelped.Engine.Witness.Relay.Crews
import GyreHelped.Engine.Witness.Relay.Tables
/-! # What a helper holds in a relayed run

A process reads only the streams from and to its party. In a relayed run these are the run's streams (`Own.mix`), for an honest helper
on the game's table and for a corrupt one on the corrupt parties' table (`stream_mix`). So what a helper sends at a dealing, and what
it holds from a take of what was sent, are those of the run's streams (`proc_sent`, `proc_held`): its points of the tape's polynomials
(`proc_tape`) and of covers with zero lanes (`proc_covers`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {w : Own p L} {ω : Table p L}

section Deal
variable {g : Geometry} {st st' : Deal.Streams g.M}
theorem sent_congr (c : Deal.Count) {i : Fin g.M} (h : st i = st' i) (j : Fin g.M) : Deal.sent g c st i j = Deal.sent g c st' i j := by
  unfold Deal.sent Deal.randomPoly Deal.coverPoly; rw [h]
theorem tape_congr {j : Fin g.M} (h : st j = st' j) (h' : ∀ i, st i j = st' i j) (got : Fin g.M → List Fq) :
    Deal.tape g st got j = Deal.tape g st' got j := by
  refine congrArg (Deal.extract g) (funext fun i => funext fun u => ?_)
  unfold Deal.takenRandom
  split_ifs with e
  · subst e; unfold Deal.randomPoly; rw [h]
  all_goals rw [h']
theorem covers_congr (c : Deal.Count) {j : Fin g.M} (h : st j = st' j) (h' : ∀ i, st i j = st' i j) (got : Fin g.M → List Fq) :
    Deal.covers g c st got j = Deal.covers g c st' got j := by
  refine congrArg (Deal.extract g) (funext fun i => funext fun u => ?_)
  unfold Deal.takenCover
  by_cases e : i = j
  · subst e; rw [if_pos rfl, if_pos rfl]; unfold Deal.coverPoly; rw [h]
  · rw [if_neg e, if_neg e, h']
end Deal

theorem stream_mix {x : Proc p κ} {a₀ : Role p} {r : Run p} (hx : x.party = a₀) (hr : x.run = r) {d : Dealing p} {k : ℕ} {a b : Role p}
    (hab : a = a₀ ∨ b = a₀) (hT : b = a₀ → a.Bad → (x.takeNamed.getD k fun _ _ => 0) a = w.stream r d k a a₀)
    (hD : a = a₀ → b.Bad → (x.dealNamed.getD k fun _ _ => 0) b = w.stream r d k a₀ b) :
    x.stream (w.tab ω a₀) d k a b = w.mix ω r d k a b := by
  unfold Proc.stream Own.mix Own.tab
  rw [hx, hr]
  by_cases h1 : b = a₀ ∧ a.Bad
  · rw [if_pos h1, if_pos (.inl h1.2), hT h1.1 h1.2, h1.1]
  by_cases h2 : a = a₀ ∧ b.Bad
  · rw [if_neg h1, if_pos h2, if_pos (.inr h2.2), hD h2.1 h2.2, h2.1]
  rw [if_neg h1, if_neg h2]
  by_cases h0 : a₀.Bad
  · have hne : a ≠ b := by rintro rfl; obtain rfl : a = a₀ := hab.elim id id; exact h1 ⟨rfl, h0⟩
    rw [if_pos h0, if_pos (hab.imp (fun e => e ▸ h0) fun e => e ▸ h0), Own.stream, if_neg hne]
  · rw [if_neg h0, if_neg]
    rintro (h | h) <;> rcases hab with rfl | rfl
    exacts [h0 h, h1 ⟨rfl, h⟩, h2 ⟨rfl, h⟩, h0 h]

variable {C : Crew p L κ} (hb : ∀ j, (C.base j).party = .inl j ∧ (C.base j).run = C.run)
theorem getD_range_map {β : Type} (f : ℕ → β) (n k : ℕ) (z : β) : ((List.range n).map f).getD k z = if k < n then f k else z := by
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, h]

include hb
/-- The streams from a helper, once it has dealt. -/
theorem proc_from (D : Desk p κ) (j : Fin p.M) {k : ℕ} (hk : k < D.cs.length) (b : Role p) :
    (C.proc w D j).stream (w.tab ω (.inl j)) C.dealing k (.inl j) b = w.mix ω C.run C.dealing k (.inl j) b := by
  refine stream_mix (x := C.proc w D j) (hb j).1 (hb j).2 (.inl rfl) (fun _ _ => ?_) fun _ _ => ?_
  · simp only [Crew.proc, getD_range_map]; split_ifs <;> simp [Own.stream]; rfl
  · simp only [Crew.proc, getD_range_map, if_pos hk]
/-- The streams to a helper, once it has taken. -/
theorem proc_to (D : Desk p κ) (j : Fin p.M) {k : ℕ} (hk : k < D.gs.length) (hk' : k < D.cs.length) (a : Role p) :
    (C.proc w D j).stream (w.tab ω (.inl j)) C.dealing k a (.inl j) = w.mix ω C.run C.dealing k a (.inl j) := by
  refine stream_mix (x := C.proc w D j) (hb j).1 (hb j).2 (.inr rfl) (fun _ _ => ?_) fun _ _ => ?_
  · simp only [Crew.proc, getD_range_map, if_pos hk]
  · simp only [Crew.proc, getD_range_map, if_pos hk']
/-- The streams from a helper at its dealing. -/
theorem proc_dealing (D : Desk p κ) (j : Fin p.M) (b : Role p) :
    Proc.stream (w.tab ω (.inl j)) { C.proc w D j with dealNamed := (C.proc w D j).dealNamed ++
      [w.stream C.run C.dealing D.cs.length (.inl j)] } C.dealing D.cs.length (.inl j) b =
      w.mix ω C.run C.dealing D.cs.length (.inl j) b := by
  have := proc_from (w := w) (ω := ω) hb (C.dealt D ⟨0, 0⟩ fun _ => []) j (k := D.cs.length) (by simp [Crew.dealt]) b
  rw [proc_dealt] at this
  exact this
theorem proc_sent (D : Desk p κ) (c : Deal.Count) (i b : Fin p.M) :
    ((List.finRange p.M).map (Deal.sent ⟨p.M, p.h, κ⟩ c (Proc.streams (w.tab ω (.inl i)) { C.proc w D i with
      dealNamed := (C.proc w D i).dealNamed ++ [w.stream C.run C.dealing D.cs.length (.inl i)] } C.dealing D.cs.length) i)).getD b.val [] =
      Deal.sent ⟨p.M, p.h, κ⟩ c (w.among ω C.run C.dealing D.cs.length) i b := by
  rw [Key.getD_map_finRange]
  exact sent_congr (g := ⟨p.M, p.h, κ⟩) c (funext fun b => proc_dealing hb D i (.inl b)) b

variable {D : Desk p κ} {k : ℕ} (hk : k < D.gs.length) (hk' : k < D.cs.length)
  (hg : ∀ i j, D.gs.getD k (fun _ _ => []) (.inl i) j = Deal.sent ⟨p.M, p.h, κ⟩ (D.cs.getD k ⟨0, 0⟩) (w.among ω C.run C.dealing k) i j)
  {V : List (Input κ)} (hV : k < takesIn V)
include hk hk' hg hV
theorem proc_held (j : Fin p.M) : (C.proc w D j).held (w.tab ω (.inl j)) C.dealing V k =
    (Deal.tape ⟨p.M, p.h, κ⟩ (w.among ω C.run C.dealing k)
      (fun i => Deal.sent ⟨p.M, p.h, κ⟩ (D.cs.getD k ⟨0, 0⟩) (w.among ω C.run C.dealing k) i j) j,
    Deal.covers ⟨p.M, p.h, κ⟩ (D.cs.getD k ⟨0, 0⟩) (w.among ω C.run C.dealing k)
      (fun i => Deal.sent ⟨p.M, p.h, κ⟩ (D.cs.getD k ⟨0, 0⟩) (w.among ω C.run C.dealing k) i j) j) := by
  have e (i : Fin p.M) : ((C.proc w D j).got.getD k fun _ => []) (.inl i) =
      Deal.sent ⟨p.M, p.h, κ⟩ (D.cs.getD k ⟨0, 0⟩) (w.among ω C.run C.dealing k) i j := by
    rw [← hg]; simp [Crew.proc, List.getD_eq_getElem?_getD, hk]
  have h1 : (C.proc w D j).streams (w.tab ω (.inl j)) C.dealing k j = w.among ω C.run C.dealing k j :=
    funext fun b => proc_from hb D j hk' (.inl b)
  have h2 (i) : (C.proc w D j).streams (w.tab ω (.inl j)) C.dealing k i j = w.among ω C.run C.dealing k i j :=
    proc_to hb D j hk hk' (.inl i)
  unfold Proc.held
  simp only [show (C.proc w D j).party = .inl j from (hb j).1, if_pos hV, e]
  exact Prod.ext (tape_congr (g := ⟨p.M, p.h, κ⟩) h1 h2 _) (covers_congr (g := ⟨p.M, p.h, κ⟩) _ h1 h2 _)
theorem proc_tape (hG : Geometry.Ok ⟨p.M, p.h, κ⟩) (j : Fin p.M) {u : ℕ} (hu : u < (D.cs.getD k ⟨0, 0⟩).random) :
    ((C.proc w D j).held (w.tab ω (.inl j)) C.dealing V k).1 u = (w.tape ω κ C.run C.dealing k u).eval (helperPt j) := by
  rw [proc_held hb hk hk' hg hV]
  exact tape_sent hG _ _ j hu
theorem proc_covers (hG : Geometry.Ok ⟨p.M, p.h, κ⟩) {u : ℕ} (hu : u < (D.cs.getD k ⟨0, 0⟩).cover) :
    throughLanes κ univ (fun j => ((C.proc w D j).held (w.tab ω (.inl j)) C.dealing V k).2 u) = 0 := by
  simp only [proc_held hb hk hk' hg hV]
  exact (Deal.tapesFit ⟨p.M, p.h, κ⟩ _ _ hG).2 u (hu.trans_le (dealings_le hG _).2)
end GyreHelped.Engine.Witness
