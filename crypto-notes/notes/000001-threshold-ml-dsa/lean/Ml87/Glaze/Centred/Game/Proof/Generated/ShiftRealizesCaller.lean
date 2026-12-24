import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftPlan
import Ml87.Glaze.Centred.Game.Proof.Pool.CountsCaller
import Ml87.Glaze.Centred.Game.Proof.Pool.Counts
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftRealizesCaller` at the constants of ML-DSA-87.
/-! # The caller of the layers of the pool under a shifted key, and what it and the simulator cost -/
noncomputable section
namespace Glaze.Game.Generated.Pooled
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Hybrid Hybrid.Count
variable {Γ : Setting} (pass : Deal Γ.ρ → Prop) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)

/-- What the caller keeps from the shift on: the key, the log, and the ledgers and vaults. -/
abbrev Keeping (Γ : Setting) := Public × Log (scheme₂ Γ) × (Party Γ.ρ → Own Γ)
/-- The state of the caller at the shift. -/
def opened (x : Drawn Γ.ρ) (w : Pair) : Keeping Γ := let pub := (begun x w).1
  (pub.1, ⟨pub, C.toList.map .corrupt⟩, fun i => ({}, { key := (shift x.2.1 w).heldBy i, pair := 0 }))
def callingLate (x : Drawn Γ.ρ) : (m : Late (scheme₂ Γ)) → Option (Keeping Γ) → Top Γ (Late.Reply _ m × Option (Keeping Γ))
  | .inl m, none => idle (fun z => (·, none) <$> oracles z) none m
  | .inl m, some g => (fun r => (r.1, some (g.1, r.2))) <$> calling C Qa Qs Qr g.1 m g.2
  | .inr w, none => let y := begun₂ x w
    pure (some (y.1, fun i => if i ∈ C then some (y.2.1 i) else none), some (opened C x w))
  | .inr _, some g => pure (none, some g)
/-- The verdict reads the log alone. -/
def judged (d : Deal Γ.ρ) (f : Forgery (types Γ)) (g : Option (Keeping Γ)) : Top Γ Prop :=
  g.elim (pure False) fun g => do
    pure ((← ((model₂ Γ Qa Qs Qr).unapproved 0 f ⟨g.2.1, fun i => (dealt 0 d 0 i, fun _ => none), {}⟩).via oracles) ∧ pass d)
variable (V : Finset (Party Γ.ρ)) (A : Shifter (scheme₂ Γ) (Forgery (types Γ)))
def playingLate (x : Drawn Γ.ρ) : Top Γ Prop := do
  let r ← (A (early V C x)).serve (callingLate C Qa Qs Qr x) none
  judged pass Qa Qs Qr x.2.1 r.1 r.2
def callerLate : Prog (Mid Γ) Mid.Ans Prop := aside (fun _ => Common.unif Out) do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal Γ.ρ)
  let K ← each _ fun i => each _ fun l => mid (.key i l)
  playingLate pass C Qa Qs Qr V A (a, d, K)
/-- The keys of honest pairs are not read. -/
theorem playing_keys (a d) (K : PairKeys Γ.ρ) :
    playingLate pass C Qa Qs Qr V A (a, d, fun i l => if i ∈ C ∨ l ∈ C then K (min i l) (max i l) else 0) =
    playingLate pass C Qa Qs Qr V A (a, d, K) := by
  have e (i) (hi : i ∈ C) : (fun l => if min i l ∈ C ∨ max i l ∈ C then K (min (min i l) (max i l)) (max (min i l) (max i l)) else 0) =
      fun l => K (min i l) (max i l) := by
    funext l
    rw [if_pos, min_eq_left min_le_max, max_eq_right min_le_max]
    rcases le_total i l with h | h
    · rw [min_eq_left h]; exact .inl hi
    · rw [max_eq_left h]; exact .inr hi
  have e₁ : early V C (a, d, fun i l => if i ∈ C ∨ l ∈ C then K (min i l) (max i l) else 0) = early V C (a, d, K) := by
    simp only [early]; congr 2; funext i; by_cases c : i ∈ C
    · simp only [if_pos c, e i c]
    · simp only [if_neg c]
  have e₂ : callingLate C Qa Qs Qr (a, d, fun i l => if i ∈ C ∨ l ∈ C then K (min i l) (max i l) else 0) =
      callingLate C Qa Qs Qr (a, d, K) := by
    funext m g
    rcases m with m | w <;> rcases g with _ | g <;> try rfl
    simp only [callingLate, begun₂, begun, opened]; congr 4; funext i; split_ifs with c
    · simp only [dealt, e i c]
    · rfl
  simp only [playingLate, e₁, e₂]

/-! ## Costs -/
theorem calling_late_paid (hN : Γ.ρ.N ≤ 25) (hK : ∀ r, (Γ.row r).K ≤ 388) (x) (m : Late (scheme₂ Γ)) (g) :
    Paid topCost (callingLate C Qa Qs Qr x m g) (if Late.isOracle _ m then 1 else 2 ^ 10) := by
  rcases m with m | w <;> rcases g with _ | g
  · cases m with
    | oracle y => exact map ((oracles_paid y).mono (by split <;> simp [Late.isOracle, Move.isOracle]))
    | _ => trivial
  · exact map (calling_paid C hN hK ..)
  · trivial
  · trivial
variable {A} in
theorem costs_late {q m : ℕ} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (cnt : Moving q m A) : Paid cost (callerLate pass C Qa Qs Qr V A) (q + 2 ^ 10 * m) := by
  obtain ⟨hN, hK⟩ := sized_le row sized
  refine map (serve (c := topCost) (fun x T => ?_) (free (draw _) fun a => free (draw _) fun d => ?_) _)
  · rcases x with x | x
    · exact map (one _ le_rfl)
    · rw [keeps]; split; exacts [trivial, map (draw _)]
  refine free (loop_free fun _ => loop_free fun _ => mid_paid _ le_rfl) fun K => rest ?_ fun r => ?_
  · exact (serve (calling_late_paid C Qa Qs Qr hN hK _) (two 1 (2 ^ 10) (cnt _).1 (cnt _).2) _).mono (by omega)
  · exact elim trivial fun g => rest
      (via oracles_paid (rest (rest (accepted (a := 0) (fun _ => one _ le_rfl) ..) fun _ => trivial) fun _ => trivial)) fun _ => trivial
/-- The shift is free. -/
def lateCost (a b : ℕ) : Late (scheme Γ) → ℕ | .inl m => moveCost a b m | .inr _ => 0
theorem carry_paid (hN : Γ.ρ.N ≤ 25) (hK : ∀ r, (Γ.row r).K ≤ 388) {a b : ℕ} (up enter) (m : Late (scheme₂ Γ)) (g) :
    Paid (lateCost a b) (carry (fun y : Input (scheme Γ) => standing C Qa Qs Qr y.1.1) up enter m g)
      (if Late.isOracle _ m then a else 2 ^ 16 * a + 2 * b) := by
  have run (k m s) : Paid (lateCost a b) ((standing C Qa Qs Qr k m s).via fun z => call (R := Late.Reply (scheme Γ)) (.inl z))
      (if m.isOracle then a else 2 ^ 16 * a + 2 * b) := via (fun _ => one _ le_rfl) (standing_paid C hN hK ..)
  obtain ⟨y, s⟩ := g
  rcases m with m | w <;> rcases y with _ | y
  · cases m with
    | oracle z => exact map (run _ (.oracle z) _)
    | _ => trivial
  · exact map (run ..)
  · exact map (one _ (Nat.zero_le _))
  · trivial
variable {A} in
theorem counts_late {n : Numbers} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (cnt : Moving n.q n.qM A) : Stepping n.realized (realize' C n Qr A) := by
  intro e
  obtain ⟨hN, hK⟩ := sized_le row sized
  have h (a b : ℕ) : Paid (lateCost a b) (realize' C n Qr A e) (a * n.q + (2 ^ 16 * a + 2 * b) * n.qM) :=
    map (serve (carry_paid C _ _ _ hN hK _ _) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨Count.calls (c := lateCost 1 0) (fun y => by rcases y with (_ | _ | _ | _) | _ <;> rfl) ((h 1 0).mono (by simp [Numbers.realized])),
    Count.calls (c := lateCost 0 1) (fun y => by rcases y with (_ | _ | _ | _) | _ <;> rfl) ((h 0 1).mono (by simp [Numbers.realized]))⟩

end Glaze.Game.Generated.Pooled
