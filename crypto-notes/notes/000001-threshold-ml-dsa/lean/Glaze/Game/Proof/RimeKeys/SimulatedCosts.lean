import Glaze.Game.Proof.RimeKeys.Plan
import Glaze.Game.Proof.Generated.PlantSimulatedCosts
/-! # What the caller and the simulator of key generation cost -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Hybrid Hybrid.Count
open Generated (Offer)
open Generated.Plant.Simulating (weigh cell_free fee)
variable {Γ : Setting} {R : ℕ}

theorem board_free {Q : Type} {A : Q → Type} {c : Q → ℕ} {bad i} (x : Ask₇ Γ) (z) {m : ℕ} : Paid c (board (R := A) bad i x z) m := by
  cases x with
  | key v l => exact Count.elim trivial fun _ => Count.map cell_free
  | coins x y => rw [board]; split <;> exact Count.map (draw _)
  | _ => trivial
/-- Signatures and their checks are free, an oracle costs `a`, and `m` covers one further operation beside the oracles of a step. -/
structure Priced (c : Op₇ Γ → ℕ) (a m : ℕ) : Prop where
  sign : ∀ x, c (.sign x) = 0
  check : ∀ l x, c (.check l x) = 0
  ora : ∀ z, c (.ora z) ≤ a
  all : ∀ o, c o ≤ m
  room : Γ.ρ.N * a + 2 * a ≤ m
  hide : ∀ t salt A, c (.hide t salt A) ≤ m - Γ.ρ.N * a - 2 * a
  keep : ∀ x, c (.keep x) ≤ m - Γ.ρ.N * a - 2 * a
theorem control_paid {c : Op₇ Γ → ℕ} {a m : ℕ} (h : Priced c a m) (hides i x r) : Paid c (control₇ hides i x r) m := by
  have expand (t) : Paid c (expand t) (2 * a) := seq a a (by omega) (one _ (h.ora _)) fun _ => rest (one _ (h.ora _)) fun _ => trivial
  have all (o) : Paid c (op₇ o) m := one _ (h.all o)
  have room := h.room
  rcases x with q | (es | ⟨x, y⟩)
  · cases q with
    | keygen _ a => exact rest (all _) fun _ => trivial
    | sign q => exact Count.map (all _)
    | other x =>
      refine free (loop_free fun _ => one _ (h.check ..).le) fun ok => ?_
      split
      · exact rest (all _) fun _ => trivial
      · trivial
    | _ => trivial
  · refine Count.elim trivial fun r => ?_
    simp only [advance]
    split
    · trivial
    split
    · exact rest (all _) fun _ => free (one _ (h.sign _).le) fun _ => trivial
    · refine free (loop_free fun _ => one _ (h.check ..).le) fun ok => seq _ (m - Γ.ρ.N * a) (by omega) (loop fun _ => one _ (h.ora _)) fun _ => ?_
      split
      · exact seq _ (m - Γ.ρ.N * a - 2 * a) (by omega) (expand _) fun y => rest (one _ (h.hide ..)) fun _ => Count.elim trivial fun _ => trivial
      · trivial
    · exact rest (all _) fun _ => trivial
    · refine seq _ (m - Γ.ρ.N * a) (by omega) (loop fun _ => one _ (h.ora _)) fun _ => ?_
      split
      · refine seq _ (m - Γ.ρ.N * a - 2 * a) (by omega) (expand _) fun y => rest (one _ (h.keep _)) fun _ => ?_
        split
        · exact free (one _ (h.sign _).le) fun _ => trivial
        · trivial
      · trivial
    · trivial
  · exact Count.map (all _)

/-! ## The caller -/
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (j : Party Γ.ρ) (n : Numbers) (Qr : ℕ) (tests : ℕ → Pair → Prop) (runs : Party Γ.ρ → ℕ)
theorem priced (row : Γ.ρ ∈ rows) (i run) : Priced (fun o => cost (Γ := Γ) (.act i run o)) 1 (2 ^ 5) := by
  have e := (rows_le row).1
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ => le_rfl, fun o => ?_, ?_, fun _ _ _ => ?_, fun _ => ?_⟩
  · cases o <;> simp only [cost] <;> omega
  all_goals first | omega | (simp only [cost]; omega)
/-- Oracles and pair keys, and steps and calls of the coins. -/
def reads : Move (scheme₇ Γ tests) → Bool := (· matches .oracle _ | .ideal _ (.key ..))
def counts : Move (scheme₇ Γ tests) → Bool := (· matches .step .. | .ideal _ (.coins ..))
theorem ruling_paid (row : Γ.ρ ∈ rows) (x g) : Paid cost (ruling C n Qr tests runs x g) (1 * (reads tests x).toNat + 2 ^ 5 * (counts tests x).toNat) := by
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Count.map (one _ (Nat.zero_le _))
  · exact Count.map (one _ le_self_add)
  · obtain ⟨w, st⟩ := g
    rw [ruling]; split
    · exact rest ((via (fun _ => one _ le_rfl) (control_paid (priced row i run) ..)).mono (by simp [counts])) fun _ => trivial
    · trivial
  · trivial
  · rw [ruling]; split
    · exact Count.map (one _ (by cases x <;> simp [cost, reads]))
    · trivial

/-! ## The simulator -/
def fee₇ (a b : ℕ) : (Generated.Plant.Hash₃ Γ ⊕ Ora₇ Γ.ρ) ⊕ Ask₇ Γ → ℕ | .inl (.inl _) => a | .inr (.coins ..) => b | _ => 0
def feeOp (b : ℕ) : Op₇ Γ → ℕ | .open _ | .session .. => b | _ => 0
variable {a b : ℕ}
theorem below_paid (c y) (g : Lab Γ R) : Paid (fee a b) (below₇ C c y g) (fee₇ a b y) := by
  rcases y with (z | z) | x
  · exact Count.map (one _ le_rfl)
  · exact Count.elim (Count.map (draw _)) fun _ => trivial
  cases x with
  | coins x y =>
    simp only [below₇]; split
    · exact rest (one _ le_rfl) fun _ => Count.elim (Count.map (board_free ..)) fun _ => trivial
    · exact Count.map (board_free ..)
  | _ => exact Count.map (board_free ..)
theorem pretend_paid (E : Fin R → Shown Γ.ρ) (i run x s) : Paid (fee a b) (pretend₇ test C j E i run x s) (feeOp b x) := by
  obtain ⟨s, g⟩ := s
  have own {x} (h : Paid (fee₇ a b) (operate₇ test True i run x (s, fun _ => none, fun _ => none)) 0) (k) : Paid (fee a b)
      ((fun r => (r.1.1, r.1.2.1, r.2)) <$> (operate₇ test True i run x (s, fun _ => none, fun _ => none)).serve (below₇ C (some i)) g) k :=
    (Count.map (serve (below_paid C _) h g)).mono (Nat.zero_le _)
  cases x with
  | toss =>
    simp only [pretend₇]; split
    · exact Count.map (draw _)
    · exact own (x := .toss) (free (draw _) fun _ => Count.map (one _ le_rfl)) _
  | coin v =>
    simp only [pretend₇]; split
    · refine free (draw _) fun _ => ?_
      split
      · exact Count.map (draw _)
      · trivial
    · exact own (x := .coin v) trivial _
  | hide t salt A =>
    refine Count.elim trivial fun p => ?_
    split
    · exact Count.map (draw _)
    · exact free (draw _) fun _ => Count.map (below_paid ..)
  | «open» t =>
    simp only [pretend₇]; split
    · split
      · exact rest (one _ le_rfl) fun _ => free (draw _) fun _ => trivial
      · trivial
    · exact own (x := .open t) trivial _
  | keep x | load x => trivial
  | session x y =>
    simp only [pretend₇]; split
    · split
      · exact Count.map (Count.map (one _ le_rfl))
      · split
        · exact Count.map (Count.map (one _ le_rfl))
        · trivial
      · exact Count.map (Count.map (one _ le_rfl))
    · trivial
  | ora z | sign z | check l z => exact own (Count.map (one _ le_rfl)) _
theorem planter_paid (E : Fin R → Shown Γ.ρ) (x g) : Paid (fee a b) (planter test C j n Qr tests runs E x g)
    (a * (reads tests x).toNat + b * (counts tests x).toNat) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Count.map ((below_paid ..).mono (by cases y <;> simp [fee₇, reads]))
  · obtain ⟨w, st, g⟩ := g
    rw [planter]; split
    · refine rest ((serve (pretend_paid test C j E i run) (control_paid (a := 0) (m := b) ?_ ..) _).mono (by simp [counts])) fun _ => trivial
      exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ => le_rfl, fun o => by cases o <;> simp [feeOp], by simp, fun _ _ _ => by simp [feeOp], fun _ => by simp [feeOp]⟩
    · trivial
  · trivial
  · rw [planter]; split
    · exact Count.map ((below_paid ..).mono (by cases x <;> simp [fee₇, counts]))
    · trivial
theorem costs' : Costs := by
  intro Γ test C j n Qr tests runs A sq _ _ cnt
  have both (a b E) : Paid (fee a b) (planting test C j n Qr tests runs A E) (a * n.q + b * n.qM) :=
    rest (serve (planter_paid test C j n Qr tests runs E) (weigh a b (cnt _).1 (cnt _).2) _) fun _ => trivial
  refine ⟨Count.map ((serve (ruling_paid C n Qr tests runs sq.1) (weigh 1 _ (cnt _).1 (cnt _).2) _).mono (by simp)), fun E => ⟨?_, ?_⟩⟩
  · exact calls (fun x => by cases x <;> rfl) ((both 1 0 E).mono (by simp))
  · exact calls (fun x => by cases x <;> rfl) ((both 0 1 E).mono (by simp))

end Glaze.Game.RimeKeys.Plant.Simulating
