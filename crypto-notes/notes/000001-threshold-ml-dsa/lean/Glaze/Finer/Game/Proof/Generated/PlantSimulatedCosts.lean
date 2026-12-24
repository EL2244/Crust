import Glaze.Finer.Game.Proof.Generated.PlantPlan
import Glaze.Finer.Game.Proof.Pool.CountsTools
-- A copy of `Glaze.Game.Proof.Generated.PlantSimulatedCosts` for cells of 11 bits and more signers.
/-! # What the caller and the simulator of key generation cost -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Hybrid Hybrid.Count
variable {Γ : Setting} {R : ℕ}

section Rules
variable {Q α ι : Type} {A : Q → Type} {c : Q → ℕ}
/-- Two counts give a price. -/
theorem weigh {o o' : Q → Bool} {p : Prog Q A α} {a b : ℕ} (k k' : ℕ) (h : Law.Calls o p a) (h' : Law.Calls o' p b) :
    Paid (fun x => k * (o x).toNat + k' * (o' x).toNat) p (k * a + k' * b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw l f ih => exact fun y hy => ih y (h y hy) (h' y hy)
  | ask x f ih =>
    have e := Nat.mul_le_mul_left k h.1; have e' := Nat.mul_le_mul_left k' h'.1
    exact ⟨Nat.add_le_add e e', fun r => (ih r (h.2 r) (h'.2 r)).mono (by simp only [Nat.mul_sub]; omega)⟩
theorem unpriced (p : Prog Q A α) : Paid (fun _ => 0) p 0 := by
  induction p with
  | ret x => trivial
  | draw l f ih => exact fun y _ => ih y
  | ask x f ih => exact ⟨le_rfl, ih⟩
theorem across_free [Fintype ι] {f : ι → Prog Q A α} (h : ∀ j, Paid c (f j) 0) : Paid c (across f) 0 := Count.map (loop_free fun _ => h _)
theorem cell_free {t : ι → Option α} {j : ι} {l : PMF α} {m : ℕ} : Paid c (cell t j (sample l : Prog Q A α)) m :=
  Count.elim (Count.map (draw _)) fun _ => trivial
theorem board_free {bad i} (x : Ask₅ Γ) (z) {m : ℕ} : Paid c (board (R := A) bad i x z) m := by
  cases x with
  | mask v l => exact Count.elim trivial fun _ => Count.map cell_free
  | coins x y => rw [board]; split <;> exact Count.map (draw _)
  | _ => trivial
end Rules

/-! ## The checks of a party -/
/-- Signatures and their checks are free, an oracle costs `a`, and `m` covers one further operation beside the oracles of a step. -/
structure Priced (c : Op₅ Γ → ℕ) (a m : ℕ) : Prop where
  sign : ∀ x, c (.sign x) = 0
  check : ∀ l x, c (.check l x) = 0
  ora : ∀ z, c (.ora z) ≤ a
  all : ∀ o, c o ≤ m
  room : Γ.ρ.N * a + 2 * a ≤ m
  commit : ∀ t salt A, c (.commit t salt A) ≤ m - Γ.ρ.N * a - 2 * a
  test : ∀ x, c (.test x) ≤ m - Γ.ρ.N * a - 2 * a
theorem control_paid {c : Op₅ Γ → ℕ} {a m : ℕ} (h : Priced c a m) (binds i x r) : Paid c (control₅ binds i x r) m := by
  have post (t b) : Paid c (post t b) 0 := free (one _ (h.sign _).le) fun _ => trivial
  have expand (t) : Paid c (expand t) (2 * a) := seq a a (by omega) (one _ (h.ora _)) fun _ => rest (one _ (h.ora _)) fun _ => trivial
  have all (o) : Paid c (op₅ o) m := one _ (h.all o)
  have room := h.room
  rcases x with q | (es | tag | _ | ⟨x, y⟩)
  · cases q with
    | keygen _ a => exact rest (all _) fun _ => post ..
    | sign q => exact Count.map (all _)
    | _ => trivial
  · refine Count.elim trivial fun r => free (loop_free fun _ => one _ (h.check ..).le) fun ok => ?_
    dsimp only
    split
    · trivial
    split
    · exact rest (all _) fun _ => trivial
    · exact rest (all _) fun _ => Count.elim trivial fun _ => post ..
    · split
      · exact rest (all _) fun _ => post ..
      · trivial
    · refine seq _ (m - Γ.ρ.N * a) (by omega) (loop fun _ => one _ (h.ora _)) fun _ => ?_
      split
      · exact seq _ (m - Γ.ρ.N * a - 2 * a) (by omega) (expand _) fun y =>
          rest (one _ (h.commit ..)) fun _ => post ..
      · trivial
    · exact (post ..).mono (Nat.zero_le _)
    · exact rest (all _) fun _ => post ..
    · refine seq _ (m - Γ.ρ.N * a) (by omega) (loop fun _ => one _ (h.ora _)) fun _ => ?_
      split
      · refine seq _ (m - Γ.ρ.N * a - 2 * a) (by omega) (expand _) fun y =>
          rest (one _ (h.test _)) fun _ => ?_
        split
        · exact free (one _ (h.sign _).le) fun _ => trivial
        · trivial
      · trivial
    · trivial
  · exact Count.elim trivial fun _ => (post ..).mono (Nat.zero_le _)
  · refine Count.elim trivial fun r => free (loop_free fun _ => one _ (h.check ..).le) fun ok => ?_
    split
    · exact rest (all _) fun _ => trivial
    · trivial
  · exact Count.map (all _)

/-! ## The caller -/
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R₀ : ℕ)
theorem priced (row : Γ.ρ ∈ rows) (i run) : Priced (fun o => cost (Γ := Γ) (.act i run o)) 1 (2 ^ (Γ.ρ.N + 2)) := by
  have e : Γ.ρ.N + 2 ≤ 2 ^ Γ.ρ.N := by
    generalize Γ.ρ = ρ at row
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ => le_rfl, fun o => ?_, ?_, fun _ _ _ => ?_, fun _ => ?_⟩
  · cases o <;> simp only [cost, pow_add] <;> omega
  all_goals simp only [cost, pow_add]; omega
/-- Steps and calls of the coins. -/
def counts : Move (scheme₅ Γ test) → Bool := (· matches .step .. | .ideal _ (.coins ..))
theorem ruling_paid (row : Γ.ρ ∈ rows) (x g) : Paid cost (ruling test C n Qr R₀ x g)
    (1 * x.isOracle.toNat + 2 ^ (Γ.ρ.N + 2) * (counts test x).toNat) := by
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Count.map (one _ (Nat.zero_le _))
  · exact Count.map (one _ le_self_add)
  · obtain ⟨w, st⟩ := g
    rw [ruling]; split
    · exact rest ((via (fun _ => one _ le_rfl) (control_paid (priced row i run) ..)).mono (by simp [counts])) fun _ => trivial
    · trivial
  · trivial
  · rw [ruling]; split
    · exact Count.map (one _ (Nat.zero_le _))
    · trivial

/-! ## The simulator -/
/-- A price `a` for oracles and `b` for other moves, at the game with `R` deals and above it. -/
def fee (a b : ℕ) : Offer Γ R → ℕ | .inl _ => a | .inr _ => b
def fee₅ (a b : ℕ) : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ → ℕ | .inl (.inl _) => a | .inr (.coins ..) => b | _ => 0
def feeOp (b : ℕ) : Op₅ Γ → ℕ | .open _ | .test _ | .session .. => b | _ => 0
variable {a b : ℕ}
theorem below_paid (c honest y) (g : Lab Γ R) : Paid (fee a b) (below₅ C c honest y g) (fee₅ a b y) := by
  have read (z : Ora₅ Γ.ρ) (m) : Paid (R := Offer.Reply) (fee (Γ := Γ) (R := R) a b) ((g.table z).elim
      ((fun v => (v, { g with table := update g.table z (some v) })) <$> sample z.law) fun v => pure (v, g)) m :=
    Count.elim (Count.map (draw _)) fun _ => trivial
  rcases y with (z | z) | x
  · exact Count.map (one _ le_rfl)
  · cases z with
    | digest v U s => simp only [below₅]; split; exacts [Count.map cell_free, read ..]
    | _ => exact read ..
  cases x with
  | coins x y =>
    simp only [below₅]; split
    · exact rest (one _ le_rfl) fun _ => Count.elim (Count.map (board_free ..)) fun _ => trivial
    · exact Count.map (board_free ..)
  | _ => exact Count.map (board_free ..)
theorem openings_paid (t) (r : Fin R) (e g) : Paid (fee a b) (openings C t r e g) b :=
  free (serve (c := fun _ => 0) (fun _ _ => by exact board_free ..) (unpriced _) _) fun _ => rest (one _ le_rfl) fun _ => free (draw _) fun _ => trivial
theorem pretend_paid (E : Fin R → Early Γ.ρ) (i run x s) : Paid (fee a b) (pretend₅ test C E i run x s) (feeOp b x) := by
  obtain ⟨s, g⟩ := s
  have own {x} (h : Paid (fee₅ a b) (operate₅ test i run x (s, fun _ => none)) 0) : Paid (fee a b)
      ((fun r => (r.1.1, r.1.2.1, r.2)) <$> (operate₅ test i run x (s, fun _ => none)).serve (below₅ C (some i) True) g) 0 :=
    Count.map (serve (below_paid C _ _) h g)
  cases x with
  | toss | commit => exact Count.map (draw _)
  | coin v =>
    refine free (draw _) fun _ => ?_
    dsimp only; split
    · exact free (draw _) fun _ => free (draw _) fun _ => trivial
    · trivial
  | «open» t =>
    simp only [pretend₅]; split
    · exact rest (Count.elim (openings_paid ..) fun _ => trivial) fun _ => free (draw _) fun _ => trivial
    · trivial
  | test x => exact Count.elim trivial fun _ => Count.map (one _ le_rfl)
  | load x => trivial
  | session x y =>
    simp only [pretend₅]; split
    · exact Count.map (one _ le_rfl)
    · trivial
  | ora z | sign z | check l z => exact own (Count.map (one _ le_rfl))
  | deal v => exact own (free (draw _) fun _ => free (across_free fun (U, l) => by dsimp only; split; exacts [one _ le_rfl, trivial]) fun _ => trivial)
  | digests v =>
    refine own (free (across_free fun U => by split; exacts [trivial, one _ le_rfl]) fun _ => ?_)
    split
    · exact Count.map (across_free fun _ => Count.elim trivial fun _ => one _ le_rfl)
    · trivial
theorem planter_paid (E : Fin R → Early Γ.ρ) (x g) : Paid (fee a b) (planter test C n Qr R₀ E x g)
    (a * x.isOracle.toNat + b * (counts test x).toNat) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Count.map ((below_paid ..).mono (by cases y <;> simp [fee₅, Move.isOracle]))
  · obtain ⟨w, st, g⟩ := g
    rw [planter]; split
    · refine rest ((serve (pretend_paid test C E i run) (control_paid (a := 0) (m := b) ?_ ..) _).mono (by simp [counts])) fun _ => trivial
      exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ => le_rfl, fun o => by cases o <;> simp [feeOp], by simp, fun _ _ _ => by simp [feeOp], fun _ => by simp [feeOp]⟩
    · trivial
  · trivial
  · rw [planter]; split
    · exact Count.map ((below_paid ..).mono (by cases x <;> simp [fee₅, counts]))
    · trivial
theorem costs' : Costs := by
  intro Γ test C n Qr R R₀ A row _ _ _ cnt
  have both (a b E) : Paid (fee a b) (planting test C n Qr R₀ R A E) (a * n.q + b * n.qM) :=
    rest (serve (planter_paid test C n Qr R₀ E) (weigh a b (cnt _).1 (cnt _).2) _) fun _ => trivial
  refine ⟨Count.map ((serve (ruling_paid test C n Qr R₀ row) (weigh 1 _ (cnt _).1 (cnt _).2) _).mono (by simp)), fun E => ⟨?_, ?_⟩⟩
  · exact calls (fun x => by cases x <;> rfl) ((both 1 0 E).mono (by simp))
  · exact calls (fun x => by cases x <;> rfl) ((both 0 1 E).mono (by simp))

end Glaze.Game.Generated.Plant.Simulating
