import Ml87.Glaze.Centred.Proof.Plants.Pays
-- A copy of `Glaze.Centred.Proof.Plants.Costs` at the constants of ML-DSA-87.
/-! # What the caller and the simulator cost -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Costing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}

section Rules
variable {Q : Type} {V : Q → Type} {c : Q → ℕ} {p : Prog Q V α}
/-- Two counts give a price. -/
theorem weigh {o o' : Q → Bool} {a b : ℕ} (k k' : ℕ) (h : Law.Calls o p a) (h' : Law.Calls o' p b) :
    Paid (fun x => k * (o x).toNat + k' * (o' x).toNat) p (k * a + k' * b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw l f ih => exact fun y hy => ih y (h y hy) (h' y hy)
  | ask x f ih =>
    have e := Nat.mul_le_mul_left k h.1; have e' := Nat.mul_le_mul_left k' h'.1
    exact ⟨Nat.add_le_add e e', fun r => (ih r (h.2 r) (h'.2 r)).mono (by simp only [Nat.mul_sub]; omega)⟩
theorem counted {o : Q → Bool} {n : ℕ} (e : ∀ x, c x = (o x).toNat) (h : Paid c p n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret x => trivial
  | draw l f ih => exact fun y hy => ih y (h y hy)
  | ask x f ih => exact ⟨e x ▸ h.1, fun r => ih r (e x ▸ h.2 r)⟩
end Rules

/-! ## The caller -/
theorem room {ρ : Row} (row : ρ ∈ rows) : 4 * ρ.N ^ 2 + 7 * ρ.N + 8 ≤ 2 ^ (ρ.N + 2) := by revert ρ; decide +kernel
theorem lead_paid (row : Γ.ρ ∈ rows) (i run x r f) : Paid (fun o : Act π Γ => cost (.act i run o)) (lead i x r f) (2 ^ (Γ.ρ.N + 3)) := by
  have := room row; have : 2 ^ (Γ.ρ.N + 3) = 2 * 2 ^ (Γ.ρ.N + 2) := by ring
  have one (o : Act π Γ) : Paid (fun o : Act π Γ => cost (.act i run o)) (act o) (cost (.act i run o)) := .call le_rfl
  have loop {h : Party Γ.ρ → Lead π Γ Dig} (e : ∀ l, Paid (fun o : Act π Γ => cost (.act i run o)) (h l) 1) :
    Paid (fun o : Act π Γ => cost (.act i run o)) (each _ h) Γ.ρ.N := (Paid.each e).mono (Nat.mul_one _).le
  refine .next (one _) fun keys => ?_
  rcases x with q | (⟨cms, ps⟩ | ⟨coins, same⟩ | ⟨coms, ag⟩ | ops | ⟨kid, sigs⟩ | ⟨kid, y⟩)
  · cases q with
    | keygen => exact .ite (.seq 1 (one _) fun _ => .map _ ((one _).mono (by simp only [cost]; omega))) trivial
    | sign => exact .ite (.map _ (.call (Nat.zero_le _))) trivial
    | _ => trivial
  · refine .elim trivial fun r => .ite (.seq (2 * Γ.ρ.N) (one _) fun _ => .ite (.seq 1 (one _) fun _ => .seq (2 * Γ.ρ.N) (one _) fun _ => ?_) (.pure _)) (.pure _)
    exact .first ((one _).mono (by simp only [cost]; omega)) fun _ => .pure _
  · refine .elim trivial fun r => .ite (.seq Γ.ρ.N (loop fun _ => one _) fun _ => .seq (2 * Γ.ρ.N) (one _) fun _ => .ite
      (.seq 1 (one _) fun _ => .seq 1 (one _) fun _ => .seq (2 ^ (Γ.ρ.N + 2) + 2) (one _) fun _ => .ite (.seq (2 * Γ.ρ.N + 4) (one _) fun _ => ?_) (.pure _)) (.pure _)) (.pure _)
    exact .first (.members 2 (fun _ => one _) (by omega)) fun _ => .pure _
  · refine .elim trivial fun r => .ite (.seq (2 * Γ.ρ.N) (one _) fun _ => .ite ?_ (.pure _)) (.pure _)
    exact .first ((one _).mono (by simp only [cost]; omega)) fun _ => .pure _
  · refine .elim trivial fun r => .ite (.seq Γ.ρ.N (loop fun _ => one _) fun _ => ?_) (.pure _)
    split
    · exact .seq 1 (one _) fun _ => .seq 1 (one _) fun _ => .seq (2 * Γ.ρ.N + 4) (one _) fun _ => .first (.call (Nat.zero_le _)) fun _ => .pure _
    · trivial
  · exact .elim trivial fun _ => .next (.each (n := 0) fun _ => one _) fun _ => .ite (.next (one _) fun _ => .pure _) (.pure _)
  · exact .ite (.map _ (.call (Nat.zero_le _))) trivial
variable (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ)
/-- Steps and calls of the coins. -/
def counts : Move (scheme₅ π D test) → Bool := (· matches .step .. | .ideal _ (.coins ..))
theorem ruling_paid (row : Γ.ρ ∈ rows) (x : Move (scheme₅ π D test)) (g) : Paid cost (ruling R₀ test C n Qr x g)
    (1 * x.isOracle.toNat + 2 ^ (Γ.ρ.N + 3) * (counts test x).toNat) := by
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact .map _ (.call (Nat.zero_le _))
  · exact .map _ (.call le_self_add)
  · exact .ite (.first ((Paid.via (fun _ => .call le_rfl) (lead_paid row ..)).mono (by simp [counts])) fun _ => trivial) trivial
  · trivial
  · refine .ite (.map _ (.call ?_)) trivial
    cases x <;> simp [cost, counts, Move.isOracle, Nat.one_le_two_pow]

/-! ## The simulator -/
/-- A price `a` for oracles and `b` for other moves. -/
def fee (a b : ℕ) : Offer D R → ℕ | .inl _ => a | .inr _ => b
def feeOp (b : ℕ) : Op₅ π Γ → ℕ | .open _ | .draw _ | .session .. => b | _ => 0
variable {a b : ℕ}
theorem control_paid (i x r f) : Paid (feeOp (π := π) (Γ := Γ) b) (control₅ i True True x r f) b := by
  have one (o : Op₅ π Γ) : Paid (feeOp b) (op₅ o) (feeOp b o) := .call le_rfl
  have loop {β} {d : β} {h : Party Γ.ρ → Code₅ π Γ β} (e : ∀ l, Paid (feeOp b) (h l) 0) : Paid (feeOp b) (others i d h) 0 := .members 0 e le_rfl
  refine .next (one _) fun keys => ?_
  rcases x with q | (⟨cms, ps⟩ | ⟨coins, same⟩ | ⟨coms, ag⟩ | ops | ⟨kid, sigs⟩ | ⟨kid, y⟩)
  · cases q with
    | keygen => exact .ite (.map _ (.next (one _) fun _ => .next (.sample _) fun _ => .next (loop fun _ =>
        .next (one _) fun _ => .next (one _) fun _ => .next (one _) fun _ => .pure _) fun _ => .pure _)) trivial
    | sign => exact .ite (.map _ (one _)) trivial
    | _ => trivial
  · exact .elim trivial fun r => .ite (.next (loop fun _ => .next (one _) fun _ => .next (one _) fun _ => .ite (.map _ (one _)) (.pure _)) fun _ =>
      .ite (.next (one _) fun _ => .next (.each (n := 0) fun _ => one _) fun _ => .next (loop fun _ => .elim (.pure _) fun _ => one _) fun _ =>
        .next (one _) fun _ => .pure _) (.pure _)) (.pure _)
  · exact .elim trivial fun r => .ite (.next (.each (n := 0) fun _ => one _) fun _ => .next (loop fun _ => .elim (.pure _) fun _ => .map _ (one _)) fun _ => .ite
      (.next (one _) fun _ => .next (one _) fun _ => .first (one _) fun _ => .ite (.next (one _) fun _ => .next (loop fun _ => one _) fun _ => .pure _) (.pure _))
      (.pure _)) (.pure _)
  · exact .elim trivial fun r => .ite (.next (loop fun _ => one _) fun _ => .ite (.first (one _) fun _ => .pure _) (.pure _)) (.pure _)
  · refine .elim trivial fun r => .ite (.next (.each (n := 0) fun _ => one _) fun _ => ?_) (.pure _)
    split
    · exact .next (one _) fun _ => .next (one _) fun _ => .next (one _) fun _ => .next (one _) fun _ => .pure _
    · trivial
  · exact .elim trivial fun _ => .next (.each (n := 0) fun _ => one _) fun _ => .ite (.next (one _) fun _ => .pure _) (.pure _)
  · exact .ite (.map _ (one _)) trivial
theorem read_paid (y) (g : Lab Γ π R) {m} : Paid (fee (D := D) a b) (g.read y) m := .elim (.map _ (.sample _)) fun _ => trivial
theorem run_paid (p : Prog (Ora₅ π Γ.ρ) Ora₅.Ans α) (g : Lab Γ π R) : Paid (fee (D := D) a b) (Lab.run p g) 0 := .quiet p (fun _ _ => read_paid ..) g
theorem ask_paid (c) (x : Ask₅ Γ π) (g : Lab Γ π R) : Paid (fee (D := D) a b) (g.ask C c x) (b * (x matches .coins ..).toNat) := by
  cases x with
  | coins => exact .elim (.map _ (.register ..)) fun _ => .first (.call (by simp [fee])) fun _ => .elim (.map _ (.register ..)) fun _ => trivial
  | _ => exact .map _ (.register ..)
theorem pretend_paid (z : Stock Γ π R₀) (E : Fin R → Early Γ.ρ) (i run x g) : Paid (fee (D := D) a b) (pretend₅ C U z E i run x g) (feeOp b x) := by
  cases x with
  | ora y => exact read_paid ..
  | crypt x =>
    refine .map _ (.quiet _ (fun y s => ?_) _)
    cases y with
    | sign => exact .ite trivial (.map _ (.closed _))
    | decaps => exact .ite trivial (.map _ (.elim trivial fun _ => trivial))
    | _ => trivial
  | describe => exact ask_paid C _ .describe g
  | toss | commit => exact .map _ (.sample _)
  | coin r =>
    refine .next (.sample _) fun _ => ?_
    dsimp only; split
    · exact .map _ (.next (.sample _) fun _ => .next (run_paid ..) fun _ => trivial)
    · trivial
  | draw r => exact .elim trivial fun _ => .map _ (.call le_rfl)
  | agree r j out => cases out <;> exact .ite (read_paid ..) (.map _ (.cell ..))
  | «open» r =>
    simp only [pretend₅]; split
    · refine .ite (.first ?_ fun _ => .next (.sample _) fun _ => trivial) (.next (.pure _) fun _ => .next (.sample _) fun _ => trivial)
      refine .next (run_paid ..) fun _ => .first (.call le_rfl) fun _ => .next (.sample _) fun _ => ?_
      dsimp only; split
      · exact .next (run_paid ..) fun _ => trivial
      · trivial
    · trivial
  | store | load => trivial
  | session => exact .elim trivial fun _ => .map _ (.call le_rfl)
theorem plantedMove_paid (z : Stock Γ π R₀) (E : Fin R → Early Γ.ρ) (x g) : Paid (fee (D := D) a b) (plantedMove C test U n Qr z E x g)
    (a * x.isOracle.toNat + b * (counts test x).toNat) := by
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact .map _ (.call (by simp [fee, Move.isOracle]))
  · exact .map _ (read_paid ..)
  · exact .ite (.first ((Paid.serve (pretend_paid C U z E i run) (control_paid ..) _).mono (by simp [counts])) fun _ => trivial) trivial
  · trivial
  · exact .ite (.map _ ((ask_paid ..).mono (by cases x <;> simp [counts]))) trivial
end Costing
open Costing in
theorem costs : Costs := by
  intro Γ π D test C U n Qr R R₀ A row _ _ _ cnt
  have steps (x) : Common.Law.Calls (counts test) (A x) n.qM := by
    convert (cnt x).2 using 1; funext y; rcases y with _ | _ | _ | ⟨_, _ | _ | _⟩ <;> rfl
  have both (a b E) : Paid (fee a b) (planting R₀ C U n Qr R A E) (a * n.q + b * n.qM) :=
    .next (.closed _) fun z => .first (.serve (plantedMove_paid test C U n Qr z E) (weigh a b (cnt _).1 (steps _)) _) fun _ => trivial
  refine ⟨fun z => (((Paid.serve (ruling_paid test C n Qr row) (weigh 1 _ (cnt _).1 (steps _)) _).bind (n := 2) fun _ => ?_).mono ?_), fun E => ⟨?_, ?_⟩⟩
  · exact .seq 1 (.call le_rfl) fun _ => .seq 1 (.call le_rfl) fun _ => .next (.call le_rfl) fun _ => .ite (.call le_rfl) trivial
  · have : 2 ≤ 2 ^ (Γ.ρ.N + 3) := by rw [pow_succ]; have := Nat.two_pow_pos (Γ.ρ.N + 2); omega
    rw [calls, mul_add]; omega
  · exact counted (fun x => by cases x <;> rfl) ((both 1 0 E).mono (by simp))
  · exact counted (fun x => by cases x <;> rfl) ((both 0 1 E).mono (by omega))

end Glaze.Game.Generated.Plants
