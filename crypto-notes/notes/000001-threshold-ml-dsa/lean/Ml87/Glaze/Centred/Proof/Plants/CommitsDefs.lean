import Ml87.Glaze.Centred.Proof.Plants.CommitsTools
-- A copy of `Glaze.Centred.Proof.Plants.CommitsDefs` at the constants of ML-DSA-87.
/-! # Uniform commitments: how the states of the levels 1 and 2 are tied -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Commit
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}

/-! ## Coins and strings that wait -/
abbrev Slot (Γ : Setting) := Party Γ.ρ × Dig
/-- The coin and the fresh string of each run. -/
abbrev Hid (Γ : Setting) := (Slot Γ → Dig) × (Slot Γ → B32)
abbrev Held (Γ : Setting) := Slot Γ → Secrets Γ.ρ
def Waits (m : Mach π D R) (y : Slot Γ) : Prop := y ∈ m.tossed ∧ ∀ sid, ∀ x ∈ m.opened sid y.1, x.2.cm ≠ y.2
def Holds (m : Mach π D R) (sid : Dig) (y : Slot Γ) (com : Dig) : Prop := m.owner (sid, y.1) = some y.2 ∧ m.made (sid, y.1) = some com ∧ (sid, y.1) ∉ m.showed
def Owed (ω : Hid Γ) (m : Mach π D R) (s : Held Γ) (p : Low π Γ R₀) : Prop :=
  (∃ y, Waits m y ∧ p = .pub (.coin y.1 (ω.1 y))) ∨ ∃ sid y c, Holds m sid y c ∧ p = .pub (.commit sid y.1 (s y).op)
def Same (s : Held Γ) (m : Mach π D R) : Prop := ∀ y, (s y).key = (m.secrets y).key ∧ (s y).op.1 = (m.secrets y).op.1 ∧ (s y).op.2.1 = (m.secrets y).op.2.1
/-- The secrets `s` and the table `T` of level 1 beside the state `m` and the table `T'` of level 2. -/
structure Tie (ω : Hid Γ) (m : Mach π D R) (s : Held Γ) (T T' : Table π Γ R₀) : Prop where
  same : Same s m
  coin : ∀ y, Waits m y → (s y).coin = ω.1 y ∧ T (.pub (.coin y.1 (ω.1 y))) = some y.2 ∧ T' (.pub (.coin y.1 (ω.1 y))) = none
  com : ∀ sid y c, Holds m sid y c → (s y).op.2.2 = ω.2 y ∧ T (.pub (.commit sid y.1 (s y).op)) = some c ∧ T' (.pub (.commit sid y.1 (s y).op)) = none
  rest : ∀ p, ¬ Owed ω m s p → T p = T' p
def lower (m : Mach π D R) (s : Held Γ) : Mach π D R := { m with secrets := s }
def Near (ω : Hid Γ) (s t : State π D R R₀) : Prop :=
  s.1.twice ∨ ∃ σ, s.1 = lower t.1 σ ∧ s.2.1.1 = t.2.1.1 ∧ s.2.2 = t.2.2 ∧ Tie ω t.1 σ s.2.1.2 t.2.1.2
def best (ω : Hid Γ) (t : State π D R R₀) (F : State π D R R₀ → ℝ≥0∞) : ℝ≥0∞ := ⨆ s, ⨆ _ : Near ω s t, F s
def peak (ω : Hid Γ) (m : Mach π D R) (T' : Table π Γ R₀) (G : Held Γ → Table π Γ R₀ → ℝ≥0∞) : ℝ≥0∞ := ⨆ s, ⨆ T, ⨆ _ : Tie ω m s T T', G s T
theorem peak_le {ω} {m : Mach π D R} {T' : Table π Γ R₀} {G e} (h : ∀ s T, Tie ω m s T T' → G s T ≤ e) : peak ω m T' G ≤ e :=
  iSup_le fun s => iSup₂_le (h s)

/-! ## What guesses cost -/
variable (C : Finset (Party Γ.ρ))
structure Extra (m : Mach π D R) : Prop where
  fresh : ∀ y ∉ m.tossed, (m.secrets y).key = ⟨0, 0⟩ ∧ (m.secrets y).op = 0
  honest : ∀ y ∈ m.tossed, y.1 ∉ C
  parts : ∀ sid, ∀ p ∈ m.parts sid, ∀ i, ∀ cm ∈ m.owner (sid, i), p i = ((m.secrets (i, cm)).op.1, (m.secrets (i, cm)).op.2.1)
def coins (T : Table π Γ R₀) : Set (Party Γ.ρ × Dig) := {x | T (.pub (.coin x.1 x.2)) ≠ none}
/-- The points under commit at places that have not committed. -/
def asks (m : Mach π D R) (T : Table π Γ R₀) : Set (Dig × Party Γ.ρ × Opened₅) := {x | T (.pub (.commit x.1 x.2.1 x.2.2)) ≠ none ∧ m.made (x.1, x.2.1) = none}
def δ : ℝ≥0∞ := (2 ^ 256)⁻¹
def ε : ℝ≥0∞ := (2 ^ 512)⁻¹
def pot (Q n : ℕ) (t : State π D R R₀) : ℝ≥0∞ := (asks t.1 t.2.1.2).encard * δ + n * (δ + 2 * Q * ε)
def Good (Q n : ℕ) (t : State π D R R₀) : Prop :=
  Neat C 5 t ∧ Extra C t.1 ∧ t.1.tossed.encard + n ≤ Q ∧ (coins t.2.1.2).encard + n ≤ Q
/-- A call that costs `a` and risks `b`. -/
structure Grows (Q a : ℕ) (b : ℝ≥0∞) (m : Mach π D R) (T : Table π Γ R₀) (m' : Mach π D R) (T' : Table π Γ R₀) : Prop where
  extra : Extra C m'
  tossed : m'.tossed.encard ≤ m.tossed.encard + a
  coins : (coins T').encard ≤ (coins T).encard + a
  asks : (asks m' T').encard * δ + b ≤ (asks m T).encard * δ + a * (δ + 2 * Q * ε)

/-! ## One call -/
variable (test : ℕ → Pair → Prop) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32) (X : Fin R → Full Γ)
def go (j : ℕ) (y : Inner π Γ) (m : Mach π D R) : Code π D R (y.Ans × Mach π D R) := (fun r => (r.1, r.2.after C y r.1)) <$> answer test C U j z X y m
/-- The value of code of the machine. -/
abbrev run (p : Code π D R (α × Mach π D R)) (f : α × State π D R R₀ → ℝ≥0∞) (s : Safe π Γ R₀ × Outer D R) : ℝ≥0∞ :=
  val (under test C n Qr 5 z u X) early₁ p (fun r => f (r.1.1, r.1.2, r.2)) s
/-- `A` lies above the values at level 1. -/
def Ahead (Q a : ℕ) (b : ℝ≥0∞) (m : Mach π D R) (T : Table π Γ R₀) (f : α × State π D R R₀ → ℝ≥0∞) (A : Hid Γ → α × State π D R R₀ → ℝ≥0∞) : Prop :=
  (∀ r, f r ≤ 1) ∧ ∀ ω r s, Near ω s r.2 → Grows C Q a b m T r.2.1 r.2.2.1.2 → f (r.1, s) ≤ A ω r
def Step (Q a : ℕ) (b : ℝ≥0∞) (y : Inner π Γ) (t : State π D R R₀) : Prop := ∀ f A, Ahead C Q a b t.1 t.2.1.2 f A →
  mean (Common.unif (Hid Γ)) (fun ω => peak ω t.1 t.2.1.2 fun s T => run C test n Qr z u X (go C test U z X 1 y (lower t.1 s)) f ((t.2.1.1, T), t.2.2)) ≤
    run C test n Qr z u X (go C test U z X 2 y t.1) (fun r => mean (Common.unif (Hid Γ)) (A · r)) t.2 + b
/-- Each call in order is such a step. -/
def Steps (Q : ℕ) (y : Inner π Γ) : Prop := ∀ (k : ℕ) (t : State π D R R₀), cost y ≤ k → Good C Q k t → t.1.Allows C n Qr y →
  ∃ a ≤ cost y, ∃ b ≤ (asks t.1 t.2.1.2).encard * δ + a * (δ + 2 * Q * ε), Step C test U n Qr z u X Q a b y t

variable {C test U n Qr z u X}
theorem mean_joint (j : ℕ) (j1 : 1 ≤ j) (y : Inner π Γ) (t : State π D R R₀) (f) : mean (joint test C U n Qr j 5 z u X y t) (Sum.elim early₁ f) =
    if t.1.Allows C n Qr y then run C test n Qr z u X (go C test U z X j y t.1) f t.2 else 0 := by
  rw [joint, mean_atop, machine]
  by_cases h : t.1.Allows C n Qr y
  · rw [if_neg fun c => c.2 h, if_pos h]; rfl
  · rw [if_pos ⟨j1, h⟩, if_neg h, stop, val_map, val_call]; simp [world, early₁, ind]
theorem run_le {Q : ℕ} (steps : ∀ y, Steps (D := D) C test U n Qr z u X Q y) {p : Caller π Γ} (hp : Paid cost p Q) :
    val (joint test C U n Qr 1 5 z u X) early₁ p (fun r => ind r.1) (start D R z) ≤
      val (joint test C U n Qr 2 5 z u X) early₁ p (fun r => ind r.1) (start D R z) + Q * (δ + 2 * Q * ε) := by
  have main := above (h := joint test C U n Qr 1 5 z u X) (h' := joint test C U n Qr 2 5 z u X) (E := early₁) (F := ind) (Good := Good C Q) (pot := pot Q)
    (Φ := fun _ t F => mean (Common.unif (Hid Γ)) fun ω => best ω t F) (fun _ => ind_le_one _) ind_le_one
    (fun _ _ e _ _ => (mean_le _ fun ω _ => iSup₂_le fun _ _ => le_rfl).trans le_self_add)
    (fun _ t _ l f _ => by
      rw [mean_comm]
      exact mean_mono _ fun ω _ => iSup₂_le fun s near => mean_mono _ fun b _ => le_iSup₂_of_le s near le_rfl)
    (fun y k t f g c good f1 _ ih => ?_) hp (t := start D R z) ⟨neat_start, ⟨fun _ _ => ⟨rfl, rfl⟩, nofun, nofun⟩, by simp [start], by simp [start, coins]⟩
  · refine le_trans ?_ (main.trans_eq (by simp [pot, start, asks]))
    exact le_mean _ fun ω _ => le_iSup₂_of_le _ (.inr ⟨_, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h.1.elim, fun _ _ _ h => (nomatch h.1), fun _ _ => rfl⟩) le_rfl
  by_cases al : t.1.Allows C n Qr y
  swap
  · refine (mean_le _ fun ω _ => iSup₂_le fun s near => ?_).trans (zero_le (a := _))
    beta_reduce; rw [mean_joint 1 le_rfl, if_neg]
    rintro c
    obtain tw | ⟨σ, e, -⟩ := near
    exacts [c.1 tw, al (by rw [e] at c; exact c)]
  obtain ⟨a, ha, b, hb, step⟩ := steps y k t c good al
  have hb' : b ≤ pot Q k t := hb.trans (by unfold pot; gcongr; omega)
  have := step f (fun ω r => if Grows C Q a b t.1 t.2.1.2 r.2.1 r.2.2.1.2 then best ω r.2 fun s => f (r.1, s) else 0)
    ⟨f1, fun ω r s near gr => by beta_reduce; rw [if_pos gr]; exact le_iSup₂_of_le s near le_rfl⟩
  refine le_trans (mean_mono _ fun ω _ => iSup₂_le fun s near => ?_) (this.trans ?_)
  · beta_reduce; rw [mean_joint 1 le_rfl]; split
    · next c =>
      obtain tw | ⟨σ, e, e₁, e₂, tie⟩ := near
      · exact (c.1 tw).elim
      · obtain ⟨m, ⟨b, T⟩, o⟩ := s
        cases e; cases e₁; cases e₂
        exact le_iSup_of_le σ (le_iSup₂_of_le T tie le_rfl)
    · exact zero_le
  have e (f) := (mean_joint (test := test) (U := U) (z := z) (u := u) (X := X) 2 one_le_two y t f).trans (if_pos al)
  rw [← e, ← mean_add_const, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  rcases r with v | r
  · exact add_le_add_right hb' _
  simp only [Sum.elim_inr]
  by_cases gr : Grows C Q a b t.1 t.2.1.2 r.2.1 r.2.2.1.2
  · simp only [if_pos gr]
    have neat := good.1.step one_le_two y r hr
    have room {x x' : ℕ∞} (h : x' ≤ x + a) (h' : x + k ≤ Q) : x' + (k - cost y : ℕ) ≤ Q :=
      (add_le_add_left h _).trans (le_trans (by rw [add_assoc]; gcongr; norm_cast; omega) h')
    refine (add_le_add_left (ih r.1 r.2 ⟨neat, gr.extra, ?_, ?_⟩) _).trans ?_
    · exact room gr.tossed good.2.2.1
    · exact room gr.coins good.2.2.2
    · rw [add_assoc]; refine add_le_add_right ?_ _
      unfold pot
      rw [add_right_comm]
      refine (add_le_add_left gr.asks _).trans ?_
      rw [add_assoc, ← add_mul]; gcongr; norm_cast; omega
  · simpa [gr] using hb'.trans le_add_self

end Glaze.Game.Generated.Plants.Commit
