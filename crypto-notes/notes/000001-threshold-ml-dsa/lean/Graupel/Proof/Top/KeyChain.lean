import Graupel.Proof.Top.KeyEnd
import Graupel.Proof.TwoSignCoreFlag
import Graupel.Proof.TwoSignLockAll
import Graupel.Proof.TwoSignSetAll
import Graupel.Proof.TwoUpHeldTop
import Graupel.Proof.UpCountSign
open Common Common.Hop Graupel.Proof Graupel.Proof.Sign Graupel.Reductions
/-! # Graupel: the bound on the game with one ideal party, ending in key-only forgery -/
noncomputable section
namespace Graupel.Key
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Common (Layer Gains)
open Common (World)
open Graupel.Proof.Two Graupel.Proof.Two.Sign

/-! ## Layers that pass the output on -/
section
variable {I Q α I' Q' α' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {P' : α' → Prop}
theorem leaves_served (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α} (l : Leaves P p) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (l _) r.2
theorem leaves_run (L : Layer I R α I' R' α') {A : I → Prog Q R α} (l : ∀ i, Leaves P (A i))
    (last : ∀ a s, P a → Leaves P' (L.last a s)) (i : I') : Leaves P' (L.run A i) :=
  Hops.Keygen.leaves_fmap (leaves_served _ (leaves_bind (leaves_true _) fun y _ =>
    leaves_bind (leaves_served _ (l y.1) y.2) fun r h => last r.1 r.2 h) _)
end

/-! ## The chain of hops, for any bound on the simulated game -/
variable (C : Caps) (E : Two.Sign.Engine) (L : Constants) (v : Gains)
/-- The bound on the game with no table, and on the game with one ideal party, where y bounds the simulated game. -/
def inner (B : Given → Prog (Call Mid Batch) MidReply Output) (y : ℝ) : ℝ :=
  eb C v + hard C E B + phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est)
def ended (c rows : ℝ) (B : Sign.Caller E) (y : ℝ) : ℝ := c * (rows + (√(inner C E L v ((toCore E).run B) y) + xb C v) ^ 2)
variable {C E L v}
theorem core_le (P : Premises C E L) (B) (p : Positive v) (b : v.Bounds Sign.Call.isOra B) {y : ℝ}
    (hy : (plain C E fun A => Stock.key.map (_root_.Common.image A)).chance (toInner.run B) ≤ y) :
    (core C E).chance B ≤ (√(inner C E L v B y) + xb C v) ^ 2 := by
  obtain ⟨cg, es, -, fρ, -⟩ := P.signs
  have b2 := (Sign.through v).2 B b
  have a12 := hop12 C E B v p b
  have a7 := chains.1 _ _ _ (hop7 C E (toInner.run B))
  have a8 := hop8 C E _ _ b2
  have a9 := hop9 C E _ _ P.grid p.under b2
  have a10 := hop10 C E _ _ p.under b2
  have u : (tried C E .sim).chance (toInner.run B) ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * y := (hop15 C E L P _).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hy (mul_nonneg fρ (inv_nonneg.2 ENNReal.toReal_nonneg))) _)
  have a13 := chains.1 _ _ _ ((hop13 C E (toInner.run B)).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((hop14 C E L P _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Sign.chance_nonneg ..) u (by norm_num)) cg) _)) (pow_nonneg phi_nonneg _)) _))
  simp only [Gains.under, max_self, mul_zero, add_zero] at a8 a9 a10
  have s (μ : ℝ) (m : ℕ) (h : 0 ≤ μ) := p 1 (Sign.own C) m μ h
  have ⟨_, e1, _⟩ := s eTau C.blocks (by unfold eTau; positivity)
  have ⟨_, e2, _⟩ := s eName C.blocks (by unfold eName; positivity)
  have ⟨x3, e3, _⟩ := s eCell C.tries (by unfold eCell; positivity)
  have ⟨x4, e4, _⟩ := s Lock.mass C.tries (by unfold Lock.mass; positivity)
  have ⟨_, _, x5, e5⟩ := s eSeed 0 (by unfold eSeed; positivity)
  have g3 : 0 ≤ Sign.gap (blocks E) ((toBlocks C E).run B ()) := abs_nonneg _
  have g4 : 0 ≤ Lock.advantages (setup C E) ((toLock C E).run (toInner.run B)) := sum_nonneg fun _ _ => abs_nonneg _
  have m1 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have m2 : 0 ≤ eApart := by unfold eApart; positivity
  have y0 : 0 ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * y := (Sign.chance_nonneg ..).trans u
  have tail : 0 ≤ phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est) :=
    mul_nonneg (pow_nonneg phi_nonneg _) (add_nonneg (mul_nonneg cg (Real.rpow_nonneg y0 _)) es)
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ 2 * x := mul_nonneg zero_le_two h
  have j := six a12 a7 a8 a9 a10 a13 (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _)
    (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) tail (add_nonneg (add_nonneg (two e1) e2) g3) (add_nonneg m1 m2) e3
    (add_nonneg (two e4) g4) e5 m1 x3 (two x4) x5
  have := chains.2.2.1 _ _ (inner C E L v B y) _ (xb C v) _ 0 (by unfold inner eb hard; linarith) (by unfold xb; linarith) j
  simpa only [add_zero] using chains.2.2.2 _ _ _ _ (Sign.chance_nonneg _ _) this
/-- The game with one ideal party ends in key-only forgery, for a caller whose output holds at most 55 hints. The step to
a uniform table costs a factor and the term rows. -/
theorem sign_le (P : Premises C E L) (B : Sign.Caller E) (p : Positive v) (b : v.Bounds Sign.Call.isOra B)
    (few : ∀ i, Leaves Hinted (B i)) {f rows : ℝ} (f0 : 0 ≤ f)
    (table : (sign C E).chance B ≤ f * ((core C E).chance ((toCore E).run B) + rows)) : (sign C E).chance B ≤ ended C E L v f rows B
      (World.rom.nma65 true ((toForger C E).run (toInner.run ((toCore E).run B))) +
        max 0 (v.search 1 (Sign.own C) (1 / 2 ^ 512))) := by
  have b1 := (Sign.through v).1 E B b
  have y := plain_le C E _ _ ((Sign.through _).2 _ b1)
    (leaves_run (P := Hinted) toInner (leaves_run (toCore E) few fun _ _ h => h) fun _ _ h => h)
  simp only [Gains.under, max_self, mul_zero, add_zero] at y
  have c := core_le P _ p.under b1 y
  have e : xb C (v.under (max · 1) 0) = xb C v ∧ eb C (v.under (max · 1) 0) = eb C v := by
    simp only [xb, eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [inner, e.1, e.2] at c
  exact table.trans (mul_le_mul_of_nonneg_left ((add_le_add_left c _).trans_eq (add_comm ..)) f0)
open Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held in
/-- The same for the game with shares and added noise. -/
theorem handed_le {H} {S : Setup E} {R : Rosters S} {eK a} (r : Ranges C R eK a) (P : Premises C E L) (B) (M)
    (pos : Positive v) (b : v.Bounds Ask.isOra B) (m : Sends Ask.isOra B M) (few : ∀ i, Leaves Hinted (B i))
    {f rows : ℝ} (f0 : 0 ≤ f) (table : (sign C E).chance (caller R C H B) ≤
      f * ((core C E).chance ((toCore E).run (caller R C H B)) + rows)) :
    (handed R C H Held.forging).chance B ≤ Z1 R.most H eK a (ended C E L (passed v M) f rows (caller R C H B)
      (World.rom.nma65 true ((toForger C E).run (toInner.run ((toCore E).run (caller R C H B)))) +
        max 0 ((passed v M).search 1 (Sign.own C) (1 / 2 ^ 512)))) := by
  have t := Held.through C H E S R Sign.Output
  have u := (t v M).2 _ (fun a _ _ => a) B b m
  exact (Held.relayed C H E S R _ _ _ Held.forging r.fits B).trans (Held.simulated C H E S R eK a r _ Held.forging _ _ (same C E ▸ sign_le P _
    (Up.Sums.positive_under (Up.Sums.positive_under pos _ _) _ _) ((t _ (M + 2)).1 _ u.1 u.2)
    (leaves_run (P := Hinted) (toSign R C H _) (leaves_run (toHeld R _) few fun _ _ h => h) fun _ _ h => h) f0 table))
end Graupel.Key
