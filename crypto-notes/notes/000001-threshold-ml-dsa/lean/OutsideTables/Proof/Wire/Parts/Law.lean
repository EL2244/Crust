import OutsideTables.Proof.Wire.Plan
import MoulinCores.Proof.Cells
import SeedEngine.Proof.Pads
import SeedEngine.Proof.CheckTools

/-! # Streams and pads of one attempt against tokens and uniform messages, and streams of a coin against seeds -/
set_option synthInstance.maxSize 4096
noncomputable section
namespace OutsideTables.Wire.Parts
open Common SeedEngine Finset Function Classical
open MoulinCores (coupled_maps)
open MoulinTables (Name)
open SeedEngine.Proof.Pad (signed_add signed_zero signed_signed)
variable {p : Profile} {R : Rings p}

abbrev Pads (p : Profile) := Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq
variable (R) in
abbrev Strands := p.Helper → p.Holder → Parts R
variable (R) in
abbrev Tokens := p.Helper → R.Tok × (Bool → R.K)
variable (R) in
abbrev Gifts := p.Helper → Vec 5 Fq × Wrap R × (Bool → Word)
/-- The helper keeps the attempt. -/
abbrev Keeps (n : Name) (a : p.Helper) : Prop := ∃ t, p.keeper (.attempt n) t = a
variable (C : Finset p.Helper) (S : Finset p.Holder) (n : Name)
/-- The pads of `a` among the honest members of `R₁`. -/
def padOf (pad : Pads p) (a : p.Helper) : Vec 5 Fq := (∑ l ∈ (p.wide n \ C).erase a, signed a l (pad s(a, l))).1
/-- The tokens are sums of streams, and the uniform messages are those of the protocol, for the noise `y` and the values `V` and `w` of `G` on the tokens. -/
structure Tied (y : p.Helper → Vec 5 Fq) (V : p.Helper → R.Tok × (Bool → R.K) → Vec 5 Fq) (w : p.Helper → R.Tok × (Bool → R.K) → Wrap R)
    (l : Pads p × Strands R) (r : Tokens R × Gifts R) : Prop where
  token : ∀ a, r.1 a = (∑ j ∈ S, l.2 a j).2.2
  cover : ∀ a ∈ p.wide n \ C, (r.2 a).1 = y a + padOf C n l.1 a - if Keeps n a then (∑ j ∈ S, l.2 a j).1 + V a (r.1 a) else 0
  wrap : ∀ a, (r.2 a).2.1 = w a (r.1 a) - (∑ j ∈ S, l.2 a j).2.1

/-- The part of the map that is additive. -/
def linear : (Pads p × Strands R) × Gifts R →+ Tokens R × Gifts R where
  toFun x := (fun a => (∑ j ∈ S, x.1.2 a j).2.2, fun a =>
    (if a ∈ p.wide n \ C then padOf C n x.1.1 a - if Keeps n a then (∑ j ∈ S, x.1.2 a j).1 else 0 else (x.2 a).1, -(∑ j ∈ S, x.1.2 a j).2.1, (x.2 a).2.2))
  map_zero' := by
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;> simp [padOf, signed_zero]
  map_add' x x' := by
    refine Prod.ext (funext fun a => ?_) (funext fun a => Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp [sum_add_distrib]
    · simp only [padOf, Prod.fst_add, Prod.snd_add, Pi.add_apply, signed_add, sum_add_distrib]
      split_ifs <;> abel
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]; abel
theorem linear_onto {j₀ : p.Holder} (hj : j₀ ∈ S) {a₀ : p.Helper} (h₀ : a₀ ∈ p.wide n \ C) (k₀ : Keeps n a₀) : Surjective (linear (R := R) C S n) := by
  rintro ⟨κ, y⟩
  let pad : Pads p := fun z => if h : a₀ ∈ z then let a := Sym2.Mem.other h; signed a a₀ ((y a).1, 0) else 0
  have one (a) (ha : a ≠ a₀) : padOf C n pad a = (y a).1 := by
    unfold padOf
    rw [sum_eq_single_of_mem a₀ (mem_erase.2 ⟨ha.symm, h₀⟩) fun l _ hl => by
      rw [show pad s(a, l) = 0 from dif_neg (by simp [ha.symm, hl.symm]), signed_zero]]
    have m : a₀ ∈ s(a, a₀) := Sym2.mem_mk_right ..
    have o : Sym2.Mem.other m = a := by
      have := Sym2.other_spec m
      rw [Sym2.eq_swap] at this
      exact Sym2.congr_left.1 this
    rw [show pad s(a, a₀) = signed a a₀ ((y a).1, 0) from (dif_pos m).trans (by rw [o]), signed_signed]
  refine ⟨((pad, fun a j => if j = j₀ then (padOf C n pad a - (y a).1, -(y a).2.1, κ a) else 0), y), ?_⟩
  refine Prod.ext (funext fun a => ?_) (funext fun a => Prod.ext ?_ (Prod.ext ?_ rfl))
  all_goals simp only [linear, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_ite_eq', if_pos hj]
  · split_ifs with w k
    · abel
    · rw [sub_zero]; exact one a fun e => k (e ▸ k₀)
    · rfl
  · exact neg_neg _
/-- **One attempt.** -/
theorem tied_law {j₀ : p.Holder} (hj : j₀ ∈ S) {a₀ : p.Helper} (h₀ : a₀ ∈ p.wide n \ C) (k₀ : Keeps n a₀) (y V w) :
    Coupled (Tied (R := R) C S n y V w) 1 0 (unif (Pads p × Strands R)) (unif (Tokens R × Gifts R)) := by
  let c (κ : Tokens R) : Gifts R := fun a => (if a ∈ p.wide n \ C then y a - if Keeps n a then V a (κ a) else 0 else 0, w a (κ a), 0)
  let e : Tokens R × Gifts R ≃ Tokens R × Gifts R := .prodShear (.refl _) fun κ => .addLeft (c κ)
  have := coupled_maps (Rel := Tied (R := R) C S n y V w) (unif ((Pads p × Strands R) × Gifts R)) (f := Prod.fst) (g := e ∘ linear C S n) fun x _ => by
    refine ⟨fun a => rfl, fun a ha => ?_, fun a => (sub_eq_add_neg _ _).symm⟩
    simp only [e, c, linear, comp, Equiv.prodShear_apply, Equiv.refl_apply, Equiv.coe_addLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
      Prod.fst_add, if_pos ha]
    split_ifs <;> abel
  rwa [← PMF.map_comp, Proof.Check.unif_map_onto _ (linear_onto C S n hj h₀ k₀), unif_map_equiv,
    show (unif ((Pads p × Strands R) × Gifts R)).map Prod.fst = unif _ from Proof.Check.unif_map_onto (AddMonoidHom.fst (Pads p × Strands R) (Gifts R)) Prod.fst_surjective] at this
/-- **One coin.** -/
theorem seed_law {j₀ : p.Holder} (hj : j₀ ∈ S) :
    Coupled (fun e e' => ∀ a, e' a = ∑ j ∈ S, e a j) 1 0 (unif (p.Helper → p.Holder → Word)) (unif (p.Helper → Word)) := by
  let φ : (p.Helper → p.Holder → Word) →+ p.Helper → Word :=
    { toFun e a := ∑ j ∈ S, e a j, map_zero' := by ext; simp, map_add' _ _ := by ext; simp [sum_add_distrib] }
  have := coupled_maps (Rel := fun e e' => ∀ a, e' a = ∑ j ∈ S, e a j) (unif (p.Helper → p.Holder → Word)) (f := id) (g := φ) fun _ _ _ => rfl
  rwa [PMF.map_id, Proof.Check.unif_map_onto φ fun e => ⟨fun a j => if j = j₀ then e a else 0, funext fun a => by simp [φ, hj]⟩] at this

end OutsideTables.Wire.Parts
