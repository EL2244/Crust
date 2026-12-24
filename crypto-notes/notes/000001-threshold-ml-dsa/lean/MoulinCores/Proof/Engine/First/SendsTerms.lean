import MoulinCores.Statement.Engine.First.Game
import SeedEngine.Proof.SharingTools
import SeedEngine.Proof.Pads

/-! # Terms on own points against terms on named points and values, in the first kind -/
noncomputable section
namespace MoulinCores.Run.Sends
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First
open Wire (Rings Tested)
open First (ownProducts)

section Fill
variable {H Λ : Type} [CommRing Λ] (π : SeedEngine.Points H Λ) {a : Λ} (h : π.Slot a) (B : Finset H)
include h in
/-- A constant moves all points, and a further part of the value moves them by `φ`. -/
theorem fill_add (v c w : Λ) (y : H → Λ) (j : H) :
    π.fill a B (v + c + w) (fun l => y l + c) j = π.fill a B v y j + c + w * π.phi a B (π.x j) := by
  have one : c = π.fill a B c (fun _ => c) j := (Points.Shares.const π a Set.univ #B c).eq_fill h (Set.subset_univ _) trivial
  rw [show π.fill a B v y j + c = π.fill a B v y j + π.fill a B c (fun _ => c) j from congrArg _ one]
  simp only [Points.fill, add_mul, sum_add_distrib]; ring
include h in
/-- The weighted values of `φ` at the holders outside a part of `B` sum to one. -/
theorem sum_phi [DecidableEq H] {S C : Finset H} (hC : C ⊆ B) (hS : #B < #S) : ∑ j ∈ S \ C, π.weight a S j * π.phi a B (π.x j) = 1 := by
  have := (Points.Shares.phi π a a Set.univ B).interpolate (Set.subset_univ _) hS
  rw [Points.phi_slot h] at this
  rw [← this]
  refine sum_subset sdiff_subset fun j hj hn => ?_
  rw [π.phi_mem a (hC (by_contra fun z => hn (mem_sdiff.2 ⟨hj, z⟩))), mul_zero]
end Fill

variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party)
/-- The label reads a kit. -/
def Reads : Label R → Prop | .top .. => False | .stage _ s _ => s = p.last | _ => True
/-- A shift of the entries of tags. -/
def onTags : (l : Label R) → (p.Party → Tag R) → l.Msg | .stage .., d => (0, 0, d) | _, _ => 0
/-- The slots agree, and the own point is the point of the value. -/
def Fits (j : p.Party) (t : Tested) (h h' : R.Held t) (x o : R.Λ t) : Prop := h.1 = h'.1 ∧ x = R.pointOf C' j t h' o
variable {C'}
theorem own_products {m m' : Named R} {x o : R.Values} {j : p.Party} (O : Finset p.Party) (s : Hidden R) (b : m.blind = m'.blind)
    (c : m.screen = m'.screen) (f : m.factor = m'.factor) (y : Lot)
    (h₅ : (∃ ν, y = .nonce ν) → ∀ e, Fits C' j .mask (m.holds.product e) (m'.holds.product e) (x.product e) (o.product e))
    (h₆ : ∀ e, Fits C' j .mask (m.holds.gamma e) (m'.holds.gamma e) (x.gamma e) (o.gamma e))
    (h₇ : (∃ κ, y = .kit κ) → Fits C' j .mask m.holds.mask m'.holds.mask x.mask o.mask ∧
      ∀ e, Fits C' j .pass (m.holds.cells e) (m'.holds.cells e) (x.cells e) (o.cells e)) :
    (ownProducts C' O m s x j).part y = (products C' O m' s o j).part y := by
  cases y with
  | pool n => simp only [Products.part, ownProducts, products, Rings.Outputs.zip, b, (h₆ _).1, (h₆ _).2]
  | kit κ =>
    obtain ⟨u, v⟩ := h₇ ⟨_, rfl⟩
    simp only [Products.part, ownProducts, products, Rings.Outputs.zip, b, c, f, u.1, u.2, (v _).1, (v _).2]
  | nonce ν => have u := h₅ ⟨_, rfl⟩; simp only [Products.part, ownProducts, products, Rings.Outputs.zip, b, (u _).1, (u _).2]
theorem sum_onTags (a t v) (j : p.Party) (O : Finset p.Party) (pads : Sym2 p.Party → (Label.stage (R := R) a t v).Msg) (d : Sym2 p.Party → p.Party → Tag R) :
    ∑ i ∈ O, signed j i (pads s(j, i) + onTags (.stage a t v) (d s(j, i))) =
      ∑ i ∈ O, signed j i (pads s(j, i)) + (0, 0, fun u => ∑ i ∈ O, signed j i (d s(j, i) u)) := by
  simp only [Proof.Pad.signed_add, sum_add_distrib, onTags]
  congr 1
  induction O using Finset.induction_on with
  | empty => rfl
  | insert i O hi ih =>
    rw [sum_insert hi, ih]; simp only [sum_insert hi, signed]
    split_ifs <;> (refine Prod.ext (by simp) (Prod.ext (by simp) (funext fun u => ?_)); rfl)
theorem shift_eq (o : R.Values) (c : Chal) : o.shift c = fun i => R.prLow (scale (n := 5) c o.s₁ i) := rfl
/-- **The message on named points and values,** under shifted pads, is the message on own points with shifted tags. -/
theorem gather_eq {m m' : Named R} {x o : R.Values} {j : p.Party} (c : p.Crew) (s : Hidden R) (ζ : p.Party → Tag R) (y hand ξ) (l : Label R)
    (pads : Sym2 p.Party → l.Msg) (d : Sym2 p.Party → p.Party → Tag R) (corr : p.Party → Tag R)
    (k₁ : m.tagKey = m'.tagKey) (k₂ : m.sigma = m'.sigma) (k₃ : m.blind = m'.blind) (k₄ : m.screen = m'.screen) (k₅ : m.factor = m'.factor)
    (h₁ : ∀ e, Fits C' j .top (m.holds.top e) (m'.holds.top e) (x.top e) (o.top e))
    (h₂ : ∀ e, Fits C' j .low (m.holds.point e) (m'.holds.point e) (x.point e) (o.point e))
    (h₃ : ∀ e, Fits C' j .low (m.holds.s₁ e) (m'.holds.s₁ e) (x.s₁ e) (o.s₁ e))
    (h₄ : ∀ e, Fits C' j .low (m.holds.s₂ e) (m'.holds.s₂ e) (x.s₂ e) (o.s₂ e))
    (h₅ : ∀ e, Fits C' j .mask (m.holds.product e) (m'.holds.product e) (x.product e) (o.product e))
    (h₆ : ∀ e, Fits C' j .mask (m.holds.gamma e) (m'.holds.gamma e) (x.gamma e) (o.gamma e))
    (h₇ : Reads l → Fits C' j .mask m.holds.mask m'.holds.mask x.mask o.mask ∧
      ∀ e, Fits C' j .pass (m.holds.cells e) (m'.holds.cells e) (x.cells e) (o.cells e))
    (tags : ∀ a v, l = .stage a p.last v → ∀ i ∈ p.signers c, let τ := tagOf (tagKey C' m'.tagKey s.tagKeys i) o.top o.point
      let L (t : Tested) (a : R.Slot) := (R.pts t).weight (R.slot t a) (p.signers c) j
      (L .low (m'.tag i).1.1 * R.pointOf C' j .low (m'.tag i).1 τ.1, L .top (m'.tag i).2.1 * R.pointOf C' j .top (m'.tag i).2 τ.2) +
        ∑ u ∈ (p.signers c \ C).erase j, signed j u (d s(j, u) i) = (L .low default * (ζ i).1, L .top default * (ζ i).2) + corr i) :
    (l.gather c j fun O => term panel C' c m' s o y hand ξ j l O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i) + onTags l (d s(j, i)))) =
      (l.gather c j fun O => First.ownTerm panel C' c m s o.s₂ x ζ y hand ξ j l O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))) +
        onTags l fun i => if Reads l ∧ i ∈ p.signers c then corr i else 0 := by
  cases l with
  | top a msg =>
    simp only [onTags, add_zero, Label.gather, term, First.ownTerm, Rings.weighted, Rings.Outputs.zip, (h₁ _).1, (h₁ _).2]
  | «open» a v =>
    obtain ⟨u, w⟩ := h₇ trivial
    simp only [onTags, add_zero, Label.gather, term, First.ownTerm, ownProducts, products, Products.weigh, Rings.Outputs.masked, Rings.Outputs.passes,
      Rings.Outputs.zip, k₃, k₄, (h₅ _).1, (h₅ _).2, (h₆ _).1, (h₆ _).2, u.1, u.2, (w _).1, (w _).2]
  | answer a v e =>
    simp only [onTags, add_zero, Label.gather, term, First.ownTerm, ownProducts, products, Rings.weighted, shift_eq,
      Rings.Outputs.zip, k₄, k₅, (h₃ _).1, (h₃ _).2]
  | stage a t v =>
    have e (O : Finset p.Party) := sum_onTags a t v j ((O \ C).erase j) pads d
    simp only [e]
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [onTags, Label.gather, term, First.ownTerm, Rings.weighted, Rings.Outputs.low, Rings.Outputs.zip, (h₂ _).1, (h₂ _).2, (h₄ _).1,
        (h₄ _).2, Prod.fst_add, add_zero]
    by_cases ht : t = p.last
    · subst ht
      obtain ⟨u, -⟩ := h₇ rfl
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp only [onTags, Label.gather, term, First.ownTerm, Rings.weighted, Rings.Outputs.masked, Rings.Outputs.zip, (h₅ _).1, (h₅ _).2, (h₆ _).1,
          (h₆ _).2, u.1, u.2, Prod.fst_add, Prod.snd_add, add_zero, if_true]
      · by_cases hi : i ∈ p.signers c
        · have := tags a v rfl i hi
          simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at this
          simp only [onTags, Label.gather, term, First.ownTerm, Reads, k₁, k₂, Prod.snd_add, if_true, Pi.add_apply, hi, and_self]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add]; linear_combination this.1
          · simp only [Prod.snd_add]; linear_combination this.2
        · simp only [onTags, Label.gather, Prod.snd_add, if_true, Pi.add_apply, hi, and_false, if_false, add_zero]
    · simp only [onTags, Label.gather, Reads, ht, Prod.snd_add, if_false, false_and, zero_add]; rfl

end MoulinCores.Run.Sends
