import EscrowLeaves.GateQuotientSoundness
import CorrelatedAgreementBound
import ExceptionalChallengeCount
open Polynomial Finset Classical
set_option linter.unusedSectionVars false
namespace BinaryTwoChallenge
open IOP
variable {B K F E σ α ι Λ : Type} [Field B] [Field K] [Field F] [Field E] [Algebra B K]
  [Algebra B F] [Algebra K F] [IsScalarTower B K F] [Algebra K E]
  [Fintype σ] [Fintype ι]

def LineOK (Dm : Finset K) (D A : ℕ) (f g : K → E) (z : E) : Prop :=
  ∀ S ⊆ Dm, A ≤ S.card → Low D S (fun x => f x + z * g x) → Low D S f ∧ Low D S g

/-- line mutual correlated agreement from the bad-count bound -/
theorem line (p : ℕ) [Fact p.Prime] [CharP E p] (Dm : Finset K) (d A m Bb H : ℕ) (hd : d < A)
    (hA : A ≤ Dm.card) (hc : CorrAgreeCount.Cert Dm.card d A m Bb H) (f g : K → E) (Γ : Finset E) :
    (Γ.filter fun z => ¬ LineOK Dm (d + 1) A f g z).card ≤ CorrAgreeCount.bound Dm.card d A Bb H := by
  have := CorrAgreeCount.bad_count (ι := Dm) (w := fun x => algebraMap K E x) (f := fun x => f x)
    (g := fun x => g x) (D := d) (A := A)
    ((algebraMap K E).injective.comp Subtype.val_injective) hd (by simpa using hA) p m Bb H _ le_rfl
    (by simpa using hc.count) (Γ.filter fun z => ¬ LineOK Dm (d + 1) A f g z) (by
      intro z hz
      have hz := (mem_filter.1 hz).2
      by_contra hn
      apply hz
      rintro S hS hSA ⟨q, hq, eq⟩
      by_contra hno
      refine hn ⟨q, by omega, hSA.trans ?_, ?_⟩
      · refine card_le_card_of_surjOn Subtype.val ?_
        intro x hx
        exact ⟨⟨x, hS hx⟩, by simpa using eq x hx, rfl⟩
      · rintro ⟨p0, p1, d0, d1, h⟩
        exact hno ⟨⟨p0, by omega, fun x hx => (h ⟨x, hS hx⟩ (eq x hx)).1⟩,
          ⟨p1, by omega, fun x hx => (h ⟨x, hS hx⟩ (eq x hx)).2⟩⟩)
  simpa [CorrAgreeCount.bound, CorrAgreeCount.c1, CorrAgreeCount.c2] using this

def Idx : ℕ → Type
  | 0 => Unit
  | l + 1 => Idx l ⊕ Idx l
instance instIdx : ∀ l, Fintype (Idx l)
  | 0 => inferInstanceAs (Fintype Unit)
  | l + 1 => @instFintypeSum _ _ (instIdx l) (instIdx l)
def Ch (E : Type) : ℕ → Type
  | 0 => Unit
  | l + 1 => E × Ch E l
def ChS (Γ : Finset E) : ∀ l, Finset (Ch E l)
  | 0 => ({()} : Finset Unit)
  | l + 1 => Γ ×ˢ ChS Γ l
/-- tensor coefficients: product of the challenges at the 1-bits of the index -/
def tc : ∀ l, Ch E l → Idx l → E
  | 0, _, _ => 1
  | l + 1, γ, Sum.inl j => tc l γ.2 j
  | l + 1, γ, Sum.inr j => γ.1 * tc l γ.2 j
def zero : ∀ l, Idx l
  | 0 => ()
  | l + 1 => Sum.inl (zero l)
theorem tc_zero : ∀ l (γ : Ch E l), tc l γ (zero l) = 1
  | 0, _ => rfl
  | l + 1, γ => tc_zero l γ.2
theorem card_ChS (Γ : Finset E) : ∀ l, (ChS Γ l).card = Γ.card ^ l
  | 0 => rfl
  | l + 1 => by
    have : (ChS Γ (l + 1)).card = Γ.card * (ChS Γ l).card := card_product _ _
    rw [this, card_ChS Γ l]; ring

def TOK (Dm : Finset K) (D A l : ℕ) (u : Idx l → K → E) (γ : Ch E l) : Prop :=
  ∀ S ⊆ Dm, A ≤ S.card → Low D S (fun x => ∑ j, tc l γ j * u j x) → ∀ j, Low D S (u j)

theorem tensor (Dm : Finset K) (D A N : ℕ) (Γ : Finset E)
    (hN : ∀ f g : K → E, (Γ.filter fun z => ¬ LineOK Dm D A f g z).card ≤ N) :
    ∀ l (u : Idx l → K → E), ((ChS Γ l).filter fun γ => ¬ TOK Dm D A l u γ).card * Γ.card
      ≤ (2 ^ l - 1) * N * Γ.card ^ l
  | 0, u => by
    have : ((ChS Γ 0).filter fun γ => ¬ TOK Dm D A 0 u γ) = ∅ := by
      refine filter_eq_empty_iff.2 fun γ _ => not_not.2 fun S _ _ h j => ?_
      have e : (fun x => ∑ j, tc 0 γ j * u j x) = u j := by
        funext x
        have : ∑ j, tc 0 γ j * u j x = tc 0 γ () * u () x :=
          Fintype.sum_unique (fun j : Unit => tc 0 γ j * u j x)
        rw [this]; exact one_mul _
      rwa [e] at h
    simp [this]
  | l + 1, u => by
    have i0 := tensor Dm D A N Γ hN l fun j => u (Sum.inl j)
    have i1 := tensor Dm D A N Γ hN l fun j => u (Sum.inr j)
    have h1 := cnt' Γ (ChS Γ l) (fun z γ => ¬ LineOK Dm D A (fun x => ∑ j, tc l γ j * u (Sum.inl j) x)
      (fun x => ∑ j, tc l γ j * u (Sum.inr j) x) z) N fun γ _ => by convert hN _ _
    have h2 := cnt Γ (ChS Γ l) (fun _ γ => ¬ TOK Dm D A l (fun j => u (Sum.inl j)) γ)
      ((ChS Γ l).filter fun γ => ¬ TOK Dm D A l (fun j => u (Sum.inl j)) γ).card fun _ _ => by convert le_rfl
    have h3 := cnt Γ (ChS Γ l) (fun _ γ => ¬ TOK Dm D A l (fun j => u (Sum.inr j)) γ)
      ((ChS Γ l).filter fun γ => ¬ TOK Dm D A l (fun j => u (Sum.inr j)) γ).card fun _ _ => by convert le_rfl
    have h4 : ((ChS Γ (l + 1)).filter fun γ => ¬ TOK Dm D A (l + 1) u γ).card ≤ (ChS Γ l).card * N
        + (Γ.card * ((ChS Γ l).filter fun γ => ¬ TOK Dm D A l (fun j => u (Sum.inl j)) γ).card
        + Γ.card * ((ChS Γ l).filter fun γ => ¬ TOK Dm D A l (fun j => u (Sum.inr j)) γ).card) := by
      refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (add_le_add h1
        ((card_union_le _ _).trans (add_le_add h2 h3))))
      intro γ hγ
      obtain ⟨hm, hb⟩ := mem_filter.1 hγ
      by_contra hn
      apply hb
      intro S hS hA h j
      have n1 := not_not.1 fun h => hn (mem_union_left _ ((@mem_filter _ _ (_) _ _).2 ⟨hm, h⟩))
      have n2 := not_not.1 fun h => hn (mem_union_right _ (mem_union_left _ ((@mem_filter _ _ (_) _ _).2 ⟨hm, h⟩)))
      have n3 := not_not.1 fun h => hn (mem_union_right _ (mem_union_right _ ((@mem_filter _ _ (_) _ _).2 ⟨hm, h⟩)))
      obtain ⟨l0, l1⟩ := n1 S hS hA (by
        convert h using 2 with x
        have := Fintype.sum_sum_type (fun j : Idx l ⊕ Idx l => tc (l + 1) γ j * u j x)
        refine Eq.trans ?_ this.symm
        simp only [tc, mul_sum, mul_assoc])
      rcases j with j | j
      · exact n2 S hS hA l0 j
      · exact n3 S hS hA l1 j
    rw [card_ChS] at h4
    have e : 2 ^ (l + 1) - 1 = 2 * (2 ^ l - 1) + 1 := by have := Nat.one_le_two_pow (n := l); omega
    rw [e, pow_succ]
    generalize 2 ^ l - 1 = c at *
    generalize Γ.card ^ l = G at *
    generalize Γ.card = g at *
    have := Nat.mul_le_mul_right g h4
    have := Nat.mul_le_mul_left g i0
    have := Nat.mul_le_mul_left g i1
    nlinarith

namespace IOP
variable (I : IOP B K F σ α ι Λ)

theorem mca_of_TOK (Dm : Finset K) (A l : ℕ) (ix : Option (Option ι) → Idx l)
    (hix : Function.Injective ix) (h0 : ix none = zero l) (U : ι → K → K) (UM : K → E) (θ : E) :
    ∃ u : Idx l → K → E, ∀ γ, TOK Dm (I.k + I.P) A l u γ →
      I.MCAok Dm A U UM θ (fun i => tc l γ (ix (some (some i)))) (tc l γ (ix (some none))) := by
  let wd : Option (Option ι) → K → E := fun o => match o with
    | none => I.u0 θ U
    | some none => UM
    | some (some i) => fun x => algebraMap K E (x ^ I.P * U i x)
  refine ⟨Function.extend ix wd 0, fun γ h S hS hA hl => ?_⟩
  have := h S hS hA (by
    convert hl using 2 with x
    rw [← sum_subset (subset_univ (univ.image ix)), sum_image hix.injOn]
    · simp only [hix.extend_apply, Fintype.sum_option, comb, wd, h0, tc_zero]; ring
    · intro j _ hj
      rw [Function.extend_apply' _ _ _ (by simpa using hj)]; simp)
  have h2 : ∀ o, Low (I.k + I.P) S (wd o) := fun o => by
    have := this (ix o); rwa [hix.extend_apply] at this
  exact ⟨h2 none, fun i => h2 (some (some i)), h2 (some none)⟩

end IOP
end BinaryTwoChallenge
#print axioms BinaryTwoChallenge.line
#print axioms BinaryTwoChallenge.tensor
