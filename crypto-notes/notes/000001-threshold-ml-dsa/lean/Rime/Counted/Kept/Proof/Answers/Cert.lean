import Rime.Counted.Kept.Proof.Shake.Base
import Rime.Counted.Proof.Answers.All
open Cost Cost.Kept Rime.Counted.Kept
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 2000
namespace Rime.Counted.Answers.Blocks
open Classical Cost.Val Common Rime.Keygen Cost.Flat
open Cost.Circuit
open Rime
open Common (Bytes Out Prog call)
open Rime.Shake (Hash Ans moveString)
open Cost.Data (code)
variable {x : Caps} {I' Q' α' : Type} {R' : Q' → Type} {c : ℕ → ℕ}

open Rime.Counted.Kept (Bill Priced Tests shaChain shaBill)
section
variable {i j : ℕ} {C : Kept.Chain} {E : Library} {T : Table → Prop} {a a' : Code} {φ : Shape} {P : Bill} {v t : Val}
theorem priced_congr (h : Priced x i j C E T a φ P v) (e : ∀ w (z : Bytes), value E w a (pair (pair (num 0) (pair (num j) (code z))) v) =
    value E w a' (pair (pair (num 0) (pair (num j) (code z))) v)) : Priced x i j C E T a' φ P v := fun a g => by
  obtain ⟨κ, h₀, h⟩ := h a g
  refine ⟨κ, h₀, fun m => ⟨(h m).1, (h m).2.1, fun r l => ⟨((h m).2.2 r l).1, fun w hw z hz => ?_⟩⟩⟩
  rw [← e]; exact ((h m).2.2 r l).2 w hw z hz
theorem view_form {up : Bool} (h : Priced x i j C E T a (form x up) P v) :
    Priced x i j C.viewed E T (.comp a toView) (Circuit.beside (form x up)) (P.add 12) (pair t v) := by
  cases up <;> exact Priced.view h
end
variable [_root_.Cost.Data Q'] [∀ z, _root_.Cost.Data (R' z)]
theorem cert_of {X : Chain x I' R' α'} [Merges x X.V] {lay at₀} {view : X.σ × Wide.Patch → Val → Prop} {up sis : Bool} {seen : X.σ × Wide.Patch → Seen x}
    {below : Bytes → Low x R' Out} {i s k k' : ℕ} {k₀ : Code} {s₀ s₁ h₀ T₀}
    (h : Prints c (nums k' ([s₀, s₁, 8, 1] ++ shaSteps x.ρ sis k) h₀ [3 + 5 * sis.toNat, sis.toNat, 1 + sis.toNat, 0] T₀ (table x.ρ up sis k)))
    (hk : x.ρ ∈ Rime.rows → k = (if up then x.ρ.t - 1 else 0) ∧ 2 + k ≤ k') (hs : sis → up) (hi : sis → i = 4)
    (flat : ∀ t y, fat x X at₀ t (.inr y) = fatOf up (seen t) below y) (hb : up → ¬ sis → ∀ y, below y = own (oraWay x false (.f y)))
    (calm : ∀ t z, ¬ Shake.long z → Calm (fat x X at₀ t z)) (calm' : ∀ y : Bytes, y.length < 128 → Calm (below y))
    (hB : ∀ D π θ, sis → ∀ y, _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (code y) (pb <$> below y) (numOf 2049) .ask ((code y).size + 100 + π.g * ((code y).size / 1088 + 2)))
    (sees : ∀ t v, view t v → (seen t).Inv up ∧ View up (seen t).d (seen t).gid (seen t).set v ∧ (up → CellView (seen t) v))
    (size : k₀.size + (if sis then 1040000 else 1) + 66006 ≤ s) (plain : ∀ m, _root_.Cost.Plain m k₀ 1) {a b : ℕ} (ha : a + 10 ≤ s₀) (hb' : b + 1 = s₁)
    (r₀ : ∀ D π θ t v, view t v → ∀ y : Bytes, _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (pair (pair (num 0) (pair (num 0) (code y))) v) (fat x X at₀ t (.inl y))
      (sized (2 ^ 23)) k₀ (a + b * (code y).size + π.g * (((code y).size - 1) / 1088 + 8)))
    (l₀ : ∀ t v, view t v → Within x i 0 10753 1344 k₀ ((form x up).fill v) fun a g w p => units c a g 0 w p)
    {C₀ : Kept.Chain} {P₀ : Bill} {feed test : Code} {q u u' v₀ v₁ s' z₀ z₁ z₂ : ℕ} (p₀ : ∀ E T t v, view t v → Priced x i 0 C₀ E T k₀ (form x up) P₀ v)
    (p₁ : x.ρ ∈ Rime.rows → Tests (fun y => if sis ∧ typed x y then 1 else 0) feed test q u u' v₀ v₁ ∧
      C₀.step.size + C₀.fin.size ≤ z₀ ∧ feed.size ≤ z₁ ∧ test.size ≤ z₂) (room : z₀ + z₁ + z₂ + 66324 ≤ s')
    {P : ℕ → Bill} (hP : ∀ j, P j = (if j = 0 then P₀ else shaBill x.ρ up sis k q u u' v₀ v₁).add 12) :
    Kept.AnsCert x i s s' c P X lay at₀ view (form x up) := fun r f _ => by
  have hn : progN (prog x.ρ.n up sis (pars x)) ≤ k := (hk r).1 ▸ cor_count f r
  refine ⟨thinAt X at₀ up sis seen below, ansC k₀ (shaC x.ρ.n up sis (pars x) (testOf x sis)),
    fun j => (if j = 0 then C₀ else shaChain x.ρ.n up sis (pars x) feed test).viewed, ?_, ?_, ?_, flat_same X lay fun t z => ?_, fun t z l => ?_,
    fun D π θ t v e => ?_⟩
  · have := size_sha (up := up) (sis := sis) (test := testOf x sis) r
    have : (testOf x sis).size ≤ if sis then 1040000 else 1 := by cases sis; exacts [le_rfl, typed_size r]
    simp only [Code.size]; omega
  · have := sha_text (up := up) (sis := sis) (feed := feed) (test := test) r
    have := (p₁ r).2
    simp only [Kept.text, Finset.sum_range_succ, Finset.sum_range_zero, viewed_size, if_true, one_ne_zero, if_false] at *; omega
  · have := plain fun _ => i = 4
    have := plain_sha (n := x.ρ.n) (up := up) (P := pars x) (m := fun _ => i = 4) (test := testOf x sis) (fun u _ => decide_eq_true (hi u))
      (by cases sis; exacts [inferInstanceAs (_root_.Cost.Plain _ (.num 0) 0), typed_plain _])
    exact _root_.Cost.Plain.mono inferInstance (by have := (hk r).2; rw [calls_eq h]; omega)
  · cases z with
    | inl y => exact .inl rfl
    | inr y => rw [thinAt]; split_ifs with u; exacts [flat t y ▸ twin_sha r f u hs hb y, .inl rfl]
  · cases z with
    | inl y => have := calm t (.inl y) l; rw [thinAt]; generalize fat x X at₀ t (.inl y) = p at this ⊢; exact this.out
    | inr y => rw [thinAt]; split_ifs; exacts [(calm_thinOf (pars_ok r).row.1 (short_of l) (calm' y (short_of l))).out, (calm t (.inr y) l).out]
  · obtain ⟨u, V, C⟩ := sees t v e
    refine ⟨answers_of (n₀ := fun ℓ => a + b * ℓ + π.g * ((ℓ - 1) / 1088 + 8)) (n₁ := fun ℓ => 600001 + 517000 * sis.toNat + (104 + 16 * k) * longOf x.ρ + 3020 * k +
      (4 + 81 * sis.toNat) * ℓ + π.g * (5 + k + (2 + k) * wholeOf x.ρ + (1 + sis.toNat) * (ℓ / 1088))) (fun y => by rw [thinAt]; exact r₀ D π θ t v e y) (fun y => by rw [thinAt, if_pos u]; exact sha_run r V hs hn C (hB D π θ) y) (xof_steps h ha hb') (sha_steps h) (l₀ t v e)
      (sha_within r V hs hn hi h), fun j hj t' => hP j ▸ view_form (Priced.both hj ?_)⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [p₀ _ _ t v e, sha_priced r V hs hi hn (p₁ r).1]
end Rime.Counted.Answers.Blocks
