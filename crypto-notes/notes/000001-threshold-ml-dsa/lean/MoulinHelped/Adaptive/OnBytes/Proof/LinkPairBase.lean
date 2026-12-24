import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlan
import MoulinHelped.Proof.LinkPairRel
import MoulinHelped.Proof.LinkPlaceBase
/-! # Laws and tools for the step to uniform pair keys -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pair
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Name
open MoulinHelped.Linking.Pair (xor_back of_known avg_any)
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
open scoped ENNReal

theorem xor_xor {a b : Bytes} (h : a.length = b.length) : xorBytes (xorBytes a b) b = a :=
  List.ext_getElem (by simp [xorBytes, h]) fun i _ _ => by simp only [xorBytes, List.getElem_zipWith, xor_back]
theorem xor_length {d : Dig} {b : Bytes} (h : b.length = 64) : (xorBytes (List.ofFn d) b).length = 64 := by simp [xorBytes, h]
theorem read_length (u : Stream) : (u.read 0 64).length = 64 := by simp [Stream.read]
theorem read_headed (u : Stream) {b : Bytes} (h : b.length = 64) : (headed u b).read 0 64 = b :=
  List.ext_getElem (by simp [Stream.read, h]) fun i l l' => by
    have i2 : i < 2 ^ 25 := by omega
    simp only [Stream.read, List.getElem_map, List.getElem_range, Nat.zero_add, nth, dif_pos i2, headed, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem l', Option.getD_some]
theorem headed_apply {d : Dig} {b : Bytes} (h : b.length = 64) (u : Stream) (p : Fin (2 ^ 25)) :
    headed u (xorBytes (List.ofFn d) b) p = if l : p.val < 64 then d ⟨p, l⟩ ^^^ b.getD p 0 else u p := by
  unfold headed
  rw [List.getD_eq_getElem?_getD]
  split_ifs with l
  · rw [List.getElem?_eq_getElem (by rw [xor_length h]; exact l), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [xorBytes, List.getElem_zipWith, List.getElem_ofFn, Option.getD_some]
  · rw [List.getElem?_eq_none (by rw [xor_length h]; omega), Option.getD_none]
theorem head_law {b : Bytes} (h : b.length = 64) :
    ((unif Stream).bind fun u => (unif Dig).map fun d => headed u (xorBytes (List.ofFn d) b)) = unif Stream := by
  have lt (i : Fin 64) : i.val < 2 ^ 25 := by omega
  refine MoulinHelped.Linking.Place.unif_lens (fun (u : Stream) (i : Fin 64) => u ⟨i, lt i⟩ ^^^ b.getD i 0)
    (fun d u => headed u (xorBytes (List.ofFn d) b)) (fun u => funext fun p => ?_) (fun d u => funext fun i => ?_) fun d d' u => funext fun p => ?_
  · rw [headed_apply h]; split_ifs with l
    exacts [xor_back .., rfl]
  · rw [headed_apply h, dif_pos i.2]; exact xor_back ..
  · rw [headed_apply h, headed_apply h, headed_apply h]; split_ifs <;> rfl
theorem avg_head {b : Bytes} (h : b.length = 64) (φ : Stream → ℝ≥0∞) :
    avg (unif Stream) φ = avg (unif Stream) fun u => avg (unif Dig) fun d => φ (headed u (xorBytes (List.ofFn d) b)) := by
  conv_lhs => rw [← head_law h]
  rw [avg_bind]
  exact tsum_congr fun u => by rw [avg_map]; rfl

section
variable {Z Z' β γ δ ε ι : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {Φ Φ' : Tab V → Tab V' → Prop}
theorem cbind {Ψ : β → Tab V → γ → Tab V' → Prop} {Ψ' : δ → Tab V → ε → Tab V' → Prop} {p : Prog Z V β} {p' : Prog Z' V' γ}
    {f : β → Prog Z V δ} {f' : γ → Prog Z' V' ε} (a : Couples ν ν' Φ Ψ p p') (b : ∀ x x', Couples ν ν' (fun T T' => Ψ x T x' T') Ψ' (f x) (f' x')) :
    Couples ν ν' Φ Ψ' (p >>= f) (p' >>= f') := fun T T' F F' u w => by
  rw [avg_lazy_bind, avg_lazy_bind]
  exact a T T' _ _ u fun x T x' T' u => b x x' T T' F F' u w
theorem cpure {Ψ : β → Tab V → γ → Tab V' → Prop} {b : β} {c : γ} (h : ∀ T T', Φ T T' → Ψ b T c T') : Couples ν ν' Φ Ψ (pure b) (pure c) :=
  fun T T' F F' u w => by rw [avg_lazy_pure, avg_lazy_pure]; exact w _ _ _ _ (h T T' u)
theorem cmono {Ψ Ψ' : β → Tab V → γ → Tab V' → Prop} {p : Prog Z V β} {p' : Prog Z' V' γ} (a : Couples ν ν' Φ Ψ p p') (h : ∀ T T', Φ' T T' → Φ T T')
    (h' : ∀ b T c T', Ψ b T c T' → Ψ' b T c T') : Couples ν ν' Φ' Ψ' p p' := fun T T' F F' u w => a T T' F F' (h _ _ u) fun _ _ _ _ x => w _ _ _ _ (h' _ _ _ _ x)
theorem cof {Ψ : β → Tab V → γ → Tab V' → Prop} {p : Prog Z V β} {p' : Prog Z' V' γ} (a : ∀ T T', Φ T T' → ∃ Φ₀, Φ₀ T T' ∧ Couples ν ν' Φ₀ Ψ p p') :
    Couples ν ν' Φ Ψ p p' := fun T T' F F' u w => let ⟨_, x, c⟩ := a T T' u; c T T' F F' x w
theorem cfold (I : List ι → β → Tab V → γ → Tab V' → Prop) {f : β → ι → Prog Z V β} {f' : γ → ι → Prog Z' V' γ}
    (h : ∀ a l s s', Couples ν ν' (fun T T' => I (a :: l) s T s' T') (I l) (f s a) (f' s' a)) (l : List ι) :
    ∀ s s', Couples ν ν' (fun T T' => I l s T s' T') (I []) (l.foldlM f s) (l.foldlM f' s') := by
  induction l with
  | nil => exact fun s s' => cpure fun _ _ u => u
  | cons a l ih => exact fun s s' => by simp only [List.foldlM_cons]; exact cbind (h a l s s') ih
theorem tmapM {f : ι → Prog Z V β} {f' : ι → Prog Z' V' β} (h : ∀ i, Twins ν ν' Φ (f i) (f' i)) (l : List ι) : Twins ν ν' Φ (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact Twins.pure _
  | cons a l ih => simp only [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => Twins.pure _
theorem leaves_fold {P : β → Prop} {f : β → ι → Prog Z V β} (h : ∀ s a, P s → Leaves P (f s a)) (l : List ι) : ∀ s, P s → Leaves P (l.foldlM f s) := by
  induction l with
  | nil => exact fun _ u => u
  | cons a l ih => exact fun s u => by simp only [List.foldlM_cons]; exact leaves_bind (h s a u) ih
end
end MoulinHelped.Adaptive.OnBytes.Linking.Pair
