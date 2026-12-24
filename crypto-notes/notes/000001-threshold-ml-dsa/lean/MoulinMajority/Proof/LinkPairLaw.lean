import Common.OracleGames.Proof.ReprogramWhole
import MoulinMajority.Model.Bytes.Game
import MoulinMajority.Proof.LinkNameBase
open Common.Hop Common.Reprogram
noncomputable section
namespace MoulinMajority.Linking.Pair
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Name
open Moulin.Engine (nth)
open scoped ENNReal

theorem map_get {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (get : A → B) (put : B → A → A)
    (pg : ∀ a, put (get a) a = a) (gp : ∀ b a, get (put b a) = b) (pp : ∀ b b' a, put b (put b' a) = put b a) :
    (unif A).map get = unif B := by
  let e : A × B ≃ A × B := Function.Involutive.toPerm (fun x => (put x.2 x.1, get x.1)) fun x => by simp [pg, gp, pp]
  have := unif_equiv e fun z : A × B => PMF.pure z.2
  rw [unif_prod, unif_prod] at this
  simp only [PMF.bind_const, PMF.bind_pure] at this
  exact (congrArg _ (funext fun a => (PMF.bind_const (unif B) (PMF.pure (get a))).symm)).trans this
theorem xor_back (a b : Fin 256) : a ^^^ b ^^^ b = a := by
  have v (a b : Fin 256) : (a ^^^ b).val = a.val ^^^ b.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.2 b.2)
  exact Fin.ext (by rw [v, v, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
def keyOf {N : ℕ} (v u : Fin N → Fin 256) : Dig := fun i => nth u i ^^^ nth v i
theorem keyOf_law {N : ℕ} [Fintype (Fin N → Fin 256)] (l : 64 ≤ N) (v : Fin N → Fin 256) :
    (unif (Fin N → Fin 256)).map (keyOf v) = unif Dig := by
  have lt (i : Fin 64) : i.val < N := i.2.trans_le l
  refine map_get _ (fun d u j => if h : j.val < 64 then d ⟨j, h⟩ ^^^ nth v j else u j) (fun u => funext fun j => ?_)
    (fun d u => funext fun i => ?_) fun d d' u => funext fun j => ?_
  · split_ifs with h
    · simp only [keyOf, xor_back]; simp [nth]
    · rfl
  · unfold keyOf; rw [nth, dif_pos (lt i)]; simp only [i.2, dif_pos, xor_back]
  · by_cases h : j.val < 64 <;> simp only [h, dif_pos, dif_neg, not_false_eq_true]
theorem keyOf_bytes (v u : Stream) : List.ofFn (keyOf v u) = xor64 u v :=
  List.ext_getElem (by simp [xor64]) fun i _ _ => by simp only [List.getElem_ofFn, xor64, List.getElem_map, List.getElem_range, keyOf]
theorem avg_key (v : Stream) (φ : Dig → ℝ≥0∞) : avg (unif Stream) (fun u => φ (keyOf v u)) = avg (unif Dig) φ := by
  rw [← keyOf_law (N := 2 ^ 25) (by norm_num) v, avg_map]; rfl
variable {Z Z' β γ : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {Φ : Tab V → Tab V' → Prop}
theorem known_left {Ψ : β → Tab V → γ → Tab V' → Prop} {p : Prog Z V β} {p' : Prog Z' V' γ} (c : Couples ν ν' Φ Ψ p p') (n : NoDraw p) :
    Couples ν ν' Φ (fun b T b' T' => Ψ b T b' T' ∧ Known ν p b T) p p' := fun T T' F F' u w => by
  refine (avg_le_avg fun y m => ?_).trans (c T T' (fun y => if Known ν p y.1 y.2 then F y else 0) F' u fun b T b' T' c => ?_)
  · exact (if_pos fun _ e => again n m e).ge
  · split_ifs with kn
    exacts [w _ _ _ _ ⟨c, kn⟩, zero_le]
theorem of_known {p : Prog Z V β} {p' : Prog Z' V' β} (a : ∀ T T', Φ T T' → ∃ b, Known ν p b T ∧ Known ν' p' b T') : Twins ν ν' Φ p p' :=
  fun T T' F F' u w => by
    obtain ⟨b, k, k'⟩ := a T T' u
    rw [k T (Ext.refl T), k' T' (Ext.refl T'), avg_pure, avg_pure]; exact w _ _ _ _ ⟨rfl, u⟩
end MoulinMajority.Linking.Pair
