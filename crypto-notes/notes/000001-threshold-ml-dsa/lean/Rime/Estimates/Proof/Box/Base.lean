import Common.Tools.Prog
import Rime.Estimates.Proof.Box.Ideal
import Rime.Proof.Functions
import Shared.Games.Ring.CodeRime
open Common Rime.Constants
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
theorem length_take48 (o : Out) : (take 48 o).length = 48 := by
  simp only [take, List.length_take, List.length_ofFn]; rfl
theorem length_take64 (o : Out) : (take 64 o).length = 64 := by
  simp only [take, List.length_take, List.length_ofFn]; rfl
theorem length_bytes {n : ℕ} (x : B n) : x.bytes.length = n := by simp [B.bytes]
theorem getD_take48 (o : Out) : (fun i : Fin 48 => (take 48 o).getD i 0) = B.take 48 o := by
  funext i
  have h : i.val < (take 48 o).length := by rw [length_take48]; exact i.2
  have h' : 0 + i.val < 256 := by have := i.2; omega
  rw [List.getD_eq_getElem _ _ h]
  simp only [take, List.getElem_take, List.getElem_ofFn, B.take, B.slice, h', dif_pos]
  congr 1; ext; simp
theorem base_take (g : Table) (o : Out) : base (some g) (take 48 o) = pure (g (B.take 48 o)) := by
  simp only [base, length_take48, if_true, getD_take48]
theorem base_long (g : Option Table) {y : Bytes} (h : y.length ≠ 48) : base g y = call y := by
  cases g <;> simp [base, h]
theorem length_points (mu : Dig) (C : Cells) (j : Fin 8) : (points mu C j).length = 832 := by
  simp only [points, List.length_append, length_bytes, encodings.1]
theorem take_points (mu : Dig) (C : Cells) (j : Fin 8) : (points mu C j).take 64 = mu.bytes := by
  rw [points, List.take_left' (length_bytes mu)]
theorem points_eq {mu mu' : Dig} {C C' : Cells} {j j' : Fin 8} (h : points mu C j = points mu' C' j') :
    mu = mu' ∧ C.w1 j = C'.w1 j' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_bytes, length_bytes])
  exact ⟨List.ofFn_injective h1, encodings.2.1 h2⟩
theorem points_injective (mu : Dig) (A : Mat) (hidden : ℕ) (W : Vec 6 Fq) : Injective (points mu (cells A hidden W)) :=
  fun _ _ h => cells_injective A hidden W (points_eq h).2
theorem each_pure {Q α : Type} {R : Q → Type} {n : ℕ} (f : Fin n → α) :
    (each n fun i => (pure (f i) : Prog Q R α)) = pure f := by
  induction n with
  | zero => simp only [each]; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [each]; rw [ih fun i => f i.succ]
    exact congrArg Prog.ret (Fin.cons_self_tail f)
theorem chals_some (g : Table) (o : Fin 8 → Out) :
    chals (some g) o = pure fun j => sampleInBall (g (B.take 48 (o j))) := by
  simp only [chals, base_take]; exact each_pure _
theorem put_at {s : Cover} {y : Fin 8 → Bytes} {v : Fin 8 → Option Out} {keep : Fin 8 → Prop} (hy : Injective y) {j : Fin 8}
    (hj : keep j) : s.put y v keep (y j) = v j := by
  have h : ∃ i, keep i ∧ y i = y j := ⟨j, hj, rfl⟩
  simp only [Cover.put, h, dif_pos]; rw [hy h.choose_spec.2]
theorem put_off {s : Cover} {y : Fin 8 → Bytes} {v : Fin 8 → Option Out} {keep : Fin 8 → Prop} {x : Bytes}
    (h : ∀ j, keep j → y j ≠ x) : s.put y v keep x = s x := by
  have : ¬ ∃ i, keep i ∧ y i = x := fun ⟨i, a, b⟩ => h i a b
  simp only [Cover.put, this, dif_neg, not_false_eq_true]
theorem put_none (s : Cover) (y : Fin 8 → Bytes) (v : Fin 8 → Option Out) {keep : Fin 8 → Prop} (h : ∀ j, ¬ keep j) :
    s.put y v keep = s := funext fun _ => put_off fun j hj => (h j hj).elim
theorem scale_add {S : Type} [CommRing S] {n : ℕ} (c : Fin 256 → ℤ) (u v : Vec n S) : scale c (u + v) = scale c u + scale c v := by
  funext i; simp only [scale, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem image_add (A : Mat) (x y : Pair) : Common.image A (x + y) = Common.image A x + Common.image A y := by
  funext i
  simp only [Common.image, Mat.app, ringMul, modq, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]
  ring
theorem coin_true {r : ℝ} (h : r ≤ 1) : coin r true = .ofReal r :=
  min_eq_left (ENNReal.ofReal_le_one.2 h)
theorem coin_false {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 1) : coin r false = .ofReal (1 - r) := by
  change 1 - min (ENNReal.ofReal r) 1 = _
  rw [min_eq_left (ENNReal.ofReal_le_one.2 h), ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
theorem chance_nonneg {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (A) : 0 ≤ Γ.chance A := ENNReal.toReal_nonneg
theorem chance_le_one {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (A) : Γ.chance A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
end Rime.Estimates.Rest.Core
