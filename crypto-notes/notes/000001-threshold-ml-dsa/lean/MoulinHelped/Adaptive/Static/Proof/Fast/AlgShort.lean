-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.AlgShort`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxPlan
import MoulinHelped.Adaptive.Static.Proof.Fast.MacLinear
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyPieces
open Common Moulin MoulinMajority MoulinHelped.MacField MoulinHelped.Adaptive.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
open MoulinHelped.Adaptive.Brief (rows)
variable {G : Setup} (t : Task G) (i : Party G) {o o' : OutputShares}

theorem byTry_get {V : Type} [Zero V] {l : List ℕ} {m τ e k : ℕ} (x : ℕ → ℕ → V) (h : l[e]? = some τ) (hk : k < m) :
    byAttempt l m x (m * e + k) = x τ k := by
  unfold byAttempt
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero, h, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]; rfl
theorem byTry_same {V : Type} [Zero V] {l : List ℕ} {m k : ℕ} {x x' : ℕ → ℕ → V} (hk : k < m * l.length)
    (h : ∀ τ ∈ l, ∀ g < m, x τ g = x' τ g) : byAttempt l m x k = byAttempt l m x' k := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at hk; omega
  unfold byAttempt
  cases e : l[k / m]? with
  | none => rfl
  | some τ => exact h τ (List.mem_of_getElem? e) _ (Nat.mod_lt _ hm)
theorem place_lt {l : List ℕ} {m e τ k : ℕ} (h : l[e]? = some τ) (hk : k < m) : m * e + k < m * l.length := by
  have := (List.getElem?_eq_some_iff.1 h).1
  calc m * e + k < m * (e + 1) := by rw [mul_add_one]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ this
theorem briefSent_sum (l n x step own holds) (o : OutputShares) : ((briefSent (G := G) l n x step own holds).body o).sum = rows l n (x o) := rfl
theorem rows_one {l : List ℕ} {e τ k : ℕ} (n : ℕ × ℕ) (x : ℕ → Vals) (h : l[e]? = some τ) (hk : k < n.1) :
    (rows l n x (n.1 * e + k)).1 = (x τ k).1 := (if_pos (place_lt h hk)).trans (byTry_get (fun τ g => (x τ g).1) h hk)
theorem rows_two {l : List ℕ} {e τ k : ℕ} (n : ℕ × ℕ) (x : ℕ → Vals) (h : l[e]? = some τ) (hk : k < n.2) :
    (rows l n x (n.2 * e + k)).2 = (x τ k).2 := (if_pos (place_lt h hk)).trans (byTry_get (fun τ g => (x τ g).2) h hk)
theorem cut_rows (l : List ℕ) (n : ℕ × ℕ) (x : ℕ → Vals) : cut (n.1 * l.length, n.2 * l.length) (rows l n x) = rows l n x := by
  unfold Brief.rows; rw [cut_cut, min_self, min_self]
theorem rows_congr {l : List ℕ} {n : ℕ × ℕ} {x x' : ℕ → Vals} (h : ∀ τ ∈ l, cut n (x τ) = cut n (x' τ)) : rows l n x = rows l n x' := by
  funext k
  refine Prod.ext (ite_congr rfl (fun hk => ?_) fun _ => rfl) (ite_congr rfl (fun hk => ?_) fun _ => rfl)
  · exact byTry_same (x := fun τ g => (x τ g).1) (x' := fun τ g => (x' τ g).1) hk fun τ hτ g hg =>
      (if_pos hg).symm.trans ((congrArg (fun v : Vals => (v g).1) (h τ hτ)).trans (if_pos hg))
  · exact byTry_same (x := fun τ g => (x τ g).2) (x' := fun τ g => (x' τ g).2) hk fun τ hτ g hg =>
      (if_pos hg).symm.trans ((congrArg (fun v : Vals => (v g).2) (h τ hτ)).trans (if_pos hg))
theorem rows_add (l : List ℕ) (n : ℕ × ℕ) (x x' : ℕ → Vals) : rows l n (fun τ => x τ + x' τ) = rows l n x + rows l n x' := by
  unfold Brief.rows; rw [← cutL_apply, ← cutL_apply, ← cutL_apply, ← map_add]
  refine congrArg _ (funext fun k => ?_)
  simp only [byAttempt, Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  ext
  · cases l[k / n.1]? <;> simp
  · cases l[k / n.2]? <;> simp
theorem Lin.rows (l : List ℕ) (n : ℕ × ℕ) {x : OutputShares → ℕ → Vals} (h : ∀ τ, Lin (x · τ)) : Lin fun o => Brief.rows l n (x o) := Lin.cut _ (.of fun k => ⟨.byTry l n.1 (f := fun o τ g => (x o τ g).1) (fun τ g => (h τ).fst g) k,
    .byTry l n.2 (f := fun o τ g => (x o τ g).2) (fun τ g => (h τ).snd g) k⟩)

theorem lin_guardOf (τ : ℕ) : Lin (macOf t τ) := (Lin.name _).skip _
theorem lin_termOf (τ : ℕ) : Lin (depositOf t τ) := (Lin.name _).skip _
theorem inner_add (x y y' : Vals) : inner x (y + y') = inner x y + inner x y' := by
  unfold inner; rw [← MacField.narrow_add, Prod.mk_add_mk, add_zero, ← sum_add_distrib]
  refine congrArg (fun z => MacField.narrow (0, z)) (sum_congr rfl fun e _ => ?_)
  have : MacField.element (y + y') e = MacField.element y e + MacField.element y' e := by
    unfold MacField.element; rw [← skipL_apply, map_add, skipL_apply, skipL_apply, MacField.wide_add]
  rw [this, Prod.snd_add, mul_add]
theorem inner_sub (x y y' : Vals) : inner x (y - y') = inner x y - inner x y' := eq_sub_of_add_eq (by rw [← inner_add, sub_add_cancel])
theorem inner_comm (x y : Vals) : inner x y = inner y x := by
  unfold inner; simp only [mul_comm]
theorem inner_congr {x x' y y' : Vals} (h : ∀ k < 1536, (x k).2 = (x' k).2) (h' : ∀ k < 1536, (y k).2 = (y' k).2) :
    inner x y = inner x' y' := by
  have e {a a' : Vals} (h : ∀ k < 1536, (a k).2 = (a' k).2) {e : ℕ} (he : e < 192) : (MacField.element a e).2 = (MacField.element a' e).2 :=
    congrArg MacField.coordsq.symm (funext fun c => h _ (by have := c.2; show 8 * e + c < 1536; omega))
  unfold inner
  exact congrArg (fun z => MacField.narrow (0, z)) (sum_congr rfl fun k hk => by rw [e h (mem_range.1 hk), e h' (mem_range.1 hk)])
theorem Lin.inner {L : OutputShares → Vals} (h : Lin L) (y : Vals) : Lin fun o => MoulinHelped.Adaptive.inner (L o) y := Lin.narrowM (.pairM .zero (.sum _ fun e => ((h.elementM e).rightM).times _))
theorem lin_guarded (τ : ℕ) (x : K × MacField.Kq) : Lin (macTimes t τ · x) := Lin.byCoefM _ fun _ => ((lin_guardOf t τ).elementM _).times x
theorem guarded_add (τ : ℕ) (o : OutputShares) (x y : K × MacField.Kq) : macTimes t τ o (x + y) = macTimes t τ o x + macTimes t τ o y := by
  unfold macTimes; simp only [mul_add]; exact MacField.byCoef_add ..
theorem half_moving (d : ℕ → Fp) (τ k : ℕ) : Half Prod.fst (authenticated t d τ · k) := Half.ite _ ((Half.fst _ _).add (.sum _ fun _ => .mul _ (.slot (fun _ => .fst _ _) _ _))) (.fst _ _)
theorem half_imaged (A : Mat) (τ k : ℕ) : Half Prod.snd (imaged A τ · k) := Half.nth (half_imageOf A fun _ => .snd _ _) k
theorem half_gateGap (c : Chal) (gv : Fp) (τ : ℕ) : Half (fun c => algebraMap Fp K c.1) (testGap t c gv τ) := by
  have x (k : ℕ) : Half (fun c => algebraMap Fp K c.1) fun o => ofCoords fun a => (depositOf t τ o (377 * a + k)).1 :=
    .elem4M fun a => (lin_termOf t τ).fst _
  have α := (Lin.name .macKeys).wideM.leftM
  exact ((((Half.sum _ fun k => (x k).smul4M _).add (.sum _ fun k => (Half.elem4M fun a => .fst _ _).smul4M _)).add (x _)).minus
    (α.smul4M _)).add (.mul _ ((Half.sum _ fun j => x _).minus α))
theorem lin_fieldW (A : Mat) (τ : ℕ) : Lin (fieldW A · τ) := Lin.ofQ fun k => half_imaged A τ k
theorem lin_fieldGv (d c ts w τ) : Lin (fieldGv t d c ts w · τ) := Lin.plus (.ofP fun _ => half_gvPoint ..) (.ofQ fun k =>
  (((lin_termOf t τ).sub ((Lin.name .macKeys).inner _)).sub (lin_guardOf t τ)).snd k)
theorem lin_fieldAcc (c live x τ) : Lin (fieldAcc t c live x · τ) := Lin.plus (.narrowM (.pairM ((half_gateGap ..).minus (lin_guardOf t τ).wideM.leftM) .zero))
  (.ofQ fun k => ((lin_termOf t τ).snd _).add ((lin_guarded t τ _).snd k))
def shutter (live : List ℕ) (y : Vals) (o : OutputShares) (τ : ℕ) : Vals := skip (1508, 0) (depositOf t τ o) + macTimes t τ o (MacField.element y (live.idxOf τ))
theorem fieldShut_eq (c live y o τ) : fieldShut t c live y o τ = lifted ((c τ).getD 0) τ o + shutter t live y o τ := add_assoc ..
theorem lin_shutter (live y τ) : Lin (shutter t live y · τ) := Lin.plus ((lin_termOf t τ).skip _) (lin_guarded ..)
theorem lin_sentW (A ts image) : Lin fun o => ((sentW (G := G) A ts image).body o).sum := Lin.rows _ _ (lin_fieldW A)
theorem lin_sentGv (d c ts live w) : Lin fun o => ((sentGv t d c ts live w).body o).sum := Lin.rows _ _ (lin_fieldGv t d c ts w)
theorem lin_sentAcc (c live x) : Lin fun o => ((sentAcc t i c live x).body o).sum := Lin.rows _ _ (lin_fieldAcc t c live x)
theorem sentShut_sum (c live x y o) : ((sentShut t i c live x y).body o).sum =
    rows live (1280, 0) (fun τ => lifted ((c τ).getD 0) τ o) + rows live (1280, 0) (shutter t live y o) := by
  rw [← rows_add, sentShut, briefSent_sum]; exact congrArg (rows live (1280, 0)) (funext fun τ => fieldShut_eq ..)
theorem shares_add (x y : OutputShares) : additiveShares t i (x + y) = additiveShares t i x + additiveShares t i y := by
  funext n; simp only [additiveShares, Pi.add_apply]; split_ifs
  exacts [rfl, smul_add ..]
theorem shares_sub (x y : OutputShares) : additiveShares t i (x - y) = additiveShares t i x - additiveShares t i y := eq_sub_of_add_eq (by rw [← shares_add, sub_add_cancel])

theorem fieldW_congr (A τ) (h : o (.nonce τ) = o' (.nonce τ)) : fieldW A o τ = fieldW A o' τ := by unfold fieldW imaged; rw [h]
theorem gvPoint_congr (d c τ) (h : o (.nonce τ) = o' (.nonce τ) ∧ o (.cross τ) = o' (.cross τ) ∧ o (.noise τ) = o' (.noise τ) ∧ o .key = o' .key) :
    testShare t d c τ o = testShare t d c τ o' := by unfold testShare; rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
theorem fieldGv_congr (d c ts w τ) (h : testShare t d ((c τ).getD 0) τ o = testShare t d ((c τ).getD 0) τ o')
    (h' : o .macKeys = o' .macKeys ∧ o .part = o' .part) : fieldGv t d c ts w o τ = fieldGv t d c ts w o' τ := by unfold fieldGv depositOf macOf; rw [h, h'.1, h'.2]
theorem fieldAcc_congr (c live x τ) (h : o .macKeys = o' .macKeys ∧ o .part = o' .part) : fieldAcc t c live x o τ = fieldAcc t c live x o' τ := by unfold fieldAcc testGap macTimes depositOf macOf; rw [h.1, h.2]
theorem shutter_congr (live y τ) (h : o .macKeys = o' .macKeys ∧ o .part = o' .part) : shutter t live y o τ = shutter t live y o' τ := by
  unfold shutter macTimes depositOf macOf; rw [h.1, h.2]
theorem lifted_congr (c : Chal) (τ : ℕ) (h : ∀ k : Fin (5 * 256), (o (.nonce τ) k).2 + scale c (fun k => (o .key k).2) k =
    (o' (.nonce τ) k).2 + scale c (fun k => (o' .key k).2) k) : lifted c τ o = lifted c τ o' := by
  have e : (fun k : Fin (5 * 256) => (((o (.nonce τ) k).2 + scale c (fun k => (o .key k).2) k).val : Fp)) =
      fun k : Fin (5 * 256) => (((o' (.nonce τ) k).2 + scale c (fun k => (o' .key k).2) k).val : Fp) := funext fun k => by rw [h k]
  unfold lifted; rw [e]
theorem lifted_less (c : Chal) (τ : ℕ) {σ : OutputShares} (h : ∀ k : Fin (5 * 256), (σ (.nonce τ) k).2 + scale c (fun k => (σ .key k).2) k = 0)
    (z : Twin) (o : OutputShares) : lifted c τ (additiveShares t i (o - z • σ)) = lifted c τ (additiveShares t i o) := by
  have H (k : Fin (5 * 256)) : Half Prod.snd fun o : OutputShares => (o (.nonce τ) k).2 + scale c (fun k => (o .key k).2) k :=
    (Half.snd _ _).add (.ringMul _ (fun _ => .snd _ _) _ _)
  have S (k : Fin (5 * 256)) (o : OutputShares) : (additiveShares t i o (.nonce τ) k).2 + scale c (fun k => (additiveShares t i o .key k).2) k =
      (weightIn t.signers i).2 * ((o (.nonce τ) k).2 + scale c (fun k => (o .key k).2) k) := by
    rw [show additiveShares t i o (.nonce τ) = (weightIn t.signers i • o) (.nonce τ) from if_neg nofun,
      show additiveShares t i o .key = (weightIn t.signers i • o) .key from if_neg nofun]
    exact (H k).2 _ o
  refine lifted_congr c τ fun k => ?_
  have e := (H k).1 (o - z • σ) (z • σ)
  rw [sub_add_cancel, (H k).2] at e
  beta_reduce at e
  rw [h, mul_zero, add_zero] at e
  rw [S, S, e]
theorem lifted_zero (c : Chal) (τ : ℕ) (h : o (.nonce τ) = 0 ∧ o .key = 0) : lifted c τ o = 0 := by
  have H (k : Fin (5 * 256)) : Half Prod.snd fun o : OutputShares => (o (.nonce τ) k).2 + scale c (fun k => (o .key k).2) k :=
    (Half.snd _ _).add (.ringMul _ (fun _ => .snd _ _) _ _)
  have z (k : Fin (5 * 256)) : (o (.nonce τ) k).2 + scale c (fun k => (o .key k).2) k = 0 := by
    rw [h.1, h.2]; exact (H k).at_zero
  funext n; simp only [lifted, z, ofP, nth_eq]; split_ifs <;> simp
end MoulinHelped.Adaptive
