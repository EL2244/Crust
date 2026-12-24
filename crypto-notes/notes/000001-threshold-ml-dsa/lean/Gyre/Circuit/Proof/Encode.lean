import Gyre.Circuit.Proof.Run
/-! # Bits and trits that write a draw -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
attribute [local irreducible] List.range places setAt

def Draw.M (δ : Draw) (c : ℕ) : ℕ := (nth δ.2.1 c).val
def Draw.M' (δ : Draw) (c : ℕ) : ℕ := (nth δ.2.2.1 c).val
def Draw.U (δ : Draw) (c : ℕ) : ℕ := (nth δ.2.2.2 c).val
def Draw.x (A : Mat) (δ : Draw) : Vec 6 Fq := Online.scaled A δ.1 (Online.maskSample A δ.masks) δ.2.2.2
/-- The bits `β` and trits `θ` write the draw `δ`, and the kept slots from 1,280 on write `R`. -/
structure Encodes (β θ : ℕ → Fq) (slot : ℕ → ℕ) (δ : Draw) (R : ℕ → Fq) : Prop where
  xi : ∀ c < 1280, ∀ j < 23, β (23 * slot c + j) = bitAt (nth δ.1 c).val j
  r : ∀ c < 1536, ∀ j < 23, β (23 * slot (1280 + c) + j) = bitAt (R c).val j
  m : ∀ c < 1280, ∀ j < 6, β (65090 + 6 * c + j) = bitAt (δ.M c / 9) j
  m' : ∀ c < 1536, β (72770 + c) = bitAt (δ.M' c / 9) 0
  u : ∀ c < 1536, ∀ i < 4, β (74306 + 4 * c + i) = bitAt (δ.U c) i
  s : ∀ c < 1280, θ (2 * c) = tritAt (δ.M c) 0 ∧ θ (2 * c + 1) = tritAt (δ.M c) 1
  s' : ∀ c < 1536, θ (2 * (1280 + c)) = tritAt (δ.M' c) 0 ∧ θ (2 * (1280 + c) + 1) = tritAt (δ.M' c) 1

theorem number_eq {β : ℕ → Fq} {i len V : ℕ} (hV : V < 2 ^ len) (h : ∀ j < len, β (i + j) = bitAt V j) :
    number β i len = V := by
  rw [number_bits (V := V) (s := 0) fun j hj => by simpa using h j hj, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hV]
theorem val_lt (x : Fq) : x.val < 2 ^ 23 := (ZMod.val_lt x).trans (by norm_num)
theorem app_sub (A : Mat) (v w : Vec 5 Fq) : A.app (v - w) = A.app v - A.app w := by
  funext c
  simp only [Mat.app, ringMul, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem cast_inj {a b : ℕ} (ha : a < q) (hb : b < q) (h : (a : Fq) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this

variable {A : Mat} {β θ : ℕ → Fq} {slot : ℕ → ℕ} {δ δ' : Draw} {R R' : ℕ → Fq}
theorem Encodes.xi_eq (e : Encodes β θ slot δ R) (c : Fin (5 * 256)) : number β (23 * slot c) 23 = δ.1 c := by
  rw [number_eq (val_lt _) (e.xi c c.2), nth_val, ZMod.natCast_zmod_val]
theorem Encodes.mask_eq (e : Encodes β θ slot δ R) : maskL β θ = modq δ.masks.1 := by
  funext c
  have hM : δ.M c = (δ.2.1 c).val := congrArg Fin.val (nth_val _ c)
  have := (δ.2.1 c).2
  have h9 := congrArg (Nat.cast : ℕ → Fq) (Nat.mod_add_div (δ.M c) 9)
  rw [maskL, small_trits (e.s c c.2).1 (e.s c c.2).2, number_eq (by omega) (e.m c c.2), const_eq]
  show _ = (((-288 + (δ.2.1 c).val : ℤ)) : Fq)
  rw [← hM]
  generalize δ.M c % 9 = a at *
  generalize δ.M c / 9 = b at *
  push_cast at h9 ⊢
  rw [nsmul_eq_mul]; push_cast
  linear_combination h9
theorem Encodes.mask'_eq (e : Encodes β θ slot δ R) (c : Fin (6 * 256)) :
    small θ (1280 + c) + 9 • β (72770 + c) - const 5 = (δ.masks.2 c : Fq) := by
  have hM : δ.M' c = (δ.2.2.1 c).val := congrArg Fin.val (nth_val _ c)
  have := (δ.2.2.1 c).2
  have h9 := congrArg (Nat.cast : ℕ → Fq) (Nat.mod_add_div (δ.M' c) 9)
  rw [small_trits (e.s' c c.2).1 (e.s' c c.2).2, e.m' c c.2, bitAt, show δ.M' c / 9 / 2 ^ 0 % 2 = δ.M' c / 9 by omega, const_eq]
  show _ = (((-9 + (δ.2.2.1 c).val : ℤ)) : Fq)
  rw [← hM]
  generalize δ.M' c % 9 = a at *
  generalize δ.M' c / 9 = b at *
  push_cast at h9 ⊢
  rw [nsmul_eq_mul]; push_cast
  linear_combination h9
theorem Encodes.x_eq (e : Encodes β θ slot δ R) : xL A β θ slot = δ.x A := by
  funext c
  have hy : (fun i : Fin (5 * 256) => number β (23 * slot i + 3) 20 - const 523776) =
      fun i => (((δ.1 i).val / 8 : ℕ) : Fq) - 523776 := funext fun i => by
    have := val_lt (δ.1 i)
    rw [number_bits (V := (δ.1 i).val) (s := 3) fun j hj => by rw [add_assoc, e.xi i i.2 _ (by omega), nth_val],
      show (δ.1 i).val / 2 ^ 3 % 2 ^ 20 = (δ.1 i).val / 8 by omega, const_eq]
    push_cast; rfl
  have hU : δ.U c = (δ.2.2.2 c).val := congrArg ZMod.val (nth_val _ c)
  rw [xL, hy, matAct_eq, app_sub, e.mask_eq, e.mask'_eq, number_eq (hU ▸ ZMod.val_lt (δ.2.2.2 c)) (e.u c c.2), hU, const_eq]
  have hh : Online.maskSample A δ.masks c = A.app (modq δ.masks.1) c - δ.masks.2 c := by
    show A.app (modq δ.masks.1) c + ((-δ.masks.2 c : ℤ) : Fq) = _
    push_cast; ring
  simp only [Draw.x, Online.scaled, hh, Pi.sub_apply, nsmul_eq_mul]
  push_cast; ring
theorem Encodes.d_eq (e : Encodes β θ slot δ R) {c : ℕ} (hc : c < 1536) : dL A β θ slot c = nth (δ.x A) c - R c := by
  rw [dL, e.x_eq, number_eq (val_lt (R c)) fun j hj => by rw [zero_add]; exact e.r c hc j hj, ZMod.natCast_zmod_val]
theorem Encodes.ready_eq (e : Encodes β θ slot δ R) : readyL A β θ slot = δ.ready A fun c => dL A β θ slot c := by
  have he : (fun c : Fin (6 * 256) => digit (dL A β θ slot c) (uL β · c) (bL β slot · c)) = fun k : Fin (6 * 256) =>
      (((Online.rounded (fun c => dL A β θ slot c) (δ.x A) δ.2.2.2 k + (dL A β θ slot k).val - 1).val + 1 : ℕ) : Fq) := by
    funext c
    have hU : δ.U c = (δ.2.2.2 c).val := congrArg ZMod.val (nth_val _ c)
    rw [digit_bits (R := R c) (U := δ.2.2.2 c) (u := (uL β · c)) (b := (bL β slot · c)) (fun i hi => hU ▸ e.u c c.2 i hi) (e.r c c.2), Online.rounded,
      show δ.x A c = dL A β θ slot c + R c by rw [e.d_eq c.2, nth_val, sub_add_cancel]]
  rw [readyL, funext e.xi_eq, e.mask_eq, e.x_eq, he]
  rfl
theorem digits_unique {M M' : ℕ} {θ : ℕ → Fq} {c : ℕ} (h : θ (2 * c) = tritAt M 0 ∧ θ (2 * c + 1) = tritAt M 1)
    (h' : θ (2 * c) = tritAt M' 0 ∧ θ (2 * c + 1) = tritAt M' 1) : M % 9 = M' % 9 :=
  cast_inj (by unfold q; omega) (by unfold q; omega) (sub_left_inj.1 ((small_trits h.1 h.2).symm.trans (small_trits h'.1 h'.2)))
theorem Encodes.unique (e : Encodes β θ slot δ R) (e' : Encodes β θ slot δ' R') : δ = δ' := by
  refine Prod.ext (funext fun c => (e.xi_eq c).symm.trans (e'.xi_eq c)) (Prod.ext (funext fun c => ?_)
    (Prod.ext (funext fun c => ?_) (funext fun c => ?_)))
  · have hM : δ.M c = (δ.2.1 c).val := congrArg Fin.val (nth_val _ c)
    have hM' : δ'.M c = (δ'.2.1 c).val := congrArg Fin.val (nth_val _ c)
    have := (δ.2.1 c).2; have := (δ'.2.1 c).2
    have h1 := digits_unique (e.s c c.2) (e'.s c c.2)
    have h2 := cast_inj (by unfold q; omega) (by unfold q; omega)
      ((number_eq (by omega) (e.m c c.2)).symm.trans (number_eq (by omega) (e'.m c c.2)))
    exact Fin.ext (by omega)
  · have hM : δ.M' c = (δ.2.2.1 c).val := congrArg Fin.val (nth_val _ c)
    have hM' : δ'.M' c = (δ'.2.2.1 c).val := congrArg Fin.val (nth_val _ c)
    have := (δ.2.2.1 c).2; have := (δ'.2.2.1 c).2
    have h1 := digits_unique (e.s' c c.2) (e'.s' c c.2)
    have h2 := cast_inj (by unfold q; omega) (by unfold q; omega) ((e.m' c c.2).symm.trans (e'.m' c c.2))
    exact Fin.ext (by omega)
  · have hU : δ.U c = (δ.2.2.2 c).val := congrArg ZMod.val (nth_val _ c)
    have hU' : δ'.U c = (δ'.2.2.2 c).val := congrArg ZMod.val (nth_val _ c)
    have := ZMod.val_lt (δ.2.2.2 c); have := ZMod.val_lt (δ'.2.2.2 c)
    have h2 := cast_inj (by unfold q; omega) (by unfold q; omega)
      ((number_eq (by omega) (e.u c c.2)).symm.trans (number_eq (by omega) (e'.u c c.2)))
    exact ZMod.val_injective _ (by omega)
theorem tritAt_add {a M i : ℕ} : tritAt (a + 9 * M) i = tritAt a i := by
  rw [tritAt, tritAt, show (a + 9 * M) % 9 = a % 9 by omega]

/-- True bits and trits, with kept slots below `q`, write some draw. -/
theorem exists_encodes (hβ : ∀ i < 80450, IsBit (β i)) (hθ : ∀ i < 5632, IsTrit (θ i))
    (hs : ∀ c < 2816, slot c < 2830 ∧ ¬ IsSquare (slotX β (slot c))) : ∃ δ R, Encodes β θ slot δ R := by
  have h1 (c : ℕ) (hc : c < 2816) : ∃ V : Fq, ∀ j < 23, β (23 * slot c + j) = bitAt V.val j := by
    obtain ⟨V, hV, e⟩ := exists_number (β := fun j => β (23 * slot c + j)) (len := 23) fun j hj =>
      hβ _ (by have := (hs c hc).1; omega)
    exact ⟨V, by rwa [ZMod.val_cast_of_lt ((slotX_iff hV e).1 (hs c hc).2)]⟩
  have h2 (c : Fin (5 * 256)) : ∃ M : Fin 576, (∀ j < 6, β (65090 + 6 * c + j) = bitAt (M.val / 9) j) ∧
      θ (2 * c) = tritAt M 0 ∧ θ (2 * c + 1) = tritAt M 1 := by
    have := c.2
    obtain ⟨W, hW, e⟩ := exists_number (β := fun j => β (65090 + 6 * c + j)) (len := 6) fun j hj => hβ _ (by omega)
    obtain ⟨a, ha, e0, e1⟩ := exists_digit (hθ (2 * c) (by omega)) (hθ (2 * c + 1) (by omega))
    exact ⟨⟨a + 9 * W, by omega⟩, by rwa [show (a + 9 * W) / 9 = W by omega], e0.trans tritAt_add.symm,
      e1.trans tritAt_add.symm⟩
  have h3 (c : Fin (6 * 256)) : ∃ M : Fin 18, β (72770 + c) = bitAt (M.val / 9) 0 ∧
      θ (2 * (1280 + c)) = tritAt M 0 ∧ θ (2 * (1280 + c) + 1) = tritAt M 1 := by
    have := c.2
    obtain ⟨W, hW, e⟩ := exists_number (β := fun j => β (72770 + c + j)) (len := 1) fun j hj => hβ _ (by omega)
    obtain ⟨a, ha, e0, e1⟩ := exists_digit (hθ (2 * (1280 + c)) (by omega)) (hθ (2 * (1280 + c) + 1) (by omega))
    exact ⟨⟨a + 9 * W, by omega⟩, by rw [show (a + 9 * W) / 9 = W by omega]; exact e 0 (by omega),
      e0.trans tritAt_add.symm, e1.trans tritAt_add.symm⟩
  have h4 (c : Fin (6 * 256)) : ∃ U : ZMod 16, ∀ i < 4, β (74306 + 4 * c + i) = bitAt U.val i := by
    have := c.2
    obtain ⟨W, hW, e⟩ := exists_number (β := fun j => β (74306 + 4 * c + j)) (len := 4) fun j hj => hβ _ (by omega)
    exact ⟨W, by rwa [ZMod.val_cast_of_lt hW]⟩
  choose! V hV using h1
  choose M hM using h2
  choose M' hM' using h3
  choose U hU using h4
  have eM (c : ℕ) (hc : c < 1280) : Draw.M (fun c => V c, M, M', U) c = M ⟨c, hc⟩ := congrArg Fin.val (nth_lt M hc)
  have eM' (c : ℕ) (hc : c < 1536) : Draw.M' (fun c => V c, M, M', U) c = M' ⟨c, hc⟩ := congrArg Fin.val (nth_lt M' hc)
  have eU (c : ℕ) (hc : c < 1536) : Draw.U (fun c => V c, M, M', U) c = (U ⟨c, hc⟩).val := congrArg ZMod.val (nth_lt U hc)
  refine ⟨(fun c => V c, M, M', U), fun c => V (1280 + c), fun c hc j hj => ?_, fun c hc => hV _ (by omega),
    fun c hc => eM c hc ▸ (hM ⟨c, hc⟩).1, fun c hc => eM' c hc ▸ (hM' ⟨c, hc⟩).1, fun c hc => eU c hc ▸ hU ⟨c, hc⟩,
    fun c hc => eM c hc ▸ (hM ⟨c, hc⟩).2, fun c hc => eM' c hc ▸ (hM' ⟨c, hc⟩).2⟩
  rw [hV c (by omega) j hj]
  exact congrArg (fun v : Fq => bitAt v.val j) (nth_fun (n := 5 * 256) V hc).symm
end Gyre.Circuit
