import LargeTables.Proof.Wire.Sums
import Common.Tools.RingRot

/-! # Points of responses and of numbers, from the points of a pass -/
noncomputable section
namespace LargeTables.Wire.Sums
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical
open MoulinTables (Name Row Short product gram)
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party}

/-! ## Turns -/
/-- The places t after each multiple of κ, at these multiples. -/
def pick (κ t : ℕ) (v : Vec 5 Fq) : Vec 5 Fq := fun i => if κ ∣ i.val then ∑ l : Fin (5 * 256) with l.val = i.val + t, v l else 0
theorem pick_add (κ t : ℕ) (v w : Vec 5 Fq) : pick κ t (v + w) = pick κ t v + pick κ t w := by
  funext i; simp only [pick, Pi.add_apply, sum_add_distrib]; split_ifs <;> simp
theorem pick_sum {ι : Type} (κ t : ℕ) (s : Finset ι) (v : ι → Vec 5 Fq) : pick κ t (∑ x ∈ s, v x) = ∑ x ∈ s, pick κ t (v x) := by
  funext i; simp only [pick, Finset.sum_apply]; split_ifs
  · exact sum_comm
  · simp
theorem pick_zero (κ : ℕ) (v : Vec 5 Fq) (i : Fin (5 * 256)) : pick κ 0 v i = if κ ∣ i.val then v i else 0 := by
  unfold pick; split_ifs
  · exact sum_eq_single_of_mem i (by simp) fun l h ne => (ne (Fin.ext (mem_filter.1 h).2)).elim
  · rfl
theorem val_pair (j : Fin 5) (e : Fin 256) : (finProdFinEquiv (j, e)).val = e.val + 256 * j.val := rfl
theorem fits {κ : ℕ} (hκ : κ ∣ 256) {e t : ℕ} (he : κ ∣ e) (lt : e < 256) (ht : t < κ) : e + t < 256 := by
  obtain ⟨a, rfl⟩ := he; obtain ⟨b, hb⟩ := hκ
  have : a < b := by by_contra h; have := Nat.mul_le_mul_left κ (not_lt.1 h); omega
  have := Nat.mul_le_mul_left κ (Nat.succ_le_of_lt this)
  rw [Nat.mul_succ] at this; omega
theorem pick_pair {κ : ℕ} (hκ : κ ∣ 256) (t : Fin 256) (ht : t.val < κ) (v : Vec 5 Fq) (j : Fin 5) (e : Fin 256) :
    pick κ t v (finProdFinEquiv (j, e)) = if κ ∣ e.val then v (finProdFinEquiv (j, e + t)) else 0 := by
  have d : κ ∣ (finProdFinEquiv (j, e)).val ↔ κ ∣ e.val := by rw [val_pair]; exact (Nat.dvd_add_left (hκ.mul_right _))
  unfold pick; simp only [d]; split_ifs with h
  · have := fits hκ h e.isLt ht
    have ev : (finProdFinEquiv (j, e + t)).val = (finProdFinEquiv (j, e)).val + t := by rw [val_pair, val_pair, Fin.val_add]; omega
    exact sum_eq_single_of_mem _ (by simp [ev]) fun l h ne => (ne (Fin.ext ((mem_filter.1 h).2.trans ev.symm))).elim
  · rfl
theorem dvd_sub {κ : ℕ} (hκ : κ ∣ 256) {k e : Fin 256} (he : κ ∣ e.val) : κ ∣ (k - e).val ↔ κ ∣ k.val := by
  rw [Fin.val_sub, Nat.dvd_mod_iff hκ, Nat.dvd_add_right (Nat.dvd_sub hκ he)]
theorem dvd_sub' {κ : ℕ} (hκ : κ ∣ 256) {k e : Fin 256} (hk : κ ∣ k.val) (h : κ ∣ (k - e).val) : κ ∣ e.val := by
  have := (dvd_sub hκ (k := k) h).2 hk
  rwa [sub_sub_cancel] at this
/-- A factor in the powers of X^κ commutes with picking. -/
theorem pick_scale {κ : ℕ} (hκ : κ ∣ 256) {t : ℕ} (ht : t < κ) (d : Fin 256 → ℤ) (hd : ∀ k : Fin 256, ¬ κ ∣ k.val → d k = 0) (w : Vec 5 Fq) :
    pick κ t (scale d w) = scale d (pick κ t w) := by
  have big : t < 256 := ht.trans_le (Nat.le_of_dvd (by norm_num) hκ)
  funext i
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  have P := pick_pair hκ ⟨t, big⟩ ht
  simp only at P
  rw [P]
  simp only [scale, ringMul, divNat_pair, modNat_pair, P]
  split_ifs with hk
  · rw [← Equiv.sum_comp (Equiv.addRight (⟨t, big⟩ : Fin 256))]
    refine sum_congr rfl fun e _ => ?_
    simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]
    by_cases he : κ ∣ e.val
    · have a := fits hκ he e.isLt ht; have b := fits hκ hk k.isLt ht
      have : e + ⟨t, big⟩ ≤ k + ⟨t, big⟩ ↔ e ≤ k := by rw [Fin.le_def, Fin.le_def, Fin.val_add, Fin.val_add]; simp only; omega
      simp only [this, if_pos he]
    · simp [he, hd _ fun h => he (dvd_sub' hκ hk h)]
  · refine (sum_eq_zero fun e _ => ?_).symm
    by_cases he : κ ∣ e.val
    · simp [hd _ fun h => hk ((dvd_sub hκ he).1 h)]
    · simp [he]
theorem part_off (c : Chal) (ς : Fin R.κz) (k : Fin 256) (h : ¬ R.κz ∣ k.val) : part (R := R) c ς k = 0 := if_neg h
/-- c s is the sum of its parts times the turns. -/
theorem scale_parts (hκ : R.κz ∣ 256) (c : Chal) (s : Vec 5 Fq) : ∑ ς : Fin R.κz, scale (part (R := R) c ς) (rot (ς.val : ZMod 512) s) = scale c s := by
  have pos : 0 < R.κz := Nat.pos_of_dvd_of_pos hκ (by norm_num)
  have le : R.κz ≤ 256 := Nat.le_of_dvd (by norm_num) hκ
  refine ext_ev fun j => ?_
  have e : elt (∑ ς : Fin R.κz, scale (part (R := R) c ς) (rot (ς.val : ZMod 512) s)) j =
      fun k => ∑ ς : Fin R.κz, elt (scale (part (R := R) c ς) (rot (ς.val : ZMod 512) s)) j k := funext fun k => Finset.sum_apply ..
  rw [e, ev_sum, ev_scale]
  simp only [ev_scale, ev_rot, ← mul_assoc, ← sum_mul]
  refine congrArg (· * ev (elt s j)) ?_
  have v (ς : Fin R.κz) : (ς.val : ZMod 512).val = ς.val := ZMod.val_cast_of_lt (by omega)
  simp only [v, ev, part, sum_mul, Int.cast_ite, Int.cast_sum, Int.cast_zero, apply_ite (AdjoinRoot.of _), map_zero, map_sum, ite_mul, zero_mul, sum_filter]
  have flat (i : Fin 256) (g : Fin 256 → Rg Fq) : (if R.κz ∣ i.val then ∑ a, g a else 0) = ∑ a, if R.κz ∣ i.val then g a else 0 := by
    split_ifs <;> simp
  simp only [flat]
  rw [sum_congr rfl fun ς _ => sum_comm, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  let ς : Fin R.κz := ⟨a.val % R.κz, Nat.mod_lt _ pos⟩
  let i : Fin 256 := ⟨a.val - a.val % R.κz, by omega⟩
  have ea : a.val = i.val + ς.val := (Nat.sub_add_cancel (Nat.mod_le _ _)).symm
  have uniq (ς' : Fin R.κz) (i' : Fin 256) (h : R.κz ∣ i'.val) (h' : a.val = i'.val + ς'.val) : ς' = ς ∧ i' = i := by
    have : a.val % R.κz = ς'.val := by rw [h', Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ς'.isLt]
    exact ⟨Fin.ext this.symm, Fin.ext (by simp only [i]; omega)⟩
  rw [sum_eq_single ς (fun ς' _ ne => sum_eq_zero fun i' _ => by split_ifs with h h' <;> first | rfl | exact (ne (uniq _ _ h h').1).elim) (by simp),
    sum_eq_single i (fun i' _ ne => by split_ifs with h h' <;> first | rfl | exact (ne (uniq _ _ h h').2).elim) (by simp),
    if_pos (Nat.dvd_sub_mod _), if_pos ea, mul_assoc, ← pow_add, ← ea]
theorem bundled_linear (j : p.Party) : ∃ (a : R.σ → Fq) (b : p.Party → Fq), ∀ v y, bundled (R := R) C' v y j =
    ∑ s, a s • ∑ ς with R.zslot ς = s, pick R.κz ς.val v + ∑ l ∈ C', b l • pick R.κz 0 (y l) := by
  obtain ⟨a, b, h⟩ := through_linear R.slotsQ univ C' (R.ptsQ.x j)
  refine ⟨a, b, fun v y => funext fun i => ?_⟩
  simp only [bundled, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pick_zero]
  split_ifs with d
  · rw [h]; simp only [bundle, pick, if_pos d]
  · simp [pick, d]
theorem bundled_pick (v : Vec 5 Fq) (y : p.Party → Vec 5 Fq) {j : p.Party} (hj : j ∈ C') : bundled (R := R) C' v y j = pick R.κz 0 (y j) :=
  funext fun i => by rw [bundled_mem v y hj, pick_zero]
theorem pick_pick (κ : ℕ) (v : Vec 5 Fq) : pick κ 0 (pick κ 0 v) = pick κ 0 v := funext fun i => by simp only [pick_zero]; split_ifs <;> rfl
/-- **The points of the response** are those of the bundles of μ + c s₁. -/
theorem response_eq (hκ : R.κz ∣ 256) (m : p.Party → Mine R) (a : Name) (c : Chal) (μ : Vec 5 Fq) (s : Vec 5 ℤ) (yμ : p.Party → Vec 5 Fq)
    (yt : Fin R.κz → p.Party → Vec 5 Fq) {j : p.Party} (h : ∀ l, l = j ∨ l ∈ C' → ((m l).attempt a).μ = bundled (R := R) C' μ yμ l ∧
      ∀ ς, (m l).key.turn ς = bundled (R := R) C' (modq (rot (ς.val : ZMod 512) s)) (yt ς) l) :
    (m j).response a c = bundled (R := R) C' (μ + modq (scale c s)) (fun l => (m l).response a c) j := by
  have pos : 0 < R.κz := Nat.pos_of_dvd_of_pos hκ (by norm_num)
  obtain ⟨α, β, e⟩ := bundled_linear (R := R) (C' := C') j
  have cast (d : Fin 256 → ℤ) : modq (scale d s) = scale d (modq s) := funext fun i => cast_scale d s i
  have turn (ς : Fin R.κz) : modq (rot (ς.val : ZMod 512) s) = rot (ς.val : ZMod 512) (modq s) := cast _
  have mine (l) (hl : l ∈ C') : pick R.κz 0 ((m l).response a c) = pick R.κz 0 (yμ l) + ∑ ς, scale (part (R := R) c ς) (pick R.κz 0 (yt ς l)) := by
    rw [Mine.response, (h l (.inr hl)).1, bundled_pick _ _ hl, pick_add, pick_pick, pick_sum]
    refine congrArg _ (sum_congr rfl fun ς _ => ?_)
    rw [(h l (.inr hl)).2, bundled_pick _ _ hl, pick_scale hκ pos _ (part_off c ς), pick_pick]
  have slot (t : Fin R.κz) : pick R.κz t.val (modq (scale c s)) = ∑ ς, scale (part (R := R) c ς) (pick R.κz t.val (modq (rot (ς.val : ZMod 512) s))) := by
    rw [cast, ← scale_parts (R := R) hκ, pick_sum]
    exact sum_congr rfl fun ς _ => by rw [pick_scale hκ t.isLt _ (part_off c ς), turn]
  rw [Mine.response, (h j (.inl rfl)).1, e, e, sum_congr rfl fun l hl => congrArg (β l • ·) (mine l hl)]
  simp only [(h j (.inl rfl)).2, e, scale_add, scale_sum, scale_smul, pick_add, slot, sum_add_distrib, smul_add, smul_sum]
  rw [add_add_add_comm]
  congr 2
  · rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  · exact sum_comm

/-! ## Numbers -/
/-- The value ϖ, from the lane and the value of the wire of ρ, the lanes and values of the wires of u, and the key. -/
def varpi (b : R.long.Lane) (rho : R.long.P) (at' : Fin 256 → R.short.Lane) (u : Fin 256 → R.short.P) (s : Pair) (c : Chal) : R.long.P :=
  R.long.lane b * rho + ∑ k, c k * R.long.lane (R.lane (at' k)) * R.up.map (u k) +
    gain * R.long.lane R.first * ∑ k, (mul c (conj c) k : ℤ) * (gram s k : R.long.P)
/-- **The point of a number** lies on the polynomial with the value z + ϖ. -/
theorem masked_eq (m : p.Party → Mine R) (a κ : Name) (c : Chal) (b : R.long.Lane) (at' : Places R) (z rho : R.long.P) (u : Fin 256 → R.short.P) (s : Pair)
    (yz yρ : p.Party → R.long.P) (yu : Fin 256 → p.Party → R.short.P) (yΓ : Fin 256 → p.Party → R.long.P) {j : p.Party}
    (h : ∀ l, l = j ∨ l ∈ C' → (m l).lane κ = b ∧ (m l).places a = some at' ∧ ((m l).kit κ).cover = R.long.fill {R.base} C' (fun _ => z) yz l ∧
      ((m l).kit κ).rho = R.long.fill {R.base} C' (fun _ => rho) yρ l ∧ (∀ k, ((m l).attempt a).u k = R.short.fill {R.base} C' (fun _ => u k) (yu k) l) ∧
      ∀ k, (m l).key.gram k = R.long.fill {R.base} C' (fun _ => gram s k) (yΓ k) l) :
    (m j).masked a κ c = R.long.fill {R.base} C' (fun _ => z + varpi b rho at'.u u s c) (fun l => (m l).masked a κ c) j := by
  let y (l : p.Party) : R.long.P := R.long.fill {R.base} C' (fun _ => z) yz l + R.long.lane b * R.long.fill {R.base} C' (fun _ => rho) yρ l +
    ∑ k, c k * R.long.lane (R.lane (at'.u k)) * R.up.map (R.short.fill {R.base} C' (fun _ => u k) (yu k) l) +
    gain * R.long.lane R.first * ∑ k, (mul c (conj c) k : ℤ) * R.long.fill {R.base} C' (fun _ => gram s k) (yΓ k) l
  have e (l) (hl : l = j ∨ l ∈ C') : (m l).masked a κ c = y l := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h l hl
    simp only [Mine.masked, h₁, h₂, h₃, h₄, h₅, h₆, Option.map_some, Option.getD_some, y]
  have sh : R.long.pts.Shares (R.long.slots.a R.base) Set.univ #C' y (z + varpi b rho at'.u u s c) :=
    ((((fill_one_shares _ _ _).add ((fill_one_shares _ _ _).const_mul _)).add (Points.Shares.sum univ fun k _ =>
      ((fill_one_shares _ (u k) (yu k)).map_add R.up.map R.up.point (R.up.slot _)).const_mul _)).add
      ((Points.Shares.sum univ fun k _ => (fill_one_shares _ _ (yΓ k)).const_mul _).const_mul _)).congr (fun _ _ => rfl) (by simp only [varpi, add_assoc])
  rw [e j (.inl rfl)]
  exact eq_fill_one sh (fun l hl => (e l (.inr hl)).symm) j
theorem cast_val {N M : ℕ} [NeZero N] (h : N = M) (a : ℤ) : (((a : ZMod N).val : ℕ) : ZMod M) = a := by subst h; simp
theorem cast_short {N M : ℕ} [NeZero N] (h : N = 2 ^ 17) (h' : M = 2 ^ 64) (a : ℤ) : (2 : ZMod M) ^ 47 * (((a : ZMod N).val : ℕ) : ZMod M) = 2 ^ 47 * a := by
  subst h h'
  have : ((2 ^ 47 * ((a : ZMod (2 ^ 17)).val : ℤ) : ℤ) : ZMod (2 ^ 64)) = (2 ^ 47 * a : ℤ) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.val_intCast, ← mul_sub]
    exact mul_dvd_mul_left (2 ^ 47 : ℤ) (Int.dvd_self_sub_emod (x := a) (m := 2 ^ 17))
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using this
theorem tr_varpi_cast (hR : R.Ok) {b : R.long.Lane} {rho : R.long.P} {at' : Fin 256 → R.short.Lane} {u : Fin 256 → R.short.P} {s x : Pair} {ρ : Long}
    (hu : ∀ k, R.short.out (u k) (at' k) = product x s k) (hρ : R.long.out rho b = ρ.val) (c : Chal) : R.long.tr (varpi b rho at' u s c) =
      ((ρ.val + (2 ^ 47 * ∑ i, c i * product x s i + gain * ∑ i, mul c (conj c) i * gram s i) : ℤ) : ZMod R.long.N) := by
  have one (k) : R.long.tr (c k * R.long.lane (R.lane (at' k)) * R.up.map (u k)) = 2 ^ 47 * (c k * product x s k) := by
    rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, tr_lane, hR.up, hu, cast_short hR.sizes.1 hR.sizes.2, zsmul_eq_mul]; ring
  have two : R.long.tr (gain * R.long.lane R.first * ∑ k, (mul c (conj c) k : ℤ) * (gram s k : R.long.P)) = gain * ∑ i, mul c (conj c) i * gram s i := by
    rw [mul_assoc, ← nsmul_eq_mul, map_nsmul, tr_lane, nsmul_eq_mul]
    exact congrArg _ (by simpa only [Int.cast_sum, Int.cast_mul] using out_intCast (k := R.long) (∑ i, mul c (conj c) i * gram s i) R.first)
  rw [varpi, map_add, map_add, map_sum, tr_lane, hρ, two]
  simp only [one, ← mul_sum]
  push_cast; ring
/-- **The trace of ϖ is T'(c) + ρ.** -/
theorem tr_varpi (hR : R.Ok) {b : R.long.Lane} {rho : R.long.P} {at' : Fin 256 → R.short.Lane} {u : Fin 256 → R.short.P} {s x : Pair} {ρ : Long}
    (hu : ∀ k, R.short.out (u k) (at' k) = product x s k) (hρ : R.long.out rho b = ρ.val) (c : Chal) :
    ((R.long.tr (varpi b rho at' u s c)).val : Long) = statistic s x c + ρ := by
  rw [tr_varpi_cast hR hu hρ, cast_val hR.sizes.2, statistic, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_comm]

/-! ## Shares of Commit -/
theorem cast_sum {N M : ℕ} [NeZero N] (h : N = M) {ι : Type} (O : Finset ι) (a : ι → ZMod N) :
    ∑ j ∈ O, (((a j).val : ℕ) : ZMod M) = (((∑ j ∈ O, a j).val : ℕ) : ZMod M) := by subst h; simp
/-- The shares of a panel above f' sum to k times the value. -/
theorem sum_shares (hR : R.Ok) (hf : #C' = p.f) {O : Finset p.Party} (hO : p.f + Fintype.card R.σ ≤ #O) (k : ℕ) (at' : Place R) (m : R.σ → R.short.P)
    (y : p.Party → R.short.P) {x : ℤ} (hx : R.short.out (m at'.1) at'.2 = x) : ∑ j ∈ O, share O j k at' (R.short.fill univ C' m y j) = k * x := by
  have card : 0 < Fintype.card R.σ := Fintype.card_pos_iff.2 ⟨R.base⟩
  simp only [share]
  rw [cast_sum hR.sizes.1, out_shares (fill_shares m y (mem_univ at'.1)) (by rw [card_univ]; omega), ← nsmul_eq_mul, map_nsmul, Pi.smul_apply, hx, nsmul_eq_mul]
  simpa only [Int.cast_mul, Int.cast_natCast] using cast_val hR.sizes.1 (k * x)
theorem sum_honest_shares (hR : R.Ok) (hC : C ⊆ C') (hf : #C' = p.f) {O : Finset p.Party} (hO : p.f + Fintype.card R.σ ≤ #O) (k : ℕ) (at' : Place R)
    (m : R.σ → R.short.P) (y : p.Party → R.short.P) {x : ℤ} (hx : R.short.out (m at'.1) at'.2 = x) :
    ∑ j ∈ O \ C, share O j k at' (R.short.fill univ C' m y j) = k * x + -∑ j ∈ O ∩ C, share O j k at' (y j) := by
  have e : ∑ j ∈ O ∩ C, share O j k at' (y j) = ∑ j ∈ O ∩ C, share O j k at' (R.short.fill univ C' m y j) :=
    sum_congr rfl fun j hj => by rw [fill_mem m y (hC (mem_inter.1 hj).2)]
  rw [← sum_shares hR hf hO k at' m y hx, e, ← sum_inter_add_sum_sdiff O C fun j => share O j k at' (R.short.fill univ C' m y j)]
  ring
/-- **The split of a right attempt has its sums,** if the attempt was drawn by its first pass. -/
theorem split_sums (hp : p.Ok) (hR : R.Ok) (hC : C ⊆ C') (hf : #C' = p.f) {y : Named R} {seen : Set MoulinTables.Item} {a : Name} (hy : y.item = .attempt a)
    (right : y.Right) (ha : .attempt a ∈ seen) : ∃ s, Named.split C C' (y, seen) = some s ∧ s.Sums C a ∧ s.move₁ = 0 ∧ s.move₂ = 0 := by
  cases y with
  | attempt a' at' x₁ x₂ u y =>
    obtain rfl : a' = a := by simpa [Named.item] using hy
    refine ⟨_, rfl, fun X => ⟨fun i => ?_, fun i => ?_⟩, rfl, rfl⟩
    · refine sum_honest_shares hR hC hf (by rw [(hp.panels a').1]; exact hR.above _ (by simp)) _ _ _ _ ?_
      simpa [ha] using (right 0 fun b => if .attempt b ∈ seen then X b else 0).1 i
    · refine (sum_honest_shares hR hC hf (by rw [(hp.panels a').2]; exact hR.above _ (by simp)) _ _ _ _ (x := 2 * (X a').2 i) ?_).trans (by push_cast; ring)
      simpa [ha] using (right 0 fun b => if .attempt b ∈ seen then X b else 0).2.1 i
  | kit => simp [Named.item] at hy
  | coin => simp [Named.item] at hy

end LargeTables.Wire.Sums
