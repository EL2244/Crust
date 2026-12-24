import Aggregate.Unregistered.Proof.Inner.PinDefn
import Aggregate.Unregistered.Proof.Key.LgAll
open Aggregate.Circuit.Unregistered Aggregate.Iop.Inner.FrontProof Aggregate.Iop.Inner.Tables

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables Aggregate.Iop.Inner.Prog Aggregate.Iop.Inner.Step
open Aggregate.Iop.Inner.Tables.Tabs (ch oX pkX slX shX)

attribute [local irreducible] lgN lgK

namespace Tabs
variable {T : Tabs} {K : Type} [Field K] [Algebra (ZMod 2) K]
  {β : Module.Basis (Fin 64) (ZMod 2) K} {s : ℕ} {t : Items K} {b : Tab K}
  {π : Fin 2}

theorem basic : Basic (T.rm β s) t b π (T.sem β s t b π) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem clear_at {M : Rm K} (hM : M.Ok) {i w : ℕ} (hi : i < M.n + 1 + M.nItems)
    (hw : w < M.itemLen i) : M.clearWord t π (M.clearAt i + w) = M.itemWord t π i w := by
  have h := hM.places.1 i hi
  unfold Rm.clearWord
  rw [sum_eq_single i, if_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hw _⟩,
    Nat.add_sub_cancel_left, List.sum_eq_zero, add_zero]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := h.2.2 x hx
    exact if_neg (by omega)
  · intro i' hi' hne
    refine if_neg fun c => ?_
    rcases lt_or_gt_of_ne hne with o | o
    · have := h.2.1 i' o; omega
    · have := (hM.places.1 i' (mem_range.1 hi')).2.1 i o; omega
  · exact fun c => absurd (mem_range.2 hi) c

theorem half_item (hM : (T.rm β s).Ok) {i c : ℕ} (hi : i < nItems T.n T.nq)
    (hc : c / 2 < itemLen T.n T.nq i) : half (T.rm β s) t π (2 * T.place (T.n + 1 + i) + c) =
      (limb β (t π i (c / 2)) (c % 2) : F π) := by
  have hn : ¬ T.n + 1 + i ≤ T.n := by omega
  have := clear_at (t := t) (π := π) hM (i := T.n + 1 + i) (w := c / 2)
    (Nat.add_lt_add_left hi _) (by simpa [Rm.itemLen, rm, hn] using hc)
  unfold half
  rw [show (2 * T.place (T.n + 1 + i) + c) / 2 = (T.rm β s).clearAt (T.n + 1 + i) + c / 2 by
    change _ = T.place _ + _; omega, this, show (2 * T.place (T.n + 1 + i) + c) % 2 = c % 2 by omega]
  simp [Rm.itemWord, rm, hn]

theorem half_bit (hM : (T.rm β s).Ok) (h1 : β 0 = 1) {k c : ℕ} (hk : k ≤ T.n) (hc : c < 9) :
    half (T.rm β s) t π (2 * T.place (T.n - k) + c) = if c = 0 then bitR (F π) s k else 0 := by
  have hn : T.n - k ≤ T.n := Nat.sub_le _ _
  have := clear_at (t := t) (π := π) hM (i := T.n - k) (w := c / 2)
    (show T.n - k < T.n + 1 + nItems T.n T.nq by omega) (by simp [Rm.itemLen, rm, hn]; omega)
  have w1 : wordNat β (1 : K) = 1 := by
    rw [show (1 : K) = wordOf β 1 by
      rw [wordOf, sum_eq_single 0 (fun z _ hz => if_neg (by
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero]; exact fun e => hz (Fin.ext e))) (by simp)]
      simp [h1], wordNat_wordOf]
    norm_num
  unfold half
  rw [show (2 * T.place (T.n - k) + c) / 2 = (T.rm β s).clearAt (T.n - k) + c / 2 by
    change _ = T.place _ + _; omega, this, show (2 * T.place (T.n - k) + c) % 2 = c % 2 by omega]
  simp only [Rm.itemWord, rm, hn, if_true, show T.n - (T.n - k) = k by omega, bitR]
  cases s.testBit k
  · simp [FrontProof.limb_zero]
  · interval_cases c <;> simp [limb, w1, wordNat_zero]

theorem d_rd (hM : (T.rm β s).Ok) {i : ℕ} (hi : i < nItems T.n T.nq) :
    den (Tables.val (T.sem β s t b π)) (T.rd i) = readF β π (t π i) := by
  have h5 : 5 ≤ itemLen T.n T.nq i := by unfold itemLen np; split_ifs <;> omega
  rw [rd, den_v]
  exact sum_congr rfl fun u hu => by
    rw [one_mul, half_item hM hi (by have := mem_range.1 hu; omega)]

theorem d_ch (i : ℕ) : den (Tables.val (T.sem β s t b π)) (ch i) = chalF β π (t π i) := den_v _ _ _ _
theorem d_w : den (Tables.val (T.sem β s t b π)) (ch 0) = (valsA β T.n π t).wR := d_ch _
theorem d_r : den (Tables.val (T.sem β s t b π)) T.rX = (valsA β T.n π t).r := d_ch _
theorem d_phi : den (Tables.val (T.sem β s t b π)) T.phiX = (valsA β T.n π t).phi := d_ch _
theorem d_mu : den (Tables.val (T.sem β s t b π)) T.muX = (valsB β T.n T.nq π t).mu := d_ch _
theorem d_tf {k : ℕ} (h : k < T.n) : den (Tables.val (T.sem β s t b π)) (T.tfX k) = (valsA β T.n π t).tf k := (d_ch _).trans (if_pos h).symm
theorem d_xs {k : ℕ} (h : k < T.n) : den (Tables.val (T.sem β s t b π)) (T.xsX k) = (valsA β T.n π t).xs k := (d_ch _).trans (if_pos h).symm
theorem d_y {k : ℕ} (h : k < T.n + 6) : den (Tables.val (T.sem β s t b π)) (T.yX k) = (valsB β T.n T.nq π t).y k := (d_ch _).trans (if_pos h).symm
theorem d_d (hM : (T.rm β s).Ok) {k j : ℕ} (h : k < T.n) (hj : j < 3) : den (Tables.val (T.sem β s t b π)) (T.dX k j) = (valsA β T.n π t).d k j :=
  (d_rd hM (by unfold nItems; omega)).trans (if_pos ⟨h, hj⟩).symm
theorem d_mq (hM : (T.rm β s).Ok) {u : ℕ} (h : u < 256) : den (Tables.val (T.sem β s t b π)) (T.mqX u) = (valsA β T.n π t).mq u :=
  (d_rd hM (by unfold nItems; omega)).trans (if_pos h).symm
theorem d_v (hM : (T.rm β s).Ok) {i : ℕ} (h : i < 11) : den (Tables.val (T.sem β s t b π)) (T.vX i) = (valsA β T.n π t).v i :=
  (d_rd hM (by unfold nItems; omega)).trans (if_pos h).symm
theorem d_m (hM : (T.rm β s).Ok) {k j : ℕ} (h : k < T.n + 6) (hj : j < 2) : den (Tables.val (T.sem β s t b π)) (T.mX k j) = (valsB β T.n T.nq π t).m k j :=
  (d_rd hM (by unfold nItems; omega)).trans (if_pos ⟨h, hj⟩).symm
theorem d_f (hM : (T.rm β s).Ok) : den (Tables.val (T.sem β s t b π)) T.fX = (valsB β T.n T.nq π t).f := d_rd hM (by unfold nItems; omega)
theorem d_u (hM : (T.rm β s).Ok) : den (Tables.val (T.sem β s t b π)) T.uX = (valsB β T.n T.nq π t).u := d_rd hM (by unfold nItems; omega)

theorem d_lf (hM : (T.rm β s).Ok) {q c : ℕ} (hq : q < T.nq) (hc : c < 132 + np T.n) :
    den (Tables.val (T.sem β s t b π)) (T.lf q c) = (valsB β T.n T.nq π t).leaf q c := by
  rw [lf, den_v]
  exact (half_item hM (by unfold nItems; omega) (by
    unfold np at hc; unfold itemLen np; split_ifs <;> omega)).trans (if_pos hq).symm

theorem d_bL (hM : (T.rm β s).Ok) (h1 : β 0 = 1) {k : ℕ} (hk : k ≤ T.n) : den (Tables.val (T.sem β s t b π)) (T.bL k) = bitR (F π) s k := by
  rw [bL, den_v]
  exact half_bit hM h1 hk (c := 0) (by norm_num)

theorem d_bS (hM : (T.rm β s).Ok) (h1 : β 0 = 1) {k : ℕ} (hk : k ≤ T.n) : den (Tables.val (T.sem β s t b π)) (T.bS k) = bitR (F π) s k := by
  rw [bS, den_v]
  refine (sum_congr rfl fun u hu => by rw [one_mul, half_bit hM h1 hk (mem_range.1 hu)]).trans ?_
  simp [sum_range_succ]

theorem d_o (k : ℕ) : den (Tables.val (T.sem β s t b π)) (oX k) = (valsA β T.n π t).o k := congrArg (· ^ (7 + k)) d_w

theorem d_oa (k : ℕ) : den (Tables.val (T.sem β s t b π)) (T.oaX k) = (valsA β T.n π t).oa k := by
  unfold oaX ValsA.oa
  split_ifs <;> simp only [den, d_o, d_r]

theorem d_ob (k : ℕ) : den (Tables.val (T.sem β s t b π)) (T.obX k) = (valsA β T.n π t).ob k := by
  unfold obX ValsA.ob
  split_ifs <;> simp only [den, d_o, d_r, Int.cast_zero]

theorem d_et (hn : 0 < T.n) : den (Tables.val (T.sem β s t b π)) T.etX = (valsA β T.n π t).et T.n (onF π) := by
  have e : ((if π = 0 then 1 else 0 : ℕ) : F π) = onF π := by fin_cases π <;> simp [onF]
  rw [etX, den, den_two, e, den_v, ValsA.et, ← prod_range_reflect]
  change _ * ∏ u ∈ range (T.n - 1 + 1), _ = _
  rw [Nat.sub_add_cancel hn]

theorem d_pk (i : ℕ) : den (Tables.val (T.sem β s t b π)) (pkX i) = ∏ u ∈ range i, eS (valsA β T.n π t).xs s (T.n - 1 - u) := by
  unfold pkX
  split_ifs with c
  · simp [c, den]
  · exact den_v _ _ _ _

theorem d_sw : den (Tables.val (T.sem β s t b π)) (v 21 0 0) = (valsA β T.n π t).sw1 T.n ∧ den (Tables.val (T.sem β s t b π)) (v 21 1 0) = (valsA β T.n π t).sw2 T.n :=
  ⟨den_v _ _ _ _, den_v _ _ _ _⟩

theorem d_sl {i : ℕ} (h : i < 5) : den (Tables.val (T.sem β s t b π)) (slX i) = (valsA β T.n π t).sl T.n i := by
  interval_cases i <;> simp [slX, den, d_sw.1, d_sw.2, ValsA.sl, Decode.RX, -den_v]

theorem d_sh {i : ℕ} (h : i < 5) : den (Tables.val (T.sem β s t b π)) (shX i) = (valsA β T.n π t).sh T.n i := by
  unfold shX ValsA.sh
  split_ifs
  · exact d_sw.2
  · rw [den, den_nat, d_sl h, Nat.cast_ofNat]

theorem d_i32 : den (Tables.val (T.sem β s t b π)) (two 261888 258048) = (((prime π - 1) / 32 : ℕ) : F π) := by
  rw [den_two]
  fin_cases π <;> rfl

theorem d_ws (hM : (T.rm β s).Ok) (hn : 0 < T.n) {m : ℕ} (h : m < 19) :
    den (Tables.val (T.sem β s t b π)) (T.wsX m) = (withKeys (valsA β T.n π t) (aVal (T.rm β s) b π (valsA β T.n π t).r)).ws T.n (onF π) (inv32 π) m := by
  have hi : ∀ p, (withKeys (valsA β T.n π t) (aVal (T.rm β s) b π (valsA β T.n π t).r)).v (11 + p) = den (Tables.val (T.sem β s t b π)) (v 27 p 0) := fun p => by
    rw [den_v]
    exact (if_neg (by omega)).trans (congrArg _ (Nat.add_sub_cancel_left ..))
  have lo : ∀ i < 11, (withKeys (valsA β T.n π t) (aVal (T.rm β s) b π (valsA β T.n π t).r)).v i = den (Tables.val (T.sem β s t b π)) (T.vX i) := fun i h =>
    (if_pos h).trans (d_v hM h).symm
  unfold wsX ValsA.ws
  split_ifs
  · rw [den, den, den, d_et hn, hi, lo _ (by omega), d_sl (by omega)]; rfl
  · rw [den, d_et hn, hi 5]; rfl
  · exact (lo _ (by omega)).symm
  · rw [den, den, den, den, den, d_et hn, d_w, d_i32, inv32]; rfl
  · rw [den, den, den, d_et hn, d_w]; rfl
  · rw [den, den, den, den, d_et hn, hi, lo _ (by omega), d_sh (by omega), den_nat, Nat.cast_ofNat]; rfl

theorem d_px : den (Tables.val (T.sem β s t b π)) (prodX T.xsX T.n) = ∏ k ∈ range T.n, (valsA β T.n π t).xs k := by
  rw [den_prodX]
  exact prod_congr rfl fun k hk => d_xs (mem_range.1 hk)

theorem eq_tabs (he : T.n = 2 * (T.n / 2)) (j : ℕ) :
    (den (Tables.val (T.sem β s t b π)) (.mul (v 9 5 (j / 2 ^ (T.n / 2))) (v 9 4 (j % 2 ^ (T.n / 2)))) = eqZ T.n (valsA β T.n π t).xs j) ∧
    den (Tables.val (T.sem β s t b π)) (.mul (v 9 3 (j / 2 ^ (T.n / 2))) (v 9 2 (j % 2 ^ (T.n / 2)))) = eqZ T.n (valsB β T.n T.nq π t).y j := by
  have e := fun p : ℕ → F π => eqZ_split (T.n / 2) (T.n / 2) p j
  rw [← two_mul, ← he] at e
  rw [e, e, den, den, den_v, den_v, den_v, den_v]
  exact ⟨rfl, rfl⟩

theorem sound8 (hM : (T.rm β s).Ok) {i j : ℕ} (h : T.valid 8 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 8 i j) = den (Tables.val (T.sem β s t b π)) (v 8 i j) := by
  obtain ⟨h2, h3, rfl⟩ := of_decide_eq_true h
  refine Eq.trans ?_ (d_ch i).symm
  simp only [defn, den, den_v, den_nat, sem, chalF, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have := mem_range.1 hu
  rw [add_assoc (2 * T.place (T.n + 1 + i)), half_item hM h2 (c := 2 * u) (by omega),
    half_item hM h2 (c := 1 + 2 * u) (by omega),
    show 2 * u / 2 = u by omega, show 2 * u % 2 = 0 by omega, show (1 + 2 * u) / 2 = u by omega,
    show (1 + 2 * u) % 2 = 1 by omega]
  push_cast
  ring

theorem sound9 {i j : ℕ} (h : T.valid 9 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 9 i j) = den (Tables.val (T.sem β s t b π)) (v 9 i j) := by
  have h6 : i < 6 := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 9 i j).symm
  simp only [defn, den_prodX, sem, eqZ]
  refine prod_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  have : den (Tables.val (T.sem β s t b π)) (T.coX i k) = if i < 4 then (valsB β T.n T.nq π t).y (T.off i + k) else (valsA β T.n π t).xs (T.off i + k) := by
    unfold coX
    unfold len at hk'
    split_ifs with c
    · exact d_y (by unfold off; split_ifs at hk' ⊢ <;> omega)
    · exact d_xs (by unfold off; split_ifs at hk' ⊢ <;> omega)
  split_ifs at this ⊢ <;> simp only [den, this, Int.cast_one]

theorem sound10 (he : T.n = 2 * (T.n / 2)) {i j : ℕ} (h : T.valid 10 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 10 i j) = den (Tables.val (T.sem β s t b π)) (v 10 i j) := by
  obtain rfl := of_decide_eq_true h
  refine (eq_tabs he i).1.trans (Eq.trans ?_ (den_v _ 10 i 0).symm)
  exact (mul_one _).symm

theorem sound12 {i j : ℕ} (h : T.valid 12 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 12 i j) = den (Tables.val (T.sem β s t b π)) (v 12 i j) := by
  obtain ⟨h2, rfl⟩ := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 12 i 0).symm
  change _ = (valsA β T.n π t).wc i
  rw [ValsA.wc, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [defn]
  split_ifs <;> simp only [den_sumX, den, d_phi, d_oa, d_ob]

theorem sound13 (hM : (T.rm β s).Ok) {i j : ℕ} (h : T.valid 13 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 13 i j) = den (Tables.val (T.sem β s t b π)) (v 13 i j) := by
  obtain ⟨h2, h3⟩ := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 13 i j).symm
  change den (Tables.val (T.sem β s t b π)) (sumX (fun c => .mul (v 12 (37 + c) 0) (T.lf i (4 * c + j))) 32) +
    den (Tables.val (T.sem β s t b π)) T.muX * den (Tables.val (T.sem β s t b π)) (if i = 0 then .num 0 else v 13 (i - 1) j) = acc (valsA β T.n π t) (valsB β T.n T.nq π t) j (i + 1)
  have e : den (Tables.val (T.sem β s t b π)) (if i = 0 then .num 0 else v 13 (i - 1) j) = acc (valsA β T.n π t) (valsB β T.n T.nq π t) j i := by
    cases i with
    | zero => exact Int.cast_zero
    | succ i => rw [if_neg (Nat.succ_ne_zero i)]; exact den_v _ 13 i j
  rw [e, den_sumX, d_mu, acc, sum_congr rfl fun c hc => by
    rw [den, den_v, d_lf hM h2 (by have := mem_range.1 hc; omega)]]
  rfl

theorem sound14 (hM : (T.rm β s).Ok) {i j : ℕ} (h : T.valid 14 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 14 i j) = den (Tables.val (T.sem β s t b π)) (v 14 i j) := by
  obtain ⟨h2, h3⟩ := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 14 i j).symm
  simp only [defn, den_sumX, den, den_v, sem, ValsB.powers, if_pos h2]
  refine sum_congr rfl fun u hu => congrArg _ ?_
  split_ifs
  · exact Int.cast_one
  · have := mem_range.1 hu
    have hp : 0 < 2 ^ (T.n / 2) := by positivity
    refine d_lf hM h3 ?_
    unfold len at this
    unfold first np
    split_ifs at this ⊢ <;> omega

theorem sound16 (hM : (T.rm β s).Ok) (h1 : β 0 = 1) {i j : ℕ} (h : T.valid 16 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 16 i j) = den (Tables.val (T.sem β s t b π)) (v 16 i j) := by
  obtain ⟨h2, h3, rfl⟩ := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 16 i 0).symm
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  change _ = ∏ u ∈ range (i + 1), eS (valsA β T.n π t).xs s (T.n - 1 - u)
  simp only [defn, den, d_pk, eX, Nat.add_sub_cancel, prod_range_succ, den_nat]
  rw [d_xs (by omega), d_bS hM h1 (by omega), d_bL hM h1 (by omega), eS, Int.cast_one,
    Nat.cast_ofNat]

theorem sound17 {i j : ℕ} (h : T.valid 17 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 17 i j) = den (Tables.val (T.sem β s t b π)) (v 17 i j) := by
  obtain ⟨h2, rfl⟩ := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 17 i 0).symm
  simp only [defn, den, sem, prod_range_succ, d_r]
  rw [d_y (by omega), Int.cast_one]
  congr 1
  cases i with
  | zero => simp [den]
  | succ i => rw [if_neg (by omega), den_v]; rfl

theorem sound18 {i j : ℕ} (h : T.valid 18 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 18 i j) = den (Tables.val (T.sem β s t b π)) (v 18 i j) := by
  obtain rfl := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 18 i 0).symm
  simp only [defn, den, sem, prod_range_succ, d_r, Int.cast_one]
  congr 1
  cases i with
  | zero => simp [den]
  | succ i => rw [if_neg (by omega), den_v]; rfl

theorem sound22 {i j : ℕ} (h : T.valid 22 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 22 i j) = den (Tables.val (T.sem β s t b π)) (v 22 i j) := by
  obtain rfl := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 22 i 0).symm
  simp only [defn, den_sumX, den, den_v]
  rfl

theorem sound19 {i j : ℕ} (h : T.valid 19 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 19 i j) = den (Tables.val (T.sem β s t b π)) (v 19 i j) := by
  obtain ⟨h2, rfl⟩ := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 19 i 0).symm
  simp only [defn, den, ekX, den_nat, sem, prod_range_succ]
  rw [d_xs (by omega), d_tf (by omega), Int.cast_one, Nat.cast_ofNat]
  congr 1
  cases i with
  | zero => simp [den]
  | succ i => rw [if_neg (by omega), den_v]; rfl

theorem sound21 {i j : ℕ} (h : T.valid 21 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 21 i j) = den (Tables.val (T.sem β s t b π)) (v 21 i j) := by
  obtain rfl := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 21 i 0).symm
  simp only [defn, sem]
  split_ifs <;> simp only [den_sumX, den, d_o, den_v] <;> rfl

theorem sem23 (i j : ℕ) : T.sem β s t b π 23 i j = lgN π (valsA β T.n π t).r i j := (rfl)

theorem sem0 (i j : ℕ) : T.sem β s t b π 0 i j = (T.rm β s).value b π i := (rfl)

theorem sound23 (i j : ℕ) :
    den (Tables.val (T.sem β s t b π)) (T.defn 23 i j) = den (Tables.val (T.sem β s t b π)) (v 23 i j) := by
  rw [den_v, sem23]
  cases i with
  | zero => exact (den_two _ 8347681 0).trans (by rw [lgN])
  | succ i =>
    have hz := den_two (π := π) (Tables.val (T.sem β s t b π)) (lgK i (j / 2)) 0
    change den (Tables.val (T.sem β s t b π)) (if j % 2 = 0 then .add (v 23 i (j / 2)) (.mul (two (lgK i (j / 2)) 0)
      (.mul (.pow T.rX (2 ^ (7 - i))) (v 23 i (j / 2)))) else .sub (.mul (nat 2) (v 23 i (j / 2))) (v 23 (i + 1) (j - 1))) = _
    generalize two (lgK i (j / 2)) 0 = z at hz ⊢
    by_cases c : j % 2 = 0
    · rw [if_pos c, lgN_even π _ i c, den, den, den, den, hz, den_v, d_r, sem23]
    · rw [if_neg c, lgN_odd π _ i c, den, den, den_nat, den_v, den_v, sem23, sem23, Nat.cast_ofNat]

theorem t1_sum (c : ℕ) : den (Tables.val (T.sem β s t b π)) (sumX (fun u => .mul (.num (-8192)) (.mul (.pow T.rX u) (v 0 (u + c) 0))) 256) =
    -2 ^ 13 * ∑ u ∈ range 256, (valsA β T.n π t).r ^ u * (T.rm β s).value b π (u + c) := by
  simp only [den_sumX, den, den_v, d_r, mul_sum, sem0]
  exact sum_congr rfl fun u _ => congrArg₂ (· * ·) (by norm_num) rfl

theorem sound27 {i j : ℕ} (h : T.valid 27 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 27 i j) = den (Tables.val (T.sem β s t b π)) (v 27 i j) := by
  obtain rfl := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 27 i 0).symm
  change _ = aVal (T.rm β s) b π (valsA β T.n π t).r i
  simp only [defn, aVal]
  split_ifs
  · simp only [den_sumX, den, den_v, sem23, sem0]
  · exact t1_sum _

theorem d_index {i : ℕ} : den (Tables.val (T.sem β s t b π)) (belowX i) = (indexRun (valsB β T.n T.nq π t).y (valsA β T.n π t).xs s i).1 ∧
    den (Tables.val (T.sem β s t b π)) (allX i) = (indexRun (valsB β T.n T.nq π t).y (valsA β T.n π t).xs s i).2 := by
  cases i with
  | zero => exact ⟨Int.cast_zero, Int.cast_one⟩
  | succ i => exact ⟨den_v _ 28 i 0, den_v _ 29 i 0⟩

theorem sound28 (hM : (T.rm β s).Ok) (h1 : β 0 = 1) {i j : ℕ} (h : T.valid 28 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 28 i j) = den (Tables.val (T.sem β s t b π)) (v 28 i j) := by
  obtain ⟨h2, rfl⟩ := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 28 i 0).symm
  change _ = (indexRun (valsB β T.n T.nq π t).y (valsA β T.n π t).xs s (i + 1)).1
  simp only [defn, den, f0X, f1X, d_index.1, d_index.2, d_xs h2, d_y (show i < T.n + 6 by omega),
    d_bL hM h1 h2.le, indexRun, bitR, Int.cast_one]
  split_ifs <;> ring

theorem sound29 {i j : ℕ} (h : T.valid 29 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 29 i j) = den (Tables.val (T.sem β s t b π)) (v 29 i j) := by
  obtain ⟨h2, rfl⟩ := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 29 i 0).symm
  change _ = (indexRun (valsB β T.n T.nq π t).y (valsA β T.n π t).xs s (i + 1)).2
  simp only [defn, den, f0X, f1X, d_index.2, d_xs h2, d_y (show i < T.n + 6 by omega), indexRun, Int.cast_one]

theorem sound24 (hM : (T.rm β s).Ok) (hn : 0 < T.n) {i j : ℕ} (h : T.valid 24 i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn 24 i j) = den (Tables.val (T.sem β s t b π)) (v 24 i j) := by
  obtain ⟨h2, rfl⟩ := of_decide_eq_true h
  refine Eq.trans ?_ (den_v _ 24 i 0).symm
  simp only [defn, den, den_sumX, den_v, ghX, d_r, Int.cast_one, d_px]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun u hu => ?_)
  · rw [← sum_erase (range 19) (a := 13) (by simp [den])]
    refine sum_congr rfl fun m hm => ?_
    rw [if_neg (ne_of_mem_erase hm), den, d_ws hM hn (mem_range.1 (mem_of_mem_erase hm)), den_v]; rfl
  · rw [d_mq hM (by have := mem_range.1 hu; omega)]

theorem defn_sound (hM : (T.rm β s).Ok) (h1 : β 0 = 1) (he : T.n = 2 * (T.n / 2)) (hn : 0 < T.n)
    (tag i j : ℕ) (h : T.valid tag i j = true) :
    den (Tables.val (T.sem β s t b π)) (T.defn tag i j) = den (Tables.val (T.sem β s t b π)) (T.repl tag i j) := by
  have h' := h
  unfold valid at h'
  split at h'
  · exact sound8 hM h
  · exact sound9 h
  · exact sound10 he h
  · exact sound12 h
  · exact sound13 hM h
  · exact sound14 hM h
  · exact sound16 hM h1 h
  · exact sound17 h
  · exact sound18 h
  · exact sound22 h
  · exact sound19 h
  · exact sound21 h
  · exact sound24 hM hn h
  · exact sound23 _ _
  · exact sound27 h
  · exact sound28 hM h1 h
  · exact sound29 h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd h' (by simp)

theorem check2_iff (hM : (T.rm β s).Ok) (hq : 0 < T.nq) :
    den (Tables.val (T.sem β s t b π)) T.check2X = 0 ↔ Check2 (valsA β T.n π t) (valsB β T.n T.nq π t) T.n T.nq := by
  rw [check2X, den, sub_eq_zero, den_roundsX _ (st := (valsB β T.n T.nq π t).regStep) _ _ fun k hk e => by
    simp only [den, den_nat, ValsB.regStep, d_m hM hk two_pos, d_m hM hk one_lt_two, d_y hk,
      Nat.cast_ofNat]]
  simp only [den, den_sumX, den_v, d_f hM, d_u hM, d_mu, d_r, d_phi]
  have e1 : ∑ i ∈ range 11, (valsA β T.n π t).phi ^ i * den (Tables.val (T.sem β s t b π)) (T.vX i) = batch (valsA β T.n π t) :=
    sum_congr rfl fun i hi => by rw [d_v hM (mem_range.1 hi)]
  have e2 : ∀ u, T.sem β s t b π 13 (T.nq - 1) u = acc (valsA β T.n π t) (valsB β T.n T.nq π t) u T.nq := fun u => by
    change acc (valsA β T.n π t) (valsB β T.n T.nq π t) u (T.nq - 1 + 1) = _
    rw [Nat.sub_add_cancel hq]
  simp only [e1, e2, acc_sum]
  exact eq_comm

theorem check3_iff (hM : (T.rm β s).Ok) (h1 : β 0 = 1) (hn : 0 < T.n) (hs : s ≤ 2 ^ T.n) :
    den (Tables.val (T.sem β s t b π)) T.check3X = 0 ↔ Check3 (valsA β T.n π t) (valsB β T.n T.nq π t) T.n s := by
  have e := Lg.index_sum (F π) T.n s (valsB β T.n T.nq π t).y (valsA β T.n π t).xs hs
  rw [check3X, den, sub_eq_zero, d_u hM, eq_comm, Check3, den, den, den_v, den_v, d_bL hM h1 le_rfl]
  refine iff_of_eq (congrArg _ (Eq.trans ?_ e))
  change (indexRun _ _ s (T.n - 1 + 1)).1 + (indexRun _ _ s (T.n - 1 + 1)).2 * _ = _
  rw [Nat.sub_add_cancel hn, bitR]
  split_ifs <;> simp

theorem check4_iff (hM : (T.rm β s).Ok) {f : ℕ → ℕ → ℕ → ℕ}
    (hf : ∀ x < 9, ∀ u < 64, (T.rm β s).value b π (u + 64 * (19 + x)) = (valsB β T.n T.nq π t).lk T.n f u x) :
    den (Tables.val (T.sem β s t b π)) T.check4X = 0 ↔ (valsB β T.n T.nq π t).Check4 T.n (AdjoinRoot.root _) f := by
  rw [check4X, den, sub_eq_zero, d_f hM, den_sumX, eq_comm, ValsB.Check4]
  refine iff_of_eq (congrArg _ ?_)
  refine sum_congr rfl fun u hu => ?_
  rw [den, den, den_v, den_v, den_v, show 6 = 3 + 3 from rfl, eqZ_split]
  refine congrArg₂ (· * ·) ?_ (sum_congr rfl fun x hx => ?_)
  · simp only [sem, len, off, zero_add, add_assoc]
    rfl
  · rw [← hf x (mem_range.1 hx) u (mem_range.1 hu)]

theorem aVal_eq {S : ℕ → ℕ → BitVec 64}
    (hA : ∀ p < 6, ∀ u < 256, (T.rm β s).value b π (u + 64 * (28 + 4 * p)) = la (valsA β T.n π t) T.n (onF π) S p u)
    (p : ℕ) : aVal (T.rm β s) b π (valsA β T.n π t).r p = keyVal (valsA β T.n π t) T.n (onF π) S p := by
  unfold aVal keyVal
  split_ifs with c
  · exact sum_congr rfl fun u hu => by rw [hA p (by omega) u (mem_range.1 hu), lgN_eq π _ (mem_range.1 hu)]
  · rw [sum_congr rfl fun u hu => by rw [hA 5 (by omega) u (mem_range.1 hu)]]

theorem check1_iff (hM : (T.rm β s).Ok) (h1 : β 0 = 1) (hn : 0 < T.n) (hs : s ≤ 2 ^ T.n)
    {S : ℕ → ℕ → BitVec 64}
    (hS : ∀ m < 19, m ≠ 13 → ∀ u < 64, (T.rm β s).value b π (u + 64 * m) = (valsA β T.n π t).ls T.n (sigOf S) m u)
    (hA : ∀ p < 6, ∀ u < 256, (T.rm β s).value b π (u + 64 * (28 + 4 * p)) = la (valsA β T.n π t) T.n (onF π) S p u) :
    den (Tables.val (T.sem β s t b π)) T.check1X = 0 ↔ Check1 (valsA β T.n π t) T.n s (onF π) (inv32 π) S := by
  have ha : aVal (T.rm β s) b π (valsA β T.n π t).r = keyVal (valsA β T.n π t) T.n (onF π) S := funext (aVal_eq hA)
  rw [check1X, den, sub_eq_zero, den_roundsX _ (st := (valsA β T.n π t).slotStep) _ _ fun k hk e => by
    simp only [den, den_nat, ValsA.slotStep, d_d hM hk (show 0 < 3 by norm_num),
      d_d hM hk (show 1 < 3 by norm_num), d_d hM hk (show 2 < 3 by norm_num), d_xs hk,
      Nat.cast_ofNat]]
  simp only [den, den_sumX, den_v, den_nat, d_i32, d_r, d_w, d_et hn, d_pk, d_bS hM h1 le_rfl,
    Int.cast_one, Int.cast_zero, Nat.cast_ofNat]
  rw [sum_congr rfl (s₁ := range T.n) fun i _ => by
      rw [d_xs (by omega), d_bL hM h1 (by omega)], sel_eq _ hs,
    show ∑ i ∈ range 5, T.sem β s t b π 27 i 0 = ∑ i ∈ range 5, keyVal (valsA β T.n π t) T.n (onF π) S i from
      sum_congr rfl fun i _ => congrFun ha i]
  have e : ∑ l ∈ range 64, (valsA β T.n π t).r ^ l * T.sem β s t b π 24 l 0 =
      ∑ l ∈ range 64, (valsA β T.n π t).r ^ l * ∑ m ∈ (range 19).erase 13,
        (withKeys (valsA β T.n π t) (keyVal (valsA β T.n π t) T.n (onF π) S)).ws T.n (onF π) (inv32 π) m * (valsA β T.n π t).ls T.n (sigOf S) m l -
        (((valsA β T.n π t).r ^ 256 + 1) * ∑ u ∈ range 256, (valsA β T.n π t).mq u * (valsA β T.n π t).r ^ u) * ∏ k ∈ range T.n, (valsA β T.n π t).xs k := by
    rw [show 256 = 64 * 4 from rfl, Front.sum_mul_range, sum_comm (s := range 4), mul_sum, sum_mul,
      ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    change _ * (∑ m ∈ (range 19).erase 13, (withKeys (valsA β T.n π t) (aVal (T.rm β s) b π (valsA β T.n π t).r)).ws T.n (onF π) (inv32 π) m * (T.rm β s).value b π (l + 64 * m) +
      ∑ h ∈ range 4, -(((valsA β T.n π t).r ^ 256 + 1) * (∏ k ∈ range T.n, (valsA β T.n π t).xs k) * (valsA β T.n π t).r ^ (64 * h)) *
        (valsA β T.n π t).mq (64 * h + l)) = _
    rw [ha, sum_congr rfl fun m hm => by
      rw [hS m (mem_range.1 (mem_of_mem_erase hm)) (ne_of_mem_erase hm) l (mem_range.1 hl)]]
    simp only [sum_range_succ (n := 3), sum_range_succ (n := 2), sum_range_succ (n := 1),
      sum_range_one]
    ring
  rw [e, show T.sem β s t b π 18 7 0 = ∑ u ∈ range 256, (valsA β T.n π t).r ^ u from geom _ 8, Check1,
    slot_rounds _ _ (_ * _), inv32]
  constructor <;> intro h <;> linear_combination -h

def Places (T : Tabs) : Prop :=
  T.n = 2 * (T.n / 2) ∧ 0 < T.n ∧ 0 < T.nq ∧ T.kw0 ∈ T.kw.map Prod.fst ∧ T.rankWE ≤ 100000 ∧
    3328 ≤ T.we ∧ 3328 ≤ T.wk ∧ 3328 ≤ T.ck ∧
    (T.one < T.we ∨ T.we + 2 ^ (T.n + 2) ≤ T.one) ∧ (T.one < T.wk ∨ T.wk + 2 ^ T.n ≤ T.one) ∧
    (T.one < T.ck ∨ T.ck + 4 ≤ T.one) ∧ (T.wk + 2 ^ T.n ≤ T.we ∨ T.we + 2 ^ (T.n + 2) ≤ T.wk) ∧
    (T.ck + 4 ≤ T.we ∨ T.we + 2 ^ (T.n + 2) ≤ T.ck) ∧ (T.ck + 4 ≤ T.wk ∨ T.wk + 2 ^ T.n ≤ T.ck) ∧
    3328 ≤ T.wa ∧ (T.one < T.wa ∨ T.wa + 2 ^ (T.n + 3) ≤ T.one) ∧
    (T.wa + 2 ^ (T.n + 3) ≤ T.we ∨ T.we + 2 ^ (T.n + 2) ≤ T.wa) ∧
    (T.wa + 2 ^ (T.n + 3) ≤ T.wk ∨ T.wk + 2 ^ T.n ≤ T.wa) ∧ (T.ck + 4 ≤ T.wa ∨ T.wa + 2 ^ (T.n + 3) ≤ T.ck)

instance (T : Tabs) : Decidable T.Places := by unfold Places; infer_instance

theorem outputs (hM : (T.rm β s).Ok) (h1 : β 0 = 1) (hP : T.Places) (hc : ∀ ρ < 2 ^ T.lr, T.Good π ρ)
    (hr : Steps (T.rm β s) t b π) :
    (∀ j < 2 ^ T.n, ∀ u < 4, (T.rm β s).value b π (T.we + (4 * j + u)) = (valsA β T.n π t).e T.n j u) ∧
    (∀ key < 2 ^ T.n, (T.rm β s).value b π (T.wk + key) = eqZ T.n (valsB β T.n T.nq π t).y key) ∧
    (∀ x < 2 ^ (T.n + 3), (T.rm β s).value b π (T.wa + x) = ea (valsA β T.n π t) T.n x) ∧
    ∀ i < 4, den (Tables.val (T.sem β s t b π)) (T.defn 25 i 0) = (T.rm β s).value b π (T.ck + i) := by
  obtain ⟨he, hn, hq, hk, hw, p1, p2, p3, p4, p5, p6, p7, p8, p9, q1, q2, q3, q4, q5⟩ := hP
  have b1 : T.we + 2 ^ (T.n + 2) ≤ 2 ^ T.lr := hM.blocks.1.2
  have b2 : T.wk + 2 ^ T.n ≤ 2 ^ T.lr := hM.blocks.2.1.2
  have b3 : T.ck + 2 ^ 2 ≤ 2 ^ T.lr := hM.blocks.2.2.2.1.2
  have b4 : T.wa + 2 ^ (T.n + 3) ≤ 2 ^ T.lr := hM.blocks.2.2.1.2
  have e4 : 2 ^ (T.n + 2) = 4 * 2 ^ T.n := by ring
  have L := labelled hM hk hr basic (defn_sound hM h1 he hn) hc 100001
  refine ⟨fun j hj u hu => ?_, fun key hkey => ?_, fun x hx => ?_, fun i hi =>
    L (T.ck + i) (25, i, 0, 100000) (by omega) (by omega) (by omega) (by
      rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left]) (by norm_num)⟩
  · have d1 : (T.we + (4 * j + u) - T.we) / 4 = j := by omega
    have d2 : (T.we + (4 * j + u) - T.we) % 4 = u := by omega
    by_cases h0 : u = 0
    · have := L (T.we + (4 * j + u)) (10, j, 0, T.rankWE) (by omega) (by omega) (by omega) (by
        rw [lab, if_pos (by omega), d1, d2, if_pos h0]) (Nat.lt_succ_of_le hw)
      rw [h0] at this ⊢
      exact this.symm.trans (den_v _ 10 j 0)
    · have := L (T.we + (4 * j + u)) (20, j, u, 100000) (by omega) (by omega) (by omega) (by
        rw [lab, if_pos (by omega), d1, d2, if_neg h0]) (by norm_num)
      refine this.symm.trans ?_
      change den (Tables.val (T.sem β s t b π)) (v 10 j 0) * den (Tables.val (T.sem β s t b π)) T.rX ^ (64 * u) = _
      rw [den_v, d_r]
      exact congrArg (· * _) (mul_one _)
  · have := L (T.wk + key) (11, key, 0, 100000) (by omega) (by omega) (by omega) (by
      rw [lab, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]) (by norm_num)
    exact this.symm.trans (eq_tabs he key).2
  · have := L (T.wa + x) (15, x, 0, 100000) (by omega) (by omega) (by omega) (by
      rw [lab, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]) (by norm_num)
    refine this.symm.trans ?_
    change den (Tables.val (T.sem β s t b π)) (if 16 ≤ x / 8 ∧ x % 8 < 6 then _ else _) = _
    unfold ea
    split_ifs
    · rw [den, den, d_w, den_v]; rfl
    · exact Int.cast_zero

theorem means (hM : (T.rm β s).Ok) (h1 : β 0 = 1) (hP : T.Places) (hs : s ≤ 2 ^ T.n)
    (hc : ∀ π : Fin 2, ∀ ρ < 2 ^ T.lr, T.Good π ρ) : (T.rm β s).Means T.nq := by
  intro t b π hr
  obtain ⟨o1, o2, o4, o3⟩ := outputs hM h1 hP (hc π) ⟨hr.1, hr.2.2⟩
  have hz : ∀ i < 4, den (Tables.val (T.sem β s t b π)) (T.defn 25 i 0) = 0 := fun i hi => (o3 i hi).trans ((inF_congr π
    (hr.2.1 _ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩)).trans (inF_zero π))
  exact ⟨o1, o2, o4, fun S hS hA => (check1_iff hM h1 hP.2.1 hs hS hA).1 (hz 3 (by norm_num)),
    (check2_iff hM hP.2.2.1).1 (hz 0 (by norm_num)),
    (check3_iff hM h1 hP.2.1 hs).1 (hz 1 (by norm_num)),
    fun f hf => (check4_iff hM hf).1 (hz 2 (by norm_num))⟩

end Tabs

end Aggregate.Iop.Inner.Any.Pin
