import Aggregate.Circuit.Proof.Fidelity.GadgetTab
import Aggregate.Circuit.Statement.Fidelity.PathMeaning

open Finset

namespace Aggregate.Iop.Fidelity.Paths

def slot (j n : ℕ) : ℕ := n / 2 ^ (21 * j) % 2 ^ 21

theorem testBit_slot (j n i : ℕ) :
    (slot j n).testBit i = (decide (i < 21) && n.testBit (21 * j + i)) := by
  rw [slot, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

theorem slot_lt (j n : ℕ) : slot j n < 2 ^ 21 := Nat.mod_lt _ (by positivity)

theorem bit_high {g e m : ℕ} (hg : g < 2 ^ e) (hm : e ≤ m) : g.testBit m = false :=
  Nat.testBit_eq_false_of_lt (hg.trans_le (Nat.pow_le_pow_right (by norm_num) hm))

theorem slot_high {n e k : ℕ} (hn : n < 2 ^ (21 * e)) (hk : e ≤ k) : slot k n = 0 := by
  rw [slot, Nat.div_eq_of_lt (hn.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
    Nat.zero_mod]

theorem slot_xor (j a b : ℕ) : slot j (a ^^^ b) = slot j a ^^^ slot j b :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [testBit_slot, Nat.testBit_xor]; cases decide (i < 21) <;> simp

theorem slot_or (j a b : ℕ) : slot j (a ||| b) = slot j a ||| slot j b :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [testBit_slot, Nat.testBit_or]; cases decide (i < 21) <;> simp

theorem slot_and (j a b : ℕ) : slot j (a &&& b) = slot j a &&& slot j b :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [testBit_slot, Nat.testBit_and]; cases decide (i < 21) <;> simp

theorem slot_shift {g : ℕ} (hg : g < 2 ^ 21) (s j : ℕ) :
    slot j (g <<< (21 * s)) = if s = j then g else 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_slot, Nat.testBit_shiftLeft]
  by_cases hi : i < 21
  · split_ifs with h
    · subst h; simp [hi]
    · by_cases hs : 21 * s ≤ 21 * j + i
      · rw [bit_high hg (show 21 ≤ 21 * j + i - 21 * s by omega)]; simp
      · simp [hs]
  · split_ifs
    · simp [hi, bit_high hg (Nat.le_of_not_lt hi)]
    · simp [hi]

theorem eq_of_slots {x y e : ℕ} (hx : x < 2 ^ (21 * e)) (hy : y < 2 ^ (21 * e))
    (h : ∀ k < e, slot k x = slot k y) : x = y :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < 21 * e
    · have := congrArg (·.testBit (i % 21)) (h (i / 21) (by omega))
      simpa [testBit_slot, Nat.mod_lt, Nat.div_add_mod] using this
    · rw [bit_high hx (by omega), bit_high hy (by omega)]

theorem xor_eq_add {c f e : ℕ} (hc : c < 2 ^ e) (hf : f % 2 ^ e = 0) : c ^^^ f = c + f := by
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hf
  refine Nat.eq_of_testBit_eq fun i => ?_
  have z := Nat.testBit_two_pow_mul_add m (show 0 < 2 ^ e by positivity) i
  rw [add_zero] at z
  rw [add_comm c, Nat.testBit_two_pow_mul_add m hc, Nat.testBit_xor, z]
  split_ifs with h
  · simp
  · simp [bit_high hc (Nat.le_of_not_lt h)]

theorem shift_lt {g : ℕ} (hg : g < 2 ^ 21) (s : ℕ) : g <<< (21 * s) < 2 ^ (21 * (s + 1)) := by
  rw [Nat.shiftLeft_eq, mul_add, pow_add, mul_comm (2 ^ (21 * s))]
  exact Nat.mul_lt_mul_of_lt_of_le hg le_rfl (by positivity)

def pack (g : ℕ → ℕ) : ℕ := g 0 <<< (21 * 0) ^^^ g 1 <<< (21 * 1) ^^^ g 2 <<< (21 * 2)

theorem shift_lt' {g s : ℕ} (hg : g < 2 ^ 21) (hs : s < 3) : g <<< (21 * s) < 2 ^ (21 * 3) :=
  (shift_lt hg s).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem pack_lt {g : ℕ → ℕ} (hg : ∀ i, g i < 2 ^ 21) : pack g < 2 ^ (21 * 3) :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (shift_lt' (hg 0) (by norm_num)) (shift_lt' (hg 1) (by norm_num)))
    (shift_lt' (hg 2) (by norm_num))

theorem slot_pack {g : ℕ → ℕ} (hg : ∀ i, g i < 2 ^ 21) {j : ℕ} (hj : j < 3) : slot j (pack g) = g j := by
  rw [pack, slot_xor, slot_xor, slot_shift (hg 0), slot_shift (hg 1), slot_shift (hg 2)]
  interval_cases j <;> simp

def at3 (w t a : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℕ := if a + i * w < t then g (a + i * w) else 0

theorem at3_lt {w t a : ℕ} {g : ℕ → ℕ} (hg : ∀ q < t, g q < 2 ^ 21) (i : ℕ) : at3 w t a g i < 2 ^ 21 := by
  unfold at3; split_ifs with h
  · exact hg _ h
  · positivity

theorem div_served {w a : ℕ} (ha : a < w) (i : ℕ) : (a + i * w) / w = i := by
  rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]

theorem or_step (p : Prop) [Decidable p] (m x : ℕ) (f : ℕ → ℕ) (l : List ℕ) :
    (if p then x :: l else l).foldl (fun m q => m ||| f q) m =
      l.foldl (fun m q => m ||| f q) (m ||| if p then f x else 0) := by
  split_ifs <;> simp

theorem spread_eq {w t a : ℕ} (ha : a < w) {g : ℕ → ℕ} (hg : ∀ q < t, g q < 2 ^ 21) :
    spread w t a g = pack (at3 w t a g) := by
  have e : ∀ i, (if a + i * w < t then g (a + i * w) <<< (21 * ((a + i * w) / w)) else 0) =
      at3 w t a g i <<< (21 * i) := fun i => by
    rw [div_served ha, at3]; split_ifs <;> simp
  have b := at3_lt (w := w) (a := a) hg
  have : spread w t a g = at3 w t a g 0 <<< (21 * 0) ||| at3 w t a g 1 <<< (21 * 1) |||
      at3 w t a g 2 <<< (21 * 2) := by
    simp only [spread, served, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
      List.filter_cons, List.filter_nil, decide_eq_true_eq,
      or_step _ _ _ fun q => g q <<< (21 * (q / w)), List.foldl_nil, e, Nat.zero_or]
  rw [this]
  refine eq_of_slots (Nat.or_lt_two_pow (Nat.or_lt_two_pow (shift_lt' (b 0) (by norm_num))
    (shift_lt' (b 1) (by norm_num))) (shift_lt' (b 2) (by norm_num))) (pack_lt b) fun k hk => ?_
  rw [slot_pack b hk, slot_or, slot_or, slot_shift (b 0), slot_shift (b 1), slot_shift (b 2)]
  interval_cases k <;> simp

theorem le_foldl_max (l : List ℕ) (m : ℕ) : m ≤ l.foldl max m ∧ ∀ x ∈ l, x ≤ l.foldl max m := by
  induction l generalizing m with
  | nil => simp
  | cons y l ih =>
    have := ih (max m y)
    refine ⟨(le_max_left _ _).trans this.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right _ _).trans this.1
    · exact this.2 x hx

theorem forall₂_getD {α β : Type} {P : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ P a b) {i : ℕ} (hi : i < a.length) (x : α) (y : β) :
    P (a.getD i x) (b.getD i y) := by
  have hb : i < b.length := h.length_eq ▸ hi
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hb]
  exact (List.forall₂_iff_get.1 h).2 i hi hb

theorem index_eq {x fx iw j wd e : ℕ} (hw : wd ≤ 21) (he : 0 < e) (hx : x < 2 ^ (21 * e))
    (hf : fx < 2 ^ (21 * e)) (hm : fx % 2 ^ wd = 0)
    (h0 : (slot j iw &&& (2 ^ wd - 1)) ^^^ slot 0 fx = slot 0 x)
    (h : ∀ k < e, k ≠ 0 → slot k fx = slot k x) : x = iw / 2 ^ (21 * j) % 2 ^ wd + fx := by
  have hc : iw / 2 ^ (21 * j) % 2 ^ wd < 2 ^ wd := Nat.mod_lt _ (by positivity)
  have hc' := hc.trans_le (Nat.pow_le_pow_right (by norm_num) hw)
  rw [Nat.and_two_pow_sub_one_eq_mod, slot, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hw)] at h0
  rw [← xor_eq_add hc hm]
  refine eq_of_slots hx (Nat.xor_lt_two_pow
    (hc'.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) hf) fun k hk => ?_
  have s := slot_shift hc' 0 k
  rw [mul_zero, Nat.shiftLeft_zero] at s
  rw [slot_xor, s]
  split_ifs with c
  · subst c; exact h0.symm
  · rw [Nat.zero_xor]; exact (h k hk (Ne.symm c)).symm

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}

theorem wd_bits (L : Laws X lb) {n e : ℕ} (hn : n < 2 ^ e) (he : e ≤ 64) :
    X.wd n = ∑ i ∈ range e, (if n.testBit i then 1 else 0) * X.wd (2 ^ i) := by
  obtain ⟨m, hm, hb, hw⟩ := exists_bits L n.testBit e
  have : m = n := Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < e
    · exact hb i hi
    · rw [bit_high hm (by omega), bit_high hn (by omega)]
  exact this ▸ hw he

theorem wd_shift (L : Laws X lb) (S : Shifts X) {g s e : ℕ} (hg : g < 2 ^ e) (hs : s + e ≤ 64) :
    X.wd (g <<< s) = X.wd g * X.wd (2 ^ s) := by
  have hgs : g <<< s < 2 ^ (s + e) := by
    rw [Nat.shiftLeft_eq, pow_add, mul_comm (2 ^ s)]
    exact Nat.mul_lt_mul_of_lt_of_le hg le_rfl (by positivity)
  rw [wd_bits L hg (by omega), wd_bits L hgs hs, sum_mul, sum_range_add, sum_eq_zero, zero_add]
  · refine sum_congr rfl fun i hi => ?_
    rw [Nat.testBit_shiftLeft, mul_assoc, S i s (by have := mem_range.1 hi; omega), add_comm i s]
    simp
  · intro i hi
    rw [Nat.testBit_shiftLeft]; simp [Nat.not_le.2 (mem_range.1 hi)]

theorem lt64 {n : ℕ} (h : n < 2 ^ (21 * 3)) : n < 2 ^ 64 := h.trans (by norm_num)

theorem wd_pack (L : Laws X lb) (S : Shifts X) {g : ℕ → ℕ} (hg : ∀ i, g i < 2 ^ 21) :
    X.wd (pack g) = ∑ i ∈ range 3, X.wd (g i) * X.wd (2 ^ (21 * i)) := by
  have b : ∀ i < 3, g i <<< (21 * i) < 2 ^ 64 := fun i hi => lt64 (shift_lt' (hg i) hi)
  rw [pack, L.wdXor _ (Nat.xor_lt_two_pow (b 0 (by norm_num)) (b 1 (by norm_num))) _ (b 2 (by norm_num)),
    L.wdXor _ (b 0 (by norm_num)) _ (b 1 (by norm_num)), wd_shift L S (hg 0) (by norm_num),
    wd_shift L S (hg 1) (by norm_num), wd_shift L S (hg 2) (by norm_num)]
  simp [sum_range_succ]

theorem eq_of_wd_add (L : Laws X lb) {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : algebraMap K R (X.wd a) + algebraMap K R (X.wd b) = 0) : a = b :=
  L.wdInj ha hb ((algebraMap K R).injective (by
    linear_combination h - algebraMap K R (X.wd b) * X.two))

theorem spec_indexField (b : List (Lc R)) : Spec X σ (indexField X.O b) fun f =>
    ev σ f = comb X σ b ((List.range 21).map (2 ^ ·)) :=
  (spec_combK _ _).bind fun s => spec_hintK.bind fun f => (spec_eqK f s).bind fun _ =>
    .pure fun _ h _ hc => h.trans hc.2

theorem spec_indexFields (L : Laws X lb) (bits : List (Lc R)) :
    Spec X σ (indexFields X.O bits) fun fs => fs.length = (bits.length + 20) / 21 ∧
      ∀ x < 2 ^ bits.length, Spells σ bits bits.length x → Fields X σ fs x := by
  refine (spec_seq _ _ _ fun b _ => spec_indexField b).mono fun fs _ h => ?_
  obtain ⟨hl, hc⟩ := chunks_spec (show 0 < 21 by norm_num) bits.length bits le_rfl
  have len : fs.length = (bits.length + 20) / 21 := by rw [← h.length_eq, hl]; omega
  refine ⟨len, fun x hx hs => ⟨hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)),
    fun k hk => ⟨(slot_lt k x).trans (by norm_num), ?_⟩⟩⟩
  have e := forall₂_getD h (h.length_eq ▸ hk) [] []
  rw [hc, comb_eq L] at e
  show ev σ _ = algebraMap K R (X.wd (slot k x))
  rw [e, wd_bits L (slot_lt k x) (by norm_num), map_sum]
  have cl : ((bits.drop (21 * k)).take 21).length = min 21 (bits.length - 21 * k) := by simp
  rw [cl, ← sum_subset (range_subset_range.2 (min_le_left 21 (bits.length - 21 * k)))]
  · refine sum_congr rfl fun i hi => ?_
    have hi := lt_min_iff.1 (mem_range.1 hi)
    rw [evs_take hi.1, evs_drop, hs.2 _ (by omega), testBit_slot,
      List.getD_eq_getElem _ _ (by simpa using hi.1)]
    cases hb : x.testBit (21 * k + i) <;> simp [hi.1, hb]
  · intro i hi hn
    have hi := mem_range.1 hi
    have : bits.length ≤ 21 * k + i := by simp only [mem_range, lt_min_iff] at hn; omega
    simp [testBit_slot, bit_high hx this]

theorem ev_terms (c : ℕ → Lc R) (e : ℕ → R) (l : List ℕ) (s : Lc R) :
    ev σ (l.foldl (fun s q => add X.O s (scale X.O (c q) (e q))) s) =
      ev σ s + (l.map fun q => ev σ (c q) * e q).sum := by
  induction l generalizing s with
  | nil => simp
  | cons q l ih => rw [List.foldl_cons, ih, ev_add, ev_scale, List.map_cons, List.sum_cons, add_assoc]

theorem sum_filter' (p : ℕ → Bool) (f : ℕ → R) (l : List ℕ) :
    ((l.filter p).map f).sum = (l.map fun q => if p q then f q else 0).sum := by
  induction l with
  | nil => rfl
  | cons q l ih => cases h : p q <;> simp [h, ih]

theorem ev_indexRow (L : Laws X lb) (S : Shifts X) {w a : ℕ} (ha : a < w) (k : ℕ)
    {fields : List (List (Lc R))} {xs : ℕ → ℕ}
    (hf : ∀ q < fields.length, Fields X σ (fields.getD q []) (xs q)) (s : Lc R) :
    ev σ (indexRow X.O w a k fields s) =
      ev σ s + algebraMap K R (X.wd (pack (at3 w fields.length a fun q => slot k (xs q)))) := by
  have e : ∀ i, (if decide (a + i * w < fields.length) = true then
      if decide (k < (fields.getD (a + i * w) []).length) = true then
        ev σ ((fields.getD (a + i * w) []).getD k []) * X.O.ck (2 ^ (21 * ((a + i * w) / w))) else 0
      else 0) = algebraMap K R (X.wd (at3 w fields.length a (fun q => slot k (xs q)) i) *
        X.wd (2 ^ (21 * i))) := fun i => by
    rw [at3, div_served ha, X.ck]
    simp only [decide_eq_true_eq]
    split_ifs with h₁ h₂
    · rw [((hf _ h₁).2 k h₂).2, map_mul]; rfl
    · rw [slot_high (hf _ h₁).1 (Nat.le_of_not_lt h₂), L.wd_zero]; simp
    · rw [L.wd_zero]; simp
  rw [indexRow, ev_terms (fun q => (fields.getD q []).getD k []) fun q => X.O.ck (2 ^ (21 * (q / w))),
    sum_filter', served, sum_filter', wd_pack L S (at3_lt fun q _ => slot_lt k _), map_sum]
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, e, sum_range_succ, sum_range_zero]
  ring

theorem spec_bindIndex (L : Laws X lb) (S : Shifts X) (words : List (Lc R))
    (fields : List (List (Lc R))) (widths fixed : List ℕ) :
    Spec X σ (bindIndex X.O words fields widths fixed) fun _ =>
    words.length = (fields.length + 2) / 3 ∧ widths.length = fields.length ∧
    fixed.length = fields.length ∧ (∀ w ∈ widths, w ≤ 21) ∧
    ∃ iw : ℕ → ℕ, (∀ a < words.length, Holds X σ (words.getD a []) (iw a)) ∧
      ∀ xs : ℕ → ℕ, (∀ q < fields.length, Fields X σ (fields.getD q []) (xs q)) →
        ∀ q < fields.length, xs q =
          iw (q % words.length) / 2 ^ (21 * (q / words.length)) % 2 ^ widths.getD q 0 + fixed.getD q 0 := by
  refine (spec_need _).bind fun _ => (spec_need _).bind fun _ => (spec_need _).bind fun _ =>
    (spec_each _ _ _ fun a _ => spec_and L _ _).bind fun cut =>
    (spec_each _ _ _ fun a _ => (spec_seq _ _ _ fun k _ => spec_zeroK _).mono
      fun _ _ h => forall_of h).bind fun _ => .pure fun h1 hrows hcut h3 h2 h0 => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h0 h2 h3
  obtain ⟨⟨⟨ht, hw⟩, hx⟩, hW⟩ := h0
  set w := words.length
  set t := fields.length
  have mask : ∀ q < t, 2 ^ widths.getD q 0 - 1 < 2 ^ 21 := fun q hq =>
    (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (h3 q hq).1.1)
  have : ∀ a, a < w → ∃ m, Holds X σ (words.getD a []) m ∧
      Holds X σ (cut.getD a []) (m &&& pack (at3 w t a fun q => 2 ^ widths.getD q 0 - 1)) := by
    intro a ha
    obtain ⟨m, n, h₁, h₂, h₃⟩ := forall₂_getD hcut (i := a) (by simpa using ha) 0 []
    rw [List.getD_eq_getElem (List.range w) _ (by simpa using ha), List.getElem_range] at h₁ h₂
    rw [spread_eq ha mask] at h₂
    exact ⟨m, h₁, h₂.eq L (lt64 (pack_lt (at3_lt mask))) (ev_const h1 _) ▸ h₃⟩
  choose! iw hiw using this
  refine ⟨hW, hw.symm, hx.symm, fun v hv => ?_, iw, fun a ha => (hiw a ha).1, fun xs hf q hq => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    exact List.getD_eq_getElem widths 0 hi ▸ (h3 i (by omega)).1.1
  have w0 : 0 < w := by omega
  have ha : q % w < w := Nat.mod_lt _ w0
  have hj : q / w < 3 := Nat.div_lt_of_lt_mul (by omega)
  have here : ∀ g, at3 w t (q % w) g (q / w) = g q := fun g => by
    rw [at3, mul_comm, Nat.mod_add_div, if_pos hq]
  have mem : fields.getD q [] ∈ fields := by
    rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _
  have most := (le_foldl_max (fields.map List.length) 0).2 _ (List.mem_map_of_mem mem)
  have pos : 0 < (fields.getD q []).length := List.length_pos_iff.2 (by simpa using h2 _ mem)
  have row := forall_of hrows (q % w) (List.mem_range.2 ha)
  have bf : ∀ k, ∀ i, at3 w t (q % w) (fun q => slot k (fixed.getD q 0)) i < 2 ^ 21 :=
    fun k => at3_lt fun _ _ => slot_lt _ _
  have bx : ∀ k, ∀ i, at3 w t (q % w) (fun q => slot k (xs q)) i < 2 ^ 21 :=
    fun k => at3_lt fun _ _ => slot_lt _ _
  have known : ∀ k, spread w t (q % w) (fun q => fixed.getD q 0 / 2 ^ (21 * k) % 2 ^ 21) =
      pack (at3 w t (q % w) fun q => slot k (fixed.getD q 0)) :=
    fun k => spread_eq ha fun _ _ => slot_lt _ _
  refine index_eq (h3 q hq).1.1 pos (hf q hq).1 (h3 q hq).2 (h3 q hq).1.2 ?_ fun k hk k0 => ?_
  · have r := row 0 (List.mem_range.2 (by omega))
    have hc := (hiw _ ha).2
    rw [ev_indexRow L S ha 0 hf, if_pos rfl, ev_add, hc.2, ev_const h1, known, ← map_add,
      ← L.wdXor _ hc.1 _ (lt64 (pack_lt (bf 0)))] at r
    have := congrArg (slot (q / w)) (eq_of_wd_add L
      (Nat.xor_lt_two_pow hc.1 (lt64 (pack_lt (bf 0)))) (lt64 (pack_lt (bx 0))) r)
    rwa [slot_xor, slot_and, slot_pack (at3_lt mask) hj, slot_pack (bf 0) hj, slot_pack (bx 0) hj,
      here, here, here] at this
  · have r := row k (List.mem_range.2 (by omega))
    rw [ev_indexRow L S ha k hf, if_neg k0, ev_const h1, known] at r
    have := congrArg (slot (q / w)) (eq_of_wd_add L (lt64 (pack_lt (bf k))) (lt64 (pack_lt (bx k))) r)
    rwa [slot_pack (bf k) hj, slot_pack (bx k) hj, here, here] at this

theorem index_claims (L : Laws X lb) (S : Shifts X) : IndexClaims X σ :=
  ⟨spec_indexFields L, spec_bindIndex L S⟩

end Aggregate.Iop.Fidelity.Paths
