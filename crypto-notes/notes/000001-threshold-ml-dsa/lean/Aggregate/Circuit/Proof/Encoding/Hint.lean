import Aggregate.Circuit.Proof.Encoding.Twin

namespace Aggregate.Circuit

def ones (h : Hint) (i : Fin 6) : List (Fin 256) := (List.finRange 256).filter (fun j => h i j)

def pre (h : Hint) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pre h n + (if hn : n < 6 then (ones h ⟨n, hn⟩).length else 0)

theorem pre_succ (h : Hint) (i : Fin 6) : pre h (i.val + 1) = pre h i.val + (ones h i).length := by
  simp [pre, i.isLt]

theorem pre_mono (h : Hint) : Monotone (pre h) :=
  monotone_nat_of_le_succ (fun n => by simp [pre])

theorem mem_ones (h : Hint) (i : Fin 6) (j : Fin 256) : j ∈ ones h i ↔ h i j = true := by
  simp [ones]

theorem ones_sorted (h : Hint) (i : Fin 6) : (ones h i).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange 256).filter _

theorem ones_length (h : Hint) (i : Fin 6) :
    (ones h i).length = (Finset.univ.filter (fun j => h i j = true)).card := by
  rw [← List.toFinset_card_of_nodup ((ones_sorted h i).imp ne_of_lt)]
  congr 1
  ext j
  simp [mem_ones]

theorem weight_eq_pre (h : Hint) : weight h = pre h 6 := by
  have : weight h = ∑ i : Fin 6, (ones h i).length := by
    simp only [weight, ones_length, Finset.card_filter, Fintype.sum_prod_type]
  rw [this, Fin.sum_univ_six]
  simp [pre]

structure Enc (y : ℕ → Octet) (h : Hint) : Prop where
  le : pre h 6 ≤ 55
  cnt : ∀ i : Fin 6, (y (55 + i.val)).val = pre h (i.val + 1)
  pos : ∀ (i : Fin 6) (t : ℕ) (ht : t < (ones h i).length), y (pre h i.val + t) = (ones h i)[t]
  zero : ∀ t, pre h 6 ≤ t → t < 55 → y t = 0

theorem exists_segment (s : ℕ → ℕ) (h0 : s 0 = 0) (n t : ℕ) (ht : t < s n) :
    ∃ i < n, s i ≤ t ∧ t < s (i + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : t < s n
    · obtain ⟨i, hi, h⟩ := ih hn
      exact ⟨i, by omega, h⟩
    · exact ⟨n, by omega, by omega, ht⟩

theorem Enc.unique {y y' : ℕ → Octet} {h : Hint} (e : Enc y h) (e' : Enc y' h) (t : ℕ)
    (ht : t < 61) : y t = y' t := by
  by_cases h55 : 55 ≤ t
  · have := e.cnt ⟨t - 55, by omega⟩
    have h' := e'.cnt ⟨t - 55, by omega⟩
    simp only [show 55 + (t - 55) = t by omega] at this h'
    exact Fin.ext (this.trans h'.symm)
  · by_cases hz : pre h 6 ≤ t
    · rw [e.zero t hz (by omega), e'.zero t hz (by omega)]
    · obtain ⟨i, hi, h1, h2⟩ := exists_segment (pre h) rfl 6 t (by omega)
      have hs := pre_succ h ⟨i, hi⟩
      have a := e.pos ⟨i, hi⟩ (t - pre h i) (by simp only at hs; omega)
      have b := e'.pos ⟨i, hi⟩ (t - pre h i) (by simp only at hs; omega)
      simp only [show pre h i + (t - pre h i) = t by omega] at a b
      rw [a, b]

theorem packFold (p : Fin 256 → Bool) (l : List (Fin 256)) (y : ℕ → Octet) (idx : ℕ) :
    l.foldl (fun (st : (ℕ → Octet) × ℕ) j =>
        if p j then (Function.update st.1 st.2 j, st.2 + 1) else st) (y, idx) =
      (fun t => if idx ≤ t ∧ t < idx + (l.filter p).length then (l.filter p).getD (t - idx) 0 else y t,
        idx + (l.filter p).length) := by
  induction l generalizing y idx with
  | nil =>
    refine Prod.ext ?_ rfl
    funext t
    exact (if_neg (show ¬ (idx ≤ t ∧ t < idx + 0) by omega)).symm
  | cons a l ih =>
    by_cases hp : p a = true
    · simp only [List.foldl_cons, hp, if_true, ih, List.filter_cons_of_pos, List.length_cons]
      refine Prod.ext ?_ (by simp only; omega)
      funext t
      simp only
      by_cases h1 : t = idx
      · subst h1; simp
      · rw [Function.update_of_ne h1]
        by_cases h2 : idx + 1 ≤ t ∧ t < idx + 1 + (l.filter p).length
        · rw [if_pos h2, if_pos (by omega), show t - idx = (t - (idx + 1)) + 1 by omega]
          simp
        · rw [if_neg h2, if_neg (by omega)]
    · simp only [List.foldl_cons, hp, ih, List.filter_cons_of_neg, Bool.false_eq_true, if_false,
        not_false_eq_true]

theorem packRow_eq (h : Hint) (i : Fin 6) (y : ℕ → Octet) (idx : ℕ) :
    packRow h i (y, idx) =
      (fun t => if idx ≤ t ∧ t < idx + (ones h i).length then (ones h i).getD (t - idx) 0 else y t,
        idx + (ones h i).length) :=
  packFold (fun j => h i j) _ y idx

theorem take_finRange_succ (n : ℕ) (hn : n < 6) :
    (List.finRange 6).take (n + 1) = (List.finRange 6).take n ++ [⟨n, hn⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hn)]
  simp

theorem pack_inv (h : Hint) (hw : pre h 6 ≤ 55) (n : ℕ) (hn : n ≤ 6) :
    let st := ((List.finRange 6).take n).foldl (packStep h) (fun _ => 0, 0)
    st.2 = pre h n ∧
    (∀ i : Fin 6, i.val < n → (st.1 (55 + i.val)).val = pre h (i.val + 1)) ∧
    (∀ i : Fin 6, i.val < n → ∀ (t : ℕ) (ht : t < (ones h i).length),
      st.1 (pre h i.val + t) = (ones h i)[t]) ∧
    (∀ t, pre h n ≤ t → t < 55 → st.1 t = 0) := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    have hn' : n < 6 := by omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    rw [take_finRange_succ n hn', List.foldl_append]
    generalize ((List.finRange 6).take n).foldl (packStep h) (fun _ => 0, 0) = st at h1 h2 h3 h4
    obtain ⟨y, idx⟩ := st
    simp only at h1 h2 h3 h4
    subst h1
    have hs : pre h (n + 1) = pre h n + (ones h ⟨n, hn'⟩).length := pre_succ h ⟨n, hn'⟩
    have hle : pre h (n + 1) ≤ 55 := (pre_mono h hn).trans hw
    simp only [List.foldl_cons, List.foldl_nil, packStep, packRow_eq, ω]
    refine ⟨hs.symm, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hin : i.val = n
      · rw [hin, Function.update_self, ← hs]
        simp only [Fin.ofNat]
        omega
      · rw [Function.update_of_ne (by omega), if_neg (by omega)]
        exact h2 i (by omega)
    · intro i hi t ht
      have hsi := pre_succ h i
      have hi6 : pre h (i.val + 1) ≤ 55 := (pre_mono h (by omega)).trans hw
      rw [Function.update_of_ne (by omega)]
      by_cases hin : i.val = n
      · obtain rfl : i = ⟨n, hn'⟩ := Fin.ext hin
        simp only at ht ⊢
        rw [if_pos (by omega)]
        simp [ht]
      · have : pre h (i.val + 1) ≤ pre h n := pre_mono h (by omega)
        rw [if_neg (by omega)]
        exact h3 i (by omega) t ht
    · intro t ht h55
      rw [Function.update_of_ne (by omega), if_neg (by omega)]
      exact h4 t (by omega) h55

@[simp] theorem hintBitPack_length (h : Hint) : (hintBitPack h).length = 61 := by
  simp [hintBitPack, ω]

theorem Enc.congr {y y' : ℕ → Octet} {h : Hint} (e : Enc y h) (hy : ∀ t < 61, y' t = y t) :
    Enc y' h where
  le := e.le
  cnt i := by rw [hy _ (by omega), e.cnt]
  pos i t ht := by
    have := pre_succ h i
    have h6 : pre h (i.val + 1) ≤ pre h 6 := pre_mono h (by omega)
    have := e.le
    rw [hy _ (by omega), e.pos i t ht]
  zero t h1 h2 := by rw [hy _ (by omega), e.zero t h1 h2]

theorem enc_pack (h : Hint) (hw : weight h ≤ 55) : Enc (fun t => (hintBitPack h).getD t 0) h := by
  rw [weight_eq_pre] at hw
  obtain ⟨-, h2, h3, h4⟩ := pack_inv h hw 6 le_rfl
  rw [List.take_of_length_le (by simp)] at h2 h3 h4
  refine Enc.congr ⟨hw, fun i => h2 i i.isLt, fun i => h3 i i.isLt, h4⟩ (fun t ht => ?_)
  simp [hintBitPack, ω, ht]

open Classical in
theorem unpackWhile_eq (y : ℕ → Octet) (i : Fin 6) (first stop index : ℕ) (h : Hint)
    (h1 : index ≤ stop) :
    unpackWhile y i first stop index h =
      if ∀ t, index ≤ t → t < stop → first < t → y (t - 1) < y t then
        some (stop, fun i' j => h i' j || decide (i' = i ∧ ∃ t, index ≤ t ∧ t < stop ∧ y t = j))
      else none := by
  induction hn : stop - index using Nat.strong_induction_on generalizing index h with
  | _ n ih =>
    rw [unpackWhile]
    by_cases hlt : index < stop
    · rw [if_pos hlt]
      by_cases hbad : index > first ∧ y (index - 1) ≥ y index
      · rw [if_pos hbad, if_neg]
        intro hall
        exact absurd (hall index le_rfl hlt hbad.1) (not_lt.mpr hbad.2)
      · rw [if_neg hbad, ih _ (by omega) (index + 1) _ hlt rfl]
        have hiff : (∀ t, index + 1 ≤ t → t < stop → first < t → y (t - 1) < y t) ↔
            (∀ t, index ≤ t → t < stop → first < t → y (t - 1) < y t) := by
          refine ⟨fun H t a b c => ?_, fun H t a b c => H t (by omega) b c⟩
          rcases Nat.eq_or_lt_of_le a with rfl | a'
          · by_contra hc
            exact hbad ⟨c, not_lt.mp hc⟩
          · exact H t a' b c
        refine if_congr hiff ?_ rfl
        congr 2
        funext i' j
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        by_cases hi : i' = i
        · subst hi
          rw [Function.update_self]
          by_cases hj : j = y index
          · subst hj
            simp only [Function.update_self, true_or, true_and, true_iff]
            exact Or.inr ⟨index, le_rfl, hlt, rfl⟩
          · rw [Function.update_of_ne hj]
            refine or_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
            · rintro ⟨t, a, b, c⟩
              exact ⟨t, by omega, b, c⟩
            · rintro ⟨t, a, b, c⟩
              refine ⟨t, ?_, b, c⟩
              rcases Nat.eq_or_lt_of_le a with rfl | a'
              · exact absurd c.symm hj
              · exact a'
        · rw [Function.update_of_ne hi]
          simp [hi]
    · have : index = stop := by omega
      subst this
      rw [if_neg hlt, if_pos (fun t a b => by omega)]
      congr 2
      funext i' j
      have : ¬ (i' = i ∧ ∃ t, index ≤ t ∧ t < index ∧ y t = j) := by
        rintro ⟨-, t, a, b, -⟩
        omega
      simp [this]

def bnd (y : ℕ → Octet) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (y (55 + n)).val

def Good (y : ℕ → Octet) (n : ℕ) : Prop :=
  ∀ i < n, bnd y i ≤ bnd y (i + 1) ∧ bnd y (i + 1) ≤ 55 ∧
    ∀ t, bnd y i < t → t < bnd y (i + 1) → y (t - 1) < y t

open Classical in
noncomputable def mark (y : ℕ → Octet) (n : ℕ) : Hint :=
  fun i j => decide (i.val < n ∧ ∃ t, bnd y i.val ≤ t ∧ t < bnd y (i.val + 1) ∧ y t = j)

theorem unpackStep_eq (y : ℕ → Octet) (idx : ℕ) (h : Hint) (n : ℕ) (hn : n < 6) :
    unpackStep y (idx, h) ⟨n, hn⟩ =
      if bnd y (n + 1) < idx ∨ bnd y (n + 1) > 55 then none
      else unpackWhile y ⟨n, hn⟩ idx (bnd y (n + 1)) idx h := rfl

open Classical in
theorem unpack_inv (y : ℕ → Octet) (n : ℕ) (hn : n ≤ 6) :
    ((List.finRange 6).take n).foldlM (unpackStep y) (0, fun _ _ => false) =
      if Good y n then some (bnd y n, mark y n) else none := by
  induction n with
  | zero =>
    rw [if_pos (show Good y 0 from fun i hi => by omega)]
    have : mark y 0 = fun _ _ => false := by
      funext i j
      simp [mark]
    rw [this]
    rfl
  | succ n ih =>
    have hn' : n < 6 := by omega
    rw [take_finRange_succ n hn', List.foldlM_append, ih (by omega)]
    by_cases hg : Good y n
    · rw [if_pos hg]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil,
        Option.pure_def, Option.bind_fun_some]
      rw [unpackStep_eq]
      by_cases hc : bnd y (n + 1) < bnd y n ∨ bnd y (n + 1) > 55
      · rw [if_pos hc, if_neg]
        intro hg'
        obtain ⟨a, b, -⟩ := hg' n (by omega)
        omega
      · rw [if_neg hc, unpackWhile_eq _ _ _ _ _ _ (by omega)]
        have hiff : (∀ t, bnd y n ≤ t → t < bnd y (n + 1) → bnd y n < t → y (t - 1) < y t) ↔
            Good y (n + 1) := by
          refine ⟨fun H i hi => ?_, fun H t _ b c => (H n (by omega)).2.2 t c b⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
          · exact ⟨by omega, by omega, fun t a b => H t a.le b a⟩
          · exact hg i hi'
        refine if_congr hiff ?_ rfl
        congr 2
        funext i j
        rw [Bool.eq_iff_iff]
        simp only [mark, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨a, b⟩ | ⟨rfl, b⟩)
          · exact ⟨by omega, b⟩
          · exact ⟨by simp, b⟩
        · rintro ⟨a, b⟩
          by_cases hi : i.val = n
          · right
            obtain rfl : i = ⟨n, hn'⟩ := Fin.ext hi
            exact ⟨rfl, b⟩
          · left
            exact ⟨by omega, b⟩
    · rw [if_neg hg, if_neg (fun H => hg (fun i hi => H i (by omega)))]
      rfl

theorem unpack_tail (y : ℕ → Octet) (h : Hint) :
    (match unpackRows y with
      | none => none
      | some (index, h) =>
        if (List.range' index (55 - index)).any (fun t => y t ≠ 0) then none else some h) = some h ↔
      Good y 6 ∧ (∀ t, bnd y 6 ≤ t → t < 55 → y t = 0) ∧ h = mark y 6 := by
  have hu := unpack_inv y 6 le_rfl
  rw [List.take_of_length_le (by simp)] at hu
  rw [unpackRows, hu]
  by_cases hg : Good y 6
  · have h55 : bnd y 6 ≤ 55 := (hg 5 (by omega)).2.1
    rw [if_pos hg]
    have hany : ((List.range' (bnd y 6) (55 - bnd y 6)).any (fun t => decide (y t ≠ 0)) = true) ↔
        ¬ ∀ t, bnd y 6 ≤ t → t < 55 → y t = 0 := by
      simp only [List.any_eq_true, List.mem_range'_1, decide_eq_true_eq, not_forall]
      constructor
      · rintro ⟨t, ⟨a, b⟩, c⟩
        exact ⟨t, a, by omega, c⟩
      · rintro ⟨t, a, b, c⟩
        exact ⟨t, ⟨a, by omega⟩, c⟩
    show (if (List.range' (bnd y 6) (55 - bnd y 6)).any (fun t => decide (y t ≠ 0)) = true then none
      else some (mark y 6)) = some h ↔ _
    by_cases hz : ∀ t, bnd y 6 ≤ t → t < 55 → y t = 0
    · rw [if_neg (fun H => hany.mp H hz)]
      simp only [Option.some.injEq]
      exact ⟨fun H => ⟨hg, hz, H.symm⟩, fun H => H.2.2.symm⟩
    · rw [if_pos (hany.mpr hz)]
      simp only [reduceCtorEq, false_iff, not_and]
      exact fun _ H => absurd H hz
  · rw [if_neg hg]
    simp [hg]

theorem hintBitUnpack_eq_some_iff (s : List Octet) (h : Hint) :
    hintBitUnpack s = some h ↔
      Good (fun t => s.getD t 0) 6 ∧
      (∀ t, bnd (fun t => s.getD t 0) 6 ≤ t → t < 55 → s.getD t 0 = 0) ∧
      h = mark (fun t => s.getD t 0) 6 :=
  unpack_tail (fun t => s.getD t 0) h

theorem Enc.bnd_eq {y : ℕ → Octet} {h : Hint} (e : Enc y h) (n : ℕ) (hn : n ≤ 6) :
    bnd y n = pre h n := by
  cases n with
  | zero => rfl
  | succ n => exact e.cnt ⟨n, by omega⟩

theorem Enc.good {y : ℕ → Octet} {h : Hint} (e : Enc y h) : Good y 6 := by
  intro i hi
  rw [e.bnd_eq i (by omega), e.bnd_eq (i + 1) (by omega)]
  have hs : pre h (i + 1) = pre h i + (ones h ⟨i, hi⟩).length := pre_succ h ⟨i, hi⟩
  refine ⟨by omega, (pre_mono h (by omega)).trans e.le, fun t a b => ?_⟩
  have p1 := e.pos ⟨i, hi⟩ (t - 1 - pre h i) (by omega)
  have p2 := e.pos ⟨i, hi⟩ (t - pre h i) (by omega)
  simp only [show pre h i + (t - 1 - pre h i) = t - 1 by omega,
    show pre h i + (t - pre h i) = t by omega] at p1 p2
  rw [p1, p2]
  exact List.pairwise_iff_getElem.mp (ones_sorted h ⟨i, hi⟩) _ _ _ _ (by omega)

theorem Enc.mark_eq {y : ℕ → Octet} {h : Hint} (e : Enc y h) : h = mark y 6 := by
  funext i j
  rw [Bool.eq_iff_iff, ← mem_ones]
  simp only [mark, decide_eq_true_eq, i.isLt, true_and]
  rw [e.bnd_eq i (by omega), e.bnd_eq (i + 1) (by omega), pre_succ, List.mem_iff_getElem]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨pre h i + t, by omega, by omega, e.pos i t ht⟩
  · rintro ⟨t, a, b, rfl⟩
    refine ⟨t - pre h i, by omega, ?_⟩
    rw [← e.pos i _ (by omega)]
    congr 1
    omega

theorem ones_mark (y : ℕ → Octet) (hg : Good y 6) (i : Fin 6) :
    ones (mark y 6) i = (List.range' (bnd y i.val) (bnd y (i.val + 1) - bnd y i.val)).map y := by
  obtain ⟨a, -, c⟩ := hg i i.isLt
  have hsorted : ((List.range' (bnd y i.val) (bnd y (i.val + 1) - bnd y i.val)).map y).Pairwise
      (· < ·) := by
    rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
    intro t ht
    simp only [List.length_map, List.length_range'] at ht
    simp only [List.getElem_map, List.getElem_range', one_mul]
    have := c (bnd y i.val + (t + 1)) (by omega) (by omega)
    rwa [show bnd y i.val + (t + 1) - 1 = bnd y i.val + t by omega] at this
  refine List.Pairwise.eq_of_mem_iff (ones_sorted _ _) hsorted (fun j => ?_)
  rw [mem_ones]
  simp only [mark, decide_eq_true_eq, i.isLt, true_and, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨t, p, q, r⟩
    exact ⟨t, ⟨p, by omega⟩, r⟩
  · rintro ⟨t, ⟨p, q⟩, r⟩
    exact ⟨t, p, by omega, r⟩

theorem enc_of_good (y : ℕ → Octet) (hg : Good y 6) (hz : ∀ t, bnd y 6 ≤ t → t < 55 → y t = 0) :
    Enc y (mark y 6) := by
  have hp : ∀ n ≤ 6, pre (mark y 6) n = bnd y n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have := pre_succ (mark y 6) ⟨n, by omega⟩
      rw [ones_mark y hg] at this
      simp only [List.length_map, List.length_range'] at this
      have hle := (hg n (by omega)).1
      rw [this, ih (by omega)]
      omega
  refine ⟨?_, fun i => ?_, fun i t ht => ?_, fun t a b => hz t (hp 6 le_rfl ▸ a) b⟩
  · rw [hp 6 le_rfl]
    exact (hg 5 (by omega)).2.1
  · rw [hp _ (by omega)]
    rfl
  · rw [hp _ (by omega), List.getElem_of_eq (ones_mark y hg i)]
    simp

theorem hintBitUnpack_iff (s : List Octet) (hs : s.length = 61) (h : Hint) :
    hintBitUnpack s = some h ↔ weight h ≤ 55 ∧ s = hintBitPack h := by
  rw [hintBitUnpack_eq_some_iff]
  constructor
  · rintro ⟨hg, hz, rfl⟩
    have e := enc_of_good _ hg hz
    have hw : weight (mark (fun t => s.getD t 0) 6) ≤ 55 := weight_eq_pre _ ▸ e.le
    refine ⟨hw, List.ext_getElem (by simp [hs]) (fun t h1 h2 => ?_)⟩
    have := e.unique (enc_pack _ hw) t (by omega)
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  · rintro ⟨hw, rfl⟩
    have e := enc_pack h hw
    exact ⟨e.good, fun t a b => e.zero t (e.bnd_eq 6 le_rfl ▸ a) b, e.mark_eq⟩

end Aggregate.Circuit
