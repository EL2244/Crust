import Shared.Games.Signatures.Spec
open Common Shared.Games.Strong

noncomputable section
namespace Shared.GamesRime.Strong
open Classical Finset Function

theorem ofDigits_lt (l : Bytes) : Nat.ofDigits 256 (l.map Fin.val) < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons]
    have ha := a.isLt
    rw [show 8 * (l.length + 1) = 8 + 8 * l.length by ring, pow_add]
    generalize 2 ^ (8 * l.length) = P at ih ⊢
    generalize Nat.ofDigits 256 (List.map Fin.val l) = N at ih ⊢
    norm_num
    omega

theorem ofDigits_inj : ∀ l l' : Bytes, l.length = l'.length →
    Nat.ofDigits 256 (l.map Fin.val) = Nat.ofDigits 256 (l'.map Fin.val) → l = l'
  | [], [], _, _ => rfl
  | a :: l, a' :: l', hl, h => by
    simp only [List.map_cons, Nat.ofDigits_cons] at h
    have h1 := congrArg (· % 256) h
    have h2 := congrArg (· / 256) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt a'.isLt] at h1
    have e1 : (a.val + 256 * Nat.ofDigits 256 (l.map Fin.val)) / 256 = Nat.ofDigits 256 (l.map Fin.val) := by
      have := a.isLt; omega
    have e2 : (a'.val + 256 * Nat.ofDigits 256 (l'.map Fin.val)) / 256 = Nat.ofDigits 256 (l'.map Fin.val) := by
      have := a'.isLt; omega
    simp only [e1, e2] at h2
    rw [Fin.ext h1, ofDigits_inj l l' (by simpa using hl) h2]

theorem fields_inj {N N' : ℕ} (hN : N < 2 ^ (20 * 1280)) (hN' : N' < 2 ^ (20 * 1280))
    (h : ∀ i < 1280, N / 2 ^ (20 * i) % 2 ^ 20 = N' / 2 ^ (20 * i) % 2 ^ 20) : N = N' := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < 20 * 1280
  · have h1 := congrArg (fun x => x.testBit (k % 20)) (h (k / 20) (by omega))
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at h1
    have e : k % 20 + 20 * (k / 20) = k := Nat.mod_add_div k 20
    simpa [Nat.mod_lt k (by norm_num : 20 > 0), e] using h1
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hN' (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem unpackZ_inj (v v' : Bytes) (hl : v.length = 3200) (hl' : v'.length = 3200) (h : unpackZ v = unpackZ v') :
    v = v' := by
  refine ofDigits_inj v v' (hl.trans hl'.symm) (fields_inj ?_ ?_ fun i hi => ?_)
  · have := ofDigits_lt v; rw [hl] at this; simpa using this
  · have := ofDigits_lt v'; rw [hl'] at this; simpa using this
  · have e := congrFun h ⟨i, by omega⟩
    simp only [unpackZ] at e
    have a := Nat.mod_lt (Nat.ofDigits 256 (v.map Fin.val) / 2 ^ (20 * i)) (by positivity : 2 ^ 20 > 0)
    have a' := Nat.mod_lt (Nat.ofDigits 256 (v'.map Fin.val) / 2 ^ (20 * i)) (by positivity : 2 ^ 20 > 0)
    generalize Nat.ofDigits 256 (v.map Fin.val) / 2 ^ (20 * i) % 2 ^ 20 = x at e a
    generalize Nat.ofDigits 256 (v'.map Fin.val) / 2 ^ (20 * i) % 2 ^ 20 = x' at e a'
    have e2 : ((x : ℕ) : Fq) = (x' : ℕ) := by linear_combination -e
    have := (ZMod.natCast_eq_natCast_iff' x x' q).1 e2
    rwa [Nat.mod_eq_of_lt (by norm_num [q] at a ⊢; omega), Nat.mod_eq_of_lt (by norm_num [q] at a' ⊢; omega)] at this

section
variable (y : Bytes)
def byte (j : ℕ) : ℕ := (y.getD j 0).val
def lastH (i : ℕ) : ℕ := byte y (55 + i)
def firstH (i : ℕ) : ℕ := if i = 0 then 0 else lastH y (i - 1)
def listed (i : ℕ) : List ℕ := (List.range' (firstH y i) (lastH y i - firstH y i)).map (byte y)
def Tests (order padding : Bool) : Prop := (∀ i < 6, firstH y i ≤ lastH y i ∧ lastH y i ≤ 55) ∧
  (order → ∀ i < 6, ∀ j, firstH y i < j → j < lastH y i → byte y (j - 1) < byte y j) ∧
  (padding → ∀ j, lastH y 5 ≤ j → j < 55 → byte y j = 0)
def marks : Vec 6 Bool := fun c =>
  decide (∃ j, firstH y c.divNat ≤ j ∧ j < lastH y c.divNat ∧ byte y j = c.modNat)
end

theorem unpackH_eq (order padding : Bool) (y : Bytes) :
    unpackH order padding y = if Tests y order padding then some (marks y) else none := by
  unfold unpackH
  dsimp only
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

theorem byte_lt (y : Bytes) (j : ℕ) : byte y j < 256 := (y.getD j 0).isLt

theorem mem_listed (y : Bytes) (i k : ℕ) :
    k ∈ listed y i ↔ ∃ j, firstH y i ≤ j ∧ j < lastH y i ∧ byte y j = k := by
  simp only [listed, List.mem_map, List.mem_range']
  constructor
  · rintro ⟨a, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨_, by omega, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨j, ⟨j - firstH y i, by omega, by omega⟩, rfl⟩

theorem listed_sorted {y : Bytes} {padding : Bool} (h : Tests y true padding) {i : ℕ} (hi : i < 6) :
    (listed y i).Pairwise (· < ·) := by
  have step : ∀ d j, firstH y i ≤ j → j + d + 1 < lastH y i → byte y j < byte y (j + d + 1) := by
    intro d
    induction d with
    | zero => intro j h1 h2; have := h.2.1 rfl i hi (j + 1) (by omega) (by omega); simpa using this
    | succ d ih =>
      intro j h1 h2
      have := h.2.1 rfl i hi (j + d + 2) (by omega) (by omega)
      have e : j + d + 2 - 1 = j + d + 1 := by omega
      rw [e] at this
      exact (ih j h1 (by omega)).trans (by simpa [show j + (d + 1) + 1 = j + d + 2 by omega] using this)
  unfold listed
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' ..)
  intro a b ha hb hab
  rw [List.mem_range'_1] at ha hb
  have := step (b - a - 1) a ha.1 (by omega)
  rwa [show a + (b - a - 1) + 1 = b by omega] at this

theorem length_listed (y : Bytes) (i : ℕ) : (listed y i).length = lastH y i - firstH y i := by simp [listed]

theorem listed_eq {y y' : Bytes} {p p' : Bool} (h : Tests y true p) (h' : Tests y' true p') (e : marks y = marks y')
    {i : ℕ} (hi : i < 6) : listed y i = listed y' i := by
  have s := listed_sorted h hi
  have s' := listed_sorted h' hi
  refine List.Perm.eq_of_pairwise' (s.imp le_of_lt) (s'.imp le_of_lt) ?_
  refine (List.perm_ext_iff_of_nodup s.nodup s'.nodup).2 fun k => ?_
  by_cases hk : k < 256
  · have := congrFun e ⟨256 * i + k, by omega⟩
    simp only [marks, decide_eq_decide] at this
    have d1 : (Fin.divNat (⟨256 * i + k, by omega⟩ : Fin (6 * 256)) : ℕ) = i := by
      simp only [Fin.coe_divNat]; omega
    have d2 : (Fin.modNat (⟨256 * i + k, by omega⟩ : Fin (6 * 256)) : ℕ) = k := by
      simp only [Fin.coe_modNat]; omega
    rw [d1, d2] at this
    rw [mem_listed, mem_listed]; exact this
  · rw [mem_listed, mem_listed]
    constructor <;> rintro ⟨j, -, -, rfl⟩ <;> exact absurd (byte_lt _ j) hk

theorem lastH_eq {y y' : Bytes} {p p' : Bool} (h : Tests y true p) (h' : Tests y' true p') (e : marks y = marks y') :
    ∀ i < 6, lastH y i = lastH y' i := by
  intro i
  induction i with
  | zero =>
    intro hi
    have := congrArg List.length (listed_eq h h' e hi)
    simp only [length_listed, firstH] at this
    simpa using this
  | succ i ih =>
    intro hi
    have := congrArg List.length (listed_eq h h' e hi)
    simp only [length_listed, firstH, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this
    have e1 := ih (by omega)
    have a := h.1 (i + 1) hi
    have a' := h'.1 (i + 1) hi
    simp only [firstH, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at a a'
    omega

theorem firstH_eq {y y' : Bytes} {p p' : Bool} (h : Tests y true p) (h' : Tests y' true p') (e : marks y = marks y')
    {i : ℕ} (hi : i < 6) : firstH y i = firstH y' i := by
  unfold firstH; split
  · rfl
  · exact lastH_eq h h' e (i - 1) (by omega)

theorem byte_eq {y y' : Bytes} (h : Tests y true true) (h' : Tests y' true true) (e : marks y = marks y') {j : ℕ}
    (hj : j < 61) : byte y j = byte y' j := by
  by_cases h55 : 55 ≤ j
  · have := lastH_eq h h' e (j - 55) (by omega)
    simp only [lastH, show 55 + (j - 55) = j by omega] at this
    exact this
  by_cases hl : j < lastH y 5
  · have ex : ∃ i, j < lastH y i := ⟨5, hl⟩
    let i := Nat.find ex
    have hi : j < lastH y i := Nat.find_spec ex
    have i6 : i < 6 := lt_of_le_of_lt (Nat.find_min' ex hl) (by norm_num)
    have hf : firstH y i ≤ j := by
      unfold firstH; split
      · exact Nat.zero_le _
      · exact not_lt.1 (Nat.find_min ex (show i - 1 < i by omega))
    have l := listed_eq h h' e i6
    have fe := firstH_eq h h' e i6
    have le := lastH_eq h h' e i i6
    have g := congrArg (fun l : List ℕ => l[j - firstH y i]?) l
    simp only [listed, List.getElem?_map] at g
    rw [List.getElem?_range' (by omega), List.getElem?_range' (by rw [← fe, ← le]; omega)] at g
    simpa [← fe, show firstH y i + (j - firstH y i) = j by omega] using g
  · have := lastH_eq h h' e 5 (by norm_num)
    rw [h.2.2 rfl j (by omega) (by omega), h'.2.2 rfl j (by omega) (by omega)]

theorem oneString : OneString := by
  intro y y' s hy hy'
  simp only [sigDecode_form] at hy hy'
  split at hy <;> split at hy' <;> try simp at hy hy'
  rename_i l l'
  obtain ⟨h, eh, rfl⟩ := hy
  obtain ⟨h2, eh2, e⟩ := hy'
  simp only [Sig.mk.injEq] at e
  obtain ⟨ect, ez, rfl⟩ := e
  rw [unpackH_eq] at eh eh2
  split at eh <;> split at eh2 <;> try simp at eh eh2
  rename_i t t'
  have em : marks (y.drop 3248) = marks (y'.drop 3248) := by
    rw [eh, eh2]
  have hz := unpackZ_inj _ _ (by simp [l]) (by simp [l']) ez.symm
  have hh : y.drop 3248 = y'.drop 3248 := by
    refine List.ext_getElem (by simp [l, l']) fun j hj hj' => ?_
    have hj61 : j < 61 := by simpa [l] using hj
    have := byte_eq t t' em hj61
    unfold byte at this
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at this
    exact Fin.ext this
  rw [← List.take_append_drop 48 y, ← List.take_append_drop 48 y', ect]
  congr 1
  rw [← List.take_append_drop 3200 (y.drop 48), ← List.take_append_drop 3200 (y'.drop 48), hz, List.drop_drop,
    List.drop_drop, hh]

end Shared.GamesRime.Strong
