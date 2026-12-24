import Refine.Aggregate.Proof.Messages.MathWords
open Aggregate.Iop.MessageClaim

open Aggregate.Iop.MessageClaim

namespace Refine.Aggregate.Codes

def headW (r len : ℕ) : W := BitVec.ofNat 64 (r + 2 ^ 16 * len)

def sameM (code : List W) (s p len : ℕ) : Prop :=
  (code.getD s 0 >>> 16).toNat = len ∧ (code.getD s 0 &&& 65535#64).toNat < 65535 ∧
    ∀ i < code.length, s + 1 + i < p → p + 1 + i < code.length →
      code.getD (s + 1 + i) 0 = code.getD (p + 1 + i) 0

instance (code : List W) (s p len : ℕ) : Decidable (sameM code s p len) := by
  unfold sameM; infer_instance

def grown (l : PackedList) (len : ℕ) (ws : List W) : List W := l.code ++ headW 1 len :: cutW len ws

def joined (l : PackedList) (s : ℕ) : PackedList :=
  { l with code := l.code.set s (l.code.getD s 0 + 1#64), starts := l.starts ++ [s] }

def fresh (l : PackedList) (len : ℕ) (ws : List W) : PackedList :=
  { l with
    code := grown l len ws, starts := l.starts ++ [l.code.length], most := max l.most (nw len),
    mixed := l.mixed || decide (((grown l len ws).getD 0 0 >>> 16).toNat ≠ len) }

def pushM (l : PackedList) (len : ℕ) (ws : List W) : PackedList :=
  match l.starts.getLast? with
  | some s => if sameM (grown l len ws) s l.code.length len then joined l s else fresh l len ws
  | none => fresh l len ws

def endedM (l : PackedList) : PackedList :=
  { l with count := l.starts.length, starts := if l.starts.getLast? = some 0 then [] else l.starts }

def emptyM : PackedList := ⟨0, [], [], 0, false⟩

def oneM (m : List Aggregate.Iop.MessageClaim.Octet) (count : ℕ) : PackedList :=
  if count = 0 then emptyM else ⟨count, headW count m.length :: chunks8 m, [], nw m.length, false⟩

def codeOf (qs : List (ℕ × List Aggregate.Iop.MessageClaim.Octet)) : List W :=
  qs.flatMap fun x => headW x.1 x.2.length :: chunks8 x.2

def Tail (starts : List ℕ) (R : MsgList) : Prop :=
  ∃ qs r m, runs R = qs ++ [(r, m)] ∧ r ≤ R.length ∧ m.length ≤ 207 ∧
    starts.getLast? = some (codeOf qs).length ∧ ∀ i < R.length,
      starts.getD i 0 = (codeOf qs).length ∨
        starts.getD i 0 + 1 + nw (R.getD i []).length ≤ (codeOf qs).length

structure Building (l : PackedList) (R : MsgList) : Prop where
  fits : Fits R
  code : l.code = Aggregate.Iop.MessageClaim.code R
  starts : l.starts.length = R.length
  run : ∀ i < R.length, RunAt l.code (l.starts.getD i 0) (R.getD i [])
  first : l.starts.getD 0 0 = 0
  most_ge : ∀ m ∈ R, nw m.length ≤ l.most
  most_le : l.most ≤ 26
  mixed : l.mixed = false → ∀ m ∈ R, m.length = (R.getD 0 []).length
  tail : R = [] ∨ Tail l.starts R

theorem headW_add (r k len : ℕ) : headW r len + BitVec.ofNat 64 k = headW (r + k) len := by
  unfold headW
  rw [← BitVec.ofNat_add]
  congr 1
  omega

theorem headW_toNat (r len : ℕ) (hr : r < 2 ^ 16) (hl : len ≤ 207) :
    (headW r len).toNat = r + 2 ^ 16 * len := by
  unfold headW
  rw [BitVec.toNat_ofNat]
  omega

theorem headW_len (r len : ℕ) (hr : r < 2 ^ 16) (hl : len ≤ 207) : (headW r len >>> 16).toNat = len := by
  rw [BitVec.toNat_ushiftRight, headW_toNat r len hr hl, Nat.shiftRight_eq_div_pow]
  omega

theorem headW_count (r len : ℕ) (hr : r < 2 ^ 16) (hl : len ≤ 207) :
    (headW r len &&& 65535#64).toNat = r := by
  rw [BitVec.toNat_and, headW_toNat r len hr hl, show (65535#64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem getD_snoc {α : Type} (l : List α) (a d : α) (i : ℕ) (h : i < l.length) :
    (l ++ [a]).getD i d = l.getD i d := List.getD_append _ _ _ _ h

theorem getD_snoc_last {α : Type} (l : List α) (a d : α) : (l ++ [a]).getD l.length d = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_head (pre : List W) (h : W) (t : List W) : (pre ++ h :: t).getD pre.length 0 = h := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_body (pre : List W) (h : W) (t : List W) (i : ℕ) :
    (pre ++ h :: t).getD (pre.length + 1 + i) 0 = t.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega), show pre.length + 1 + i - pre.length = i + 1 by omega,
    List.getD_cons_succ]

theorem RunAt.new (pre : List W) (r : ℕ) (m : List Aggregate.Iop.MessageClaim.Octet) (hr : r < 2 ^ 16) (hm : m.length ≤ 207) :
    RunAt (pre ++ headW r m.length :: chunks8 m) pre.length m where
  fits := by simp [chunks8_length]; omega
  len := by rw [getD_head, headW_len r _ hr hm]
  body i _ := getD_body _ _ _ _

theorem RunAt.before {pre t : List W} {s : ℕ} {m : List Aggregate.Iop.MessageClaim.Octet} (h : RunAt (pre ++ t) s m) (t' : List W)
    (hs : s + 1 + nw m.length ≤ pre.length) : RunAt (pre ++ t') s m where
  fits := by rw [List.length_append]; omega
  len := by
    have := h.len
    rwa [List.getD_append _ _ _ _ (by omega), ← List.getD_append _ t' _ _ (by omega)] at this
  body i hi := by
    have := h.body i hi
    rwa [List.getD_append _ _ _ _ (by omega), ← List.getD_append _ t' _ _ (by omega)] at this

theorem RunAt.append {code : List W} {s : ℕ} {m : List Aggregate.Iop.MessageClaim.Octet} (h : RunAt code s m) (t : List W) :
    RunAt (code ++ t) s m :=
  RunAt.before (t := []) (by simpa using h) t h.fits

theorem RunAt.slice {code : List W} {s : ℕ} {m : List Aggregate.Iop.MessageClaim.Octet} (h : RunAt code s m) :
    (code.drop (s + 1)).take (nw m.length) = chunks8 m := by
  have hf := h.fits
  rw [chunks8_eq]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < nw m.length := by simpa using h2
    have := h.body i hi
    rw [List.getD_eq_getElem _ _ (by omega)] at this
    simp [this]

theorem RunAt.cut {code : List W} {s : ℕ} {m : List Aggregate.Iop.MessageClaim.Octet} (h : RunAt code s m) :
    cutW m.length (code.drop (s + 1)) = chunks8 m := by
  rw [← List.take_append_drop (nw m.length) (code.drop (s + 1)), h.slice, cutW_append]

theorem RunAt.unique {code : List W} {s : ℕ} {m m' : List Aggregate.Iop.MessageClaim.Octet} (h : RunAt code s m)
    (h' : RunAt code s m') : m = m' := by
  have e : m.length = m'.length := h.len.symm.trans h'.len
  exact chunks8_inj e (by rw [← h.slice, ← h'.slice, e])

theorem code_eq (R : MsgList) : code R = codeOf (runs R) := rfl

theorem codeOf_snoc (qs : List (ℕ × List Aggregate.Iop.MessageClaim.Octet)) (r : ℕ) (m : List Aggregate.Iop.MessageClaim.Octet) :
    codeOf (qs ++ [(r, m)]) = codeOf qs ++ headW r m.length :: chunks8 m := by
  simp [codeOf]

theorem runs_cons (a : List Aggregate.Iop.MessageClaim.Octet) (R : MsgList) (r : ℕ) (m : List Aggregate.Iop.MessageClaim.Octet) (rest : List (ℕ × List Aggregate.Iop.MessageClaim.Octet))
    (h : runs R = (r, m) :: rest) :
    runs (a :: R) = if a = m then (r + 1, a) :: rest else (1, a) :: (r, m) :: rest := by
  rw [runs, h]

theorem runs_ne_nil (a : List Aggregate.Iop.MessageClaim.Octet) (R : MsgList) : runs (a :: R) ≠ [] := by
  rw [runs]
  split
  · split_ifs <;> simp
  · simp

theorem runs_snoc (a : List Aggregate.Iop.MessageClaim.Octet) : ∀ (R : MsgList) (qs : List (ℕ × List Aggregate.Iop.MessageClaim.Octet)) (r : ℕ) (m : List Aggregate.Iop.MessageClaim.Octet),
    runs R = qs ++ [(r, m)] →
    runs (R ++ [a]) = if a = m then qs ++ [(r + 1, m)] else qs ++ [(r, m), (1, a)]
  | [], qs, r, m, h => by simp [runs] at h
  | [b], qs, r, m, h => by
    have e : runs [b] = [] ++ [(1, b)] := by simp [runs]
    rw [e] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    obtain ⟨rfl, rfl⟩ : 1 = r ∧ b = m := by simpa using h2
    subst h1
    have e' : runs [a] = [(1, a)] := by simp [runs]
    rw [show [b] ++ [a] = b :: [a] from rfl, runs_cons b [a] 1 a [] e']
    by_cases c : a = b
    · simp [c]
    · simp [c, Ne.symm c]
  | b :: c :: R, qs, r, m, h => by
    obtain ⟨qs', ⟨r', m'⟩, e⟩ := (List.eq_nil_or_concat' (runs (c :: R))).resolve_left (runs_ne_nil c R)
    have ih := runs_snoc a (c :: R) qs' r' m' e
    rw [show (b :: c :: R) ++ [a] = b :: ((c :: R) ++ [a]) from rfl]
    cases qs' with
    | nil =>
      rw [runs_cons b _ r' m' [] e] at h
      by_cases c1 : b = m'
      · rw [if_pos c1, ← List.nil_append [_]] at h
        obtain ⟨h1, h2⟩ := List.append_inj' h rfl
        obtain ⟨rfl, rfl⟩ : r' + 1 = r ∧ b = m := by simpa using h2
        subst h1 c1
        by_cases c2 : a = b
        · rw [if_pos c2] at ih ⊢
          rw [runs_cons b _ _ _ _ ih]; simp
        · rw [if_neg c2] at ih ⊢
          rw [runs_cons b _ _ _ _ ih]; simp
      · rw [if_neg c1, show [(1, b), (r', m')] = [(1, b)] ++ [(r', m')] from rfl] at h
        obtain ⟨h1, h2⟩ := List.append_inj' h rfl
        obtain ⟨rfl, rfl⟩ : r' = r ∧ m' = m := by simpa using h2
        subst h1
        by_cases c2 : a = m'
        · rw [if_pos c2] at ih ⊢
          rw [runs_cons b _ _ _ _ ih]; simp [c1]
        · rw [if_neg c2] at ih ⊢
          rw [runs_cons b _ _ _ _ ih]; simp [c1]
    | cons x qs' =>
      obtain ⟨r0, m0⟩ := x
      rw [runs_cons b _ r0 m0 (qs' ++ [(r', m')]) e] at h
      by_cases c1 : b = m0
      · rw [if_pos c1, ← List.cons_append] at h
        obtain ⟨h1, h2⟩ := List.append_inj' h rfl
        obtain ⟨rfl, rfl⟩ : r' = r ∧ m' = m := by simpa using h2
        subst h1
        by_cases c2 : a = m'
        · rw [if_pos c2] at ih ⊢
          rw [runs_cons b _ _ _ _ ih]; simp [c1]
        · rw [if_neg c2] at ih ⊢
          rw [runs_cons b _ _ _ _ ih]; simp [c1]
      · rw [if_neg c1, ← List.cons_append, ← List.cons_append] at h
        obtain ⟨h1, h2⟩ := List.append_inj' h rfl
        obtain ⟨rfl, rfl⟩ : r' = r ∧ m' = m := by simpa using h2
        subst h1
        by_cases c2 : a = m'
        · rw [if_pos c2] at ih ⊢
          rw [runs_cons b _ _ _ _ ih]; simp [c1]
        · rw [if_neg c2] at ih ⊢
          rw [runs_cons b _ _ _ _ ih]; simp [c1]

theorem code_length_le (R : MsgList) (h : ∀ m ∈ R, m.length ≤ 207) :
    (code R).length ≤ 27 * R.length := by
  induction R with
  | nil => simp [code, runs]
  | cons a R ih =>
    have ih := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
    have ha : nw a.length ≤ 26 := by have := h a List.mem_cons_self; unfold nw; omega
    rw [code_eq] at ih ⊢
    cases e : runs R with
    | nil =>
      rw [runs, e]
      simp [codeOf, chunks8_length]
      omega
    | cons x rest =>
      obtain ⟨r, m⟩ := x
      rw [runs_cons a R r m rest e]
      rw [e] at ih
      split_ifs with c
      · subst c
        simp only [codeOf, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        omega
      · simp only [codeOf, List.flatMap_cons, List.length_append, List.length_cons, chunks8_length] at ih ⊢
        omega

theorem runs_replicate (m : List Aggregate.Iop.MessageClaim.Octet) (n : ℕ) : runs (List.replicate (n + 1) m) = [(n + 1, m)] := by
  induction n with
  | zero => simp [runs]
  | succ n ih => rw [List.replicate_succ, runs_cons m _ _ _ _ ih, if_pos rfl]

theorem building_empty : Building emptyM [] where
  fits := by simp [Fits]
  code := by simp [emptyM, code, runs]
  starts := rfl
  run i hi := by simp at hi
  first := rfl
  most_ge := by simp
  most_le := by simp [emptyM]
  mixed := by simp
  tail := Or.inl rfl

theorem fits_snoc {R : MsgList} (h : Fits R) {m : List Aggregate.Iop.MessageClaim.Octet} (hm : m.length ≤ 207) (hR : R.length + 1 < 2 ^ 16) :
    Fits (R ++ [m]) := by
  refine ⟨by simpa using hR, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact h.2 x hx
  · rw [List.mem_singleton.mp hx]; exact hm

theorem Building.fresh {l : PackedList} {R : MsgList} (h : Building l R) (m : List Aggregate.Iop.MessageClaim.Octet) (ws : List W)
    (hm : m.length ≤ 207) (hR : R.length + 1 < 2 ^ 16) (hw : cutW m.length ws = chunks8 m)
    (hr : runs (R ++ [m]) = runs R ++ [(1, m)]) : Building (Codes.fresh l m.length ws) (R ++ [m]) := by
  have hg : grown l m.length ws = l.code ++ headW 1 m.length :: chunks8 m := by rw [grown, hw]
  have hs := h.starts
  have run : ∀ i < (R ++ [m]).length, RunAt (grown l m.length ws)
      ((l.starts ++ [l.code.length]).getD i 0) ((R ++ [m]).getD i []) := by
    intro i hi
    rw [hg]
    by_cases c : i < R.length
    · rw [getD_snoc _ _ _ _ c, getD_snoc _ _ _ _ (hs ▸ c)]
      exact (h.run i c).append _
    · obtain rfl : i = R.length := by simp at hi; omega
      rw [getD_snoc_last, ← hs, getD_snoc_last]
      exact RunAt.new _ _ _ (by norm_num) hm
  have first : (l.starts ++ [l.code.length]).getD 0 0 = 0 := by
    by_cases c : 0 < R.length
    · rw [getD_snoc _ _ _ _ (hs ▸ c)]; exact h.first
    · obtain rfl : R = [] := List.length_eq_zero_iff.mp (by omega)
      have e : l.starts = [] := List.length_eq_zero_iff.mp hs
      rw [e, h.code]
      simp [Aggregate.Iop.MessageClaim.code, runs]
  refine ⟨fits_snoc h.fits hm hR, ?_, by simp [Codes.fresh, hs], run, first, ?_, ?_, ?_, Or.inr ?_⟩
  · show grown l m.length ws = _
    rw [hg, code_eq, hr, codeOf_snoc, h.code, code_eq]
  · intro x hx
    show _ ≤ max l.most (nw m.length)
    rcases List.mem_append.mp hx with hx | hx
    · exact le_max_of_le_left (h.most_ge x hx)
    · rw [List.mem_singleton.mp hx]; exact le_max_right _ _
  · show max l.most (nw m.length) ≤ 26
    exact max_le h.most_le (by unfold nw; omega)
  · intro hx x hxm
    have hx : (l.mixed || decide (((grown l m.length ws).getD 0 0 >>> 16).toNat ≠ m.length)) = false := hx
    have r0 := (run 0 (by simp)).len
    rw [first] at r0
    rw [r0] at hx
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hx
    rcases List.mem_append.mp hxm with hxm | hxm
    · rw [getD_snoc _ _ _ _ (List.length_pos_of_mem hxm)]
      exact h.mixed hx.1 x hxm
    · rw [List.mem_singleton.mp hxm]; exact hx.2.symm
  · refine ⟨runs R, 1, m, hr, by simp, hm, ?_, fun i hi => ?_⟩
    · rw [← code_eq, ← h.code]; simp [Codes.fresh]
    · rw [← code_eq, ← h.code]
      show (l.starts ++ [l.code.length]).getD i 0 = _ ∨ (l.starts ++ [l.code.length]).getD i 0 + _ + _ ≤ _
      by_cases c : i < R.length
      · rw [getD_snoc _ _ _ _ c, getD_snoc _ _ _ _ (hs ▸ c)]
        exact Or.inr (h.run i c).fits
      · obtain rfl : i = R.length := by simp at hi; omega
        rw [← hs, getD_snoc_last]
        exact Or.inl rfl

theorem Building.joined {l : PackedList} {R : MsgList} (h : Building l R) (m : List Aggregate.Iop.MessageClaim.Octet) (hm : m.length ≤ 207)
    (hR : R.length + 1 < 2 ^ 16) (qs : List (ℕ × List Aggregate.Iop.MessageClaim.Octet)) (r : ℕ) (hq : runs R = qs ++ [(r, m)])
    (hr : r ≤ R.length) (hl : l.starts.getLast? = some (codeOf qs).length)
    (ht : ∀ i < R.length, l.starts.getD i 0 = (codeOf qs).length ∨
      l.starts.getD i 0 + 1 + nw (R.getD i []).length ≤ (codeOf qs).length) :
    Building (Codes.joined l (codeOf qs).length) (R ++ [m]) := by
  have hs := h.starts
  have hc : l.code = codeOf qs ++ headW r m.length :: chunks8 m := by
    rw [h.code, code_eq, hq, codeOf_snoc]
  have hn : (Codes.joined l (codeOf qs).length).code = codeOf qs ++ headW (r + 1) m.length :: chunks8 m := by
    show l.code.set _ (l.code.getD _ 0 + 1#64) = _
    rw [hc, getD_head, headW_add r 1]
    simp
  have hp : 0 < R.length := by
    rw [← hs]
    exact List.length_pos_of_mem (List.mem_of_getLast? hl)
  have hlast : R.getD (R.length - 1) [] = m := by
    have a := h.run (R.length - 1) (by omega)
    have e : l.starts.getD (R.length - 1) 0 = (codeOf qs).length := by
      rw [List.getLast?_eq_getElem?, hs] at hl
      simp [List.getD_eq_getElem?_getD, hl]
    rw [e, hc] at a
    exact a.unique (RunAt.new _ _ _ (by omega) hm)
  have hmem : m ∈ R := by
    rw [← hlast, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hsn : runs (R ++ [m]) = qs ++ [(r + 1, m)] := by rw [runs_snoc m R qs r m hq, if_pos rfl]
  refine ⟨fits_snoc h.fits hm hR, ?_, by simp [Codes.joined, hs], fun i hi => ?_, ?_, ?_, h.most_le,
    ?_, Or.inr ?_⟩
  · rw [hn, code_eq, hsn, codeOf_snoc]
  · rw [hn]
    show RunAt _ ((l.starts ++ [(codeOf qs).length]).getD i 0) _
    by_cases c : i < R.length
    · rw [getD_snoc _ _ _ _ c, getD_snoc _ _ _ _ (hs ▸ c)]
      have a := h.run i c
      rw [hc] at a
      rcases ht i c with e | e
      · rw [e] at a ⊢
        rw [a.unique (RunAt.new _ _ _ (by omega) hm)]
        exact RunAt.new _ _ _ (by omega) hm
      · exact a.before _ e
    · obtain rfl : i = R.length := by simp at hi; omega
      rw [getD_snoc_last, ← hs, getD_snoc_last]
      exact RunAt.new _ _ _ (by omega) hm
  · show (l.starts ++ [_]).getD 0 0 = 0
    rw [getD_snoc _ _ _ _ (hs ▸ hp)]
    exact h.first
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.most_ge x hx
    · rw [List.mem_singleton.mp hx]; exact h.most_ge m hmem
  · intro hx x hxm
    rw [getD_snoc _ _ _ _ hp]
    rcases List.mem_append.mp hxm with hxm | hxm
    · exact h.mixed hx x hxm
    · rw [List.mem_singleton.mp hxm]; exact h.mixed hx m hmem
  · refine ⟨qs, r + 1, m, hsn, by simp; omega, hm, by simp [Codes.joined], fun i hi => ?_⟩
    show (l.starts ++ [_]).getD i 0 = _ ∨ (l.starts ++ [_]).getD i 0 + _ + _ ≤ _
    by_cases c : i < R.length
    · rw [getD_snoc _ _ _ _ c, getD_snoc _ _ _ _ (hs ▸ c)]
      exact ht i c
    · obtain rfl : i = R.length := by simp at hi; omega
      rw [← hs, getD_snoc_last]
      exact Or.inl rfl

theorem sameM_iff (pre : List W) (r : ℕ) (m m' : List Aggregate.Iop.MessageClaim.Octet) (hr : r < 65535) (hm : m.length ≤ 207)
    (hm' : m'.length ≤ 207) :
    sameM ((pre ++ headW r m'.length :: chunks8 m') ++ headW 1 m.length :: chunks8 m) pre.length
      (pre ++ headW r m'.length :: chunks8 m').length m.length ↔ m = m' := by
  have a := (RunAt.new pre r m' (by omega) hm').append (headW 1 m.length :: chunks8 m)
  have b := RunAt.new (pre ++ headW r m'.length :: chunks8 m') 1 m (by omega) hm
  have hl : (pre ++ headW r m'.length :: chunks8 m').length = pre.length + 1 + nw m'.length := by
    simp [chunks8_length]; omega
  have hL : ((pre ++ headW r m'.length :: chunks8 m') ++ headW 1 m.length :: chunks8 m).length =
      pre.length + 1 + nw m'.length + 1 + nw m.length := by
    simp [chunks8_length]; omega
  constructor
  · rintro ⟨h1, -, h3⟩
    have e : m'.length = m.length := a.len.symm.trans h1
    refine chunks8_inj e.symm ?_
    rw [chunks8_eq, chunks8_eq, e]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [← b.body i hi, ← a.body i (e ▸ hi)]
    exact (h3 i (by omega) (by rw [hl, e]; omega) (by omega)).symm
  · rintro rfl
    refine ⟨a.len, ?_, fun i _ h2 _ => ?_⟩
    · rw [List.append_assoc, List.cons_append, getD_head, headW_count r _ (by omega) hm]
      exact hr
    · rw [a.body i (by omega), b.body i (by omega)]

theorem Building.push {l : PackedList} {R : MsgList} (h : Building l R) (m : List Aggregate.Iop.MessageClaim.Octet) (ws : List W)
    (hm : m.length ≤ 207) (hR : R.length + 1 < 2 ^ 16) (hw : cutW m.length ws = chunks8 m) :
    Building (pushM l m.length ws) (R ++ [m]) := by
  rcases h.tail with rfl | ⟨qs, r, m', hq, hr, hm', hl, ht⟩
  · have e : l.starts = [] := List.length_eq_zero_iff.mp h.starts
    have : pushM l m.length ws = Codes.fresh l m.length ws := by simp [pushM, e]
    rw [this]
    exact h.fresh m ws hm hR hw (by simp [runs])
  · have hc : l.code = codeOf qs ++ headW r m'.length :: chunks8 m' := by
      rw [h.code, code_eq, hq, codeOf_snoc]
    have hi : sameM (grown l m.length ws) (codeOf qs).length l.code.length m.length ↔ m = m' := by
      rw [grown, hw, hc]
      exact sameM_iff _ r m m' (by omega) hm hm'
    simp only [pushM, hl]
    by_cases c : m = m'
    · rw [if_pos (hi.mpr c)]
      subst c
      exact h.joined m hm hR qs r hq hr hl ht
    · rw [if_neg fun x => c (hi.mp x)]
      exact h.fresh m ws hm hR hw (by rw [runs_snoc m R qs r m' hq, if_neg c, hq]; simp)

theorem Building.last {l : PackedList} {R : MsgList} (h : Building l R) {s : ℕ} (hs : l.starts.getLast? = some s) :
    s < l.code.length ∧ (l.code.getD s 0).toNat < 2 ^ 24 := by
  rcases h.tail with rfl | ⟨qs, r, m, hq, hr, hm, hl, -⟩
  · have e : l.starts = [] := List.length_eq_zero_iff.mp h.starts
    simp [e] at hs
  · obtain rfl : (codeOf qs).length = s := Option.some.inj (hl.symm.trans hs)
    have := h.fits.1
    rw [h.code, code_eq, hq, codeOf_snoc, getD_head, headW_toNat r _ (by omega) hm]
    exact ⟨by simp, by omega⟩

theorem Building.ended {l : PackedList} {R : MsgList} (h : Building l R) : (endedM l).Ok R := by
  refine ⟨h.fits, h.starts, h.code, ?_, fun i hi => ?_, ?_, h.most_ge, h.most_le, h.mixed⟩
  · simp only [endedM]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr h.starts
  · simp only [endedM]
    split_ifs with c
    · rcases h.tail with rfl | ⟨qs, r, m, -, -, -, hl, ht⟩
      · simp at hi
      · have e : (codeOf qs).length = 0 := Option.some.inj (hl.symm.trans c)
        have z : l.starts.getD i 0 = 0 := by have := ht i hi; omega
        have := h.run i hi
        rwa [z] at this
    · exact h.run i hi
  · simp only [endedM]
    split_ifs
    · rfl
    · exact h.first

theorem oneM_ok (m : List Aggregate.Iop.MessageClaim.Octet) (count : ℕ) (hm : m.length ≤ 207) (hc : count < 2 ^ 16) :
    (oneM m count).Ok (List.replicate count m) := by
  cases count with
  | zero => exact building_empty.ended
  | succ n =>
    have hg : ∀ i < n + 1, (List.replicate (n + 1) m).getD i [] = m := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    rw [oneM, if_neg (by omega)]
    refine ⟨⟨by simpa using hc, fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hm⟩, by simp, ?_,
      Or.inl rfl, fun i hi => ?_, rfl, fun x hx => by rw [List.eq_of_mem_replicate hx], ?_,
      fun _ x hx => by rw [List.eq_of_mem_replicate hx, hg 0 (by omega)]⟩
    · rw [code_eq, runs_replicate]; simp [codeOf]
    · rw [hg i (by simpa using hi)]
      exact RunAt.new [] _ m hc hm
    · show nw m.length ≤ 26
      unfold nw; omega

theorem PackedList.Ok.all_eq {l : PackedList} {R : MsgList} (h : l.Ok R) (hs : l.starts = []) :
    ∀ m ∈ R, m = R.getD 0 [] := by
  intro m hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have a := h.run i hi
  have b := h.run 0 (by omega)
  rw [hs] at a b
  rw [List.getD_eq_getElem _ _ hi] at a
  exact RunAt.unique (s := 0) (by simpa using a) (by simpa using b)

theorem Building.code_le {l : PackedList} {R : MsgList} (h : Building l R) : l.code.length ≤ 27 * R.length := by
  rw [h.code]
  exact code_length_le R h.fits.2

theorem PackedList.Ok.run_zero {l : PackedList} {R : MsgList} (h : l.Ok R) (hR : 0 < R.length) :
    RunAt l.code 0 (R.getD 0 []) := by
  have := h.run 0 hR
  rwa [h.first] at this

end Refine.Aggregate.Codes
