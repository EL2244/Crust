import NistP.Machine.Strict.EvalSound
/-! # Soundness of the memory of `Check.lean` -/
namespace Isa.Strict
open Isa.Core X86
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- A byte of the stack in the plain run (x) and in the watched run (y); `t`: others have written it last. -/
def Cell.R (X : Ctx) : Cell → Byte → Byte → Prop → Prop
  | .same, x, y, _ => y = x
  | .stale, x, y, t => ¬ t → y = x
  | .junk, _, _, _ => True
  | .byte b, x, y, _ => x = b ∧ y = b
  | .part b o k, x, y, _ => x = byteOf [X.β b + o] k ∧ y = x

theorem Cell.R.eq {X : Ctx} {c : Cell} {x y : Byte} {t : Prop} (h : Cell.R X c x y t) (hf : c.firm = true) : y = x := by
  cases c with
  | same => exact h
  | stale => simp [Cell.firm] at hf
  | junk => simp [Cell.firm] at hf
  | byte b => exact h.2.trans h.1.symm
  | part b o k => exact h.2

/-- The cells hold the bytes from `a` on. -/
def CellsR (X : Ctx) (mP mH : Mem) (th : W → Prop) (cs : List Cell) (a : W) : Prop :=
  ∀ j, j < cs.length → Cell.R X (cs.getD j .junk) (mP (a + BitVec.ofNat 64 j)) (mH (a + BitVec.ofNat 64 j)) (th (a + BitVec.ofNat 64 j))

theorem CellsR.tail {X mP mH th} {c : Cell} {cs : List Cell} {a : W} (h : CellsR X mP mH th (c :: cs) a) :
    CellsR X mP mH th cs (a + 1) := by
  intro j hj
  have := h (j + 1) (by simp; omega)
  rw [Abi.ofNat_succ]; simpa using this

theorem CellsR.head {X mP mH th} {c : Cell} {cs : List Cell} {a : W} (h : CellsR X mP mH th (c :: cs) a) :
    Cell.R X c (mP a) (mH a) (th a) := by
  have := h 0 (by simp)
  simpa using this

theorem readNat_firm {X mP mH th} : ∀ (cs : List Cell) (a : W), cs.all Cell.firm = true → CellsR X mP mH th cs a →
    mH.readNat a cs.length = mP.readNat a cs.length
  | [], _, _, _ => rfl
  | c :: cs, a, hf, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    simp only [List.length_cons, Mem.readNat]
    rw [h.head.eq hf.1, readNat_firm cs (a + 1) hf.2 h.tail]

theorem readNat_bytes {X mP mH th} : ∀ (cs : List Cell) (a : W) (N : Nat), bytesNat cs = some N → CellsR X mP mH th cs a →
    mP.readNat a cs.length = N ∧ mH.readNat a cs.length = N
  | [], _, N, e, _ => by simp [bytesNat] at e; subst e; simp [Mem.readNat]
  | c :: cs, a, N, e, h => by
    cases c with
    | byte b =>
      simp only [bytesNat, Option.map_eq_some_iff] at e
      obtain ⟨n, e1, rfl⟩ := e
      obtain ⟨h1, h2⟩ := readNat_bytes cs (a + 1) n e1 h.tail
      have h0 := h.head
      simp only [Cell.R] at h0
      refine ⟨?_, ?_⟩
      · show (mP a).toNat + 256 * mP.readNat (a + 1) cs.length = b.toNat + 256 * n
        rw [h1, h0.1]
      · show (mH a).toNat + 256 * mH.readNat (a + 1) cs.length = b.toNat + 256 * n
        rw [h2, h0.2]
    | _ => simp [bytesNat] at e

theorem byte_of_word (m : Mem) (a : W) (j : Nat) (hj : j < 8) :
    byteOf [BitVec.ofNat 64 (m.readNat a 8)] j = m (a + BitVec.ofNat 64 j) := by
  apply BitVec.eq_of_toNat_eq
  rw [Abi.byteOf_one _ _ hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Abi.readNat_lt m a 8), Abi.readNat_byte _ _ _ _ hj]

theorem word_of_bytes (m : Mem) (a w : W) (h : ∀ j, j < 8 → m (a + BitVec.ofNat 64 j) = byteOf [w] j) :
    BitVec.ofNat 64 (m.readNat a 8) = w :=
  Abi.eq_of_bytes _ _ fun j hj => by rw [byte_of_word _ _ _ hj, h j hj]

theorem isWord_spec {b : Base} {o : W} {cs : List Cell} (h : isWord b o cs = true) :
    cs.length = 8 ∧ ∀ j, j < 8 → cs.getD j .junk = .part b o j := by
  simp only [isWord, beq_iff_eq] at h
  subst h
  refine ⟨by simp, fun j hj => ?_⟩
  simp [List.getD_eq_getElem?_getD, hj]

theorem firm_sound {X : Ctx} {mP mH : Mem} {th : W → Prop} (cs : List Cell) (a : W) (h : CellsR X mP mH th cs a) :
    V.R X (if cs.all Cell.firm = true then V.same else V.junk) (BitVec.ofNat 64 (mP.readNat a cs.length))
      (BitVec.ofNat 64 (mH.readNat a cs.length)) := by
  split
  · rename_i hf; show _ = _; rw [readNat_firm cs a hf h]
  · trivial

theorem wordBytes_sound {X : Ctx} {mP mH : Mem} {th : W → Prop} (cs : List Cell) (a : W) (h : CellsR X mP mH th cs a) :
    V.R X (wordBytes cs) (BitVec.ofNat 64 (mP.readNat a cs.length)) (BitVec.ofNat 64 (mH.readNat a cs.length)) := by
  unfold wordBytes
  split
  · rename_i N hN
    obtain ⟨h1, h2⟩ := readNat_bytes cs a N hN h
    rw [h1, h2]; exact ⟨rfl, rfl⟩
  · exact firm_sound cs a h

theorem wordOf_sound {X : Ctx} {mP mH : Mem} {th : W → Prop} (cs : List Cell) (a : W) (h : CellsR X mP mH th cs a) :
    V.R X (wordOf cs) (BitVec.ofNat 64 (mP.readNat a cs.length)) (BitVec.ofNat 64 (mH.readNat a cs.length)) := by
  match cs, h with
  | .part b o 0 :: r, h =>
    show V.R X (if isWord b o (.part b o 0 :: r) then .p b o else if (Cell.part b o 0 :: r).all Cell.firm then .same else .junk) _ _
    split
    · rename_i hw
      obtain ⟨hl, hc⟩ := isWord_spec hw
      have hP : ∀ j, j < 8 → mP (a + BitVec.ofNat 64 j) = byteOf [X.β b + o] j := fun j hj => by
        have := h j (by omega); rw [hc j hj] at this; exact this.1
      have hH : ∀ j, j < 8 → mH (a + BitVec.ofNat 64 j) = byteOf [X.β b + o] j := fun j hj => by
        have := h j (by omega); rw [hc j hj] at this; exact this.2.trans this.1
      rw [hl]
      exact ⟨word_of_bytes mP a _ hP, (word_of_bytes mH a _ hH).trans (word_of_bytes mP a _ hP).symm⟩
    · exact firm_sound _ a h
  | [], h => exact wordBytes_sound [] a h
  | .part b o (k + 1) :: r, h => exact wordBytes_sound _ a h
  | .same :: r, h => exact wordBytes_sound _ a h
  | .stale :: r, h => exact wordBytes_sound _ a h
  | .junk :: r, h => exact wordBytes_sound _ a h
  | .byte x :: r, h => exact wordBytes_sound _ a h


/-! ## Arrays -/

theorem getD_toArray {α} (l : List α) (k : Nat) (d : α) : l.toArray.getD k d = l.getD k d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem getD_set! {α} (a : Array α) (i j : Nat) (v d : α) :
    (a.set! i v).getD j d = if i = j ∧ j < a.size then v else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j <;> by_cases h2 : j < a.size <;> simp [h1, h2]

theorem getD_modify {α} (a : Array α) (i j : Nat) (f : α → α) (d : α) :
    (a.modify i f).getD j d = if i = j ∧ j < a.size then f (a.getD j d) else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h1 : i = j <;> by_cases h2 : j < a.size <;> simp [h1, h2, Array.getElem?_eq_none]

theorem foldl_set_size {α} (f : Nat → α) (o : Nat) : ∀ (n : Nat) (a : Array α),
    ((List.range n).foldl (fun a j => a.set! (o + j) (f j)) a).size = a.size
  | 0, _ => rfl
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Array.size_set!]
    exact foldl_set_size f o n a

theorem foldl_set_getD {α} (f : Nat → α) (o : Nat) (d : α) : ∀ (n : Nat) (a : Array α) (q : Nat), o + n ≤ a.size →
    ((List.range n).foldl (fun a j => a.set! (o + j) (f j)) a).getD q d = if o ≤ q ∧ q < o + n then f (q - o) else a.getD q d
  | 0, a, q, _ => by simp; intro h1 h2; omega
  | n + 1, a, q, h => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [getD_set!, foldl_set_size, foldl_set_getD f o d n a q (by omega)]
    by_cases e : o + n = q
    · subst e; simp; omega
    · have : ¬ (o ≤ q ∧ q < o + n) ↔ ¬ (o ≤ q ∧ q < o + (n + 1)) := by omega
      by_cases h2 : o ≤ q ∧ q < o + n
      · simp [e, h2, show o ≤ q ∧ q < o + (n + 1) by omega]
      · simp [e, h2, this.1 h2]

theorem foldl_modify_size {α} (g : α → α) (o : Nat) : ∀ (n : Nat) (a : Array α),
    ((List.range n).foldl (fun a j => a.modify (o + j) g) a).size = a.size
  | 0, _ => rfl
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Array.size_modify]
    exact foldl_modify_size g o n a

theorem foldl_modify_getD {α} (g : α → α) (o : Nat) (d : α) : ∀ (n : Nat) (a : Array α) (q : Nat),
    ((List.range n).foldl (fun a j => a.modify (o + j) g) a).getD q d =
      if o ≤ q ∧ q < o + n ∧ q < a.size then g (a.getD q d) else a.getD q d
  | 0, a, q => by simp; intro h1 h2; omega
  | n + 1, a, q => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [getD_modify, foldl_modify_size, foldl_modify_getD g o d n a q]
    by_cases e : o + n = q
    · subst e; by_cases h : o + n < a.size <;> simp [h]
    · by_cases h2 : o ≤ q ∧ q < o + n ∧ q < a.size
      · simp [e, h2, show o ≤ q ∧ q < o + (n + 1) ∧ q < a.size by omega]
      · simp [e, h2, show ¬ (o ≤ q ∧ q < o + (n + 1) ∧ q < a.size) by omega]

theorem storeStk_size (stk : Array Cell) (o size : Nat) (ws : List V) : (storeStk stk o size ws).size = stk.size :=
  foldl_set_size _ _ _ _

theorem storeStk_getD (stk : Array Cell) (o size : Nat) (ws : List V) (q : Nat) (h : o + size ≤ stk.size) :
    (storeStk stk o size ws).getD q .junk =
      if o ≤ q ∧ q < o + size then cellOf (ws.getD ((q - o) / 8) (.c 0)) ((q - o) % 8) else stk.getD q .junk :=
  foldl_set_getD _ _ _ _ _ _ h

def staleOf (c : Cell) : Cell := if c = .junk then .junk else .stale

theorem staleFrom_size (stk : Array Cell) (lo hi : Nat) : (staleFrom stk lo hi).size = stk.size :=
  foldl_modify_size _ _ _ _

theorem staleFrom_getD (stk : Array Cell) (lo hi q : Nat) :
    (staleFrom stk lo hi).getD q .junk = if lo ≤ q ∧ q < hi ∧ q < stk.size then staleOf (stk.getD q .junk) else stk.getD q .junk := by
  unfold staleFrom
  rw [foldl_modify_getD]
  by_cases h : lo ≤ q ∧ q < hi ∧ q < stk.size
  · simp [h, show lo ≤ q ∧ q < lo + (hi - lo) ∧ q < stk.size by omega, staleOf]
  · simp [h, show ¬ (lo ≤ q ∧ q < lo + (hi - lo) ∧ q < stk.size) by omega]

theorem staleOf_R {X : Ctx} {c : Cell} {x y : Byte} {t : Prop} (h : Cell.R X c x y t) : Cell.R X (staleOf c) x y t := by
  unfold staleOf
  split
  · trivial
  · cases c with
    | junk => simp at *
    | stale => exact h
    | same => exact fun _ => h
    | byte b => exact fun _ => h.2.trans h.1.symm
    | part b o k => exact fun _ => h.2

theorem cellOf_R {X : Ctx} {v : V} {x y : W} (h : V.R X v x y) (k : Nat) (t : Prop) :
    Cell.R X (cellOf v k) (byteOf [x] k) (byteOf [y] k) t := by
  cases v with
  | c w => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | p b o => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | same => show _ = _; rw [h]
  | junk => trivial

theorem cellsAt_length (stk : Array Cell) : ∀ (o n : Nat), (cellsAt stk o n).length = n
  | _, 0 => rfl
  | o, n + 1 => by simp [cellsAt, cellsAt_length stk (o + 1) n]

theorem cellsAt_getD (stk : Array Cell) : ∀ (o n j : Nat), j < n → (cellsAt stk o n).getD j .junk = stk.getD (o + j) .junk
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | o, n + 1, 0, _ => by simp [cellsAt]
  | o, n + 1, j + 1, h => by
    simp only [cellsAt, List.getD_cons_succ]
    rw [cellsAt_getD stk (o + 1) n j (by omega)]; congr 1; omega

theorem dataBytes_length (d : Data) : ∀ (o n : Nat), (dataBytes d o n).length = n
  | _, 0 => rfl
  | o, n + 1 => by simp [dataBytes, dataBytes_length d (o + 1) n]

theorem dataBytes_getD (d : Data) : ∀ (o n j : Nat), j < n → (dataBytes d o n).getD j .junk = .byte (byteOf d.words (o + j))
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | o, n + 1, 0, _ => by simp [dataBytes]
  | o, n + 1, j + 1, h => by
    simp only [dataBytes, List.getD_cons_succ]
    rw [dataBytes_getD d (o + 1) n j (by omega)]; congr 2; omega

/-! ## Loads -/

theorem loadStk_sound {X : Ctx} {mP mH : Mem} {th : W → Prop} {stk : Array Cell} {o size : Nat} {A : W}
    (h : ∀ q, q < size → Cell.R X (stk.getD (o + q) .junk) (mP (A + BitVec.ofNat 64 q)) (mH (A + BitVec.ofNat 64 q))
      (th (A + BitVec.ofNat 64 q))) :
    LdR X (loadStk stk o size) (mP.word A size) (mH.word A size) := by
  intro k
  unfold loadStk
  rw [getD_toArray, List.getD_eq_getElem?_getD]
  by_cases hk : k < (size + 7) / 8
  · simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
    have hc := wordOf_sound (th := th) (mP := mP) (mH := mH) (X := X) (cellsAt stk (o + 8 * k) (min 8 (size - 8 * k)))
      (A + BitVec.ofNat 64 (8 * k)) (fun j hj => by
        rw [cellsAt_length] at hj
        rw [cellsAt_getD _ _ _ _ hj, Abi.add_ofNat, show o + 8 * k + j = o + (8 * k + j) by omega]
        exact h _ (by omega))
    rw [cellsAt_length] at hc
    exact hc
  · have hn : (List.range ((size + 7) / 8))[k]? = none := by simp; omega
    simp only [List.getElem?_map, hn, Option.map_none, Option.getD_none]
    have : min 8 (size - 8 * k) = 0 := by omega
    simp only [Mem.word, this, Mem.readNat]
    exact ⟨rfl, rfl⟩

theorem loadData_sound {X : Ctx} {mP mH : Mem} {d : Data} {o size : Nat} {A : W}
    (h : ∀ q, q < size → mP (A + BitVec.ofNat 64 q) = byteOf d.words (o + q) ∧ mH (A + BitVec.ofNat 64 q) = byteOf d.words (o + q)) :
    LdR X (loadData d o size) (mP.word A size) (mH.word A size) := by
  intro k
  unfold loadData
  rw [getD_toArray, List.getD_eq_getElem?_getD]
  by_cases hk : k < (size + 7) / 8
  · simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
    by_cases ha : (o + 8 * k) % 8 = 0 ∧ 8 ≤ size - 8 * k
    · rw [if_pos ha]
      have hw : ∀ (m : Mem), (∀ q, q < size → m (A + BitVec.ofNat 64 q) = byteOf d.words (o + q)) →
          m.word A size k = d.words.getD ((o + 8 * k) / 8) 0 := by
        intro m hm
        simp only [Mem.word, show min 8 (size - 8 * k) = 8 by omega]
        apply word_of_bytes
        intro j hj
        have e1 : (o + (8 * k + j)) / 8 = (o + 8 * k) / 8 := by omega
        have e2 : (o + (8 * k + j)) % 8 = j := by omega
        rw [Abi.add_ofNat, hm _ (by omega), Abi.byteOf_cell, e1, e2]
      exact ⟨hw mP (fun q hq => (h q hq).1), hw mH (fun q hq => (h q hq).2)⟩
    · rw [if_neg ha]
      have hc := wordOf_sound (th := fun _ => False) (mP := mP) (mH := mH) (X := X) (dataBytes d (o + 8 * k) (min 8 (size - 8 * k)))
        (A + BitVec.ofNat 64 (8 * k)) (fun j hj => by
          rw [dataBytes_length] at hj
          rw [dataBytes_getD _ _ _ _ hj, Abi.add_ofNat]
          have := h (8 * k + j) (by omega)
          rw [show o + (8 * k + j) = o + 8 * k + j by omega] at this
          exact this)
      rw [dataBytes_length] at hc
      exact hc
  · have hn : (List.range ((size + 7) / 8))[k]? = none := by simp; omega
    simp only [List.getElem?_map, hn, Option.map_none, Option.getD_none]
    have : min 8 (size - 8 * k) = 0 := by omega
    simp only [Mem.word, this, Mem.readNat]
    exact ⟨rfl, rfl⟩

end Isa.Strict
