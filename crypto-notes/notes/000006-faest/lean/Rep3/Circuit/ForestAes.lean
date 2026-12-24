import Rep3.Spec.ForestLayers
import Faest.Proof.CSKey
import Faest.Proof.CSConv
/-! One key: if every listed S-box holds the inverse of its input, the outputs are those of AES. -/
namespace Faest.Rep3.Trees

@[simp] theorem mem_tab {α : Type} {n : Nat} {f : Nat → α} {a : α} : a ∈ tab n f ↔ ∃ i, i < n ∧ f i = a := by simp [tab]

theorem getD_addBytes {a b : List B8} {p : Nat} (ha : p < a.length) (hb : p < b.length) :
    (addBytes a b).getD p 0 = a.getD p 0 + b.getD p 0 := by simp [addBytes, ha, hb, List.getElem?_zipWith]

theorem getD_roundKey (k : List B8) (r : Nat) {p : Nat} (h : p < 16) : (roundKey 4 k r).getD p 0 = k.getD (16 * r + p) 0 := by
  simp [roundKey, h]

theorem shifted_lt (p) : shifted p < 16 := by unfold shifted; omega

theorem getD_subShift {s : List B8} (hs : s.length = 16) {p : Nat} (h : p < 16) : (subShift 4 s).getD p 0 = sbox (s.getD (shifted p) 0) := by
  have : shifted p < s.length := hs ▸ shifted_lt p
  rw [subShift, shiftRows, getD_tab _ _ _ h, show rowShift 4 (p % 4) = p % 4 by simp [rowShift], ← shifted]
  simp [this]

theorem expansion {key : List B8} (h : key.length = 16) : (keyExpansion 4 4 10 key).length = 176 ∧ (keyExpansion 4 4 10 key).take 16 = key ∧
    ∀ i, 4 ≤ i → i < 44 → word (keyExpansion 4 4 10 key) i = OWF.stepE 4 (keyExpansion 4 4 10 key) i := by
  have := OWF.expand_spec ⟨128, false⟩ (.inl rfl) key h
  simp only [OWF.expand, show OWF.Nk ⟨128, false⟩ = 4 from rfl, show OWF.Nst ⟨128, false⟩ = 4 from rfl, show OWF.R ⟨128, false⟩ = 10 from rfl] at this
  exact this

attribute [local irreducible] keyExpansion sboxAffine

theorem expansion_low {key : List B8} (h : key.length = 16) {n} (hn : n < 16) : (keyExpansion 4 4 10 key).getD n 0 = key.getD n 0 := by
  conv => rhs; rw [← (expansion h).2.1]
  simp [hn]

theorem expansion_high {key : List B8} (h : key.length = 16) {n} (h1 : 16 ≤ n) (h2 : n < 176) : let k := keyExpansion 4 4 10 key
    k.getD n 0 = k.getD (n - 16) 0 + if n % 16 < 4 then
      sbox (k.getD (16 * (n / 16 - 1) + 12 + (n % 16 + 1) % 4) 0) + (if n % 16 = 0 then rcon (n / 16 - 1) else 0) else k.getD (n - 4) 0 := by
  obtain ⟨hl, -, hw⟩ := expansion h
  generalize keyExpansion 4 4 10 key = k at hl hw
  have e := hw (n / 4) (by omega) (by omega)
  simp only [OWF.stepE] at e
  rw [word_eq k _ (by omega), word_eq k _ (by omega), word_eq k _ (by omega), ite_eq_right (by omega)] at e
  have cs : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  dsimp only
  by_cases c : n % 16 < 4
  · rw [ite_eq_left (by omega), show n / 4 / 4 = n / 16 by omega] at e
    simp only [addBytes, rotWord, List.drop, List.take, List.cons_append, List.nil_append, List.map, List.zipWith, List.cons.injEq] at e
    have use {a b c a' b' c' : Nat} {z : B8} (e : k.getD a 0 = k.getD b 0 + (sbox (k.getD c 0) + z)) (h : a' = a ∧ b' = b ∧ c' = c) :
      k.getD a' 0 = k.getD b' 0 + (sbox (k.getD c' 0) + z) := by rw [h.1, h.2.1, h.2.2, e]
    rw [ite_eq_left c]
    rcases cs with d | d | d | d
    · rw [ite_eq_left (by omega)]; exact use e.1 (by omega)
    · rw [ite_eq_right (by omega)]; exact use e.2.1 (by omega)
    · rw [ite_eq_right (by omega)]; exact use e.2.2.1 (by omega)
    · rw [ite_eq_right (by omega)]; exact use e.2.2.2.1 (by omega)
  · rw [ite_eq_right (by omega)] at e
    simp only [addBytes, List.zipWith, List.cons.injEq] at e
    have use {a b c a' b' c' : Nat} (e : k.getD a 0 = k.getD b 0 + k.getD c 0) (h : a' = a ∧ b' = b ∧ c' = c) :
      k.getD a' 0 = k.getD b' 0 + k.getD c' 0 := by rw [h.1, h.2.1, h.2.2, e]
    rw [ite_eq_right c]
    rcases cs with d | d | d | d
    · exact use e.1 (by omega)
    · exact use e.2.1 (by omega)
    · exact use e.2.2.1 (by omega)
    · exact use e.2.2.2.1 (by omega)

theorem length_roundKey {k : List B8} (hk : k.length = 176) {r} (h : r ≤ 10) : (roundKey 4 k r).length = 16 :=
  roundKey_length (m := 11) hk (by omega)

theorem length_roundState {k b : List B8} (hk : k.length = 176) (hb : b.length = 16) {r} (h : r ≤ 10) : (roundState 4 k b r).length = 16 := by
  cases r <;> simp [roundState, addBytes_len, length_roundKey hk h, hb, mixColumns_length]

theorem needed_lt {n d p} (h : p ∈ needed n d) : p < 16 := by
  cases d <;> simp only [needed, List.mem_eraseDups, List.mem_flatMap, mem_tab] at h
  · obtain ⟨_, _, rfl⟩ := h; exact shifted_lt _
  · obtain ⟨_, _, _, _, rfl⟩ := h; exact shifted_lt _

theorem needed_feeds {n d p t} (h : p ∈ needed n d) (ht : t < 4) : feeds p t ∈ needed n (d + 1) := by
  simp only [needed, List.mem_eraseDups, List.mem_flatMap, mem_tab]; exact ⟨p, h, t, ht, rfl⟩

theorem needed_all (d) {p} (h : p < 16) : p ∈ needed 16 d := by
  have onto : ∀ p : Fin 16, ∃ q : Fin 16, shifted q = p ∧ feeds q 0 = p := by decide
  induction d generalizing p with
  | zero => obtain ⟨q, e, _⟩ := onto ⟨p, h⟩; exact mem_tab.2 ⟨q, q.2, e⟩
  | succ d ih => obtain ⟨q, _, e⟩ := onto ⟨p, h⟩; exact (show _ = p from e) ▸ needed_feeds (ih q.2) (by omega)

theorem mem_cells {sch blocks r c} : c ∈ cells sch blocks r ↔
    (∃ b ∈ blocks, ∃ p ∈ needed b.2 (9 - r), cell r p b.1 = c) ∨ sch = true ∧ ∃ i, i < 4 ∧ .key r i = c := by
  cases sch <;> simp [cells]

namespace Aes
variable {A : Aes} {blocks : List (List B8 × Nat)} {r : Nat}

/-- Sharing an S-box does not change its input. -/
theorem input_cell (A : Aes) (r) {p} (hp : p < 16) (b) : A.input (cell r p b) = A.input (.state r p b) := by
  match r with
  | 0 => simp only [cell, input, getD_tab _ _ _ hp, ite_true]
  | 1 =>
    have e (t) (ht : t < 4) : cell 0 (feeds p t) (tab 16 fun q => if q ∈ tab 4 (feeds p) then b.getD q 0 else 0) = cell 0 (feeds p t) b := by
      refine congrArg (Cell.state _ _) (tab_congr fun q hq => ?_)
      split
      next h => rw [getD_tab _ _ _ hq, ite_eq_left (mem_tab.2 ⟨t, ht, h.symm⟩)]
      next => rfl
    rw [cell]
    simp only [input, sub, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  | r + 2 => exact congrArg A.input rfl

def kbar (A : Aes) : List B8 := keyExpansion 4 4 10 (A.publicKey.getD A.secret)
def plain (A : Aes) (b : List B8) : List B8 := if A.publicKey.isSome then A.secret else b

structure Shape (A : Aes) (blocks : List (List B8 × Nat)) : Prop where
  secret : A.secret.length = 16
  key : (A.publicKey.getD A.secret).length = 16
  block : ∀ b ∈ blocks, b.1.length = 16 ∧ ∀ x, A.publicKey = some x → b.1 = x

/-- The first `r` rounds are done. -/
structure Good (A : Aes) (blocks : List (List B8 × Nat)) (r : Nat) : Prop extends A.Shape blocks where
  keys : A.publicKey = none → ∀ r', r' < r → ∀ i, i < 4 →
    sboxAffine (A.inverse (.key r' i)) = sbox (A.kbar.getD (16 * r' + 12 + (i + 1) % 4) 0)
  subs : ∀ r', r' < r → ∀ b ∈ blocks, ∀ p ∈ needed b.2 (9 - r'), A.sub r' p b.1 = sbox ((roundState 4 A.kbar (A.plain b.1) r').getD p 0)

theorem Shape.kbar (h : A.Shape blocks) : A.kbar.length = 176 := (expansion h.key).1
theorem Shape.plain (h : A.Shape blocks) {b} (hb : b ∈ blocks) : (A.plain b.1).length = 16 := by
  unfold Aes.plain; split; exact h.secret; exact (h.block b hb).1

theorem Good.keyByte (h : A.Good blocks r) (hr : r ≤ 10) {n} (hn : n < 16 * (r + 1)) : A.keyByte n = A.kbar.getD n 0 := by
  have hk := h.keys
  unfold Aes.keyByte; unfold Aes.kbar at hk ⊢
  cases e : A.publicKey with
  | some x => rfl
  | none =>
    simp only [e, Option.elim, Option.getD_none, forall_const] at hk ⊢
    induction n using Nat.strongRecOn with | _ n ih =>
    rw [scheduled]
    by_cases c : n < 16
    · rw [ite_eq_left c, expansion_low h.secret c]
    · rw [ite_eq_right c, expansion_high h.secret (n := n) (by omega) (by omega), ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      by_cases d : n % 16 < 4
      · rw [hk _ (by omega) _ d]
      · rw [ite_eq_right d, ite_eq_right d]

theorem Good.input (h : A.Good blocks r) (hr : r < 10) {b p} (hb : b ∈ blocks) (hp : p ∈ needed b.2 (9 - r)) :
    A.input (cell r p b.1) = (roundState 4 A.kbar (A.plain b.1) r).getD p 0 := by
  have lt := needed_lt hp
  have lk := length_roundKey h.kbar (Nat.le_of_lt hr)
  have lp := h.plain hb
  rw [input_cell _ _ lt]
  cases r with
  | zero =>
    rw [Aes.input, roundState, getD_addBytes (by omega) (by omega), getD_roundKey _ _ lt, Nat.zero_add, Aes.kbar, expansion_low h.key lt, Aes.plain]
    cases e : A.publicKey with
    | none => rfl
    | some x => rw [(h.block b hb).2 x e]; exact GF.add_comm ..
  | succ r =>
    have e (t) (ht : t < 4) : A.sub r (feeds p t) b.1 = (subShift 4 (roundState 4 A.kbar (A.plain b.1) r)).getD (4 * (p / 4) + (p % 4 + t) % 4) 0 := by
      rw [h.subs r (by omega) b hb _ ((show 9 - (r + 1) + 1 = 9 - r by omega) ▸ needed_feeds hp ht),
        getD_subShift (length_roundState h.kbar lp (by omega)) (by omega), feeds]
    rw [Aes.input, roundState, getD_addBytes (by rw [mixColumns_length]; exact lt) (by omega), getD_roundKey _ _ lt,
      h.keyByte (by omega) (by omega), mixColumns, getD_tab _ _ _ lt, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]

theorem Good.keep (h : A.Good blocks r) {y : Cell → B8} (old : ∀ c, c.round < r → y c = A.inverse c) : Good { A with inverse := y } blocks r :=
  ⟨⟨h.secret, h.key, h.block⟩, fun e r' hr i hi => (congrArg sboxAffine (old (.key r' i) hr)).trans (h.keys e r' hr i hi),
    fun r' hr b hb p hp => (congrArg sboxAffine (old (cell r' p b.1) hr)).trans (h.subs r' hr b hb p hp)⟩

theorem Good.step (h : A.Good blocks r) (hr : r < 10) {y : Cell → B8} (old : ∀ c, c.round < r → y c = A.inverse c)
    (new : ∀ c ∈ cells A.publicKey.isNone blocks r, sboxAffine (y c) = sbox (A.input c)) : Good { A with inverse := y } blocks (r + 1) := by
  have k := h.keep old
  refine ⟨k.toShape, fun e r' lt i hi => ?_, fun r' lt b hb p hp => ?_⟩ <;> rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
  · exact k.keys e r' lt i hi
  · exact (new _ (mem_cells.2 (.inr ⟨Option.isNone_iff_eq_none.2 e, i, hi, rfl⟩))).trans (congrArg sbox (h.keyByte (by omega) (by omega)))
  · exact k.subs r' lt b hb p hp
  · exact (new _ (mem_cells.2 (.inl ⟨b, hb, p, hp, rfl⟩))).trans (congrArg sbox (h.input hr hb hp))

theorem Good.output (h : A.Good blocks 10) {b n p} (hb : (b, n) ∈ blocks) (hp : p < n) (lt : p < 16) :
    A.output b p = (encrypt 4 10 A.kbar (A.plain b)).getD p 0 := by
  rw [Aes.output, encrypt, getD_addBytes (by rw [subShift_length]; exact lt) (by rw [length_roundKey h.kbar (Nat.le_refl _)]; exact lt),
    getD_roundKey _ _ lt, h.keyByte (Nat.le_refl _) (by omega), getD_subShift (length_roundState h.kbar (h.plain hb) (by omega)) lt,
    h.subs 9 (by omega) _ hb _ (mem_tab.2 ⟨p, hp, rfl⟩)]

theorem Good.trace (h : A.Good blocks 10) {b} (hb : (b, 16) ∈ blocks) (hr : r < 10) :
    (tab 16 fun p => A.sub r (shifted p) b) = subShift 4 (roundState 4 A.kbar (A.plain b) r) :=
  Enc.tab_eq 0 (subShift_length ..) fun p lt => by
    rw [getD_subShift (length_roundState h.kbar (h.plain hb) (by omega)) lt, h.subs r hr _ hb _ (needed_all _ (shifted_lt p))]

end Aes
end Faest.Rep3.Trees
