import Proof.Top.Rel
import Proof.Top.Strs
/-! # Strings of pieces and cells -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

variable {Γ : Ctx} {σ ρ : List Bytes}

@[simp] theorem Piece.len_front (p : Piece) (k : Nat) : (p.front k).len = k := by cases p <;> rfl
@[simp] theorem Piece.len_back (p : Piece) (k : Nat) : (p.back k).len = p.len - k := by cases p <;> rfl

theorem Piece.len_join {p q j : Piece} (h : p.join q = some j) : j.len = p.len + q.len := by
  cases p <;> cases q <;> simp only [Piece.join, reduceCtorEq] at h <;> try (cases h; rfl)
  rw [Bool.cond_eq_ite] at h; split at h <;> cases h; rfl

theorem len_front (l : Str) (k : Nat) : (l.front k).len = min k l.len := by
  induction l generalizing k with
  | nil => simp [Str.front, Str.len]
  | cons p r ih =>
    simp only [Str.front, Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq]
    split
    · simp [Str.len, *]
    · split <;> simp only [Str.len, ih, Piece.len_front] <;> omega

theorem len_back (l : Str) (k : Nat) : (l.back k).len = l.len - k := by
  induction l generalizing k with
  | nil => simp [Str.back, Str.len]
  | cons p r ih =>
    simp only [Str.back, Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq]
    split
    · simp [Str.len, *]
    · split <;> simp only [Str.len, ih, Piece.len_back] <;> omega

theorem len_cons (p : Piece) (l : Str) : (cons p l).len = p.len + l.len := by
  cases l with
  | nil => rfl
  | cons q r =>
    simp only [cons]; split
    · rename_i j h; simp only [Str.len, Piece.len_join h]; omega
    · rfl

theorem len_app (a b : Str) : (app a b).len = a.len + b.len := by
  induction a with
  | nil => simp [app, Str.len]
  | cons p r ih => simp only [app, len_cons, ih, Str.len]; omega

theorem len_mid {l : Str} {o n : Nat} (h : o + n ≤ l.len) : (l.mid o n).len = n := by
  simp only [Str.mid, len_front, len_back]; omega
theorem len_put {l x : Str} {o : Nat} (h : o + x.len ≤ l.len) : (l.put o x).len = l.len := by
  induction l generalizing o with
  | nil => simp only [Str.put, len_app, Str.len] at h ⊢; omega
  | cons p r ih =>
    simp only [Str.put, Bool.cond_eq_ite, Nat.blt_eq]
    split
    · simp only [Str.len] at h ⊢; rw [ih (by omega)]
    · simp only [Str.splice, len_app, len_front, len_back]; omega

theorem Piece.len_spoil (p : Piece) : p.spoil.len = p.len := by unfold Piece.spoil; cases p.plain <;> rfl
theorem len_spoil (l : Str) : l.spoil.len = l.len := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [Str.spoil, len_cons, ih, Str.len, Piece.len_spoil]
theorem len_fit (l : Str) (n : Nat) : (fit l n).len = n := by
  simp only [fit, len_front, len_app, Str.len, Piece.len]; omega

theorem Piece.Is_front {p : Piece} {k i c} (h : i < k) (e : p.Is Γ σ i c) : (p.front k).Is Γ σ i c := by
  cases p <;> simp only [Piece.front, Piece.Is, Piece.byte] at e ⊢ <;> try exact e
  rw [byte_mod _ _ _ h]; exact e

theorem Piece.Is_back {p : Piece} {k i c} (e : p.Is Γ σ (k + i) c) : (p.back k).Is Γ σ i c := by
  cases p <;> simp only [Piece.back, Piece.Is, Piece.byte, Nat.add_assoc] at e ⊢ <;> try exact e
  rw [← Nat.shiftRight_add, ← Nat.mul_add]; exact e

theorem Piece.Is_join {p q j : Piece} {i c} (h : p.join q = some j)
    (e : if i < p.len then p.Is Γ σ i c else q.Is Γ σ (i - p.len) c) : j.Is Γ σ i c := by
  replace e : i < p.len ∧ p.Is Γ σ i c ∨ ¬i < p.len ∧ q.Is Γ σ (i - p.len) c := by
    split at e
    · exact .inl ⟨‹_›, e⟩
    · exact .inr ⟨‹_›, e⟩
  cases p <;> cases q <;> simp only [Piece.join, reduceCtorEq] at h
  · rename_i v n w m
    cases h
    simp only [Piece.len, Piece.Is, Piece.byte] at e ⊢
    rcases e with ⟨hi, e⟩ | ⟨hi, e⟩
    · rw [e, ← byte_mod _ n _ hi, ← byte_mod (v % 256 ^ n + _) n _ hi, Nat.add_mul_mod_self_left, Nat.mod_mod]
    · obtain ⟨d, rfl⟩ : ∃ d, i = n + d := ⟨i - n, by omega⟩
      rw [byte_high, e, Nat.add_sub_cancel_left]
  · rename_i s t
    rw [Bool.cond_eq_ite] at h; split at h <;> cases h
    rename_i k
    simp only [Bool.and_eq_true, Nat.beq_eq] at k
    simp only [Piece.len, Piece.Is, Piece.byte] at e ⊢
    rcases e with ⟨hi, e⟩ | ⟨hi, e⟩
    · exact e
    · rw [k.1, show s.lo + i = t.lo + (i - s.n) by omega]; exact e
  · cases h; exact e.elim (·.2) (·.2)
  · cases h; trivial

theorem Is_front {l : Str} {k i c} (h : i < k) (e : l.Is Γ σ i c) : (l.front k).Is Γ σ i c := by
  induction l generalizing k i with
  | nil => trivial
  | cons p r ih =>
    simp only [Str.front, Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq]
    simp only [Str.Is] at e
    rw [ite_eq_right (by omega)]
    split
    · simp only [Str.Is]; split <;> rename_i hi <;> simp only [hi, ite_true, ite_false] at e
      · exact e
      · exact ih (by omega) e
    · rw [ite_eq_left (by omega)] at e
      simp only [Str.Is, Piece.len_front, h, ite_true]; exact Piece.Is_front h e

theorem Is_back {l : Str} {k i c} (e : l.Is Γ σ (k + i) c) : (l.back k).Is Γ σ i c := by
  induction l generalizing k with
  | nil => trivial
  | cons p r ih =>
    simp only [Str.back, Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq]
    split
    · rename_i h; subst h; simpa using e
    · simp only [Str.Is] at e
      split
      · rw [ite_eq_right (by omega)] at e
        exact ih (by rw [show k - p.len + i = k + i - p.len by omega]; exact e)
      · simp only [Str.Is, Piece.len_back]
        split
        · rw [ite_eq_left (by omega)] at e; exact Piece.Is_back e
        · rw [ite_eq_right (by omega)] at e; rw [show i - (p.len - k) = k + i - p.len by omega]; exact e

theorem Is_cons {p : Piece} {l : Str} {i c} (e : Str.Is Γ σ (p :: l) i c) : (cons p l).Is Γ σ i c := by
  cases l with
  | nil => exact e
  | cons q r =>
    simp only [cons]; split
    · rename_i j h
      simp only [Str.Is, Piece.len_join h] at e ⊢
      split
      · refine Piece.Is_join h ?_
        split <;> rename_i hi <;> simp only [hi, ite_true, ite_false] at e
        · exact e
        · rwa [ite_eq_left (by omega)] at e
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at e; rw [Nat.sub_add_eq]; exact e
    · exact e

theorem Is_app {a b : Str} {i c} (e : if i < a.len then a.Is Γ σ i c else b.Is Γ σ (i - a.len) c) : (app a b).Is Γ σ i c := by
  induction a generalizing i with
  | nil => simpa [Str.len, app] using e
  | cons p r ih =>
    refine Is_cons ?_
    have hl : Str.len (p :: r) = p.len + Str.len r := rfl
    split at e
    · simp only [Str.Is] at e ⊢
      split <;> rename_i h <;> simp only [h, ite_true, ite_false] at e
      · exact e
      · exact ih (by rw [ite_eq_left (by omega)]; exact e)
    · simp only [Str.Is]
      rw [ite_eq_right (by omega)]
      exact ih (by rw [ite_eq_right (by omega), ← Nat.sub_add_eq]; exact e)

theorem Is_mid {l : Str} {o n i c} (h : i < n) (e : l.Is Γ σ (o + i) c) : (l.mid o n).Is Γ σ i c := Is_front h (Is_back e)

theorem Is_splice {l x : Str} {o i c} (h : o + x.len ≤ l.len)
    (e : if o ≤ i ∧ i < o + x.len then x.Is Γ σ (i - o) c else l.Is Γ σ i c) : (l.splice o x).Is Γ σ i c := by
  refine Is_app ?_
  rw [len_front, Nat.min_eq_left (by omega)]
  split
  · rw [ite_eq_right (by omega)] at e; exact Is_front ‹_› e
  · refine Is_app ?_
    split
    · rwa [ite_eq_left (by omega)] at e
    · rw [ite_eq_right (by omega)] at e
      exact Is_back (by rw [show o + x.len + (i - o - x.len) = i by omega]; exact e)

theorem Is_put {l x : Str} {o i c} (h : o + x.len ≤ l.len)
    (e : if o ≤ i ∧ i < o + x.len then x.Is Γ σ (i - o) c else l.Is Γ σ i c) : (l.put o x).Is Γ σ i c := by
  induction l generalizing o i with
  | nil =>
    obtain rfl : o = 0 := by simp only [Str.len] at h; omega
    exact Is_splice h e
  | cons p r ih =>
    simp only [Str.put, Bool.cond_eq_ite, Nat.blt_eq]
    split
    · simp only [Str.Is, Str.len] at h e ⊢
      split
      · rwa [ite_eq_right (by omega), ite_eq_left ‹_›] at e
      · refine ih (by omega) ?_
        split
        · rw [ite_eq_left (by omega)] at e; rwa [show i - p.len - (o - p.len) = i - o by omega]
        · rwa [ite_eq_right (by omega), ite_eq_right ‹_›] at e
    · exact Is_splice h e

theorem Piece.Is_plain {p : Piece} {i c} (d : p.plain = true) (e : p.Is Γ σ i c) : plainCell c := by
  cases p <;> simp only [Piece.plain, Piece.Is, reduceCtorEq] at d e
  · exact .inr ⟨_, e⟩
  · exact .inr ⟨_, e.2⟩
  · exact e

/-- A cell that is unchanged, or overwritten by one that holds no pointer. -/
theorem Is_spoil {l : Str} {i c c'} (e : l.Is Γ σ i c) (h : c' = c ∨ plainCell c') : l.spoil.Is Γ σ i c' := by
  induction l generalizing i with
  | nil => trivial
  | cons p r ih =>
    refine Is_cons ?_
    simp only [Str.Is, Piece.len_spoil] at e ⊢
    split <;> rename_i hi <;> simp only [hi, ite_true, ite_false] at e
    · unfold Piece.spoil
      cases d : p.plain
      · trivial
      · exact h.elim (fun x => x ▸ Piece.Is_plain d e) id
    · exact ih e

theorem Is_data {l : Str} {i c} (d : l.all Piece.data = true) (h : i < l.len) (e : l.Is Γ σ i c) :
    ∃ x, l.byte σ i = some x ∧ c = .byte ⟨x⟩ := by
  induction l generalizing i with
  | nil => cases h
  | cons p r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at d
    simp only [Str.Is, Str.byte, Str.len] at e h ⊢
    split <;> rename_i hi <;> simp only [hi, ite_true, ite_false] at e
    · cases p <;> simp only [Piece.data, reduceCtorEq, false_and] at d
      · exact ⟨_, rfl, e⟩
      · exact ⟨_, rfl, e.2⟩
    · exact ih d.2 (by omega) e

theorem Is_plain {l : Str} {i c} (d : l.all Piece.plain = true) (h : i < l.len) (e : l.Is Γ σ i c) : plainCell c := by
  induction l generalizing i with
  | nil => cases h
  | cons p r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at d
    simp only [Str.Is, Str.len] at e h
    split at e
    · exact Piece.Is_plain d.1 e
    · exact ih d.2 (by omega) e

theorem Is_byte {l : Str} {i c x} (h : i < l.len) (e : l.Is Γ σ i c) (b : l.byte σ i = some x) : c = .byte ⟨x⟩ := by
  induction l generalizing i with
  | nil => cases h
  | cons p r ih =>
    simp only [Str.Is, Str.byte, Str.len] at e h b
    split at e <;> rename_i hi <;> simp only [hi, ite_true, ite_false] at b
    · cases p <;> simp only [Piece.byte, reduceCtorEq, Option.some.injEq] at b <;> subst b
      · exact e
      · exact e.2
    · exact ih (by omega) e b

theorem getD_ext {a : Nat} (h : a < σ.length) : (σ ++ ρ).getD a [] = σ.getD a [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem Seg.nat_ext {s : Seg} (h : s.a < σ.length) : s.nat (σ ++ ρ) = s.nat σ :=
  Str.nat_mono (by simp [Str.below, h])

theorem Place.Known.mono {p : Place} (h : p.Known Γ σ) : p.Known Γ (σ ++ ρ) ∧ Γ.place (σ ++ ρ) p = Γ.place σ p := by
  have e : shift (σ ++ ρ) p.ix = shift σ p.ix := by
    cases hx : p.ix with
    | none => rfl
    | some x => simp only [shift, Seg.nat_ext (h.1 x hx).1]
  refine ⟨⟨fun x hx => ⟨?_, ?_⟩, h.2⟩, by simp only [Ctx.place, e]⟩
  · have := (h.1 x hx).1; simp only [List.length_append]; omega
  · rw [Seg.nat_ext (h.1 x hx).1]; exact (h.1 x hx).2

theorem Piece.Is.mono {p : Piece} {i c} (e : p.Is Γ σ i c) : p.Is Γ (σ ++ ρ) i c := by
  cases p <;> simp only [Piece.Is, Piece.byte] at e ⊢ <;> try exact e
  · rw [getD_ext e.1]; exact ⟨by simp only [List.length_append]; omega, e.2⟩
  · rename_i v lo n
    refine ⟨fun p hp => (e.1 p hp).mono.1, e.2.1, ?_⟩
    cases v with
    | near p => simp only [Ctx.link, (e.1 p rfl).mono.2] at e ⊢; exact e.2.2
    | far a => exact e.2.2

theorem Str.Is.mono {l : Str} {i c} (e : l.Is Γ σ i c) : l.Is Γ (σ ++ ρ) i c := by
  induction l generalizing i with
  | nil => trivial
  | cons p r ih =>
    simp only [Str.Is] at e ⊢
    split <;> rename_i hi <;> simp only [hi, ite_true, ite_false] at e
    · exact e.mono
    · exact ih e

theorem byte_ext {l : Str} {i c} (e : l.Is Γ σ i c) : l.byte (σ ++ ρ) i = l.byte σ i := by
  induction l generalizing i with
  | nil => rfl
  | cons p r ih =>
    simp only [Str.Is, Str.byte] at e ⊢
    split <;> rename_i hi <;> simp only [hi, ite_true, ite_false] at e
    · cases p <;> simp only [Piece.byte]
      rw [getD_ext e.1]
    · exact ih e

theorem Str.Has.mono {l : Str} (e : l.Has Γ σ) : l.Has Γ (σ ++ ρ) ∧ l.bytes (σ ++ ρ) = l.bytes σ :=
  ⟨fun i h => by rw [byte_ext (e i h)]; exact (e i h).mono,
    List.map_congr_left fun i h => by rw [byte_ext (e i (List.mem_range.1 h))]⟩

theorem V.Is.mono {a : V} {x} (e : a.Is Γ σ x) : a.Is Γ (σ ++ ρ) x := by
  cases a <;> simp only [V.Is] at e ⊢ <;> try exact e
  · exact ⟨by rw [Str.nat, e.2.2.2.mono.2]; exact e.1, e.2.1, e.2.2.1, e.2.2.2.mono.1⟩
  · exact ⟨by rw [e.2.mono.2]; exact e.1, e.2.mono.1⟩

theorem Vals.mono {l x} (e : Vals Γ σ l x) : Vals Γ (σ ++ ρ) l x := ⟨e.1, fun a h => (e.2 a h).mono⟩

open Spec.Keccak (little)

theorem little_cons (x : Spec.Byte) (b : Bytes) : little (x :: b) = x.toNat + 256 * little b := rfl

theorem little_lt : ∀ b : Bytes, little b < 256 ^ b.length
  | [] => by decide
  | x :: b => by
    have := little_lt b; have := x.isLt
    rw [little_cons, List.length_cons, Nat.pow_succ]; omega

theorem nat_lt (l : Str) : l.nat σ < 256 ^ l.len := by
  have := little_lt (l.bytes σ); rwa [Str.length_bytes] at this

theorem little_byte : ∀ (b : Bytes) (i : Nat), BitVec.ofNat 8 (little b >>> (8 * i)) = b.getD i 0
  | [], i => by simp [little]
  | x :: b, 0 => by
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    simp only [little_cons, Nat.mul_zero, Nat.shiftRight_zero, BitVec.toNat_ofNat, List.getD_cons_zero]; omega
  | x :: b, i + 1 => by
    have := x.isLt
    rw [List.getD_cons_succ, ← little_byte b i, Nat.mul_succ, Nat.add_comm (8 * i), Nat.shiftRight_add, little_cons]
    congr 2; rw [Nat.shiftRight_eq_div_pow]; omega

theorem little_le : ∀ (n v : Nat), little ((List.range n).map fun i => BitVec.ofNat 8 (v >>> (8 * i))) = v % 256 ^ n
  | 0, v => by simp [little, Nat.mod_one]
  | n + 1, v => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, little_cons]
    have : ((fun i => BitVec.ofNat 8 (v >>> (8 * i))) ∘ Nat.succ) = fun i => BitVec.ofNat 8 ((v / 256) >>> (8 * i)) := by
      funext i; simp only [Function.comp, Nat.mul_succ]
      rw [Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow v 8]
    rw [this, little_le n, Nat.pow_succ, Nat.mul_comm (256 ^ n), Nat.mod_mul]
    simp

theorem little_word {n : Nat} (h : n < 2 ^ 64) : Spec.Keccak.little (word n) = n := by
  rw [word, little_le]; exact Nat.mod_eq_of_lt h

theorem const_bytes (v n : Nat) : Str.bytes σ [.const v n] = (List.range n).map fun i => BitVec.ofNat 8 (v >>> (8 * i)) :=
  List.map_congr_left fun i h => by
    have : i < n := by simpa [Str.len, Piece.len] using h
    simp [Str.byte, Piece.len, Piece.byte, this]

theorem const_nat (v n : Nat) : Str.nat σ [.const v n] = v % 256 ^ n := by rw [Str.nat, const_bytes, little_le]

theorem const_has (v n : Nat) : Str.Has Γ σ [.const v n] := fun i h => by
  have : i < n := by simpa [Str.len, Piece.len] using h
  simp [Str.Is, Str.byte, Piece.len, Piece.Is, this]

/-- A number as a string. -/
theorem V.str_is {a : V} {x l} (e : a.Is Γ σ x) (h : a.str = some l) :
    x = .int (l.nat σ) ∧ l.all Piece.data = true ∧ l.len ≤ 8 ∧ l.Has Γ σ := by
  cases a <;> simp only [V.str, reduceCtorEq, Option.some.injEq] at h
  · rw [Bool.cond_eq_ite] at h; split at h <;> cases h
    rename_i k
    refine ⟨?_, rfl, Nat.le_refl _, const_has _ _⟩
    rw [const_nat, Nat.mod_eq_of_lt (by simpa using k)]; exact e
  · subst h; exact e

theorem all_front {f : Piece → Bool} (hf : ∀ p k, f p = true → f (p.front k) = true) {l : Str} {k} (d : l.all f = true) :
    (l.front k).all f = true := by
  induction l generalizing k with
  | nil => rfl
  | cons p r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at d
    simp only [Str.front, Bool.cond_eq_ite]
    split
    · rfl
    · split <;> simp [d.1, ih d.2, hf _ _ d.1]

theorem data_app {a b : Str} (h : a.all Piece.data = true) (k : b.all Piece.data = true) : (app a b).all Piece.data = true := by
  induction a with
  | nil => exact k
  | cons p r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := ih h.2
    simp only [app]
    cases e : app r b with
    | nil => simp [cons, h.1]
    | cons q t =>
      rw [e] at this
      simp only [List.all_cons, Bool.and_eq_true] at this
      simp only [cons]; split
      · rename_i j hj
        have : j.data = true := by
          cases p <;> cases q <;> simp only [Piece.join, reduceCtorEq, Piece.data, false_and] at hj h <;> try (cases hj; rfl)
          rw [Bool.cond_eq_ite] at hj; split at hj <;> cases hj; rfl
        simp [*]
      · simp [h.1, this.1, this.2]

theorem bytes_getD {l : Str} (i : Nat) : (l.bytes σ).getD i 0 = if i < l.len then (l.byte σ i).getD 0 else 0 := by
  simp only [Str.bytes, List.getD_eq_getElem?_getD, List.getElem?_map]
  split <;> rename_i h
  · simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

/-- A string of data whose cells are the bytes `f i`. -/
theorem has_of {l : Str} {f : Nat → Spec.Byte} (d : l.all Piece.data = true) (h : ∀ i, i < l.len → l.Is Γ σ i (.byte ⟨f i⟩)) :
    l.Has Γ σ ∧ l.bytes σ = (List.range l.len).map f := by
  have k : ∀ i, i < l.len → (l.byte σ i).getD 0 = f i := fun i hi => by
    obtain ⟨x, h1, h2⟩ := Is_data d hi (h i hi)
    cases h2; rw [h1]; rfl
  exact ⟨fun i hi => by rw [k i hi]; exact h i hi, List.map_congr_left fun i hi => k i (List.mem_range.1 hi)⟩

theorem encode_cells (n x : Nat) : encode n (.int x) = some (cells ((List.range n).map fun i => BitVec.ofNat 8 (x >>> (8 * i)))) := by
  simp only [encode, cells, List.map_map]; rfl

theorem fit_is {l : Str} (n : Nat) (d : l.all Piece.data = true) (h : l.Has Γ σ) :
    (fit l n).all Piece.data = true ∧ (fit l n).Has Γ σ ∧ encode n (.int (l.nat σ)) = some (cells ((fit l n).bytes σ)) ∧
      (l.len ≤ n → (fit l n).nat σ = l.nat σ) := by
  have dd : (fit l n).all Piece.data = true :=
    all_front (fun p _ h => by cases p <;> exact h) (data_app d rfl)
  have k := has_of (Γ := Γ) (σ := σ) (f := fun i => BitVec.ofNat 8 (l.nat σ >>> (8 * i))) dd fun i hi => by
    rw [len_fit] at hi
    refine Is_front hi (Is_app ?_)
    simp only [Str.nat, little_byte, bytes_getD]
    split
    · exact h i ‹_›
    · simp only [Str.Is]; split
      · simp [Piece.Is, Piece.byte]
      · trivial
  rw [len_fit] at k
  refine ⟨dd, k.1, by rw [k.2, encode_cells], fun le => ?_⟩
  rw [Str.nat, k.2, little_le]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (nat_lt l) (Nat.pow_le_pow_right (by decide) le))

/-- The newest string as a number. -/
theorem fresh_is {b : Bytes} (h : b.length = 8) : V.Is Γ (σ ++ [b]) (.sym [.seg ⟨σ.length, 0, 8⟩]) (.int (Spec.Keccak.little b)) := by
  have e : (σ ++ [b]).getD σ.length [] = b := by simp [List.getD_eq_getElem?_getD]
  have k := has_of (Γ := Γ) (σ := σ ++ [b]) (l := [.seg ⟨σ.length, 0, 8⟩]) (f := fun i => b.getD i 0) rfl fun i hi => by
    have : i < 8 := by simpa [Str.len, Piece.len] using hi
    simp only [Str.Is, Piece.len, this, ite_true, Piece.Is, Piece.byte, e, Nat.zero_add, Option.getD_some, List.length_append,
      List.length_singleton, Nat.lt_succ_self, true_and]
  refine ⟨?_, rfl, Nat.le_refl _, k.1⟩
  rw [Str.nat, k.2]
  congr 2
  apply List.ext_getElem
  · simp [h, Str.len, Piece.len]
  · intro i h1 h2; simp [List.getD_eq_getElem?_getD, h1]

end PQ.Top
