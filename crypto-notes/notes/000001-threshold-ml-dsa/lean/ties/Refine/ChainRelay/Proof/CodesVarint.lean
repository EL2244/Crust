import Refine.ChainRelay.Spec.Runs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic
/-! Facts on numbers of variable length and on subjects. -/
namespace Refine.ChainRelay.Spec

theorem byte_val (x : ℕ) : (byte x).val = x % 256 := by
  show (BitVec.ofNat 8 x).toNat = _
  simp
theorem val_lt (b : Aeneas.Std.U8) : b.val < 256 := b.hBounds
theorem byte_of_val (b : Aeneas.Std.U8) : byte b.val = b := by
  apply Aeneas.Std.UScalar.eq_of_val_eq
  rw [byte_val]; exact Nat.mod_eq_of_lt (val_lt b)
theorem at?_eq {l : Bytes} {i : ℕ} (h : i < l.length) : at? l i = l[i].val := by simp [at?, h]
theorem at?_lt (l : Bytes) (i : ℕ) : at? l i < 256 := by
  unfold at?
  cases l[i]? with
  | none => simp
  | some b => simpa using val_lt b
theorem at?_congr {l m : Bytes} {i j : ℕ} (h : l[i]? = m[j]?) : at? l i = at? m j := by simp [at?, h]

theorem readVarint_iff {l : Bytes} {i x j : ℕ} : readVarint l i = some (x, j) ↔
    ∃ last, ((l.drop i).take 10).findIdx? (·.val < 128) = some last ∧
      ¬((0 < last ∧ at? ((l.drop i).take 10) last = 0) ∨ (last = 9 ∧ 1 < at? ((l.drop i).take 10) last)) ∧
      x = Nat.ofDigits 128 ((((l.drop i).take 10).take (last + 1)).map (·.val % 128)) ∧ j = i + last + 1 := by
  unfold readVarint
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  refine exists_congr fun last => and_congr_right fun _ => ?_
  split
  · exact ⟨fun h => (by cases h), fun h => absurd ‹_› h.1⟩
  · exact ⟨fun h => by cases h; exact ⟨‹_›, rfl, rfl⟩, fun h => by rw [h.2.1, h.2.2]⟩

theorem digits_lt (l : Bytes) : Nat.ofDigits 128 (l.map (·.val % 128)) < 128 ^ l.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 128) (l := l.map (·.val % 128)) (by norm_num) (by
    intro d hd
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hd
    exact Nat.mod_lt _ (by norm_num))
  simpa using this

theorem readVarint_le {l : Bytes} {i x j : ℕ} (h : readVarint l i = some (x, j)) : i < j ∧ j ≤ l.length ∧ x < 2 ^ 64 := by
  obtain ⟨last, e, hc, rfl, rfl⟩ := readVarint_iff.1 h
  obtain ⟨hl, -, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  generalize hr : (l.drop i).take 10 = rest at *
  have hlen : rest.length = min 10 (l.length - i) := by rw [← hr]; simp
  refine ⟨by omega, by omega, ?_⟩
  by_cases h9 : last = 9
  · subst h9
    rw [List.take_succ_eq_append_getElem hl, List.map_append, Nat.ofDigits_append]
    have h1 := digits_lt (rest.take 9)
    have h2 : rest[9].val ≤ 1 := by rw [← at?_eq hl]; omega
    have h3 : (rest.take 9).length = 9 := by simp; omega
    simp only [List.length_map, h3, List.map_cons, List.map_nil, Nat.ofDigits_singleton] at *
    omega
  · have h1 := digits_lt (rest.take (last + 1))
    have h3 : (rest.take (last + 1)).length ≤ 9 := by simp; omega
    have : 128 ^ (rest.take (last + 1)).length ≤ 128 ^ 9 := Nat.pow_le_pow_right (by norm_num) h3
    omega

/-- A number is read from its own bytes alone. -/
theorem readVarint_congr {l m : Bytes} {i x j : ℕ} (h : readVarint l i = some (x, j)) (e : m.take j = l.take j) :
    readVarint m i = some (x, j) := by
  obtain ⟨last, e', hc, rfl, rfl⟩ := readVarint_iff.1 h
  obtain ⟨hl, hp, hq⟩ := List.findIdx?_eq_some_iff_getElem.1 e'
  have h10 : last < 10 := by simp at hl; omega
  have key : ∀ k ≤ last, ((m.drop i).take 10)[k]? = ((l.drop i).take 10)[k]? := by
    intro k hk
    have := congrArg (·[i + k]?) e
    simp only [List.getElem?_take, show i + k < i + last + 1 by omega, if_true] at this
    simp [show k < 10 by omega, this]
  have ht : ((m.drop i).take 10).take (last + 1) = ((l.drop i).take 10).take (last + 1) := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k ≤ last
    · simp only [List.getElem?_take (i := last + 1), show k < last + 1 by omega, if_true, key k hk]
    · simp only [List.getElem?_take (i := last + 1), show ¬k < last + 1 by omega, if_false]
  have hl' : last < ((m.drop i).take 10).length := by
    have := key last le_rfl
    rw [List.getElem?_eq_getElem hl] at this
    exact (List.getElem?_eq_some_iff.1 this).1
  have get : ∀ k (hk : k ≤ last), ((m.drop i).take 10)[k]'(by omega) = ((l.drop i).take 10)[k]'(by omega) := by
    intro k hk
    have := key k hk
    rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
  refine readVarint_iff.2 ⟨last, List.findIdx?_eq_some_iff_getElem.2 ⟨hl', ?_, fun k hk => ?_⟩, ?_, by rw [ht], rfl⟩
  · rw [get last le_rfl]; exact hp
  · rw [get k hk.le]; exact hq k hk
  · rwa [at?_congr (key last le_rfl)]

theorem readSubject_iff {l : Bytes} {payload : ℕ} {x : Subject} : readSubject l payload = some x ↔
    ∃ b i j, l.head? = some b ∧ b.val = x.slot.kind.rank ∧ readVarint l 1 = some (x.epoch, i) ∧
      readVarint l i = some (x.slot.view, j) ∧ x.len ≤ l.length ∧
      if x.slot.kind = .nullify then x.len = j else ∃ y k, readVarint l j = some (y, k) ∧ x.len = k + payload := by
  obtain ⟨epoch, ⟨view, kind⟩, len⟩ := x
  unfold readSubject
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b, hb, h⟩
    have key : ∀ k : Kind, b.val = k.rank → ((readVarint l 1).bind fun x => (readVarint l x.2).bind fun y =>
        (if k = .nullify then some y.2 else (readVarint l y.2).map (·.2 + payload)).bind fun len' =>
          if len' ≤ l.length then some (⟨x.1, ⟨y.1, k⟩, len'⟩ : Subject) else none) = some ⟨epoch, ⟨view, kind⟩, len⟩ →
        ∃ b i j, l.head? = some b ∧ b.val = kind.rank ∧ readVarint l 1 = some (epoch, i) ∧
          readVarint l i = some (view, j) ∧ len ≤ l.length ∧
          if kind = .nullify then len = j else ∃ y k, readVarint l j = some (y, k) ∧ len = k + payload := by
      intro k hk h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨e, i⟩, h1, ⟨v, j⟩, h2, n, h3, h4⟩ := h
      split at h4
      · simp only [Option.some.injEq, Subject.mk.injEq, Slot.mk.injEq] at h4
        obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h4
        refine ⟨b, i, j, hb, hk, h1, h2, ‹_›, ?_⟩
        split
        · simp_all
        · rw [if_neg ‹_›] at h3
          obtain ⟨⟨y, k'⟩, h5, rfl⟩ := Option.map_eq_some_iff.1 h3
          exact ⟨y, k', h5, rfl⟩
      · simp at h4
    split at h
    · exact key .notarize ‹_› (by simpa using h)
    · exact key .nullify ‹_› (by simpa using h)
    · exact key .finalize ‹_› (by simpa using h)
    · simp at h
  · rintro ⟨b, i, j, hb, hk, h1, h2, h3, h4⟩
    refine ⟨b, hb, ?_⟩
    cases kind <;> simp only [Kind.rank] at hk <;> simp only [hk] <;> simp at h4
    · obtain ⟨y, k, h5, rfl⟩ := h4; simp [h1, h2, h5, h3]
    · subst h4; simp [h1, h2, h3]
    · obtain ⟨y, k, h5, rfl⟩ := h4; simp [h1, h2, h5, h3]

theorem readSubject_le {l : Bytes} {payload : ℕ} {x : Subject} (h : readSubject l payload = some x) :
    x.len ≤ l.length := by
  obtain ⟨b, i, j, -, -, -, -, h, -⟩ := readSubject_iff.1 h; exact h

/-- A subject is read from its own bytes alone. -/
theorem readSubject_take {l : Bytes} {payload : ℕ} {x : Subject} (h : readSubject l payload = some x) (rest : Bytes) :
    readSubject (l.take x.len ++ rest) payload = some x := by
  obtain ⟨b, i, j, hb, hk, h1, h2, h3, h4⟩ := readSubject_iff.1 h
  have a1 := readVarint_le h1
  have a2 := readVarint_le h2
  have same : ∀ n ≤ x.len, (l.take x.len ++ rest).take n = l.take n := by
    intro n hn
    rw [List.take_append_of_le_length (by simp; omega), List.take_take, min_eq_left hn]
  have hj : j ≤ x.len := by
    split at h4
    · omega
    · obtain ⟨y, k, h5, h6⟩ := h4
      have := readVarint_le h5; omega
  refine readSubject_iff.2 ⟨b, i, j, ?_, hk, readVarint_congr h1 (same _ (by omega)),
    readVarint_congr h2 (same _ hj), by simp; omega, ?_⟩
  · have := congrArg List.head? (same 1 (by omega))
    simpa [List.head?_take, hb] using this
  · split
    · rwa [if_pos ‹_›] at h4
    · rw [if_neg ‹_›] at h4
      obtain ⟨y, k, h5, h6⟩ := h4
      exact ⟨y, k, readVarint_congr h5 (same _ (by omega)), h6⟩

end Refine.ChainRelay.Spec
