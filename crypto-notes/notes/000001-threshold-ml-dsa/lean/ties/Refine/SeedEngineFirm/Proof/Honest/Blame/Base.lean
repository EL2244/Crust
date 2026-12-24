import Refine.SeedEngineFirm.Statement.HonestBlame
import Refine.SeedEngineFirm.Proof.Honest.Fit.Seeds
import Refine.SeedEngine.Proof.Keys.Misses
/-! # Sets of signers, and fits with zero at a prover -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Blame
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Fit
open Refine.SeedEngineFirm.Honest.Fit
open Common (Bytes)
variable {t : keys.Terms} {ring : program.Ring} {H A S j : ℕ} {y Y : ℕ → Vec}

/-! ## Sets as numbers -/
theorem testBit_sum (s : Finset ℕ) (j : ℕ) : (∑ l ∈ s, 2 ^ l).testBit j ↔ j ∈ s := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, Nat.add_comm, add_two_pow (by simpa [← ih a] using ha)]
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq, mem_insert, or_comm, eq_comm]
theorem lt_of_bits {U n : ℕ} (h : ∀ i, U.testBit i → i < n) : U < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    by_contra c
    have := h i (by simpa using c)
    omega
theorem testBit_fold {α : Type} (g : α → ℕ) (l : List α) (U j : ℕ) :
    (l.foldl (fun U e => U ||| g e) U).testBit j ↔ U.testBit j ∨ ∃ e ∈ l, (g e).testBit j := by
  induction l generalizing U with
  | nil => simp
  | cons a l ih => simp [ih, or_assoc]
theorem testBit_signers (l : List Entry) (j : ℕ) : (signerSet l).testBit j ↔ ∃ e ∈ l, e.by' = j := by
  simp [signerSet, testBit_fold, Nat.testBit_two_pow]
theorem most_of (h : Among t A) (hH : H < 2 ^ t.n.val) : Most t H A := by
  refine (card_le_card (sdiff_subset_sdiff (fun l hl => ?_) subset_rfl)).trans h.2.2.2
  exact mem_members.2 ⟨(mem_members.1 hl).1, by simp [everyone, members_lt hH hl]⟩
theorem few_of (h : Among t A) (hH : H < 2 ^ t.n.val) : #(members H) ≤ 3 * t.f.val + 1 :=
  ((card_le_card (members_range hH)).trans (card_range _).le).trans h.2.1
theorem most_more (h : Most t H A) (B : ℕ) : Most t H (A ||| B) :=
  (card_le_card (sdiff_subset_sdiff subset_rfl (by rw [members_or]; exact subset_union_left))).trans h
theorem mem_with (h : Valid t) (hj : j < t.n.val) {l : ℕ} : l ∈ members (A ||| 2 ^ j) ↔ l ∈ members A ∨ l = j := by
  rw [members_or, members_pow (by have := (sizes h).1; omega), mem_union, mem_singleton]
theorem with_lt (hA : A < 2 ^ t.n.val) (hj : j < t.n.val) : A ||| 2 ^ j < 2 ^ t.n.val :=
  Nat.or_lt_two_pow hA (Nat.pow_lt_pow_right (by decide) hj)
/-- The holders left out of the greatest fit miss A. -/
theorem off_misses {c} (hS : S ∈ agreed t ring c H y) (k : Holds S H A) : Disjoint (members (H - S)) (members A) := by
  rw [members_less' (agreed_spec hS).1.1, disjoint_left]
  exact fun l a b => (mem_sdiff.1 a).2 (k (mem_inter.2 ⟨(mem_sdiff.1 a).1, b⟩))

/-- The greatest fit leaves out no member of A, and leaves out j exactly if its value does not fit those of A. -/
theorem spares (h : Among t A) (hr : Viewed ring) (hH : H < 2 ^ t.n.val) (hj : j ∈ members H) (a : Lie t ring 1 A Y)
    (e : ∀ l ∈ members H, l ∈ members A ∨ l = j → y l = Y l) (hS : S ∈ agreed t ring 1 H y) :
    Disjoint (members (H - S)) (members A) ∧ ((H - S).testBit j ↔ ¬ Lie t ring 1 (A ||| 2 ^ j) Y) := by
  have lt := members_lt hH hj
  have m := most_of h hH
  have q := (agreed_spec hS).1
  refine ⟨off_misses hS (keeps h.1 hr hH h.2.2.1 m a (fun l hl => e l (mem_inter.1 hl).1 (.inl (mem_inter.1 hl).2)) hS).1, ?_⟩
  rw [← bit_iff h.1 lt, members_less' q.1, mem_sdiff, and_iff_right hj, not_iff_not]
  obtain ⟨s, k⟩ := quorum_meets h.1 hH m q
  refine ⟨fun c => lie_join h.1 hr (inter_subset_right.trans (members_range h.2.2.1)) q.2.2 a subset_rfl k
    (fun l hl => e l (s (mem_inter.1 hl).1) (.inl (mem_inter.1 hl).2)) fun l hl => ?_, fun c => ?_⟩
  · exact ((mem_with h.1 lt).1 hl).imp id fun o : l = j => o ▸ ⟨c, e j hj (.inr rfl)⟩
  · exact (keeps h.1 hr hH (with_lt h.2.2.1 lt) (most_more m _) c (fun l hl => e l (mem_inter.1 hl).1 ((mem_with h.1 lt).1 (mem_inter.1 hl).2)) hS).1
      (mem_inter.2 ⟨hj, (mem_with h.1 lt).2 (.inr rfl)⟩)

theorem account_ring (h : ring ∈ accountRings) : RingOk ring ∧ Served ring := by
  simp only [accountRings, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, nofun, nofun⟩ <;> simp [RingOk, PlainRing, WideRing, ShortRing]
theorem marked_ring {mark i : ℕ} (hi : i < (markedBy mark).length) : (markedBy mark)[i]! ∈ accountRings := by
  obtain ⟨a, ha, e⟩ := List.mem_map.1 (at_mem hi)
  exact e ▸ at_mem (List.mem_range.1 (List.mem_filter.1 ha).1)
theorem one_lt_cap : 0 < 1 ∧ 1 < cap := by unfold cap; decide

/-! ## Lists -/
theorem mapM_at {α β : Type} [Inhabited α] [Inhabited β] {f : α → Option β} {l : List α} {v : List β} (h : l.mapM f = some v) :
    v.length = l.length ∧ ∀ i < l.length, f l[i]! = some v[i]! := by
  induction l generalizing v with
  | nil => cases h; simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, u, hu, rfl⟩ := h
    refine ⟨by simp [(ih hu).1], fun i hi => ?_⟩
    cases i
    · simpa using hb
    · simpa using (ih hu).2 _ (by simpa using hi)
theorem mapM_isSome {α β : Type} {f : α → Option β} {l : List α} (h : ∀ a ∈ l, (f a).isSome) : (l.mapM f).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (ih fun a m => h a (by simp [m]))
    simp [hb, hu]
theorem eachOf_at {rings : List program.Ring} {b : Bytes} {v : List Vec} (h : eachOf rings b = some v) {i : ℕ} (hi : i < rings.length) :
    decode rings[i]! 1 ((b.drop (eachBytes (rings.take i))).take (ringBytes rings[i]! 1)) = some v[i]! := by
  induction rings generalizing b v i with
  | nil => simp at hi
  | cons r l ih =>
    simp only [eachOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, u, hu, rfl⟩ := h
    cases i
    · simpa [eachBytes] using hx
    · simpa [eachBytes] using ih hu (by simpa using hi)
theorem orElse_ok {β : Type} {e : Abort} {o : Option β} {b : β} (h : orElse e o = .ok b) : o = some b := by
  cases o <;> cases h; rfl
theorem bind_ok {α β : Type} {x : Except Abort α} {f : α → Except Abort β} {b : β} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩
theorem test_ok {β : Type} {c : Prop} [Decidable c] {x : Except Abort β} {e : Abort} {b : β} (h : (if c then x else throw e) = .ok b) : c ∧ x = .ok b := by
  split at h
  · exact ⟨‹_›, h⟩
  · cases h
theorem le_byte (x : Fin 256) : le 1 x.val = [x] := by simp [le]
/-- Entries that a reader gives have these bytes. -/
theorem entry_slice {b : Bytes} {a len : ℕ} (h : a + (1 + len + 4627) ≤ b.length) :
    Entry.bytes ⟨(b.getD a 0).val, (b.drop (a + 1)).take len, (b.drop (a + 1 + len)).take 4627⟩ = (b.drop a).take (1 + len + 4627) := by
  rw [Entry.bytes, le_byte, List.take_add, List.take_add, List.drop_drop, List.drop_drop, List.drop_eq_getElem_cons (i := a) (by omega),
    List.getD_eq_getElem _ _ (by omega), Nat.add_assoc a]
  rfl
theorem entries_bytes {b : Bytes} {len : ℕ} {l : List Entry} (h : entriesOf len b = some l) : l.flatMap Entry.bytes = b := by
  simp only [entriesOf, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨n, hn⟩, rfl⟩ := h
  rw [hn, Nat.mul_div_cancel_left _ (by omega), List.flatMap_map]
  suffices k : ∀ m ≤ n, ((List.range m).flatMap fun i => Entry.bytes ⟨(b.getD ((1 + len + 4627) * i) 0).val, (b.drop ((1 + len + 4627) * i + 1)).take len,
      (b.drop ((1 + len + 4627) * i + 1 + len)).take 4627⟩) = b.take ((1 + len + 4627) * m) by rw [k n le_rfl, ← hn, List.take_length]
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton, entry_slice (by rw [hn, ← Nat.mul_succ]; gcongr), Nat.mul_succ,
      ← List.take_add]

end Refine.SeedEngineFirm.Honest.Blame
