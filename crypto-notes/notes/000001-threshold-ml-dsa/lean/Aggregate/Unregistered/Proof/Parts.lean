import Aggregate.Main
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Proof.Reader.RefWalk
import Aggregate.RingForm.Proof.Digest
import Aggregate.Unregistered.Proof.Key.Order
import Aggregate.Unregistered.Proof.KeyTable.Ok
import Aggregate.Unregistered.Proof.Slot
import Aggregate.Unregistered.Statement
open Aggregate.Circuit.Unregistered

/-! # Lists, the words of the statement, and good tables -/

noncomputable section
namespace Aggregate.Unregistered
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Form Digest.Family
open Aggregate.Iop.KeyLists (wd cleared bitsOfK)
open Aggregate.Iop.Mod.Compiled (kindOf pinOf)
open Common (Bytes)
open Fips204 (real Bound)
open Aggregate.Circuit.Unregistered (placesOf Covers)
open Aggregate.Circuit.Unregistered.KOk (blockL)

theorem binds : digest.Binds (Streams.narrow (Streams.pairs 1008)) :=
  (Streams.carries (Streams.pairs 1008) Place).1 (ring_room 1008)

theorem wide_slack {p : Params} (h : Slack p) (A : Type) [Fintype A] : (familyDigest p A).wide (allNarrow p) = 0 := by
  refine (wide_eq (D := familyDigest p A) _).trans ((ENNReal.toReal_eq_zero_iff _).2 (.inl ?_))
  refine ENNReal.tsum_eq_zero.2 fun z => ?_
  by_cases hz : z ∈ (world p A).support
  · exact mul_eq_zero_of_right _ (ind_false (not_not.2 fun α s hα hs =>
      (Digest.Main.familyWorldTrapdoor p z.1 z.2 id s α hz (fun _ _ _ _ h => h) hα hs).narrow h))
  · exact mul_eq_zero_of_left ((PMF.apply_eq_zero_iff _ _).2 hz) _

theorem wide_zero : digest.wide (Streams.narrow (Streams.pairs 1008)) ≤ 0 :=
  (Streams.carries (Streams.pairs 1008) Place).2.1.trans (wide_slack ((ring_slack 1008 25590 67084670).2 (by
    simp only [half]; norm_num)) _).le

variable {F : Fixed} {o : Sub}

theorem sizes : ∀ b : Cls, slots b ≤ 10 ∧ proofs b ≤ 4 := by decide +kernel

theorem list_length (c) : (o.list c).length = (placesOf o.entries.length (o.bit c)).length := List.length_map _

theorem mem_list {c e} (h : e ∈ o.list c) : e ∈ o.entries := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  have l : i < o.sorted.length := by
    rw [Sub.sorted, List.length_mergeSort]; exact (Order.mem_places.1 hi).1
  rw [List.getD_eq_getElem _ _ l]
  exact List.mem_mergeSort.1 (List.getElem_mem l)

theorem list_fits (h : o.Passes F) {c} (hc : c < proofs o.cls) :
    1 ≤ (o.list c).length ∧ (o.list c).length ≤ 2 ^ slots o.cls - 16 ∧ (o.list c).length ≤ 1008 := by
  obtain ⟨a, b⟩ := h.2.2.2.2.1.1 c hc
  have : 2 ^ slots o.cls ≤ 2 ^ 10 := Nat.pow_le_pow_right two_pos (sizes _).1
  rw [list_length]; omega

theorem leaf_spec (h : o.Passes F) {e} (he : e ∈ o.entries) : o.leaf e < proofs o.cls ∧ e ∈ o.list (o.leaf e) := by
  refine Nat.sInf_mem (s := {c | c < proofs o.cls ∧ e ∈ o.list c}) ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (l := o.sorted) ((List.mem_mergeSort (le := _)).2 he)
  have hi' : i < o.entries.length := hi.trans_eq (List.length_mergeSort ..)
  have all := List.length_filter_eq_length_iff.1 (h.2.2.2.2.1.2.trans List.length_range.symm) i (List.mem_range.2 hi')
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.1 all
  exact ⟨c, List.mem_range.1 hc, List.mem_map.2 ⟨i, Order.mem_places.2 ⟨hi', hb⟩, List.getD_eq_getElem _ _ hi⟩⟩

theorem flat_getD {α : Type} (f : ℕ → List α) (m : ℕ) (h : ∀ c, (f c).length = m) (d : α) (n c i : ℕ) (hc : c < n)
    (hi : i < m) : ((List.range n).flatMap f).getD (m * c + i) d = (f c).getD i d := by
  have len (n : ℕ) : ((List.range n).flatMap f).length = m * n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [h, Nat.mul_succ]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases e : c = n
    · rw [List.getD_append_right _ _ _ _ (by rw [len, e]; omega), len, e]; simp
    · have : m * (c + 1) ≤ m * n := Nat.mul_le_mul_left _ (by omega)
      rw [List.getD_append _ _ _ _ (by rw [len]; rw [Nat.mul_succ] at this; omega), ih (by omega)]

theorem acc_length : o.acc.length = 4 * vars o.cls + 4 := by
  have flat {α : Type} (f : α → List Word) (h : ∀ a, (f a).length = 4) (l : List α) :
      (l.flatMap f).length = 4 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; omega
  refine List.length_append.trans (congrArg₂ (· + ·) ((flat _ (fun k => ?_) _).trans ?_) (by simp))
  · split <;> simp
  · exact congrArg (4 * ·) (List.length_reverse.trans List.length_finRange)

theorem shows_length (c) : (o.shows F c).length = 23 := by simp [Sub.shows, salted]

theorem five (a : Word) (f : Fin 7 → Word) (v : Fin 8 → Word) (p q : Fin 4 → Word) :
    let l := a :: List.ofFn f ++ salted v ++ List.ofFn p ++ List.ofFn q
    l.getD 0 0 = a ∧ (∀ i : Fin 7, l.getD (1 + i) 0 = f i ∧ l.getD (8 + i) 0 = (salted v).getD i 0) ∧
      ∀ i : Fin 4, l.getD (15 + i) 0 = p i ∧ l.getD (19 + i) 0 = q i :=
  ⟨rfl, fun i => by fin_cases i <;> exact ⟨rfl, rfl⟩, fun i => by fin_cases i <;> exact ⟨rfl, rfl⟩⟩

/-- The words of the statement by their places. -/
theorem words (T) : let st := (o.claim F T).stmt
    st.head? = some 1 ∧ (∀ i : Fin 7, st.getD (2 + i) 0 = F.key o.cls i ∧ st.getD (9 + i) 0 = F.top (slots o.cls) T i ∧
      st.getD (16 + i) 0 = (salted o.id).getD i 0) ∧ (∀ i < 4 * vars o.cls + 4, st.getD (32 + i) 0 = o.acc.getD i 0) ∧
    ∀ c < proofs o.cls, ∀ i < 23, st.getD (36 + 4 * vars o.cls + 23 * c + i) 0 = (o.shows F c).getD i 0 := by
  have l : ([1, 65535] ++ List.ofFn (F.key o.cls) ++ List.ofFn (F.top (slots o.cls) T) ++ salted o.id ++
      List.replicate 9 (0 : Word)).length = 32 := by simp [salted]
  refine ⟨rfl, fun i => ?_, fun i hi => ?_, fun c hc i hi => ?_⟩
  · fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  · rw [Sub.claim, List.getD_append _ _ _ _ (by rw [List.length_append, l, acc_length]; omega),
      List.getD_append_right _ _ _ _ (by omega), l, Nat.add_sub_cancel_left]
  · rw [Sub.claim, List.getD_append_right _ _ _ _ (by rw [List.length_append, l, acc_length]; omega), List.length_append, l,
      acc_length, show 36 + 4 * vars o.cls + 23 * c + i - (32 + (4 * vars o.cls + 4)) = 23 * c + i by omega,
      flat_getD _ 23 shows_length _ _ _ _ hc hi]

/-- The pair of slot x, by the coefficients of its two elements. Position i lies in slot 16 + i. -/
theorem opens_of_good {T : digest.Table} (hT : ∀ x, ((Streams.pairs 1008).read (T x)).isSome) {l : List (Bytes × Bytes)}
    (hl : l.length ≤ 1008) (hk : ∀ e ∈ l, e.1.length = 1952) {a b' clear t}
    (ha : ∀ i : Place, a (16 + i) = Ring.upper (Streams.matrices (Streams.pairs 1008) T i) ∧
      b' (16 + i) = Ring.lower (Streams.matrices (Streams.pairs 1008) T i))
    (hG : KOk.KInner.Good ⟨a, b', l.map record, clear⟩ t) (b : Bound) :
    ∃ X, digest.Opens T {i | i.val < l.length} (Ring.read clear) X ∧ ∀ i : Place, i.val < l.length →
      let e := l.getD i ([], [])
      Valid (mldsa65 real b) e.1 e.2 (signatureOf real e.1 e.2 (spread (limit := 1008) (X i))) := by
  have hs : KOk.KInner.s ⟨a, b', l.map record, clear⟩ = 16 + l.length := by simp [KOk.KInner.s]
  have sum (f : ℕ → ℤ) : ∑ i : Place with i.val < l.length, f (16 + i) = ∑ j ∈ Ico 16 (16 + l.length), f j := by
    refine sum_bij (fun i _ => 16 + i.val) (fun i hi => ?_) (fun i _ j _ h => Fin.ext (by omega)) (fun j hj => ?_)
      fun _ _ => rfl
    · have := (mem_filter.1 hi).2; exact mem_Ico.2 (by omega)
    · have := mem_Ico.1 hj
      exact ⟨⟨j - 16, by omega⟩, mem_filter.2 ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
  refine ⟨fun i => Ring.digits (blockL (t (16 + i))), ⟨fun x _ => hT x, Ring.opens_read _ _ _ (fun k => blockL (t k)) clear
    (fun π i => KOk.KInner.rows ⟨a, b', l.map record, clear⟩ π (16 + i)) (fun π _ i _ k hk u _ => ?_)
    (fun π hπ u hu => ⟨fun k hk => ?_, fun k hk => ?_⟩) hG.g3⟩, fun i hi => ?_⟩
  · rw [KOk.rows_a _ _ _ _ _ hk, KOk.rows_b, ← (ha i).1, ← (ha i).2]; exact ⟨rfl, rfl⟩
  · have := (hG.g2 π hπ u hu).1 k hk
    rwa [hs, ← sum] at this
  · have := (hG.g2 π hπ u hu).2 k hk
    rwa [hs, ← sum] at this
  · have hj : 16 + i.val ∈ Ico 16 (KOk.KInner.s ⟨a, b', l.map record, clear⟩) := by rw [hs]; exact mem_Ico.2 (by omega)
    have h4 := hG.g4 _ hj
    simp only [KOk.KInner.pk, KOk.KInner.mu, Nat.add_sub_cancel_left] at h4
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at h4
    rw [Ring.spread_digits, List.getD_eq_getElem _ _ hi]
    exact Slot.valid (hk _ (List.getElem_mem hi)) (hG.g1 _ hj).1 h4 (hG.g1 _ hj).2

end Aggregate.Unregistered
