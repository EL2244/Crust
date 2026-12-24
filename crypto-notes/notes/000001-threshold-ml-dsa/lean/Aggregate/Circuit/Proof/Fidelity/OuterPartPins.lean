import Aggregate.Circuit.Statement.Fidelity.Join
import Aggregate.Circuit.Statement.Fidelity.OuterMeaning
import Aggregate.Circuit.Statement.Fidelity.OuterParameters
open Aggregate.Iop.KeyLists

namespace Aggregate.Iop.Fidelity

open Aggregate.Iop.Fields Aggregate.Iop.Placement Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter

theorem said_of {K : Type} [Field K] {σ : ℕ → K} {st u v w : List K} {n : ℕ} (e : st = u ++ v ++ w)
    (hn : st.length ≤ n) (h : ∀ i < n, σ (stmt i) = st.getD i 0) {a m : ℕ} (ha : u.length = a)
    (hm : v.length = m) : said σ a m = v := by
  refine List.ext_getElem (by simp [said, hm]) fun i h1 h2 => ?_
  have : a + i < n := by rw [e] at hn; simp at hn; omega
  simp only [said, List.getElem_map, List.getElem_range]
  rw [h _ this, e, List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega),
    ha, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ h2]

theorem flatMap_split {α : Type} (f : ℕ → List α) (e : ℕ) (h : ∀ c, (f c).length = e) (k : ℕ) :
    ((List.range k).flatMap f).length = k * e ∧ ∀ c < k, ∃ u w, u.length = c * e ∧
      (List.range k).flatMap f = u ++ f c ++ w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, ih.1, h]; ring, fun c hc => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · obtain ⟨u, w, h1, h2⟩ := ih.2 c hc
      exact ⟨u, w ++ f k, h1, by simp [h2]⟩
    · exact ⟨_, [], ih.1, by simp⟩

theorem acc_length (b : Cls) (s : Entries.Shape) (free : ℕ → Word) :
    (accWords b s free).length = 4 * nv b + 4 := by
  have t : ∀ {ι : Type} (l : List ι) (f : ι → List Word), (∀ k, (f k).length = 4) →
      (l.flatMap f).length = 4 * l.length := fun l f h => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring
  refine List.length_append.trans (congrArg₂ (· + ·) ((t _ _ fun k => ?_).trans ?_) (by simp))
  · split <;> simp
  · simp [nv]

theorem word_one : word 1 = 1 := pinned.one

theorem word_bit (x : Bool) : word (wd x.toNat).val = if x then 1 else 0 := by
  cases x
  · simp [wd, word]
  · simp [wd, word_one]

theorem room {Nw : ℕ} (F : Fixed Nw) (b : Cls) (h : (KeyLists.each F).table.lookup b.val ≠ none) :
    36 + 4 * nv b + (KeyLists.each F).size ((KeyLists.each F).shape b) ((KeyLists.each F).k b) ≤ 2 ^ (pinOf b).ly.sl := by
  have t : ∀ x ∈ (KeyLists.each F).table, ∀ b : Cls, b.val = x.1 →
      36 + 4 * nv b + (KeyLists.each F).size ((KeyLists.each F).shape b) ((KeyLists.each F).k b) ≤ 2 ^ (pinOf b).ly.sl := by
    intro x hx b hb
    simp only [KeyLists.each, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [nv, pinOf, Form.shape, Form.k, KeyLists.each, hb]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hy
  exact t (b.val, y) (by simp [e]) b rfl

theorem reads {Nw : ℕ} (F : Fixed Nw) (com : Words Nw) (b : Cls) (nm : (KeyLists.each F).Names) (acc : ℕ → Word)
    (coms : ℕ) (pre : List ℕ) (σ : ℕ → K) (hb : (KeyLists.each F).table.lookup b.val ≠ none)
    (m : ∀ i < 2 ^ (pinOf b).ly.sl,
      σ (stmt i) = (inK (stmtFor F (KeyLists.each F) com b nm acc)).getD i 0)
    (D : Dims) (hD : D = dimsOf F b coms pre) :
    said σ 2 7 = inK (List.ofFn (F.key b)) ∧
    said σ 9 7 = inK ((List.range 7).map fun i => com.at (1 + i)) ∧ said σ 16 7 = inK (saltOf com) ∧
    ∀ c < D.k, digitsOf σ D c =
        (List.range D.height).map (fun l => if (nm c).1.t.testBit l then 1 else 0) ∧
      bitsOf σ D c = inK (bitWords (nm c).1.bm D.words) ∧
      digestOf σ D c = inK (digestFor F com nm c) := by
  obtain ⟨dig, hdig⟩ : ∃ dig : ℕ → List Word, dig = fun c =>
    (List.range D.height).map fun l => wd ((nm c).1.t.testBit l).toNat := ⟨_, rfl⟩
  have ld : ∀ c, (dig c).length = D.height := fun c => by simp [hdig]
  have lb : ∀ c, (bitWords (nm c).1.bm D.words).length = D.words := fun c => by simp [bitWords]
  have lg : ∀ c, (digestFor F com nm c).length = 7 := fun c => by simp [digestFor]
  obtain ⟨s1, s2⟩ := flatMap_split (fun c => dig c ++ bitWords (nm c).1.bm D.words ++ digestFor F com nm c)
    D.shown (fun c => by simp [ld, lb, lg, Dims.shown, add_assoc]) D.k
  obtain ⟨ac, hac⟩ : ∃ ac, ac = accWords b ((KeyLists.each F).shape b) acc := ⟨_, rfl⟩
  have la : ac.length + 32 = D.payload := by rw [hac, acc_length, hD]; simp only [dimsOf]; omega
  obtain ⟨pay, hpay⟩ : ∃ pay, pay = (List.range D.k).flatMap
    fun c => dig c ++ bitWords (nm c).1.bm D.words ++ digestFor F com nm c := ⟨_, rfl⟩
  have e : stmtFor F (KeyLists.each F) com b nm acc = [1, 65535] ++ List.ofFn (F.key b) ++
      (List.range 7).map (fun i => com.at (1 + i)) ++ saltOf com ++ List.replicate 9 0 ++ ac ++ pay := by
    rw [hac, hpay, hdig, hD]; rfl
  rw [← hpay] at s1 s2
  have hr : D.payload + D.k * D.shown ≤ 2 ^ (pinOf b).ly.sl := by rw [hD]; exact room F b hb
  have ls : (saltOf com).length = 7 := by simp [saltOf]
  have lk : (List.ofFn (F.key b)).length = 7 := by simp
  have lr : ((List.range 7).map fun i => com.at (1 + i)).length = 7 := by simp
  rw [e] at m
  generalize List.ofFn (F.key b) = ky at *
  generalize ((List.range 7).map fun i => com.at (1 + i)) = rt at *
  generalize saltOf com = sa at *
  obtain ⟨head, hh⟩ : ∃ head, head = [1, 65535] ++ ky ++ rt ++ sa ++ List.replicate 9 0 ++ ac := ⟨_, rfl⟩
  have lh : head.length = D.payload := by simp [hh, lk, lr, ls]; omega
  rw [← hh] at m
  have read : ∀ u v w : List Word, head ++ pay = u ++ v ++ w →
      ∀ a n, u.length = a → v.length = n → said σ a n = inK v := fun u v w h a n ha hm =>
    said_of (u := inK u) (w := inK w) (by rw [h]; simp [inK])
      (by rw [inK, List.length_map, List.length_append, lh, s1]; exact hr) m (by simpa [inK] using ha)
      (by simpa [inK] using hm)
  refine ⟨read [1, 65535] ky (rt ++ sa ++ List.replicate 9 0 ++ ac ++ pay)
      (by simp only [hh, List.append_assoc]) _ _ rfl lk,
    read ([1, 65535] ++ ky) rt (sa ++ List.replicate 9 0 ++ ac ++ pay)
      (by simp only [hh, List.append_assoc]) _ _ (by simp [lk]) lr,
    read ([1, 65535] ++ ky ++ rt) sa (List.replicate 9 0 ++ ac ++ pay)
      (by simp only [hh, List.append_assoc]) _ _ (by simp [lk, lr]) ls, fun c hc => ?_⟩
  obtain ⟨u, w, hu, hw⟩ := s2 c hc
  refine ⟨(read (head ++ u) (dig c) (bitWords (nm c).1.bm D.words ++ digestFor F com nm c ++ w)
      (by simp only [hw, List.append_assoc]) _ _ (by simp [lh, hu]) (ld c)).trans ?_,
    read (head ++ u ++ dig c) _ (digestFor F com nm c ++ w)
      (by simp only [hw, List.append_assoc]) _ _ (by simp [lh, hu, ld, add_assoc]) (lb c),
    read (head ++ u ++ dig c ++ bitWords (nm c).1.bm D.words) _ w
      (by simp only [hw, List.append_assoc]) _ _ (by simp [lh, hu, ld, lb, add_assoc]) (lg c)⟩
  simp [hdig, inK, Function.comp_def, word_bit]

end Aggregate.Iop.Fidelity
