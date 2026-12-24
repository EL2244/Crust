import Pingo.Robust.Proof.Disputes.Trees
/-! The referee: cuts, an honest end, and the end of each dispute. -/
noncomputable section
namespace Pingo.Robust.Proof
open Pair Finset Classical
namespace Disputes

theorem width_spec (n : ℕ) : width n ≤ 81 ∧ n ≤ width n ^ rounds n :=
  have : 81 ∈ {w | n ≤ w ^ rounds n} := Nat.le_pow_clog (by norm_num) n
  ⟨Nat.sInf_le this, Nat.sInf_mem ⟨81, this⟩⟩

variable {N : ℕ} {S : Setting N} {q : S.Question} (own : ℕ → S.Leaf)

theorem sum_add (a m n : ℕ) : S.sum q own a (m + n) = S.sum q own a m + S.sum q own (a + m) n := by
  unfold Setting.sum
  by_cases c : a + m ≤ S.count q
  · rw [min_eq_left c, sum_Ico_consecutive _ (by omega) (by omega), add_assoc]
  · rw [Ico_eq_empty (a := a + m) (by omega), sum_empty, add_zero, min_eq_right (by omega), min_eq_right (by omega)]
theorem sum_past {a : ℕ} (len : ℕ) (c : S.count q ≤ a) : S.sum q own a len = 0 := by
  rw [Setting.sum, Ico_eq_empty (by omega), sum_empty]
theorem sum_one {a : ℕ} (c : a < S.count q) : S.sum q own a 1 = S.term q a (own (S.place q a)) := by
  rw [Setting.sum, min_eq_left (by omega), Nat.Ico_succ_singleton, sum_singleton]
theorem sum_all : S.sum q own 0 (width (S.count q) ^ rounds (S.count q)) = S.sum q own 0 (S.count q) := by
  rw [Setting.sum, Setting.sum, zero_add, zero_add, min_eq_right (width_spec _).2, min_self]
theorem sum_cut (a len w : ℕ) : ∑ i ∈ range w, S.sum q own (a + i * len) len = S.sum q own a (w * len) := by
  induction w with
  | zero => simp [Setting.sum]
  | succ w ih => rw [sum_range_succ, ih, add_mul, one_mul, sum_add]
/-- The parts of an honest end add up, and those past the last leaf are zero. -/
theorem parts_good (r a : ℕ) : ¬ (∑ i, S.parts q own r a i ≠ S.sum q own a (width (S.count q) ^ (r + 1)) ∨
    ∃ i : Fin (width (S.count q)), S.count q ≤ a + i.val * width (S.count q) ^ r ∧ S.parts q own r a i ≠ 0) := by
  rintro (c | ⟨i, c, ne⟩)
  · exact c (by rw [pow_succ', ← sum_cut, ← Fin.sum_univ_eq_sum_range (fun i => S.sum q own (a + i * _) _)]; rfl)
  · exact ne (sum_past own _ c)

variable {own} (E : Bool → S.Replies q)
/-- The sums that an end sends in a round. -/
abbrev said (r a : ℕ) (e : Bool) : Fin (width (S.count q)) → S.Val := ((E e).sums r a).getD 0
/-- They miss the last claim, or a part past the last leaf is not zero. -/
def Bad (r a : ℕ) (c : Bool → S.Val) (e : Bool) : Prop :=
  ∑ i, said E r a e i ≠ c e ∨ ∃ i : Fin (width (S.count q)), S.count q ≤ a + i.val * width (S.count q) ^ r ∧ said E r a e i ≠ 0
/-- A round goes on in a part in which the ends differ, or it ends the dispute. -/
theorem halve_succ (r a : ℕ) (c : Bool → S.Val) :
    (∃ i, (∀ e, ¬ Bad E r a c e) ∧ said E r a false i ≠ said E r a true i ∧
      S.halve E (r + 1) a c = S.halve E r (a + i * width (S.count q) ^ r) (said E r a · i)) ∨
    (¬ ((∀ e, (E e).sums r a ≠ none ∧ ¬ Bad E r a c e) ∧ ∃ i, said E r a false i ≠ said E r a true i) ∧
      S.halve E (r + 1) a c = ⟨fun e => (E e).sums r a ≠ none ∧ Bad E r a c e, fun e => (E e).sums r a = none⟩) := by
  rw [Setting.halve]
  split_ifs with h
  · exact .inl ⟨_, fun e => (h.1 e).2, Fin.find_spec h.2, rfl⟩
  · exact .inr ⟨h, rfl⟩
theorem inside {r a : ℕ} {c : Bool → S.Val} {i : Fin (width (S.count q))} (h : ∀ e, ¬ Bad E r a c e)
    (ne : said E r a false i ≠ said E r a true i) : a + i * width (S.count q) ^ r < S.count q := lt_of_not_ge fun k =>
  have zero (e) := not_not.1 fun ne => h e (.inr ⟨_, k, ne⟩)
  ne ((zero false).trans (zero true).symm)
variable {E}

theorem halve_honest {e : Bool} (valid : S.Valid q) (he : E e = S.honest q own)
    (root : S.hash (S.pair q) (built (S.hash (S.pair q)) own S.depth 0) = S.root (S.pair q)) (r a : ℕ) (c : Bool → S.Val)
    (ha : a < S.count q) (hc : c e = S.sum q own a (width (S.count q) ^ r)) :
    (¬ (S.halve E r a c).named e ∧ ¬ (S.halve E r a c).late e) ∨
      ∃ k < S.count q, ∃ o ∈ (E !e).opens k, Clash (S.hash (S.pair q)) own S.depth (S.place q k) o := by
  induction r generalizing a c with
  | zero =>
    rw [pow_zero, sum_one own ha] at hc
    have mine : (E e).opens a = some (S.opening q own a) := by rw [he]; rfl
    refine (Classical.em _).symm.imp (fun no => ⟨?_, by simp [Setting.halve, mine]⟩) id
    rintro (⟨o, ho, bad⟩ | ⟨e', o, ho, ok, ne⟩)
    · obtain rfl := Option.some.inj (mine.symm.trans ho)
      exact bad (root ▸ opens_own _ own (valid.2.2 a ha))
    · by_cases k : e' = e
      · obtain rfl := Option.some.inj (mine.symm.trans (k ▸ ho))
        exact ne hc.symm
      · obtain rfl : e' = !e := by revert k; cases e <;> cases e' <;> simp
        rcases opens_clash _ own (root ▸ ok) with k | k
        · exact ne (by rw [k, hc])
        · exact no ⟨a, ha, o, ho, k⟩
  | succ r ih =>
    have mine : (E e).sums r a = some (S.parts q own r a) := by rw [he]; rfl
    rcases halve_succ E r a c with ⟨i, good, ne, k⟩ | ⟨-, k⟩ <;> rw [k]
    · exact ih _ _ (inside E good ne) (by simp only [said, mine]; rfl)
    · refine .inl ⟨fun k => parts_good (q := q) own r a ?_, by simp [mine]⟩
      simpa only [Bad, said, mine, Option.getD_some, hc] using k.2

theorem halve_ends (r a : ℕ) (c : Bool → S.Val) (ne : c false ≠ c true) : ∃ e, (S.halve E r a c).named e ∨ (S.halve E r a c).late e := by
  induction r generalizing a c with
  | zero =>
    rcases ho : (E false).opens a with _ | o
    · exact ⟨false, .inr ho⟩
    by_cases ok : Opens (S.hash (S.pair q)) S.depth (S.root (S.pair q)) (S.place q a) o
    · by_cases k : S.term q a o.1 = c false
      · exact ⟨true, .inl (.inr ⟨false, o, ho, ok, k ▸ ne⟩)⟩
      · exact ⟨false, .inl (.inr ⟨false, o, ho, ok, k⟩)⟩
    · exact ⟨false, .inl (.inl ⟨o, ho, ok⟩)⟩
  | succ r ih =>
    rcases halve_succ E r a c with ⟨i, -, ne, k⟩ | ⟨h, k⟩ <;> rw [k]
    · exact ih _ _ ne
    · by_contra no
      simp only [not_exists, not_or, not_and] at no
      refine h ⟨fun e => ⟨(no e).2, (no e).1 (no e).2⟩, by_contra fun same => ne ?_⟩
      rw [← not_not.1 (not_or.1 ((no false).1 (no false).2)).1, ← not_not.1 (not_or.1 ((no true).1 (no true).2)).1]
      exact sum_congr rfl fun i _ => not_not.1 fun k => same ⟨i, k⟩
end Disputes
open Disputes

theorem noFrame : NoFrame := fun N S q own E e valid he re => by
  have claim : (E e).claim = some True := by rw [he]; rfl
  have value : (E e).value = some (S.base q + S.sum q own 0 (S.count q)) := by rw [he]; rfl
  rw [Setting.referee]
  split_ifs with c c'
  · exact .inl ⟨id, fun k : e = true => c (k ▸ claim)⟩
  · exact .inl ⟨fun k => c' (k.1 ▸ claim), fun k => c' (k.1 ▸ claim)⟩
  rcases hv : (E true).value with _ | v
  · exact .inl ⟨id, fun k : e = true => by rw [k, hv] at value; cases value⟩
  rw [Option.elim_some]
  split_ifs with k
  · refine .inl ⟨fun t : e = true => ?_, id⟩
    subst t
    exact Bool.noConfusion (re.2.1 ((Option.some.inj (value.symm.trans hv)).trans k))
  · refine halve_honest valid he re.1 _ _ _ valid.2.1 ?_
    rw [sum_all]
    cases e
    · simp [← re.2.2 rfl]
    · simp [← Option.some.inj (value.symm.trans hv)]

theorem named : Named := fun N S q _ => by
  refine ⟨fun E => ?_, fun own k => Bool.noConfusion (k.2.2.1 (k.1.2.2 rfl))⟩
  rw [Setting.referee]
  split_ifs with c c'
  · exact ⟨true, .inr rfl⟩
  · exact ⟨false, (Classical.em _).symm.imp (⟨rfl, ·⟩) (⟨rfl, ·⟩)⟩
  rcases (E true).value with _ | v
  · exact ⟨true, .inr rfl⟩
  rw [Option.elim_some]
  split_ifs with k
  · exact ⟨true, .inl rfl⟩
  · exact halve_ends _ _ _ (by simpa using Ne.symm k)

theorem rounds : Rounds := ⟨fun n _ => width_spec n, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Pingo.Robust.Proof
