import Refine.Yedoma.Statement.Checked
import Refine.SeedEngine.Proof.Full
/-! # Facts on checks, on the engine's own code -/
namespace Refine.Yedoma.Checked
open Aeneas Aeneas.Std Result seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Full Classical
open seed_engine.program hiding Ring Unit
open Build (most most_le le_most cuts upto word snoc snoc_val word_val)
variable {c : Program} {n : ℕ}

theorem upto_le (a : ℕ) {b : ℕ} (h : 0 < b) : upto a b ≤ a := by
  unfold upto
  rcases a with _ | a
  · simp; omega
  · exact Nat.div_le_of_le_mul (by obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩; simp; nlinarith)
theorem cuts_length (j : ℕ) : ∀ k a, a ≤ 8 ^ j → (cuts k 0 a).length ≤ j := by
  induction j with
  | zero => rintro (_ | k) a h <;> simp [cuts]; omega
  | succ j ih =>
    rintro (_ | k) a h
    · simp [cuts]
    · unfold cuts
      split
      · rw [Full.cutIn_zero ‹_›]
        refine Nat.succ_le_succ (ih _ _ ?_)
        have := Nat.one_le_pow j 8 (by norm_num)
        rcases le_total a 8 with e | e
        · rw [min_eq_right e]; unfold upto
          exact (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))).trans this
        · rw [min_eq_left e]; unfold upto; omega
      · simp
theorem fewest_short (h : Firm c n) {among} (ha : Code.Among c among) {R} (hR : R ∈ rings) : (fewest c.plan among R).length ≤ 32 := by
  unfold fewest
  split
  · exact Code.Counting.least_short h ha hR 0
  have s := Code.sizes_le h ha hR
  have := h.small
  have p := (Code.rings_ok hR).2.2.1
  unfold eights
  dsimp only
  generalize groups c.plan among R = g at *
  generalize singles c.plan among R = w at *
  have hb : 0 < (if g = 0 ∧ w < 8 then w + 1 else 8) := by split <;> omega
  generalize (if g = 0 ∧ w < 8 then w + 1 else 8) = b at *
  have all (x y : ℕ) (hx : x ≤ g) (hy : y ≤ w + 1) : (cuts 64 0 (R.2.2 * x + y)).length ≤ 14 :=
    cuts_length 14 _ _ (by have := Nat.mul_le_mul p hx; omega)
  split
  · split
    · have := all _ _ ((upto_le (upto g b) (b := 8) (by norm_num)).trans (upto_le g hb))
        ((upto_le (upto (w + 1) b) (b := 8) (by norm_num)).trans (upto_le _ hb))
      simp only [List.length_cons]; omega
    · have := all _ _ (upto_le g hb) (upto_le (w + 1) hb)
      simp only [List.length_cons]; omega
  · simp

/-- The round of Verdict lies within 34 rounds of all that the rows read. -/
theorem verdict_le (h : Firm c n) {among} (ha : Code.Among c among) (after m : ℕ)
    (hm : ∀ R ∈ rings, stands c.plan among after R ≤ m) : verdictRound c.plan among after ≤ m + 34 := by
  have a : openRound c.plan among after ≤ m + 33 := most_le fun x hx => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    have := hm R hR
    have := fewest_short h ha hR
    split <;> omega
  have b : most ((rings.filter (linesOf c.plan among · ≠ [])).map (stands c.plan among after)) ≤ m := most_le fun x hx => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    exact hm R (List.mem_filter.1 hR).1
  unfold verdictRound; omega
/-- With a row, it lies after the round after. -/
theorem lt_verdict (h : Firm c n) {among} (ha : Code.Among c among) (ne : among ≠ []) (after : ℕ) : after < verdictRound c.plan among after := by
  have split := Code.lines_split c.plan among fun i hi => (h.lines _ (mem_get (ha.2 i hi))).1.served
  obtain ⟨R, hR, hl⟩ : ∃ R ∈ rings, linesOf c.plan among R ≠ [] := by
    by_contra no
    push Not at no
    rw [List.map_congr_left (g := fun _ => 0) fun R hR => by rw [no R hR]; rfl] at split
    exact ne (List.length_eq_zero_iff.1 (by simpa using split.symm))
  have : stands c.plan among after R ≤ most ((rings.filter (linesOf c.plan among · ≠ [])).map (stands c.plan among after)) :=
    le_most (List.mem_map.2 ⟨R, List.mem_filter.2 ⟨hR, by simpa using hl⟩, rfl⟩)
  have : after ≤ stands c.plan among after R := le_max_left ..
  unfold verdictRound; omega

theorem check_refused (h : Firm c n) (hn : n < 2 ^ 31) (r : Usize) (ok : (runCheck r c).2.refused = false) :
    c.refused = false ∧ uncovered (settle c) ≠ [] := by
  obtain ⟨s, v, e⟩ := check_form c r
  rw [e] at ok
  refine ⟨(h.check_adds hn r).refused ok, ?_⟩
  have g := h.settle
  have few := few (linesOf (settle c).plan (uncovered (settle c)) · ≠ [])
  have o := (Adds.refl g.under).opened' r (by omega)
  have a := mapM_sub (c := opened' (settle c) r) (folds (settle c).plan (uncovered (settle c)) r.val) 15000
    (rings.filter (linesOf (settle c).plan (uncovered (settle c)) · ≠ []))
    (fun R hR d m a hm => a.folds (by have := Code.sizes_le g (uncovered_fits _) (List.mem_filter.1 hR).1; omega) g.slots_le.1 _ hm)
    _ _ (Adds.refl o.under) (by omega)
  exact ((Build.need_refused ..).1 (a.refused ok)).2.2.1

theorem stays (x : Call) (m : May c x) (r : c.refused) : (x.next c).refused := by
  obtain ⟨n, h, hx, hn⟩ := m.firm
  by_contra no
  have ok : (x.next c).refused = false := by simpa using no
  suffices c.refused = false by simp [r] at this
  by_cases h1 : x = .grow
  · subst h1
    exact ((Adds.refl h.under).settle (by omega)).1.refused ((grow_same c).2.2.2.2.2.2.2.2.2.2.2 ok)
  by_cases h2 : ∃ w, x = .first (.output w)
  · obtain ⟨w, rfl⟩ := h2; exact ok
  by_cases h3 : ∃ k, x = .check k
  · obtain ⟨k, rfl⟩ := h3; exact (check_refused h (by omega) k ok).1
  by_cases h4 : ∃ U b, x = .first (.guard U b)
  · obtain ⟨U, b, rfl⟩ := h4; exact ((Build.need_refused ..).1 ok).1
  exact (h.adds (by omega) x (h.fine hx) h1 (fun w e => h2 ⟨w, e⟩) (fun k e => h3 ⟨k, e⟩) fun U b e => h4 ⟨U, b, e⟩).refused ok

theorem checked : Claim := fun W => by
  obtain ⟨-, calls⟩ := runCalls_holds W
  refine ⟨fun c r m => ?_, fun _ x m => stays x m, fun c m r => ?_⟩
  · obtain ⟨n, h, -, hn⟩ := m.firm
    simp only [Call.cost] at hn
    have g := h.settle
    have ha := uncovered_fits (settle c)
    have l := h.lengths.2.2.2.2.2.1
    have big := (g.rounds_small ha r.val).2
    have k : (runCheck r c).1.val = c.plan.checks.val.length := word_val (by show c.plan.checks.val.length < _; omega)
    obtain ⟨y, e, ey⟩ : ∃ y, (runCheck r c).2.plan.checks.val = c.plan.checks.val ++ [y] ∧
        y.verdict = word (verdictRound (settle c).plan (uncovered (settle c)) r.val) := by
      rw [runCheck_eq]; exact ⟨_, snoc_val _ (by show c.plan.checks.val.length + 1 < _; omega), rfl⟩
    have v : y.verdict.val = verdictRound (settle c).plan (uncovered (settle c)) r.val := by rw [ey]; exact word_val (by omega)
    have run := (calls c).2.2.2.2.1 r m
    have read := (calls (runCheck r c).2).2.2.2.2.2.1 (runCheck r c).1 (by rw [e, k]; simp)
    rw [e, k] at read
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some] at read
    refine ⟨(runCheck r c).1, (runCheck r c).2, _, run, k, read, fun le => ?_, ?_⟩
    · by_contra no
      have := lt_verdict g ha (check_refused h (by omega) r (by simpa using no)).2 r.val
      omega
    · rw [v]
      refine (verdict_le g ha r.val (max r.val (rowsStand c)) fun R _ => max_le_max le_rfl (most_le fun x hx => ?_)).trans (by omega)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact le_most (List.mem_map.2 ⟨i, (List.mem_append.1 hi).elim Code.Counting.mem_linesIn Code.Counting.mem_linesIn, rfl⟩)
  · have s := stays .grow m r
    refine ⟨_, ?_, s⟩
    rw [(calls c).2.2.2.2.2.2 m]
    cases e : (grow c).1 with
    | none => rfl
    | some P => have := (grow_plan e).2.1; simp [Call.next, this] at s

end Refine.Yedoma.Checked
