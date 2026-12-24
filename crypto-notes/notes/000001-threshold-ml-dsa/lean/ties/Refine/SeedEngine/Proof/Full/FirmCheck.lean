import Refine.SeedEngine.Proof.Full.FirmLater
/-! # A check of a run keeps Firm -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes word_val vec_val snoc_val most most_le le_most vec_nil bare readyOf)
variable {c : Program} {n m : ℕ}

theorem Firm.stands_le (h : Firm c n) {among : List ℕ} (ha : ∀ i ∈ among, i < c.plan.lines.val.length) (after : ℕ) (R : Ring × Ring × ℕ) :
    stands c.plan among after R ≤ max n after := by
  refine max_le (le_max_right ..) ((most_le fun x hx => ?_).trans (le_max_left ..))
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hi : i < c.plan.lines.val.length := ha i ((List.mem_append.1 hi).elim (fun e => (List.mem_filter.1 e).1) fun e => (List.mem_filter.1 e).1)
  obtain ⟨-, -, -, a, b, -⟩ := h.lines _ (mem_get hi)
  refine most_le fun y hy => ?_
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    exact (h.wire (a w hw)).2.2.1
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    exact (h.shown (b u (Option.mem_toList.1 hu))).2
/-- Both lists of counts are short, with counts from 2 to 8. -/
theorem Firm.either_small (h : Firm c n) {among : List ℕ} (ha : among.Nodup ∧ ∀ i ∈ among, i < c.plan.lines.val.length)
    {R : Ring × Ring × ℕ} (hR : R ∈ rings) (k : ℕ) : let l := if Single c.plan among R then least (singles c.plan among R) k else eights c.plan among R
    l.length ≤ 66 ∧ ∀ b ∈ l, 2 ≤ b ∧ b ≤ 8 := by
  dsimp only
  split
  · have := Code.sizes_le h ha hR
    have := h.small
    exact ⟨by rw [least_length]; exact (depth_le_of (k := 32) (by omega) k).trans (by norm_num), least_small _ _⟩
  · exact Code.eights_small ..
theorem Firm.rounds_small (h : Firm c n) {among : List ℕ} (ha : among.Nodup ∧ ∀ i ∈ among, i < c.plan.lines.val.length) (after : ℕ) :
    openRound c.plan among after ≤ max n after + 67 ∧ verdictRound c.plan among after ≤ max n after + 68 := by
  have a : openRound c.plan among after ≤ max n after + 67 := most_le fun x hx => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    have := h.stands_le ha.2 after R
    have : (fewest c.plan among R).length ≤ 66 := (h.either_small ha hR 0).1
    split <;> omega
  have b : most ((rings.filter (linesOf c.plan among · ≠ [])).map (stands c.plan among after)) ≤ max n after := most_le fun x hx => by
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hx
    exact h.stands_le ha.2 after R
  exact ⟨a, by unfold verdictRound; omega⟩
/-- The places and wires of one ring, on a program d that has grown from c. -/
theorem Firm.foldsOf (h : Firm c n) {among : List ℕ} (ha : among.Nodup ∧ ∀ i ∈ among, i < c.plan.lines.val.length) (after : ℕ)
    {R : Ring × Ring × ℕ} (hR : R ∈ rings) {d : Program} (hd : Firm d m) (hm : max n after + 68 ≤ m) (hs : m + 60000 < 2 ^ 32 - 2 ^ 22) :
    Firm (folds c.plan among after R d).2 (m + 60000) ∧ Beside d (folds c.plan among after R d).2 := by
  obtain ⟨r1, r2⟩ := h.rounds_small ha after
  obtain ⟨l1, l2⟩ : (counts c.plan among after R).length ≤ 66 ∧ ∀ b ∈ counts c.plan among after R, 2 ≤ b ∧ b ≤ 8 := h.either_small ha hR _
  have hr := served_whole hR
  obtain ⟨k1, k2⟩ := h.slots_le
  unfold folds
  dsimp only
  generalize counts c.plan among after R = l at *
  obtain ⟨a1, a2⟩ := hd.levels hr c.plan.parties.preparers (l := l)
    (weighed := if l = [] then verdictRound c.plan among after - 1 else openRound c.plan among after - 1 - l.length)
    (fun b hb => (l2 b hb).2) (by omega) (by split <;> [(subst_vars; simp; omega); omega])
  obtain ⟨b1, b2⟩ := a1.lastMask (by omega) hr c.plan.parties.preparers l (round := openRound c.plan among after) (by omega)
  generalize (Full.levels R.2.1 c.plan.parties.preparers l _ d) = x at *
  generalize (Full.lastMask R.2.1 c.plan.parties.preparers l _ x.2) = y at *
  have t : (word ((if l = [] then 1 else 2) * c.plan.terms.n.val)).val ≤ 62 := (word_le _).trans (by split <;> omega)
  generalize word ((if l = [] then 1 else 2) * c.plan.terms.n.val) = count at *
  have := room_most hr count.val
  have c1 := b1.apart (m := m + 400 * l.length + 1700) (by omega) .Blind hr.wire (count := count) (slot := 0#usize) (copy := none) (by omega) (by omega)
    (by simp) nofun
  obtain ⟨d1, d2⟩ := c1.copies hr (count := count) (first := word y.2.plan.regions.val.length) (Full.apart .Blind R.2.1 count 0#usize none y.2).1
    (Uses c.plan among R) (k := c.plan.terms.slots.val - 1) (by omega) t
    (by rw [(b1.apart_grows ..).2]; exact (word_le _).trans_lt (Nat.lt_succ_self _)) (by omega)
  exact ⟨d1.mono (by omega) hs, ((a2.trans b2).trans (beside_apart b1 ..)).trans d2⟩
theorem uncovered_among (c : Program) : (uncovered c).Nodup ∧ ∀ i ∈ uncovered c, i < c.plan.lines.val.length :=
  ⟨List.nodup_range.filter _, fun _ hi => List.mem_range.1 (List.mem_filter.1 hi).1⟩
theorem arith {n a k : ℕ} (hs : n + (a + 2 ^ 18) < 2 ^ 32 - 2 ^ 22) (hk : k < 4) :
    (n + a + 70 + 60000 * k + 60000 < 2 ^ 32 - 2 ^ 22 ∧ n + a + 70 + 60000 * k + 60000 = n + a + 70 + 60000 * (k + 1)) ∧
      n + a + 70 + 60000 * k ≤ n + (a + 2 ^ 18) := by
  have e : n + a + 70 + 60000 * k + 60000 = n + a + 70 + 60000 * (k + 1) := by rw [Nat.mul_add_one, ← Nat.add_assoc]
  have b (j : ℕ) (hj : j < 4 + 1) : n + a + 70 + 60000 * j ≤ n + (a + 2 ^ 18) := by omega
  exact ⟨⟨lt_of_eq_of_lt e (Nat.lt_of_le_of_lt (b (k + 1) (Nat.succ_lt_succ hk)) hs), e⟩, b k (Nat.lt_succ_of_lt hk)⟩
theorem Firm.runCheck (h₀ : Firm c n) (after : Usize) (hs : n + (after.val + 2 ^ 18) < 2 ^ 32 - 2 ^ 22) :
    Firm (Full.runCheck after c).2 (n + (after.val + 2 ^ 18)) := by
  have h := h₀.settle
  unfold Full.runCheck
  dsimp only
  generalize Full.settle c = c at *
  have ha := uncovered_among c
  obtain ⟨-, r2⟩ := h.rounds_small ha after.val
  generalize (c.plan.run = true ∧ _) = p
  have h1 := (((h.covered (l := c.growth.covered.val.mapIdx fun i b => b || decide (i ∈ uncovered c)) (by simp)).atSlot
    (s := 0#usize) (by simp)).need p).mono (m := n + after.val + 70) (by omega) (by omega)
  have len : (rings.filter (linesOf c.plan (uncovered c) · ≠ [])).length ≤ 3 := List.length_filter_le ..
  have mem : ∀ R ∈ rings.filter (linesOf c.plan (uncovered c) · ≠ []), R ∈ rings := fun R hR => (List.mem_filter.1 hR).1
  generalize rings.filter (linesOf c.plan (uncovered c) · ≠ []) = T at *
  have big (k) (hk : k < T.length) : n + after.val + 70 + 60000 * k + 60000 < 2 ^ 32 - 2 ^ 22 ∧
      n + after.val + 70 + 60000 * k + 60000 = n + after.val + 70 + 60000 * (k + 1) := (arith hs (hk.trans_le (len.trans (Nat.le_succ 3)))).1
  obtain ⟨a1, a2⟩ := mapM_keeps (folds c.plan (uncovered c) after.val) (fun k d => Firm d (n + after.val + 70 + 60000 * k) ∧ Beside _ d)
    T _ ⟨h1, .rfl' _⟩ fun k hk d e => by
      have := h.foldsOf ha after.val (mem _ (List.getElem_mem hk)) e.1 (by omega) (big k hk).1
      rw [(big k hk).2] at this
      exact ⟨this.1, e.2.trans this.2⟩
  have k : _ = c.plan.checks := a2.same.2.2.2.1
  clear a2 h1
  generalize List.mapM (m := Makes) (folds c.plan (uncovered c) after.val) _ _ = a at *
  have a3 := (a1.mono (arith hs (Nat.lt_succ_of_le len)).2 hs).atSlot h.slot
  have l := h.lengths
  have e (x) : (snoc c.plan.checks x).val = c.plan.checks.val ++ [x] := snoc_val _ (by omega)
  exact { a3 with
    lengths := by have := a3.lengths; simp only [e, List.length_append, List.length_singleton] at this ⊢; omega
    checks := fun x hx => by
      simp only [e] at hx
      refine (List.mem_append.1 hx).elim (fun o => (h.checks x o).trans (by omega)) fun o => ?_
      rw [List.mem_singleton.1 o]
      exact (word_le _).trans (by omega)
    grown := by have := a3.grown; simp only [e, k, List.length_append, List.length_singleton] at this ⊢; omega
    extra := fun F e => nomatch a3.plain.symm.trans e
    rounds := by
      refine ⟨a3.latest.trans (le_trans ?_ (le_max_left ..)), a3.rounds.2⟩
      simp only [lastRound, e, k, Build.most_append, List.map_append]
      omega }

end Refine.SeedEngine.Batch.Full
