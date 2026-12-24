import Refine.FrazilRobust.Proof.Safe.Plans.Finish
import Refine.FrazilRobust.Proof.Safe.Plans.Calls
import Refine.SeedEngine.Proof.Plan.Facts
/-! # Sets of first holders, and the start of a batch -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.SeedEngine.Batch.Build (Makes)
open Refine.SeedEngine.Batch.Proof (mem_listed listed_nodup listed_length listed_le)
variable {c : Program} {U : U32} {t : seed_engine.keys.Terms}

theorem sum_bit {l : List ℕ} (h : l.Nodup) (i : ℕ) : (l.map (2 ^ ·)).sum.testBit i ↔ i ∈ l := by
  rw [← List.sum_toFinset _ h, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow, List.mem_toFinset]
theorem or_bit (l : List ℕ) (V i : ℕ) : (l.foldl (fun U j => U ||| 2 ^ j) V).testBit i ↔ V.testBit i ∨ i ∈ l := by
  induction l generalizing V with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq, or_assoc, eq_comm (a := a)]
/-- The set of the first k members of U. -/
theorem first_set {k V : ℕ} (hk : 0 < k ∧ k ≤ card U) (hV : ∀ i, V.testBit i ↔ i ∈ (listed U.val).take k) :
    (Build.set V).val ≠ 0 ∧ Build.Within (Build.set V) U ∧ card (Build.set V) = k := by
  have lt : V < 2 ^ 32 := Nat.lt_pow_two_of_testBit _ fun i hi => Bool.eq_false_iff.2 fun z => by
    have := (mem_listed.1 (List.mem_of_mem_take ((hV i).1 z))).1; omega
  have v : (Build.set V).val = V := Nat.mod_eq_of_lt lt
  have m : members V = ((listed U.val).take k).toFinset := Finset.ext fun i => by
    simp only [members, Finset.mem_filter, Finset.mem_range, hV, List.mem_toFinset]
    exact ⟨(·.2), fun z => ⟨(mem_listed.1 (List.mem_of_mem_take z)).1, z⟩⟩
  have cd : card (Build.set V) = k := by
    rw [card, v, m, List.toFinset_card_of_nodup ((listed_nodup _).sublist (List.take_sublist ..)), List.length_take, listed_length]
    exact min_eq_left hk.2
  refine ⟨fun z => ?_, Nat.eq_of_testBit_eq fun i => ?_, cd⟩
  · rw [card, z] at cd; simp [members] at cd; omega
  · rw [v, Nat.testBit_and, Bool.eq_iff_iff, Bool.and_eq_true]
    exact ⟨(·.1), fun z => ⟨z, (mem_listed.1 (List.mem_of_mem_take ((hV i).1 z))).2⟩⟩
theorem ne_zero {k} (h : k < card U) : U.val ≠ 0 := fun z => by rw [card, z] at h; simp [members] at h
/-- The notes of the lock. -/
theorem notes_adds (ok : c.refused = false) (h : c.plan.publics.val = [] ∧ c.plan.steps.val = []) (l : List ℕ) (hl : l.length ≤ 32)
    (hj : ∀ j ∈ l, j < 32 ∧ c.plan.parties.preparers.val.testBit j) :
    let a := l.mapM (m := Makes) (fun j => Build.told (Build.bare 1#usize (.Note (word j)) .Bit 512#usize (Build.one (word j)))) c
    a.2.refused = false ∧ ∃ us ss, Adds c a.2 [] us ss [] ∧ us.length = l.length ∧ ss.length = l.length ∧
      (∀ s ∈ ss, ∃ j V u, s = { Build.bare 1#usize (.Note j) .Bit 512#usize V with «public» := some u }) ∧ (∀ u ∈ us, u.ready.val = 1) ∧
      ∀ i < us.length, ∃ s ∈ ss, s.public.map (·.val) = some i := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨ok, [], [], ⟨by simp; rfl, by simp; rfl, by simp; rfl, by simp; rfl, ⟨rfl, rfl⟩, units_refl _, id⟩, by simp⟩
  | append_singleton l j ih =>
    rw [List.length_append, List.length_singleton] at hl
    obtain ⟨a, us, ss, A, l1, l2, p, q, r⟩ := ih (by omega) fun i m => hj i (by simp [m])
    rw [List.mapM_append]
    change let d := (Build.told _ (l.mapM (m := Makes) _ c).2).2; d.refused = false ∧ ∃ us ss, Adds c d [] us ss [] ∧ _
    generalize (l.mapM (m := Makes) _ c).2 = d at a A ⊢
    have e1 : d.plan.publics.val.length = l.length := by simp [A.publics, h.1, l1]
    have e2 : d.plan.steps.val.length = l.length := by simp [A.steps, h.2, l2]
    obtain ⟨j1, j2⟩ := hj j (by simp)
    have v : (Build.one (word j)).val = 2 ^ j := by
      rw [Build.one, wval (by omega), Nat.mod_eq_of_lt j1]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) j1)
    refine ⟨need_ok.2 ⟨a, by simp [Build.bare], by simp [Build.bare], by show (Build.one _).val ≠ 0; rw [v]; positivity, ?_⟩, _, _,
      A.addTold (by omega) (by omega) _, by simp [l1], by simp [l2], List.forall_mem_append.2 ⟨p, List.forall_mem_singleton.2 ⟨_, _, _, rfl⟩⟩,
      List.forall_mem_append.2 ⟨q, by simp [Build.bare]⟩, fun i hi => ?_⟩
    · show (Build.one _).val &&& d.plan.parties.preparers.val = (Build.one _).val
      rw [v, show d.plan.parties = c.plan.parties from congrArg (·.plan.parties) A.same.1, Nat.and_comm, Nat.and_two_pow, j2]; simp
    · by_cases z : i < us.length
      · exact (r i z).imp fun _ y => ⟨List.mem_append_left _ y.1, y.2⟩
      · simp only [List.length_append, List.length_singleton] at hi
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), congrArg some ((wval (by omega)).trans (by omega))⟩
/-- The terms have 3f + 1 holders and f + 1 slots, and U holds more than 2f of them. -/
def Seats (t : seed_engine.keys.Terms) (U : U32) : Prop :=
  Valid t ∧ t.n.val = 3 * t.f.val + 1 ∧ t.slots.val = t.f.val + 1 ∧ U.val < 2 ^ t.n.val ∧ 2 * t.f.val < card U
theorem start_ok (E : Engine) (W : Words64) (h : Seats t U) : ∃ c₀ c, seed_engine.program.firm.Program.firm t U = ok c₀ ∧
    Program.check_ring c₀ 22#usize = ok c ∧ St U c (2 ^ 15 + 1) ∧ Batched c U ∧ c.plan.terms = t ∧ c.plan.parties.preparers = U ∧
    bitsOf c.plan.steps.val ≤ 32 * 520 ∧ wideOf c.plan.steps.val = 0 := by
  have B : Built (SeedEngineFirm.Builder.batch t U) (2 ^ 15) := .batch t U _ h.1 le_rfl (by norm_num)
  have ok' : (Call.old (.first (.checkRing 22#usize))).Ok (SeedEngineFirm.Builder.batch t U) := by simp [Call.Ok, Build.Call.Ok]
  obtain ⟨fine, us, ss, A, l1, l2, p, q, r⟩ := notes_adds (c := SeedEngineFirm.Builder.among t U false) (by simpa [SeedEngineFirm.Builder.among] using h.2)
    ⟨nil_val, nil_val⟩ (listed U.val) (listed_le _) fun j m => mem_listed.1 m
  have l := listed_le U.val
  have nr := first_set (U := U) (k := t.f.val + 1) ⟨by omega, by have := h.2.2.2.2; have := h.1.1; omega⟩
    (sum_bit ((listed_nodup _).sublist (List.take_sublist ..)))
  refine ⟨_, _, (E.starts W t U h.1).1, (made E W _).checkRing _ ⟨_, B, ok', by norm_num [Call.cost, Full.Call.cost, Build.Call.cost]⟩, ?_⟩
  have B' := Built.call (m := 2 ^ 15 + 1) _ B ok' le_rfl (by norm_num)
  unfold SeedEngineFirm.Builder.batch at B' ⊢
  generalize (listed U.val).mapM (m := Makes) _ (SeedEngineFirm.Builder.among t U false) = a at fine A B' ⊢
  have n1 : a.2.plan.nodes.val = [] := A.nodes.trans (by simp; exact nil_val)
  have n2 : a.2.plan.publics.val = us := A.publics.trans (by erw [nil_val]; rfl)
  have n3 : a.2.plan.steps.val = ss := A.steps.trans (by erw [nil_val]; rfl)
  have n4 : a.2.plan.lines.val = [] := A.lines.trans (by simp; exact nil_val)
  have n5 : a.2.plan.regions.val.length ≤ 1 := A.units.1.1.trans (by erw [nil_val]; rfl)
  have e := A.same.1
  have f : a.2.plan.firm = _ := congrArg (·.plan.firm) e
  have tm : a.2.plan.terms = t := congrArg (·.plan.terms) e
  have pa : a.2.plan.parties = _ := congrArg (·.plan.parties) e
  refine ⟨⟨⟨_, le_rfl, B'⟩, ⟨need_ok.2 ⟨fine, by decide⟩, ⟨⟨congrArg (·.preparers) pa, ne_zero h.2.2.2.2, by erw [tm]; exact h.2.2.2.2⟩,
      congrArg (·.follows) e, by simp only [SeedEngineFirm.tallies, Build.checkRing, Build.need, SeedEngineFirm.Builder.onFirm, f]; exact nil_val,
      (congrArg (·.plan.checks.val) e).trans nil_val, congrArg (·.plan.run) e⟩, A.units.2 (fun G m => by erw [nil_val] at m; cases m),
      by erw [A.same.2, tm]; exact h.1.2.2.2.2.1⟩, by erw [n1, n2, n3, n4]; exact ⟨by simp, by omega, by omega, n5.trans (by omega), by simp⟩, by erw [n1]; simp, fun s m => ?_, by erw [n4]; simp,
      fun u m => ?_, fun u hu => by erw [n3]; exact r u (n2 ▸ hu)⟩,
    ⟨by erw [tm]; exact h.1, by erw [pa]; exact ⟨rfl, nr.1, nr.2.1⟩, ⟨(congrArg (·.plan.ties.val) e).trans nil_val, (congrArg (·.plan.numbers.val) e).trans nil_val,
      (congrArg (·.plan.factors.val) e).trans nil_val, congrArg (·.plan.link) e⟩, rfl, _, congrArg (Option.map _) f, nil_val, nil_val⟩,
    tm, congrArg (·.preparers) pa, ?_, ?_⟩
  · obtain ⟨j, V, u, rfl⟩ := p s (n3 ▸ m)
    exact ⟨⟨by simp [Build.bare], ⟨.inr (.inr ⟨_, rfl⟩), nil_val⟩, .inl rfl, nofun⟩, nofun⟩
  · obtain ⟨s, hs⟩ := List.exists_mem_of_length_pos (l := ss) (by rw [l2, ← l1]; exact List.length_pos_of_mem (n2 ▸ m))
    obtain ⟨j, V, u', e⟩ := p s hs
    exact (q u (n2 ▸ m)).trans_le (le_most (List.mem_map.2 ⟨s, by erw [n3]; exact hs, by simp [e, Build.bare]⟩))
  · erw [n3]
    refine (List.sum_le_card_nsmul _ 520 fun _ m => ?_).trans (by simp; omega)
    obtain ⟨s, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨j, V, u, rfl⟩ := p s m'
    simp [Build.bare]
  · erw [n3]
    refine List.sum_eq_zero fun _ m => ?_
    obtain ⟨s, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨j, V, u, rfl⟩ := p s m'
    simp [Build.bare]

end Refine.RobustPlans
