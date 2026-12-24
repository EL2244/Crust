import Refine.SeedEngineFirm.Statement.Plans
import Refine.SeedEngine.Proof.Program.Kit
/-! # The calls that read a field of a firm plan -/
noncomputable section
namespace Refine.SeedEngineFirm.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word vec most card word_val word_eq vec_eq vec_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx)
variable (P : Plan)

theorem word_max {n : ℕ} (h : n ≤ Usize.max) : (word n).val = n := usize_mk_val n h
theorem vec_max {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (vec l).val = l := by rw [vec, dif_pos h, alloc.vec.Vec.from_val]
/-- A loop over the items of a list, where I holds of the items k passed, and x is the next. -/
theorem each_loop {α σ β : Type} [Inhabited α] (l : List α) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : List α → σ → Prop)
    (post : β → Prop) (n : Usize) (s : σ) (hn : n.val = l.length) (h0 : I [] s)
    (hs : ∀ (i : Usize) it it' s k x, i.val < l.length → l[i.val]! = x → k.length = i.val → k ++ [x] <+: l → nextOf it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (k ++ [x]) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I l s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ :=
  list_loop l body I post n s hn h0 (fun i it it' s hi e h _ => hs i it it' s _ _ hi (getElem!_pos l i.val hi) (by simp; omega)
    (List.take_succ_eq_append_getElem hi ▸ List.take_prefix ..) e h) hd
theorem ite_spec {α : Type} {c : Prop} {inst : Decidable c} {a b : Result α} {post : α → Prop} (h1 : c → a ⦃ post ⦄) (h2 : ¬ c → b ⦃ post ⦄) :
    (if c then a else b) ⦃ post ⦄ := by split <;> simp_all
theorem last_mem {α : Type} {k l : List α} {x : α} (h : k ++ [x] <+: l) : x ∈ l := h.subset (by simp)
theorem tallies_spec : firm.Plan.tallies P ⦃ l => l.val = tallies P ⦄ := by
  unfold firm.Plan.tallies tallies
  cases P.firm
  · exact empty_spec _
  · simp
theorem tallies_le : (tallies P).length ≤ Usize.max := by
  obtain ⟨l, -, e⟩ := spec_imp_exists (tallies_spec P)
  exact e ▸ l.property
/-- The checks as the code reads them. -/
def tallySlice : Slice Tallied := (vec (tallies P)).deref
@[simp] theorem tallySlice_val : (tallySlice P).val = tallies P := by rw [tallySlice, deref_val, vec_max (tallies_le P)]
theorem tallies_eq : firm.Plan.tallies P = ok (tallySlice P) :=
  eq_ok (spec_mono (tallies_spec P) fun _ h => (Slice.eq_iff ..).2 (h.trans (tallySlice_val P).symm))
theorem sums_spec : firm.Plan.sums P ⦃ l => l.val = summed P ⦄ := by
  unfold firm.Plan.sums summed
  cases P.firm
  · exact empty_spec _
  · simp
theorem locks_spec : firm.Plan.locks P ⦃ l => nats l.val = locks P ⦄ := by
  unfold firm.Plan.locks locks
  cases P.firm
  · exact spec_mono (empty_spec _) fun _ h => by rw [h]; rfl
  · simp
theorem is_firm_eq : firm.Plan.is_firm P = ok P.firm.isSome := rfl
theorem is_audit_eq : firm.Plan.is_audit P = ok (decide (IsAudit P)) := by
  unfold firm.Plan.is_audit IsAudit
  cases P.firm with
  | none => simp
  | some F => dsimp only; cases e : F.audit <;> simp [e]
theorem is_bare_eq (p : Usize) : firm.Plan.is_bare P p = ok (decide (IsBare P p.val)) := by
  unfold firm.Plan.is_bare IsBare
  cases P.firm with
  | none => simp
  | some F =>
    dsimp only
    rw [contains_eq _ (fun x y => by simp [Place.Insts.CoreCmpPartialEqPlace.eq]), deref_val]
    simp only [nats, List.mem_map, Option.mem_def, Option.some.injEq, exists_eq_left']
    exact congrArg ok (decide_eq_decide.2 ⟨fun x => ⟨p, x, rfl⟩, fun ⟨q, x, e⟩ => UScalar.eq_of_val_eq e ▸ x⟩)
theorem firm_bits_eq : firm.Plan.firm_bits P = ok (word (firmBits P)) := by
  unfold firm.Plan.firm_bits firmBits
  cases P.firm <;> simp
  rfl
theorem firmBits_val : (word (firmBits P)).val = firmBits P := word_max (by unfold firmBits; cases P.firm <;> simp; scalar_tac)
theorem appended_spec (r : Usize) : firm.Plan.appended P r ⦃ x => x.val = appended P r.val ⦄ := by
  unfold firm.Plan.appended appended
  cases P.firm with
  | none => simp
  | some F =>
    simp only [Option.elim_some, UScalar.eq_equiv, unc]
    split <;> simp
theorem commitIn_lt {r c : ℕ} (h : commitIn P r = some c) : c < (tallies P).length ∧ (tallies P)[c]!.commit.val = r := by
  simpa using List.mem_filter.1 (List.mem_of_getLast? h)
theorem commitIn_some {r : ℕ} : (commitIn P r).isSome ↔ ∃ k ∈ tallies P, k.commit.val = r := by
  rw [commitIn, List.getLast?_isSome, Ne, List.filter_eq_nil_iff]
  simp only [List.mem_range, decide_eq_true_eq, not_forall, not_not, exists_prop]
  exact ⟨fun ⟨c, a, b⟩ => ⟨_, by rw [getElem!_pos _ c a]; exact List.getElem_mem a, b⟩, fun ⟨k, a, b⟩ => by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem a
    exact ⟨c, hc, by rwa [getElem!_pos _ c hc]⟩⟩
theorem commit_in_spec (r : Usize) : firm.Plan.commit_in P r ⦃ c => c.map (·.val) = commitIn P r.val ⦄ := by
  unfold firm.Plan.commit_in firm.Plan.commit_in_loop
  rw [tallies_eq, bind_tc_ok]
  refine index_loop _ (fun k (x : Option Usize) => x.map (·.val) = ((List.range k).filter fun c => (tallies P)[c]!.commit.val = r.val).getLast?)
    _ _ _ _ (by simp) rfl (fun i it it' s hi e hs => ?_) fun it it' s e hs => ?_
  · simp only [firm.Plan.commit_in_loop.body, e, bind_tc_ok, unc, sidx _ _ (show i.val < (tallySlice P).val.length by simpa using hi),
      tallySlice_val, UScalar.eq_equiv, List.range_succ, List.filter_append]
    split <;> rename_i c <;> exact (spec_ok _).2 ⟨_, rfl, by simp only [List.filter_singleton, c, decide_true, decide_false]; simp [hs]⟩
  · simp only [firm.Plan.commit_in_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [commitIn] using hs⟩
theorem map_word {c : Option Usize} {x : Option ℕ} (h : c.map (·.val) = x) : c = x.map word := by subst h; cases c <;> simp
theorem commit_in_eq (r : Usize) : firm.Plan.commit_in P r = ok ((commitIn P r.val).map word) :=
  eq_ok (spec_mono (commit_in_spec P r) fun _ => map_word)
theorem reveal_in_spec (r : Usize) : firm.Plan.reveal_in P r ⦃ c => c.map (·.val) = revealIn P r.val ⦄ := by
  unfold firm.Plan.reveal_in revealIn
  split <;> rename_i c
  · have c : 0 < r.val := c
    step as ⟨i, hi⟩
    rw [if_neg (by omega), ← hi]
    exact commit_in_spec P i
  · have c : ¬ 0 < r.val := c
    rw [if_pos (by omega)]; simp
theorem after_reveal_eq (r : Usize) : firm.Plan.after_reveal P r = ok (decide (2 < r.val ∧ (commitIn P (r.val - 2)).isSome)) := by
  unfold firm.Plan.after_reveal
  split <;> rename_i c
  · have c : 2 < r.val := c
    rw [Build.Code.sub_eq _ _ (by simpa using c.le), bind_tc_ok, commit_in_eq, bind_tc_ok, word_max (by scalar_tac)]
    simp [c]
  · have c : ¬ 2 < r.val := c
    simp [c]
theorem last_reveal_eq (h : ∀ k ∈ tallies P, k.commit.val + 1 < 2 ^ 32) : firm.Plan.last_reveal P = ok (word (lastReveal P)) := by
  unfold firm.Plan.last_reveal firm.Plan.last_reveal_loop
  rw [tallies_eq, bind_tc_ok]
  refine eq_ok (list_loop (tallies P) _ (fun l (x : Usize) => x.val = most (l.map (·.commit.val + 1))) _ _ _ (by simp) rfl
    (fun i it it' s hi e hs _ => ?_) fun it it' s e hs => ?_)
  · have := Build.le_max (h _ (List.getElem_mem hi))
    simp only [firm.Plan.last_reveal_loop.body, e, bind_tc_ok, unc, sidx _ _ (show i.val < (tallySlice P).val.length by simpa using hi),
      tallySlice_val]
    rw [getElem!_pos (tallies P) i.val hi]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    exact ⟨_, rfl, by rw [List.map_append, most_append, hb, hs, ha]; simp [most]⟩
  · simp only [firm.Plan.last_reveal_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, word_eq hs⟩
theorem tallies_once_eq : firm.Plan.tallies_once P = ok (decide (∃ k, tallies P = [k] ∧ k.tests.val.length ≤ 3)) := by
  unfold firm.Plan.tallies_once
  simp only [tallies_eq, bind_tc_ok, UScalar.eq_equiv, Slice.len_val, Slice.length, tallySlice_val]
  split <;> rename_i c
  · obtain ⟨k, e⟩ := List.length_eq_one_iff.1 c
    rw [sidx _ _ (by simp [e]), bind_tc_ok]
    simp [e]
  · exact congrArg ok (decide_eq_false fun ⟨k, e, _⟩ => c (by rw [e]; rfl)).symm
theorem commit_eq (i : Usize) (h : i.val < (tallies P).length) : audit.Plan.commit P i = ok (tallies P)[i.val]!.commit := by
  unfold audit.Plan.commit
  rw [tallies_eq, bind_tc_ok, sidx _ _ (by simpa using h), bind_tc_ok, tallySlice_val]
theorem starred_eq (i : Usize) (h : i.val < P.lines.val.length) : audit.Plan.starred P i = ok (line P i.val).form.star.isSome := by
  unfold audit.Plan.starred
  rw [idx _ _ h, bind_tc_ok]; rfl

theorem _root_.Refine.SeedEngineFirm.reads_holds : Reads := fun P =>
  ⟨of_eq (is_firm_eq P) rfl, of_eq (is_audit_eq P) decide_eq_true_iff, tallies_spec P, locks_spec P, of_eq (firm_bits_eq P) (firmBits_val P),
    fun i => ⟨of_eq (is_bare_eq P i) decide_eq_true_iff, appended_spec P i, commit_in_spec P i, reveal_in_spec P i,
      fun h => of_eq (commit_eq P i h) rfl, fun h => of_eq (starred_eq P i h) rfl⟩⟩

end Refine.SeedEngineFirm.Plans
