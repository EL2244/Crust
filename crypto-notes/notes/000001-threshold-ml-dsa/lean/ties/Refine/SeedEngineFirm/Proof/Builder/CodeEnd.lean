import Refine.SeedEngineFirm.Proof.Builder.CodeTally
import Refine.SeedEngineFirm.Proof.Builder.CodeGrow
import Refine.SeedEngine.Proof.Full.Finish.Settle
import Refine.SeedEngine.Proof.Full.Finish.Weigh
/-! # The end of finish on a firm batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set ruled vec snoc Makes most card need wire head told bare one addNode addShown addStep addLine Panel Starred Binary upto
  word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq last_eq len_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq need_eq need_true need_need
  need_congr ext' ext'' nodeAt idxMut_last mem_at Forms.bind_eq)
open Full (Mode Firm FormRing WireRing room lone)
variable {c d : Program} {n m : ℕ}

open Full (filed everyLine)
open Full.Code (Among range_eq nats_words lists lists_length lists_succ wide_ok)
open Proof.Vectors (Spaced)

theorem all_eq (k : Usize) (hk : k.val < 2 ^ 32 - 1) :
    firm.Program.finish_firm_loop0 ⟨0#usize, k⟩ (alloc.vec.Vec.new Usize) = ok (vec ((List.range k.val).map word)) := by
  unfold firm.Program.finish_firm_loop0
  refine range_eq _ (fun j => vec ((List.range j).map word)) _ _ _ _ (by simp) (new_eq _) (fun i it it' _ hi z => ?_) fun it it' z => ?_
  · simp only [firm.Program.finish_firm_loop0.body, z, bind_tc_ok, unc, Build.Code.push_map ((List.range i.val).map word) (by simp; omega),
      List.range_succ, List.map_append, List.map_singleton, Build.word_of_val]
  · simp only [firm.Program.finish_firm_loop0.body, z, bind_tc_ok, unc]
theorem kinds_eq (v : alloc.vec.Vec Step) (g : Bool) : firm.Program.finish_firm_loop1 ⟨0#usize, v.len⟩ v g =
    ok (g && decide (∀ s ∈ v.val, (∀ x, s.kind ≠ .Loose x) ∧ ∀ k, s.kind ≠ .Cut k)) := by
  unfold firm.Program.finish_firm_loop1
  rw [Local.all_eq _ (fun j => (∀ x, v.val[j]!.kind ≠ .Loose x) ∧ ∀ k, v.val[j]!.kind ≠ .Cut k) _ _ (fun i it it' x hi z => ?_) fun it it' x z => ?_]
  · exact congrArg (fun b => ok (g && b)) (decide_eq_decide.2 (by
      simpa using Local.forall_at (l := v.val) (p := fun s : Step => (∀ x, s.kind ≠ .Loose x) ∧ ∀ k, s.kind ≠ .Cut k)))
  · simp only [firm.Program.finish_firm_loop1.body, z, bind_tc_ok, unc, idx v i (by simpa using hi)]
    cases v.val[i.val]!.kind <;> simp
  · simp only [firm.Program.finish_firm_loop1.body, z, bind_tc_ok, unc]
theorem filed_eq (P : Plan) {R : ℕ} (hR : R < 2 ^ 32) (hl : P.steps.val.length + 1 < 2 ^ 32) (h : ∀ s ∈ P.steps.val, 0 < s.round.val ∧ s.round.val ≤ R) :
    firm.Program.finish_firm_loop2 ⟨0#usize, P.steps.len⟩ P.steps (vec (List.replicate R (vec []))) = ok (filed P R) := by
  have hv (k) : (vec (lists P k R)).val = lists P k R := vec_val (by rw [lists_length]; exact hR)
  unfold firm.Program.finish_firm_loop2
  refine range_eq _ (fun k => vec (lists P k R)) _ _ _ _ (by simp) (congrArg vec (by simp [lists, Full.filedTo])) ?_ ?_
  · intro i it it' _ h2 e
    have h2 : i.val < P.steps.val.length := by simpa using h2
    obtain ⟨a, b⟩ : 0 < (step P i.val).round.val ∧ (step P i.val).round.val ≤ R := h _ (mem_at h2)
    have e1 : (word ((step P i.val).round.val - 1)).val = _ := word_val (by omega)
    have lt : (step P i.val).round.val - 1 < (lists P i.val R).length := by rw [lists_length]; omega
    have short : (lists P i.val R)[(step P i.val).round.val - 1]!.val.length + 1 < 2 ^ 32 := by
      rw [getElem!_pos (lists P i.val R) _ lt]
      simp only [lists, Full.filedTo, List.getElem_map]
      have := List.length_filter_le (fun p => decide ((step P p).round.val = (List.range' 1 R)[(step P i.val).round.val - 1]'(by
        simpa [lists_length] using lt))) (List.range i.val)
      rw [List.length_range] at this
      rw [vec_val (by rw [List.length_map]; omega), List.length_map]; omega
    simp only [firm.Program.finish_firm_loop2.body, e, bind_tc_ok, unc, idx _ i h2]
    rw [show P.steps.val[i.val]! = step P i.val from rfl, sub_eq (step P i.val).round 1#usize a, bind_tc_ok, show (1#usize).val = 1 from rfl,
      idxMut _ _ (by rwa [e1, hv]), e1, hv]
    simp only [bind_tc_ok, unc, push_eq _ i short]
    rw [← lists_succ a b (by omega), Build.word_of_val]
  · intro it it' e
    simp only [firm.Program.finish_firm_loop2.body, e, bind_tc_ok, unc]
    simp [filed, lists, Full.filedTo, List.map_map, Function.comp_def]
theorem filed_places (P : Plan) {R r : ℕ} (hR : R < 2 ^ 32) (hl : P.steps.val.length < 2 ^ 32) (h1 : 1 ≤ r) (h2 : r ≤ R) :
    nats (filed P R).val[r - 1]!.val = (List.range P.steps.val.length).filter fun p => (step P p).round.val = r := by
  have m (q : ℕ → Bool) : ((List.range P.steps.val.length).filter q).length < 2 ^ 32 := (List.length_filter_le ..).trans_lt (by simpa using hl)
  rw [filed, vec_val (by simpa using hR), getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range', vec_val (by simpa using m _),
    nats_words fun i hi => (List.mem_range.1 (List.mem_filter.1 hi).1).trans hl, show 1 + 1 * (r - 1) = r by omega]
/-- The program that the check of a batch starts from, and the end of finish. -/
def searched (d : Program) : Program := onFirm ({ · with owners := vec (owners d.plan) }) (need d (Searched d.plan))
def ended (d : Program) : Program := ending (tallied (everyLine d.plan) d.plan.weighed.val (searched d)).2

variable [M : Mode]
/-- What the end of finish asks of a batch that is not refused. -/
structure Ready (d : Program) : Prop where
  steps : ∀ s ∈ d.plan.steps.val, WireRing s.ring ∧ ∀ k ∈ s.packed, k.val < d.plan.terms.slots.val
  numbers : ∀ x ∈ d.plan.numbers.val, x.owner.val < 32 ∧ ∀ k a, x.factors = .Direct k a → k.val < d.plan.ties.val.length
  span : 0 < span d.plan
  tallies : tallies d.plan = []
theorem ring_ok {r : Ring} (h : WireRing r) : RingOk r := by
  rcases wide_ok h with (a | a) | ⟨a, -⟩
  exacts [.inl a, .inr (.inr a), a.imp id .inl]
theorem firm_searched (h : Firm d n) : Firm (searched d) n := firm_onFirm (h.need _) _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
/-- The program after a tally. -/
theorem tallied_at (W : Words64) (hm : M.firm = true) (h : Firm c n) {l : List ℕ} (ha : Among c l) {after : ℕ} (hn : n < 2 ^ 31 ∧ after < 2 ^ 31) :
    ∃ y m, ∃ t : Tallied, let v := commitRound c.plan l after (rings c)
      Stage (need { c with slot := 0#usize } (taking c.plan l (rings c) ≠ [] ∧ ∀ k ∈ tallies c.plan, k.commit.val + 1 < v ∨ v + 1 < k.commit.val))
        y m v ∧ t.commit.val = v ∧ v < 2 ^ 32 - 1 ∧
      tallied l after c = (word (tallies c.plan).length, onFirm (fun F => { F with tallies := snoc F.tallies t }) { y with slot := c.slot }) := by
  have r := (rounds_le hm h hn.1 ha after).2.1
  exact ⟨_, _, _, tests_keep W hm ((h.atSlot (s := 0#usize) (by simp)).need _) (l := l) ha hn rfl (taking c.plan l (rings c))
    ⟨List.length_filter_le .., fun R hR => (List.mem_filter.1 hR).1⟩, word_val (by omega), by omega, rfl⟩
omit M in
theorem after_lt {P : Plan} {l : List ℕ} {after : ℕ} {all : List (Ring × Ring × ℕ)} (h : taking P l all ≠ []) : after < commitRound P l after all := by
  obtain ⟨R, hR⟩ := List.exists_mem_of_ne_nil _ h
  have := le_most (List.mem_map_of_mem (f := stands P l after) hR)
  have : after ≤ stands P l after R := le_max_left ..
  unfold commitRound; omega
omit M in
theorem tallies_snoc {F : firm.Firm} (e : c.plan.firm = some F) (h : F.tallies.val.length + 1 < 2 ^ 32) (t : Tallied) :
    tallies (onFirm (fun F => { F with tallies := snoc F.tallies t }) c).plan = F.tallies.val ++ [t] := by
  simp only [tallies, onFirm, e, Option.map_some, Option.elim, snoc_val t h]
theorem ended_ok (W : Words64) (hm : M.firm = true) (h : Firm d n) (hn : n < 2 ^ 31 ∧ d.plan.weighed.val < 2 ^ 31) (x : (ended d).refused = false) :
    d.refused = false ∧ Searched d.plan ∧ d.plan.weighed.val < 256 := by
  have h' := firm_searched h
  obtain ⟨y, m, t, k, e1, e2, e⟩ := tallied_at W hm h' (l := everyLine d.plan) ⟨List.nodup_range, fun _ => List.mem_range.1⟩ hn
  obtain ⟨F, eF⟩ := Option.isSome_iff_exists.1 (firm_some h' hm)
  have lF := (h'.extra F eF).lengths.1
  rw [ended, e, ending, Build.need_refused] at x
  have z := (Build.need_refused ..).1 (k.keep.rest.2.2.2.2.2 x.1)
  have a := after_lt (after := d.plan.weighed.val) z.2.1
  have b : t.commit.val + 1 ≤ _ := le_most (List.mem_map_of_mem (f := fun k : Tallied => k.commit.val + 1) 
    ((tallies_snoc (c := { y with slot := (searched d).slot }) (k.keep.rest.1.trans eF) (by omega) t).symm ▸ List.mem_append_right _ (.head _)))
  have := b.trans_lt x.2.2.1
  exact ⟨((Build.need_refused ..).1 z.1).1, ((Build.need_refused ..).1 z.1).2, by omega⟩
theorem finishFirm_eq (W : Words64) (hm : M.firm = true) (h : Firm d n) (hn : n + 2 ^ 19 < 2 ^ 31 ∧ d.plan.weighed.val < 2 ^ 31) (r : Ready d)
    (h1 : d.plan.own_wires.val ≤ d.plan.nodes.val.length) (h2 : 2 * (dealers d.plan).length ≤ d.plan.lines.val.length)
    (h3 : ∀ s ∈ d.plan.steps.val, (∀ v, s.kind ≠ .Loose v) → s.round.val ≤ d.plan.weighed.val) : firm.Program.finish_firm d d.plan.weighed =
      ok (if (ended d).refused = false then .Ok (ended d).plan else .Err .Order) := by
  have h' := firm_searched h
  have hL := h.lines_le
  have ha : Among (searched d) (everyLine d.plan) := ⟨List.nodup_range, fun _ => List.mem_range.1⟩
  obtain ⟨F, eF⟩ := Option.isSome_iff_exists.1 (firm_some h hm)
  have xF := h.extra F eF
  have dv : nats (vec ((everyLine d.plan).map word)).deref.val = everyLine d.plan := by
    rw [deref_val, vec_val (by simp [everyLine]; omega), nats_words fun i hi => by have := List.mem_range.1 hi; omega]
  have e1 := tallied_eq W hm h' (vec ((everyLine d.plan).map word)).deref (by rwa [dv]) d.plan.weighed hn
  obtain ⟨y, m, t, k, t1, t2, e⟩ := tallied_at W hm h' ha (after := d.plan.weighed.val) (by omega)
  have sm : summed d.plan = F.summed.val := by rw [summed, eF]; rfl
  have t0 : F.tallies.val = [] := by have := r.tallies; rwa [tallies, eF] at this
  have eS : (searched d).plan.firm = some { F with owners := vec (owners d.plan) } := by simp only [searched, onFirm, Build.need_plan, eF, Option.map_some]
  have eT := tallies_snoc (c := { y with slot := (searched d).slot }) (k.keep.rest.1.trans eS) (by simp [t0]) t
  rw [dv, e, show tallies (searched d).plan = [] by rw [tallies, eS]; exact t0] at e1
  unfold firm.Program.finish_firm ended
  rw [Local.owners_eq W h.terms (fun L hL => Full.Code.form_in h hL) (by omega) h2, bind_tc_ok, unc]
  dsimp only
  rw [all_eq _ (by simp; omega), bind_tc_ok, kinds_eq, bind_tc_ok, Local.searchable_eq r.numbers (sm ▸ xF.summed.1) (sm ▸ xF.summed.2) h1 fun w hw => ⟨?_, fun a e => ((h.wire (by omega)).2.2.2.2.2 a e).2⟩,
    bind_tc_ok, need_eq, bind_tc_ok, need_congr d (q := Searched d.plan) (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Searched]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨⟨a, b⟩, c⟩⟩),
    Local.extra_eq (c := need d _) eF, bind_tc_ok, unc, e]
  swap
  · rcases wide_ok (h.wire (show w < _ by omega)).1 with ((z | z | z | z) | z | z) | ⟨-, _, z | z⟩ <;> simp [z]
  dsimp only
  rw [Local.onFirm_congr (F := F) (g := ({ · with owners := vec (owners d.plan) })) (by exact eF) rfl]
  refine Forms.bind_eq e1 ?_
  have f := k.keep.firm
  have fs := f.small
  have ok1 : (onFirm (fun F => { F with tallies := snoc F.tallies t }) { y with slot := (searched d).slot }).refused = false →
      (d.refused = false ∧ Searched d.plan) ∧ taking (searched d).plan (everyLine d.plan) (rings (searched d)) ≠ [] := fun x =>
    have z := (Build.need_refused ..).1 (k.keep.rest.2.2.2.2.2 x)
    ⟨(Build.need_refused ..).1 z.1, z.2.1⟩
  have same : let T := (onFirm (fun F => { F with tallies := snoc F.tallies t }) { y with slot := (searched d).slot })
      T.plan.regions = y.plan.regions ∧ T.plan.steps = y.plan.steps ∧ T.plan.terms = y.plan.terms ∧ T.refused = y.refused ∧ span T.plan = span d.plan :=
    ⟨rfl, rfl, rfl, rfl, by simp only [span, onFirm, k.keep.rest.1.trans eS, eF, Option.map_some]; rfl⟩
  rw [t0, List.nil_append] at eT
  generalize onFirm (fun F => { F with tallies := snoc F.tallies t }) { y with slot := (searched d).slot } = T at *
  obtain ⟨s1, s2, s3, s4, s5⟩ := same
  have rv : lastReveal T.plan = t.commit.val + 1 := by simp [lastReveal, eT, most]
  simp only [unc, Plans.tallies_once_eq, bind_tc_ok, need_eq, eT, List.cons.injEq, and_true, exists_eq_left']
  by_cases good : T.refused = false ∧ t.tests.val.length ≤ 3
  swap
  · rw [if_pos (by rw [Build.Code.need_refused]; simpa [or_iff_not_imp_left] using good), if_neg fun x => good ?_]
    rw [ending, Build.need_refused] at x
    exact ⟨x.1, x.2.1 t (show t ∈ tallies T.plan by simp [eT])⟩
  obtain ⟨⟨o1, o2⟩, o3⟩ := ok1 good.1
  have a := after_lt (after := d.plan.weighed.val) o3
  have all : ∀ s ∈ T.plan.steps.val, (0 < s.round.val ∧ s.round.val ≤ t.commit.val + 1) ∧ RingOk s.ring ∧
      (∀ j ∈ s.packed, j.val < T.plan.terms.slots.val) ∧ ∀ j, s.kind ≠ .Cut j := fun s hs => by
    rw [s2] at hs
    rw [s3, k.keep.terms]
    refine ⟨⟨(f.steps s hs).2.2.2.1 (s4 ▸ good.1), ?_⟩, ?_, ?_, (k.rounds s hs).elim (fun m => (o2.1 s m).2) (·.2)⟩
    · rcases k.rounds s hs with m | m
      · have := h3 s m (o2.1 s m).1; omega
      · omega
    · exact ring_ok ((k.keep.fresh s hs).elim (fun m => (r.steps s m).1) (·.1))
    · exact (k.keep.fresh s hs).elim (fun m => (r.steps s m).2) fun m => by simp [m.2]
  have ls : T.plan.steps.val.length + 1 < 2 ^ 32 := by have := f.steps_le; rw [s2]; omega
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneUsize) (alloc.vec.Vec.new Usize)
    (Full.Code.cloneWords _) (word (t.commit.val + 1)))
  rw [word_val (by omega), new_eq] at hv
  rw [need_true T (by simpa using good.2), if_neg (by simp [good.1]), Full.Code.placeRegions_by W f blocksOf (fun _ _ => rfl) T s1, bind_tc_ok]
  have e2 : firm.Program.reveal T (word 0) = ok (word (t.commit.val + 1)) := by
    rw [Local.reveal_eq _ (by simp [eT]; omega), eT, word_val (n := 0) (by norm_num)]; rfl
  refine Forms.bind_eq e2 ?_
  simp only [ev, bind_tc_ok, vec_eq hv, filed_eq T.plan (by omega) ls fun s hs => (all s hs).1]
  have fl : (filed T.plan (t.commit.val + 1)).val.length = t.commit.val + 1 := by rw [filed, vec_val (by simp; omega)]; simp
  have lR : (filed T.plan (t.commit.val + 1)).val.length < cap := by rw [cap_eq]; omega
  refine (Forms.bind_eq (Local.in_reach_eq (c := { T with
    plan.regions := vec (Full.Code.placedBy blocksOf y.plan.regions.val), plan.rounds := filed T.plan (t.commit.val + 1) }) W
    ⟨⟨s3 ▸ f.terms, r.span.trans_eq s5.symm⟩, ⟨cap_eq ▸ lt_trans (Nat.lt_succ_self _) ls, ?_⟩,
    fun s hs => (all s hs).2, fun j j1 j2 => ?_⟩ (by exact lR)) rfl).trans ?_
  · have := f.sums.1
    have := List.sum_le_sum (l := y.plan.steps.val) (f := fun s : Step => s.count.val) (g := fun s => s.count.val + 1) fun _ _ => Nat.le_succ _
    show (T.plan.steps.val.map _).sum < _
    rw [cap_eq, s2]; omega
  · show (nats (filed T.plan (t.commit.val + 1)).val[j - 1]!.val).Nodup ∧ ∀ p ∈ nats (filed T.plan (t.commit.val + 1)).val[j - 1]!.val, _
    rw [filed_places T.plan (by omega) (by omega) j1 (fl ▸ j2)]
    exact ⟨List.nodup_range.filter _, fun p hp => List.mem_range.1 (List.mem_filter.1 hp).1⟩
  · rw [ending, rv, ← s1]
    simp only [rounds, fl, decide_eq_true_eq]
    rw [need_congr _ (and_iff_right (a := ∀ k ∈ tallies T.plan, k.tests.val.length ≤ 3) (by simpa [eT] using good.2)).symm]
    exact (apply_ite ok ..).symm.trans (congrArg ok ((ite_not ..).symm.trans (if_congr (Bool.not_eq_true _).to_iff rfl rfl)))

end Refine.SeedEngineFirm.Builder.Code
