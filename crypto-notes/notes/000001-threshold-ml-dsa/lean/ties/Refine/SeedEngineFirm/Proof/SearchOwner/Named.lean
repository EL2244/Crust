import Refine.SeedEngineFirm.Proof.SearchOwner.Ties
/-! # A step names a member of A only for a false row or false ties -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Owner
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Fit (mem_listed' sum_listed members_lt)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A : ℕ} {x : ℕ → Mem} {o : ℕ → Own R}
  {log : ℕ → ℕ → Bytes} {setup : Bytes} {W : Walk R} {board : Board}
variable {m j : ℕ} {V : Mem}

theorem mine_pad {o : Own R} (me : o.me = j) {l} (q : l ∈ othersOf C v j) : (mineOf C v o).getD ((tieSums C v).length + (othersOf C v j).idxOf l) 0 =
    weighedPads C v o l (0, (shared v.P (2 ^ j + 2 ^ l)).length) := by
  subst me
  simp [mineOf, List.idxOf_lt_length_of_mem q]
variable (h : Jointly C I v len A x o log) (t : TestFacts C v len)
include h t
theorem ties_named (hs : Honest.Slotted v.P) (ok : W.Ok C v) {g} (hw : W.wait = .ties g) (tr : ∀ j ∈ members A, Truthful C (v.of x j) (o j) log W) {y}
    (hy : ∀ j ∈ members A, Among C (v.of x j) (o j) W y) {U} (hj : j ∈ members A) (e : (onTiesOf C v W log g y).1 = .named U) (b : U.testBit j)
    (tt : Tied C v A x o log V j) : False := by
  have w := ok.wait
  simp only [hw] at w
  obtain ⟨all', g0, lg, -⟩ := w
  obtain ⟨-, b0, st, -, -, G⟩ := h.facts.plan
  have tj := tr j hj
  simp only [Truthful, hw] at tj
  obtain ⟨p, me, -⟩ := h.each j hj
  have ex := (ties_spared (h.one t hj) (of_other p ▸ ok_other ok _) (tr j hj) hw (hy j hj)).2.2.1 U (by rw [of_other p, ties_other]; exact e) (by rwa [me])
  simp only [Excused, hw] at ex
  have lk := t.parts.2.2 g0
  obtain ⟨_, T⟩ := test_in G b0 t.test.1
  obtain ⟨_, i, hi, -⟩ : ∃ s, GapPart v.P v.t.ring s := by by_contra n; exact g0 (T.blinds.2.1.1.2 (not_exists.1 n))
  obtain ⟨m, K, ⟨φ⟩⟩ := tie_ring h.laws.known (hi.2.trans t.test.2.1.ring)
  have ly : y.length = #(members (preparers v.P)) := all' ▸ (hy j hj).1
  have idx {l} (hl : l ∈ members (preparers v.P)) : (listed (preparers v.P)).idxOf l < (listed (preparers v.P)).length :=
    List.idxOf_lt_length_of_mem (mem_listed'.2 hl)
  have got {l} (hl : l ∈ members A) : C.takeAll (.replicate ((tieSums C v).length + (othersOf C v l).length) True)
      y[(listed (preparers v.P)).idxOf l]! = some (mineOf C (v.of x l) (o l)) := by
    have one := h.one t hl
    have an := (hy l hl).2 (all' ▸ one.faithful.keys.1)
    simp only [answer, tj.1, all', (h.each l hl).2.1, of_t, g0, if_false] at an
    have := said_at one an
    rwa [(h.each l hl).2.1] at this
  unfold onTiesOf at e
  extract_lets all names' parts k sums weigh constants others said c pads at e
  have ll : said.length = all.length := List.length_mapIdx
  have es {l} (hl : l ∈ members A) : said[all.idxOf l]! = some (mineOf C (v.of x l) (o l)) := by
    rw [getElem!_pos said _ (ll ▸ idx (h.most.1 hl)), ← got hl]
    simp only [said, all, List.getElem_mapIdx, List.getElem_idxOf]
    rfl
  have ec {l} (hl : l ∈ members A) (i) : cell c (all.idxOf l) i = (mineOf C (v.of x l) (o l)).getD i 0 := by
    have lt : all.idxOf l < said.length := ll ▸ idx (h.most.1 hl)
    have := es hl
    rw [getElem!_pos said _ lt] at this
    simp [cell, c, List.getElem?_eq_getElem lt, this]
  have sum {l} (hl : l ∈ members A) : ∀ a ∈ names'.zipIdx, cell c (all.idxOf l) a.2 = ownPart C (v.of x l) (o l) a.1 := fun a m => by
    obtain ⟨lt, e⟩ := List.mem_zipIdx' m
    rw [ec hl, mineOf, List.getD_append _ _ _ _ (by rw [List.length_map]; exact lt), List.getD_eq_getElem _ _ (by rw [List.length_map]; exact lt),
      List.getElem_map, e]
    rfl
  have first : ∀ a ∈ parts.zipIdx, ((4, a.1), a.2) ∈ names'.zipIdx ∧ sumOf C v 4 a.1.1 a.1.2 = some (Dispute.gap C v a.1.1 a.1.2) ∧
      constants.getD a.2 0 = (Dispute.gap C v a.1.1 a.1.2).constant := fun a m => by
    obtain ⟨lt, e⟩ := List.mem_zipIdx' m
    have := List.mem_product.1 (List.mem_filter.1 (List.fst_mem_of_mem_zipIdx m)).1
    simp only [List.mem_range] at this
    exact ⟨List.mem_zipIdx_iff_getElem?.2 (by
      simp [names', tieSums, List.getElem?_append_left (show a.2 < ((gaps v.P C.whole).map (4, ·)).length by simpa using lt), e, parts, lt]),
      by simp [sumOf, this.1, this.2, lk], by
      simp [constants, List.getElem?_append_left (show a.2 < (parts.map fun a => (Dispute.gap C v a.1 a.2).constant).length by simpa using lt), e, lt]⟩
  obtain ⟨-, e⟩ | e := naming_cases e
  swap
  · obtain ⟨-, z⟩ := names_bit (e ▸ b)
    refine z ?_
    have := ex _ (by rw [ly, ← listed_length]; exact idx (h.most.1 hj))
    rw [getElem!_pos said _ (ll ▸ idx (h.most.1 hj))]
    simp only [said, List.getElem_mapIdx, ← getElem!_pos all ((listed (preparers v.P)).idxOf j) (idx (h.most.1 hj))]
    rw [of_other p] at this
    exact this
  split at e
  · next a ea =>
    have m := List.mem_of_find?_eq_some ea
    refine (spares_cut (W := W) (E := fun _ => False) (h.one t hj) (k := a.1.1) (a := a.1.2.1) (b := a.1.2.2)
      (y := (column c a.2).map (· + if a.2 < parts.length then constants.getD a.2 0 else 0))
      (by simp [ByRank, column_length, c, ll, all, listed_length, of_P]) fun S eS => ?_).2.2.1 U (by rw [of_other p, cut_other]; exact e) (by rwa [me])
    rw [h.place hj, getD_map_lt (by rw [column_length, List.length_map, ll]; exact idx (h.most.1 hj)), column_at, ← cell, sum hj a m]
    simp only [ownPart, Option.mem_def.1 eS, Option.elim_some]
    rw [of_other p, sumOf_other] at eS
    congr 1
    obtain ⟨lt, e1⟩ := List.mem_zipIdx' m
    split
    · next g =>
      obtain ⟨m', e2, e3⟩ := first (parts[a.2], a.2) (List.mem_zipIdx_iff_getElem?.2 (by simp))
      have : a.1 = (4, parts[a.2]) := Option.some.inj ((List.mem_zipIdx_iff_getElem?.1 m).symm.trans (List.mem_zipIdx_iff_getElem?.1 m'))
      rw [this] at eS
      rw [e3, Option.some.inj (e2.symm.trans eS)]
    · next g =>
      have : a.1.1 = 5 := by
        have m5 : a.1 ∈ (if C.whole = .F then (List.range (summed v.P).length).map (5, ·, 0) else []) := by
          rw [e1]; simp only [names', tieSums]
          rw [List.getElem_append_right (by simpa [parts] using g)]; exact List.getElem_mem _
        split at m5
        · obtain ⟨_, -, e⟩ := List.mem_map.1 m5; rw [← e]
        · cases m5
      simp only [sumOf, this, Option.mem_def] at eS
      norm_num at eS
      rw [← eS.2.2.2]
  next fit =>
  split at e
  · cases e
  obtain ⟨-, e⟩ | e := naming_cases e
  · cases e
  obtain ⟨mj, z⟩ := names_bit (e ▸ b)
  have jn : j < v.P.terms.n.val := members_lt st.2.2.2.1 (h.most.1 hj)
  have n32 : v.P.terms.n.val ≤ 32 := by have := G.terms.2.1; have := G.terms.2.2.1; omega
  have li : (listed (2 ^ v.P.terms.n.val - 1)).idxOf j = j := by
    rw [show listed (2 ^ v.P.terms.n.val - 1) = List.range v.P.terms.n.val from List.Pairwise.eq_of_mem_iff (listed_sorted _) List.pairwise_lt_range
      fun i => by simp only [mem_listed, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, List.mem_range]; omega]
    have := (List.nodup_range (n := v.P.terms.n.val)).idxOf_getElem j (by simpa using jn)
    rwa [List.getElem_range] at this
  rw [li] at z
  refine z ?_
  have rk : rank v.P j = all.idxOf j := by rw [← h.place hj, place, me]; rfl
  have ja : j ∈ all := mem_listed'.2 (h.most.1 hj)
  have one := h.one t hj
  rw [filter_zip parts (·.1 = j) (G := fun b => gapOn C v (fun w i => worth C v A x w i b.2) b.1 b.2) fun a m => ?_, gaps_true h hs K φ lk hj tt]
  swap
  · obtain ⟨m', e1, e2⟩ := first a m
    have ft : Fits C v (column c a.2) := by simpa using List.find?_eq_none.1 fit _ m'
    have on := h.fits (g := fun l => ((gap C v a.1.1 a.1.2).terms.map fun b => b.2 * valued (point C (v.of x l).toSeen) b.1).sum + 0) ft
      (fun l hl => by
        rw [column_at, ← cell, sum hl _ m', ownPart, of_other (h.each l hl).1, sumOf_other, e1, Option.elim_some, whole_of_lanes (gap_lanes _ _), add_zero]
        exact congrArg _ (List.map_congr_left fun b mb => by obtain ⟨w, i, e⟩ := gap_lanes _ _ b mb; rw [e]; rfl)) (C.slot v.P.terms a.1.2)
    rw [e2, gapOn, valueAt, ← h.value ((fit_on h.apart ft _).subset h.most.1), h.value (on.subset h.most.1), h.linear, add_zero]
    exact congrArg (· + _) (congrArg _ (List.map_congr_left fun b mb => by obtain ⟨w, i, e⟩ := gap_lanes _ _ b mb; rw [e]; rfl))
  by_cases hF : C.whole = .F
  swap
  · simp [sums, pads, others, hF]
  have pd : (all.map fun l => (if j < l then 1 else -1) * (pads j l).getD 0).sum =
      ∑ l ∈ (members (preparers v.P)).erase j, sign j l * weighedPads C (v.of x j) (o j) l (0, (shared v.P (2 ^ j + 2 ^ l)).length) := by
    rw [sum_listed, ← add_sum_erase _ _ (h.most.1 hj), show pads j j = none from if_neg (by simp [others, hF, (listed_nodup _).mem_erase_iff, all]),
      Option.getD_none, mul_zero, zero_add]
    refine sum_congr rfl fun l hl => congrArg _ ?_
    by_cases q : l ∈ others j
    · rw [show pads j l = _ from if_pos ⟨ja, q⟩, Option.getD_some, rk, ec hj]
      exact mine_pad (v := v.of x j) me q
    · have : shared v.P (2 ^ j + 2 ^ l) = [] := by
        simpa [others, hF, (listed_nodup _).mem_erase_iff, all, (mem_erase.1 hl).1, mem_listed'.2 (mem_erase.1 hl).2] using q
      simp [pads, q, this, weighedPads, range']
  have pt := pads_total one
  simp only [me, of_P] at pt
  rw [pd, ← pt, if_pos hF]
  simp only [sums, if_pos hF, ja, true_and]
  rw [sub_add_eq_add_sub, ← List.sum_map_add, sub_eq_zero]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  obtain ⟨ha, sd⟩ := List.mem_filter.1 ha
  replace sd := of_decide_eq_true sd
  obtain ⟨lt, ea⟩ := List.mem_zipIdx' (x := a.1) (i := a.2) ha
  have ma := List.fst_mem_of_mem_zipIdx ha
  have mu := (h.facts.sums.2 _ ma).2.2.2.2.1
  obtain ⟨u, eu, lane⟩ := sum_message one hF (a := a) ha (by rwa [me]) (t := summand C v x V j a.1) (fun n => (small_cast one hF _).sub one
    ((small_weight one hF ..).mul one (by
      simp only [point, of_P, mu.2.1]
      split
      · split
        exacts [small_lane one hF .., (small_lane one hF ..).sub one (small_lane one hF ..)]
      · exact small_lane one hF ..))) (tt.sums hF _ ma sd)
  simp only [me, of_P] at eu lane
  rw [eu, Option.elim_some, rk, sum hj ((5, a.2, 0), parts.length + a.2)
    (List.mem_zipIdx_iff_getElem?.2 (by simp [names', tieSums, hF, parts, lt])), ownPart, of_other p, sumOf_other,
    show sumOf C v 5 a.2 0 = some ⟨(List.range (node v.P a.1.mu.val).count.val).map fun k => (.lane a.1.mu.val k, laneWeight C v (a.2, k)), 0⟩ by
      simp [sumOf, lt, hF, lk, ea, laneWeight], Option.elim_some, whole_of_lanes fun b mb => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 mb; exact ⟨_, _, rfl⟩, List.map_map, range_total]
  simp only [weigh, mu.2.2, mul_sum (s := range _), ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [lane n (mem_range.1 hn), summand, ← of_other p]
  simp only [Function.comp_def, value, Option.getD_some, of_P, show laneWeight C (v.of x j) = laneWeight C v from rfl]
  ring

omit h t in
theorem owners_on (M : Words64) {D : ℕ → Dead R T} (L : ∀ (v : View R) len, Rules v.toSeen len → Tested (D (deg v.P)) v → Laws (D (deg v.P)) v.P I) :
    OwnersOn D := fun v len A x o log board setup => by
  intro C r s t ll sl G W w ok U answers V tr e j hj b
  have h : Jointly C I v len A x o log := jointly M (L v len r t) (r.facts s) G
  have t := t.facts h.laws r
  obtain ⟨tt, la⟩ := walks h t r.plan.1 G.blinds (fun j hj => (G.each j hj).2.2.1) w
  obtain ⟨p, me, st, -⟩ := G.each j hj
  have ex := (take_spared (h.one t hj) (of_other p ▸ ok_other ok _) (tt j hj) (board := board) (U := U) (answers := answers) tr.1
    fun m => by rw [me] at m ⊢; exact tr.2 j (mem_inter.2 ⟨hj, m⟩)).2.2.1 V (by
      rwa [st, show take C (v.of x j) = take C v from (SeedEngineFirm.Proof.publicSteps_holds C v _ p).2]) (by rwa [me])
  obtain ⟨z, e', ne⟩ | ⟨rfl, e1, l, e'⟩ := take_cases (C := C) (v := v) (log := log) (board := board) (setup := setup) (U := U) (answers := answers) tr.1
  · rw [e'] at e; exact absurd e (ne V)
  rw [e', onAll] at e
  cases hw : W.wait <;> simp only [Excused, hw] at ex e ⊢
  · exact row_named h t ll ok hw la tt (fun j hj => among_of tr e1 l (by simp [hw]) hj (h.each j hj).2.1) hj e b
  · obtain ⟨-, F, hF, a, ha, e1, e2⟩ := ex
    have ow : (W.ask.n[0]!, j) ∈ owned v.P := by
      rw [owned, show v.P.firm = some F from hF, ← e1, ← me, ← e2]; exact List.mem_map_of_mem ha
    simp only [Lasting, hw, (owned_facts r.plan.1 r.plan.2.1 ll ow).2.2] at la
    cases la
  · exact fun _ => ties_named h t sl ok hw tt (fun j hj => among_of tr e1 l (by simp [hw]) hj (h.each j hj).2.1) hj e b
omit h t in
theorem ownersSpared : OwnersSpared := fun M =>
  ⟨owners_on M fun _ _ h _ => lawsK M h.valid, owners_on M fun _ _ h _ => lawsF M h.valid, owners_on M fun _ _ h _ => lawsP M h.valid,
    owners_on M fun _ _ h t => lawsL M h.valid (h.test t)⟩

end Refine.SeedEngineFirm.Dispute.Owner
