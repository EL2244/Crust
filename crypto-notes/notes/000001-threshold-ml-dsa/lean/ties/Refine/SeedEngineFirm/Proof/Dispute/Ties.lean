import Refine.SeedEngineFirm.Proof.Dispute.TieOwn
/-! # Step 5 of the search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}

theorem others_eq (P : Plan) (h : ℕ) : (if C.whole = .F then ((listed (preparers P)).erase h).filter fun l => shared P (2 ^ h + 2 ^ l) ≠ [] else []) =
    others C P h := by
  unfold others sharing
  split
  · rw [(listed_nodup _).erase_eq_filter, List.filter_filter]; exact List.filter_congr fun l _ => by by_cases e : l = h <;> simp [e]
  · rfl
theorem others_mem {P : Plan} {a b : ℕ} : a ∈ listed (preparers P) ∧ b ∈ others C P a ↔ C.whole = .F ∧ a ∈ listed (preparers P) ∧
    b ∈ listed (preparers P) ∧ b ≠ a ∧ shared P (2 ^ a + 2 ^ b) ≠ [] := by
  unfold others sharing
  split <;> simp [*]
theorem find_among {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a, p a → q a) : (l.filter q).find? p = l.find? p := by
  rw [List.find?_filter]; exact congrFun (congrArg _ (funext fun a => by cases e : p a <;> simp [h a, e])) _
theorem _root_.List.find?_congr' {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.find?_cons, List.find?_cons, h a (by simp), ih fun b m => h b (List.mem_cons_of_mem _ m)]
theorem listed_range {U n : ℕ} (h : U < 2 ^ n) (hn : n ≤ 32) : listed U = (List.range n).filter (· ∈ listed U) := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le hn
  conv_lhs => rw [listed, e, List.range_add, List.filter_append]
  rw [List.filter_eq_nil_iff (l := List.map _ _).2, List.append_nil]
  · exact List.filter_congr fun i m => by have := List.mem_range.1 m; simp [mem_listed, show i < 32 by omega]
  · intro i m
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
    simp [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)))]
theorem product_filter (l : List ℕ) (p : ℕ → Bool) : l.filter p ×ˢ l.filter p = (l ×ˢ l).filter fun a => p a.1 && p a.2 := by
  have : ∀ m : List ℕ, m.filter p ×ˢ l.filter p = (m ×ˢ l).filter fun a => p a.1 && p a.2 := fun m => by
    induction m with
    | nil => rfl
    | cons a m ih => rw [List.product_cons, List.filter_append, ← ih, List.filter_map, List.filter_cons]; cases e : p a <;> simp [e, Function.comp_def]
  exact this l

theorem ties_step [X : Ext] {aes} (A : Aes X aes) (h : Turn C I d v a W cache x y) (ho : IsOuter J o v.toSeen) {gap l} (hw : W.wait = .ties gap)
    (hl : AllAre C l gap) :
    walk.ties.Walk.ties I J a d cache o l.deref x ⦃ r a' c => Moves C v (onTiesOf C v W (logOf ⟨d.log⟩) gap y) (either r) a' c ⦄ := by
  have L := h.laws
  have ok := h.ok.wait
  simp only [hw] at ok
  obtain ⟨all, g0, lg, rg⟩ := ok
  have link := h.test.parts.2.2 g0
  have few : (listed (preparers v.P)).length = _ := h.few
  have ly : ByRank v.P y := h.answers.2.trans (by rw [all])
  have ly' : y.length = (listed (preparers v.P)).length := ly.trans few.symm
  have gl := gaps_length h.toOn C.whole
  have cp := cap_eq
  have n31 := h.valid.2.2.1
  have n0 : 0 < v.P.terms.n.val := by have := h.valid.2.1; omega
  unfold walk.ties.Walk.ties
  simp only [L.rings.1, bind_tc_ok, h.plan]
  refine spec_bind (gaps_spec h.toOn) fun p hp => spec_bind (Pₘ := fun s => s.val = if C.whole = .F then summed v.P else []) (by
    unfold walk.ties.sums_in
    rw [Batch.Proof.ringEq_eq, bind_tc_ok]
    split
    · next e => rw [if_pos (of_decide_eq_true e)]; exact summed_spec _
    · next e => rw [if_neg (by simpa using e)]; exact Batch.Proof.empty_spec _) fun s hs => ?_
  have ls : s.val.length < cap := by rw [hs]; split; exacts [h.facts.sums.1, by simp; omega]
  refine spec_bind (constants_spec A h.toOnTest h.idle h.cache ho link p.deref (by simpa using hp)) ?_
  rintro ⟨_, a1, c1⟩ ⟨ha, hc, k, rfl, hk⟩
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (sum_weights_spec A h.toOn hc link s hs k hk (by simp; omega)) ?_
  rintro ⟨_, c2, k2⟩ ⟨hc2, ⟨w, rfl, hw'⟩, hk2⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
  generalize ec : (gaps v.P C.whole).map (fun a => (Dispute.gap C v a.1 a.2).constant) ++ s.val.zipIdx.map
    (fun a => weigh C v a (shownAt v.P v.x a.1.place.val)) = c at hk2
  have lc : c.length = (gaps v.P C.whole).length + s.val.length := by simp [← ec]
  have lt : (tieSums C v).length = c.length := by rw [lc, hs, tieSums]; split <;> simp
  have lk : k2.val.length = c.length := Are.length hk2
  have lp : p.val.length = (gaps v.P C.whole).length := by simp [← hp]
  refine spec_bind (read_ties_spec h.toOnTest ha p.deref (by simpa using hp) (k := k2.deref) (by simpa using hk2) lc hl lg rg h.answers.1 ly) ?_
  rintro ⟨cl, pads, bad⟩ ⟨hb, hr⟩
  have es : (if C.whole = .F then (summed v.P).zipIdx else []) = s.val.zipIdx := by rw [hs]; split <;> rfl
  have said : (listed (preparers v.P)).mapIdx (fun j h => C.takeAll (.replicate (c.length + (others C v.P h).length) True) y[j]!) =
      (List.range y.length).map (tiesOf C v.P c.length y) := List.ext_getElem (by simp [few, show y.length = _ from ly]) fun j h1 _ => by
    simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, tiesOf]; rw [getElem!_pos (listed (preparers v.P)) _ (by simpa using h1)]
  unfold onTiesOf
  simp only [others_eq, es, lt]
  change _ ⦃ r a' c' => Moves C v (naming W _ _) _ _ _ ⦄
  simp only [show ∀ a m, ∑ i ∈ range (node v.P (Prod.fst a).mu.val).count.val, laneWeight C v (a.2, i) * C.lane .Residue m i = weigh C v a m from
    fun _ _ => rfl, ec, said, List.map_map]
  rw [names_congr (q := fun j => ¬ ∃ z ∈ tiesOf C v.P c.length y j, ∀ t < gap.length, cell gap t j = gapAt (gaps v.P C.whole) s.val.length z c t) fun j hj => by
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    simp only [gapAt, zipIdx_eq s.val, List.map_map, Function.comp_def], ← hb]
  refine spec_bind (named_spec bad) ?_
  rintro _ rfl
  unfold naming
  by_cases z0 : bad.val = 0
  swap
  · simp only [z0, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
    exact (spec_ok _).2 (ha.stop hc2 rfl)
  simp only [z0, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  obtain ⟨hcl, hpads⟩ := hr fun j hj => by
    by_contra n
    exact names_pos (j := j) (by omega) (fun ⟨z, ez, _⟩ => n (Option.isSome_of_mem ez)) (hb ▸ z0)
  generalize ez : (List.range y.length).map (fun j => (tiesOf C v.P c.length y j).getD []) = z at *
  have ez' : (List.range y.length).map ((·.getD []) ∘ tiesOf C v.P c.length y) = z := ez
  rw [ez']
  have rz : ByRank v.P (z.map (·.take c.length)) := by simpa [ByRank, ← ez] using ly
  have col : ∀ i < c.length, column (z.map (·.take c.length)) i = column z i := fun i hi => by
    simp only [column, List.map_map]; exact List.map_congr_left fun w _ => by rw [Function.comp, getD_take, if_pos hi]
  refine spec_bind (unfit_sum_spec h.toOnTest ha (c := cl.deref) (by simpa using hcl) rz _ (by simp [lk])) fun r hr => ?_
  rw [vec_len_val, lk, List.find?_congr' (q := fun i => ¬ Fits C v (column z i)) fun i m => by rw [col i (List.mem_range.1 m)]] at hr
  rw [zipIdx_eq (tieSums C v), List.find?_map, lt, show ((fun a : (ℕ × ℕ × ℕ) × ℕ => decide ¬ Fits C v (column z a.2)) ∘ fun i => ((tieSums C v)[i]!, i)) =
    fun i => decide ¬ Fits C v (column z i) from rfl, ← hr]
  cases r with
  | some i =>
    have hi : i.val < c.length := List.mem_range.1 (List.mem_of_find?_eq_some hr.symm)
    simp only [Option.map_some]
    step as ⟨t, et⟩
    refine spec_bind (with_constant_spec L (c := cl.deref) (by simpa using hcl) i (by simpa using hi) (k := t) (w := c.take (gaps v.P C.whole).length)
      (by rw [show t.val = k2.val.take (gaps v.P C.whole).length by simp [et, List.slice, lp]]; exact Are.take hk2 _)) fun q hq => spec_bind (tie_sum_spec (C := C) p.deref i (by simpa using hp) (lt ▸ hi)) fun n en => ?_
    rw [col _ hi, getD_take] at hq
    exact spec_bind (cut_move A h.toOnTest ha hc2 ho n en (x := q.deref) (by simpa using hq) (by simpa [ByRank, column_length] using rz))
      fun ⟨_, _, _⟩ k => (spec_ok _).2 k
  | none =>
  simp only [Option.map_none]
  generalize ef : (fun a b => if a ∈ listed (preparers v.P) ∧ b ∈ others C v.P a then some (cell z (rank v.P a) (c.length + (others C v.P a).idxOf b))
    else none) = f at hpads
  have fe : ∀ a b, (if a ∈ listed (preparers v.P) ∧ b ∈ others C v.P a then some (cell z (rank v.P a) (c.length + (others C v.P a).idxOf b)) else none) =
    f a b := fun a b => by rw [← ef]
  have some' : ∀ a b, (f a b).isSome ↔ C.whole = .F ∧ a ∈ listed (preparers v.P) ∧ b ∈ listed (preparers v.P) ∧ b ≠ a ∧ shared v.P (2 ^ a + 2 ^ b) ≠ [] :=
    fun a b => by rw [← fe, ← others_mem]; split <;> simp [*]
  have sym : ∀ a b, (f a b).isSome ↔ (f b a).isSome := fun a b => by rw [some', some', add_comm]; tauto
  have both : ∀ a b, f a b ≠ f b a → (f a b).isSome := fun a b ne => by
    by_contra k
    exact ne ((Option.not_isSome_iff_eq_none.1 k).trans (Option.not_isSome_iff_eq_none.1 (mt (sym a b).2 k)).symm)
  simp only [fe]
  refine spec_bind (split_pair_spec h.words L n0 n31 (l := pads.deref) (by simpa using hpads) sym) fun r hr => ?_
  rw [listed_range h.staffed.2.2.2.1 (by omega), product_filter, find_among fun a e => by
    obtain ⟨-, k1, k2, -⟩ := (some' ..).1 (both _ _ (of_decide_eq_true e).2); simp [k1, k2], ← listed_range h.staffed.2.2.2.1 (by omega)]
  generalize e : (List.range v.P.terms.n.val ×ˢ List.range v.P.terms.n.val).find? _ = found at hr
  cases hr with
  | @some r q hr =>
    obtain ⟨B, two⟩ := r
    obtain ⟨lt', ne⟩ : q.1 < q.2 ∧ f q.1 q.2 ≠ f q.2 q.1 := by simpa using List.find?_some e
    obtain ⟨hF, m1, m2, -, sh⟩ := (some' ..).1 (both _ _ ne)
    have e1 : B.val = 2 ^ q.1 + 2 ^ q.2 := hr.1
    dsimp only
    rw [← e1] at sh ⊢
    obtain ⟨u1, u2⟩ := members_add (A := 2 ^ q.1) (mem_listed.1 m2).1 (by simp [SeedEngine.members, Nat.testBit_two_pow]; omega)
    unfold walk.ties.Walk.cut_pair
    simp only [uncurry_apply_pair, bind_assoc, lift, bind_tc_ok]
    refine spec_bind (shared_spec h.words h.facts B) ?_
    rintro ⟨pl, bf⟩ ⟨⟨-, s1⟩, s2, -⟩
    have lb : bf.val.length = pl.val.length + 1 := by simpa using congrArg List.length s1
    step as ⟨m, em⟩
    have em : m.val = (shared v.P B.val).length := by rw [← s2, getElem!_pos (nats bf.val) _ (by simp; omega), em]; simp [nats]
    refine spec_bind (put_spec ha hc2 B _ _ rfl kinds.2.2.2.2.2.2.2.1 (l := [B.val, 0, (shared v.P B.val).length]) (y := .sum _) (by simp [nats, em]) hr.2
      (ha.ok (by simp) ?_ (.inr (.inr ⟨rfl, hF, rfl, ?_, ?_, by simpa [put] using List.length_pos_iff.2 sh, by simp [put]⟩)))) fun ⟨_, _⟩ k => (spec_ok _).2 k
    · refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and, e1, u1, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
      by_cases c1 : q.1 = i
      · simp [← c1, (mem_listed.1 m1).2]
      · by_cases c2 : q.2 = i
        · simp [← c2, (mem_listed.1 m2).2]
        · simp [c1, c2]
    · have : members (2 ^ q.1) = {q.1} := by
        ext i; simp only [SeedEngine.members, Nat.testBit_two_pow, mem_filter, mem_range, decide_eq_true_eq, mem_singleton]
        exact ⟨fun k => k.2.symm, fun k => ⟨k ▸ (mem_listed.1 m1).1, k.symm⟩⟩
      simp only [put, List.cons_append, List.getElem!_cons_zero, e1, u1, u2, this]
      exact card_pair lt'.ne'
    · obtain ⟨_, k1⟩ := Option.isSome_iff_exists.1 (both _ _ ne)
      obtain ⟨_, k2⟩ := Option.isSome_iff_exists.1 (both _ _ ne.symm)
      simp [k1, k2]
  | none =>
  refine spec_bind (owned_spec h.toOnTest ha p.deref (by simpa using hp) (k := k2.deref) (by simpa using hk2) (by omega) (cl := cl.deref)
    (by simpa using hcl) rz) fun own hown => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (less_sums_spec h.toOnTest h.log ha s hs hw' (cl := cl.deref) (by simpa using hcl) rz _ (by simp [lp]; omega) (by omega)
    (own := own.slice) hown) ?_
  rintro ⟨_, own'⟩ ⟨rfl, ho'⟩
  simp only [uncurry_apply_pair, if_true]
  refine spec_bind (off_spec h.words L n0 n31 ho' (l := pads.deref) (by simpa using hpads)) ?_
  rintro ⟨B, _⟩ hB
  rw [names_congr (p := fun j => _ + (List.map _ (listed (preparers v.P))).sum ≠ 0) fun j _ => ?_, ← show B.val = _ from hB]
  · refine spec_bind (named_spec B) ?_
    rintro _ rfl
    by_cases z1 : B.val = 0
    · simp only [z1, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      exact (spec_ok _).2 (ha.stuck hc2)
    · simp only [z1, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
      exact (spec_ok _).2 (ha.stop hc2 rfl)
  refine iff_of_eq (congrArg (· ≠ 0) (congrArg₂ _ (congrArg₂ _ (congrArg _ (List.map_congr_left fun a m => ?_))
    (congrArg _ (List.map_congr_left fun a m => ?_))) ?_))
  · rw [col _ (by have := (List.mem_zipIdx' (List.mem_filter.1 m).1).1; omega)]
  · have := (List.mem_zipIdx' (List.mem_filter.1 m).1).1
    simp only [sentAt, vec_len_val, lp, cell]
    congr 2
    rw [List.getD_eq_getElem?_getD (l := z.map _), List.getElem?_map, List.getD_eq_getElem?_getD (l := z)]
    cases z[rank v.P j]? <;> simp [-List.getD_eq_getElem?_getD, getD_take, show (gaps v.P C.whole).length + a.2 < c.length by omega]
  · rw [listed_range h.staffed.2.2.2.1 (by omega), List.sum_map_filter', List.sum_range_eq_sum']
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    · next m => rw [show f j i = none from Option.not_isSome_iff_eq_none.1 fun k => m (by simpa using ((some' ..).1 k).2.2.1)]; simp

end Refine.SeedEngineFirm.Dispute
