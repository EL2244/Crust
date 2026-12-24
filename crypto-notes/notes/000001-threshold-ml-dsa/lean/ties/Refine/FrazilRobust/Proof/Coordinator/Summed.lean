import Refine.FrazilRobust.Proof.Coordinator.Trial
import Refine.FrazilRobust.Proof.Coordinator.Shadows
/-! # The answers to (Z1) -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

open Refine.SeedEngineFirm (ArePoints Lie)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
/-- The sums in an answer that are well formed. -/
def sumsIn (κ : ℕ) (x : Bytes) : List F := (List.range κ).filterMap fun s => (unpackQ 11 ((x.drop (32 * s)).take 32)).map fOf
omit X in
theorem take_sums_spec (W : Words64) (x : Slice U8) (κ : Usize) (hκ : κ.val ≤ 16) (v : alloc.vec.Vec seed_engine.fq.F) (hv : v.val = []) :
    coordinator.after.take_sums x κ v ⦃ u => elsF u.val = (if x.val.length = 32 * κ.val then sumsIn κ.val (bytes x.val) else []) ∧ RedF u.val ⦄ := by
  unfold coordinator.after.take_sums coordinator.after.take_sums_loop
  have M := usize_max W
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun k : Usize => k.val = if x.val.length = 32 * κ.val then κ.val else 0) (by split <;> rw [spec_ok] <;> scalar_tac) fun k hk => ?_
  refine index_loop _ (fun k (u : alloc.vec.Vec seed_engine.fq.F) => elsF u.val = sumsIn k (bytes x.val) ∧ RedF u.val ∧ u.val.length ≤ k) _ _ _ _ (by simp)
    (by simp [hv, elsF, sumsIn, RedF]) ?_ ?_
  · rintro i it it' u hi e ⟨h1, h2, h3⟩
    have : x.val.length = 32 * κ.val ∧ i.val < κ.val := by split at hk <;> omega
    simp only [coordinator.after.take_sums_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨s, hs, _⟩
    step with SeedEngine.Proof.take_f_spec W as ⟨y, hy⟩
    rw [SeedEngineFirm.Proof.slice_bytes hs, ha, show d.val - 32 * i.val = 32 by omega] at hy
    rcases SeedEngine.Proof.Take.cases hy with ⟨rfl, e⟩ | ⟨s, _, rfl, e, rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simpa [sumsIn, List.range_succ, e] using h1, h2, by omega⟩
    · step as ⟨u1, hu⟩
      refine ⟨_, rfl, by simpa [sumsIn, List.range_succ, e, hu, elsF, elF] using h1, fun z m => ?_, by simp [hu, h3]⟩
      rcases List.mem_append.1 (hu ▸ m) with m | m
      · exact h2 z m
      · rw [List.mem_singleton.1 m]
        exact fun w k => of_decide_eq_true (Option.filter_eq_some_iff.1 e).2 _ (List.mem_map_of_mem k)
  · rintro it it' u e ⟨h1, h2, _⟩
    simp only [coordinator.after.take_sums_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [h1, hk]; split <;> rfl, h2⟩
omit X in
theorem blame_congr (got : Got) {l : List ℕ} {f f' : ℕ → Prop} (h : ∀ j ∈ l, f j ↔ f' j) : got.blame l f = got.blame l f' := by
  unfold Got.blame
  congr 1 <;> exact those_congr fun j m => and_congr_left' (h j m)
theorem taking_spec (G : Ground g t) (z : coordinator.after.Sums) {y} (hz : IsSumming z y) (ly : y.sums.length = g.profile.n.val) (h0 : ∀ s ∈ y.sums, s = [])
    {A} (hA : A < 2 ^ g.profile.n.val) (all : Slice Usize) (hall : nats all.val = rising A) (κ : Usize) (hκ : κ.val ≤ 16) (T : U32) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8)))
    (lg : got.val.length = g.profile.n.val) (S : ℕ → List F)
    (hS : ∀ j, S j = if j ∈ rising A ∧ ((gotIn got.val).at j).length = 32 * κ.val then sumsIn κ.val ((gotIn got.val).at j) else []) :
    coordinator.after.Sums.take z all (κ, T) got ⦃ x z' => let U := those (rising A) fun j => (S j).length = κ.val ∧ ¬ T.val.testBit j
      x.1.val = U ∧ ArePoints t .F κ.val U x.2.val (.f <| S ·) ∧ IsSumming z' { y with
        sums := (List.range g.profile.n.val).map S, blame := y.blame.join ((gotIn got.val).blame (rising A) (¬ U.testBit ·)) } ⦄ := by
  unfold coordinator.after.Sums.take coordinator.after.Sums.take_loop
  have M := G.max; have l32 := rising_le A
  obtain ⟨e1, e2, e3, e4⟩ := summing_fields hz
  simp only [uncurry_apply_pair]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Prop, ∀ j, ((S j).length = κ.val ∧ ¬ T.val.testBit j) = Q j := ⟨_, fun _ => rfl⟩
  simp only [hQ]
  let I (k : List ℕ) (x : coordinator.after.Sums × U32 × alloc.vec.Vec seed_engine.store.Data) : Prop :=
    IsSumming x.1 { y with sums := (List.range g.profile.n.val).map fun j => if j ∈ k then S j else []
                           blame := y.blame.join ((gotIn got.val).blame k (¬ Q ·)) } ∧
    x.2.1.val = those k Q ∧ x.2.2.val.length ≤ k.length ∧ List.Forall₂ (fun a l => SeedEngine.Batch.IsVec (degreeOf t) (degreeOf t) .F κ.val a (.f (S l)) ∧
      (Batch.Vec.f (S l)).There) x.2.2.val (k.filter (Q ·))
  refine spec_bind (over_loop (rising A) _ I (I (rising A)) _ _ (by simp [← hall]) ⟨?_, rfl, by simp, by simp⟩ ?_ ?_) fun ⟨z1, U, d⟩ ⟨k1, k2, _, k4⟩ => ?_
  · convert hz using 1
    rw [blame_nil, join_empty, show (List.map _ _ : List (List F)) = y.sums from
      List.ext_getElem (by simp [ly]) fun i _ _ => by simp [h0 _ (List.getElem_mem _)]]
  · rintro i it it' ⟨x, U, d⟩ hi e ⟨k1, k2, k3, k4⟩
    obtain ⟨f1, f2, f3, f4⟩ := summing_fields k1
    dsimp only at f1 f2 f3 f4 k2 k3 k4
    have li : i.val < all.val.length := by rwa [← hall, nats_length] at hi
    have lk := List.length_take_le' i.val (rising A)
    obtain ⟨_, e1, jn, j32, m⟩ := member_at hall hA i.val li
    simp only [coordinator.after.Sums.take_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    rw [← hj] at e1 jn j32 m
    have new : j.val ∉ (rising A).take i.val := fun c => by
      have := (take_step _ hi ▸ (rising_nodup A).sublist (List.take_sublist (i.val + 1) _))
      rw [← e1] at this
      exact List.disjoint_of_nodup_append this c (by simp)
    rw [← e1]
    have lx : x.sums.val.length = g.profile.n.val := by simpa using congrArg List.length f2
    step with bytes_spec got.deref j (by rw [deref_val]; omega) as ⟨s, hs⟩
    step as ⟨v, back, hv, hb⟩
    step with take_sums_spec G.words s κ hκ v (by simpa [new, elsF, ← hv] using map_at f2 j.val (by omega)) as ⟨u, u1, u2⟩
    rw [deref_val] at hs
    rw [← bytes_length, hs, ← if_congr (and_iff_right m) rfl rfl, ← hS] at u1
    have lu : u.val.length = (S j.val).length := by simp [← u1, elsF]
    have sums (b : Blame) (eb : blamed b = y.blame.join ((gotIn got.val).blame ((rising A).take i.val ++ [j.val]) (¬ Q ·))) :
        IsSumming { x with sums := back u, blame := b } { y with
          sums := (List.range g.profile.n.val).map fun l => if l ∈ (rising A).take i.val ++ [j.val] then S l else []
          blame := y.blame.join ((gotIn got.val).blame ((rising A).take i.val ++ [j.val]) (¬ Q ·)) } := by
      refine ⟨fun w k => ?_, ?_⟩
      · rw [hb] at k
        exact (List.mem_or_eq_of_mem_set (by simpa using k)).elim (k1.1 w) (· ▸ u2)
      · simp only [hb, alloc.vec.Vec.set_val_eq, List.map_set, f1, f2, f3, eb, u1, Summing.mk.injEq, true_and, and_true]
        refine List.ext_getElem (by simp) fun l _ _ => ?_
        by_cases c : j.val = l
        · subst c; simp
        · simp [c, Ne.symm c]
    have lb : (back u).val.length = g.profile.n.val := by simp [hb, lx]
    have at' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) (back u) j ⦃ w => w = u ⦄ := by
      step as ⟨w, hw⟩
      simp [hw, hb]
    have bad (k : ¬ Q j.val) : (do
        let o1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) got j
        let b1 ← Blame.fault x.blame j (core.option.Option.is_some o1)
        ok (ControlFlow.cont (it', { x with sums := back u, blame := b1 }, U, d))) ⦃
        (fun r : ControlFlow _ (coordinator.after.Sums × U32 × alloc.vec.Vec seed_engine.store.Data) =>
          ∃ s', r = .cont (it', s') ∧ I ((rising A).take i.val ++ [j.val]) s') ⦄ := by
      step as ⟨o, ho⟩
      step with fault_spec _ _ _ j32 as ⟨b, hb'⟩
      exact ⟨_, rfl, sums b (by rw [hb', blame_concat, if_pos k, f4, ho, ← is_some_got]; rfl), by simp [those_concat, k, k2], by simp at k3 ⊢; omega,
        by simpa [List.filter_append, k] using k4⟩
    refine spec_bind at' fun w hw => ?_
    subst hw
    split
    swap; · exact bad (hQ _ ▸ fun c => by scalar_tac)
    step with has_spec T j j32 as ⟨n, _, hn⟩
    simp only [Std.lift, bind_tc_ok]
    split
    swap; · exact bad (hQ _ ▸ fun c => ‹¬ _› (hn.2 c.2))
    have k : Q j.val := hQ _ ▸ ⟨by scalar_tac, hn.1 ‹_›⟩
    step with bit_spec j j32 as ⟨f, hf⟩
    refine spec_bind at' fun w' hw => ?_
    subst hw
    rw [clone_vec _ (fun _ => rfl), bind_tc_ok]
    step as ⟨d1, hd1⟩
    refine ⟨_, rfl, sums _ (by rw [blame_concat, if_neg (not_not.2 k), f4]), by simp [those_concat, k, k2, hf], by simp [hd1] at k3 ⊢; omega, ?_⟩
    rw [List.filter_append, List.filter_singleton, decide_eq_true k, hd1]
    exact List.rel_append k4 (.cons ⟨⟨rfl, by scalar_tac, u2, u1⟩, nofun⟩ .nil)
  · rintro it it' ⟨x, U, d⟩ e k
    simp only [coordinator.after.Sums.take_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k⟩
  simp only [uncurry_apply_pair, spec_ok, uncurry'_pair]
  refine ⟨k2, (congrArg (List.Forall₂ _ d.val) (rising_those A Q)).mpr k4, ?_⟩
  convert k1 using 2
  · exact List.map_congr_left fun j _ => by by_cases c : j ∈ rising A <;> simp [c, hS j]
  · rw [blame_congr _ fun j m => not_congr ((testBit_those ..).trans (and_iff_right m))]
theorem on_sums_spec (G : Ground g t) (hg : C.group = g) (ht : C.terms = t) (hr : IsCourse r c) (hc : HasPassed g c) (z : coordinator.after.Sums) {y}
    (hz : IsSumming z y) (U : U32) (hU : U.val < 2 ^ g.profile.n.val) (S : ℕ → List F) (hS : y.sums = (List.range g.profile.n.val).map S) :
    Tracks (coordinator.after.Coordinator.on_sums C r z U) (fun I x => ∃ made, x = .ok made ∧
        I = inquiryOn U.val (le 1 0 ++ nameBytes 8 c.coin ++ le 1 (c.opened - 1)) made.reduceOption ∧ ∀ a ∈ made.reduceOption, a.1.length < 2 ^ 24)
      ((rising U.val).mapM fun j => unless' (lanesShadow g t j c.tale (c.opened - 1) y.v (S j))) := by
  unfold coordinator.after.Coordinator.on_sums coordinator.after.Coordinator.on_sums_loop
  have w := hc.1.1.sizes; have Z := G.sizes; have Q := hr.reads; have p := hc.2.1; have W := G.words; have l32 := rising_le U.val
  obtain ⟨e1, e2, -, -⟩ := summing_fields hz
  obtain ⟨aes, snd⟩ := G.sound
  refine .step (members_spec U) fun all hall => .step (opened_spec hr (by omega)) fun n hn => .step (Usize.sub_spec (by scalar_tac)) fun i hi => ?_
  have ei : i.val = c.opened - 1 := by scalar_tac
  simp only [Std.lift, bind_tc_ok]
  refine .step (body_spec W _ _ _ _ (by simp [empty_val])) fun v ⟨v1, v2⟩ => .step (led_spec W _ _ (by simp [empty_val] at v2 ⊢; omega)) fun u ⟨u1, _⟩ => ?_
  rw [new_inquiry, bind_tc_ok, u1, deref_val, v1, Q.coin, empty_val, show bytes (Array.make 1#usize [UScalar.cast .U8 i]).to_slice.val = le 1 i.val by
    simpa using low_byte i, ei, bytes_nil, List.append_nil, List.append_nil, ← List.append_assoc, mapM_eq_foldlM]
  change Tracks (loop _ (_, inquiryOn _ (le 1 0 ++ _ ++ _) _)) _ _
  generalize (le 1 0 ++ nameBytes 8 c.coin ++ le 1 (c.opened - 1)) = ask
  refine Tracks.fold _ _ _ (fun k I x => ∃ made, x = .ok made ∧ I = inquiryOn U.val ask made.reduceOption ∧ made.length ≤ k ∧
    ∀ a ∈ made.reduceOption, a.1.length < 2 ^ 24) _ _ _ (by simp [← hall]) ⟨_, rfl, rfl, by simp, by simp⟩ ?_ (by rintro _ _ _ _ _ _ _ ⟨_, ⟨⟩, _⟩) ?_
  · rintro k it it' I made hk e ⟨_, ⟨⟩, rfl, k1, k2⟩ x ex0
    obtain ⟨_, ex1, rfl⟩ := run_map_ok ex0
    obtain ⟨x, ex, rfl⟩ := unless_ok ex1
    have li : k.val < all.val.length := by rwa [← hall, nats_length] at hk
    obtain ⟨_, e3, jn, j32, m⟩ := member_at hall hU k.val li
    simp only [coordinator.after.Coordinator.on_sums_loop.body, e, Std.lift, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j2, hj2⟩
    obtain rfl : j2 = j := hj2.trans hj.symm
    rw [← hj] at e3 jn j32 m
    have lz : z.sums.val.length = g.profile.n.val := by simpa [hS] using congrArg List.length e2
    step as ⟨s, hs⟩
    have es : elsF s.val = S j2.val := by simpa [hS, ← hs] using map_at e2 j2.val (by omega)
    rw [← e3, ← es, ← e1, ← ei, ← Q.tale] at ex
    rw [hg, ht]
    step with (lateCases_holds aes snd g t j2 r.story G.group G.terms.1 G.terms.2 j32).2 i z.late.to_slice s.deref (Q.tale ▸ hc.1.1.tale.1.toTold)
      (by rw [deref_val, hs]; exact hz.1 _ (List.getElem_mem _)) x (by rwa [deref_val, to_slice_val]) as ⟨o, ho⟩
    have lm := List.reduceOption_length_le made
    step with add_inquiry W U.val ask made.reduceOption (by omega) ho as ⟨b, I, _, hI⟩
    refine ⟨_, rfl, _, rfl, by rw [hI, List.reduceOption_append]; cases x <;> rfl, by simp; omega, fun a m => ?_⟩
    rw [List.reduceOption_append, List.mem_append] at m
    refine m.elim (k2 a) fun m => ?_
    rcases x with _ | x <;> simp [Except.toOption] at m
    exact m ▸ lanes_case_le W G.robust hr hc.1.1.tale.1.toTold (Q.tale ▸ ex)
  · rintro it it' I _ e ⟨made, rfl, rfl, -, k⟩
    simp only [coordinator.after.Coordinator.on_sums_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, _, rfl, rfl, k⟩
theorem summed_spec (h : St g t B R a β C O []) (ha : a < 2 ^ 48) (hβ : ∀ x ∈ β, FitGot g x.2) (hr : IsCourse r c) (z : coordinator.after.Sums) {y}
    (hz : IsSumming z y) (fit : FitWork g t O.asked β.isSome (.lanes c y)) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Turns' g t B R (coordinator.after.Coordinator.summed C r z got) (O.summed g t c y (gotIn got.val)) := by
  obtain rfl := h.group
  obtain rfl := h.terms
  obtain ⟨hc, hy, hA, h0, hp⟩ := fit
  have G := h.ground; have Z := G.sizes; have W := G.words; have An := h.inv.asked; have w := hc.1.1.sizes; have M := G.max
  have lg : got.val.length = C.group.profile.n.val := by simpa using hg.1
  unfold Turns' coordinator.after.Coordinator.summed Office.summed
  dsimp only
  refine .step (Frazil.Proof.lanes_on G.served.toTabled) fun κ hκ => .step (members_spec _) fun all hall => ?_
  rw [h.fields.asked] at hall
  refine .step (torn_spec hr (by omega)) fun T hT => ?_
  rw [← hκ, ← hT]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → List F, ∀ j, (if j ∈ rising O.asked ∧ ((gotIn got.val).at j).length = 32 * κ.val then
    (List.range κ.val).filterMap fun s => (unpackQ 11 ((((gotIn got.val).at j).drop (32 * s)).take 32)).map fOf else []) = S j := ⟨_, fun _ => rfl⟩
  simp only [hS]
  refine .step (taking_spec G z hz hy.2.1 h0 An all.deref (by rwa [deref_val]) κ (by omega) T got lg S fun j => (hS j).symm) fun ⟨⟨U, d⟩, z1⟩ ⟨k1, k2, k3⟩ => ?_
  simp only [uncurry_apply_pair]
  rw [← k1] at k2 k3 ⊢
  have bit (j) : U.val.testBit j ↔ j ∈ rising O.asked ∧ (S j).length = κ.val ∧ ¬ T.val.testBit j := k1 ▸ testBit_those ..
  have sub : U.val &&& c.tale.signers = U.val := sub_iff.2 fun j m => sub_iff.1 hA j (mem_rising.1 ((bit j).1 m).1).2
  have Un := lt_of_sub sub hc.1.1.signers_lt
  have lb := join_lt.2 ⟨hy.2.2.1, blame_lt (gotIn got.val) (¬ U.val.testBit ·) fun j => rising_lt An⟩
  have places := hy.2.2.2.imp_right fun k => And.intro k.1 fun j (m : j ∈ rising U.val) => k.2 j ((bit j).1 (mem_rising.1 m).2).1
  have whole (j) (m : j ∈ rising U.val) : ((List.range C.group.profile.n.val).map S)[j]!.length = lanes C.group.profile := by
    simpa [rising_lt Un m, hκ] using ((bit j).1 (mem_rising.1 m).2).2.1
  refine .step (SeedEngineFirm.Proof.fitCalls_holds W C.terms .F κ U d.deref _ (fitting G Un (.inr rfl) (by omega)) (by rwa [deref_val])).1 fun b hb => ?_
  split
  · rw [if_pos (hb.1 ‹_›)]
    exact tested_spec h (by omega) hβ hr hc z1 k3 U ⟨hy.1, by simp, lb, places⟩ sub whole hp
  rw [if_neg (mt hb.2 ‹_›)]
  refine .step (stop_spec h (by omega) hβ) fun ⟨V, C1⟩ ⟨e1, l1, h1⟩ => ?_
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok]
  have k4 := summing_blame k3 { z1.blame with named := z1.blame.named ||| V }
  have eb : blamed { z1.blame with named := z1.blame.named ||| V } = (y.blame.join ((gotIn got.val).blame (rising O.asked) (¬ U.val.testBit ·))).join
      ⟨O.stop.2, 0⟩ := by rw [← show _ = Blamed.join _ _ from (summing_fields k3).2.2.2, ← e1]; simp [blamed, Blamed.join]
  rw [eb] at k4
  refine .both (on_sums_spec G h1.group h1.terms hr hc _ k4 U Un S rfl) ?_ (by rintro _ _ ⟨_, ⟨⟩, _⟩)
  rintro _ made ⟨_, ⟨⟩, rfl, k5⟩
  have eU : (inquiryOn U.val (le 1 0 ++ nameBytes 8 c.coin ++ le 1 (c.opened - 1)) made.reduceOption).provers.val = U.val := congrArg _ (set_self U)
  have := nameBytes_le 8 c.coin
  refine Turns'.pure (summon_spec h1 (by omega) (Std.Array.empty _).to_slice _ (by rw [empty_val]; simp [Leads]) ⟨eU.trans_lt Un, ?_, case_le W k5⟩ (.Lanes r _) ⟨hr, k4⟩ ?_)
  · rw [inquiryOn, ← bytes_length, bytes_bytesOf (by simp; omega)]; simp; omega
  · rw [eU]
    exact ⟨hc, ⟨hy.1, by simp, join_lt.2 ⟨lb, any_lt.2 ⟨e1 ▸ l1, Nat.two_pow_pos _⟩⟩, places⟩, sub,
      fun j m => ⟨whole j m, hT ▸ ((bit j).1 (mem_rising.1 m).2).2.2⟩⟩

end Refine.FrazilRobust.Proof.Bureau
