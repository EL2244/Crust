import Refine.FrazilRobust.Proof.Coordinator.Tested
import Refine.FrazilRobust.Proof.Coordinator.Summon
/-! # The accounts of the provers -/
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

open seed_engine.firm.account.prover (Account)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

theorem judged_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 50) (th : coordinator.trial.Then) {e} (he : IsEnding th e) {U} (fit : FitEnding g U e)
    (b : Blame) {y} (eb : blamed b = y) (hy : y.any < 2 ^ g.profile.n.val) (V : U32) (hV : V.val &&& U = V.val) :
    Turns' g t B R (coordinator.trial.Coordinator.judged C th b V) (O.judged g t e y V.val) := by
  unfold coordinator.trial.Coordinator.judged Office.judged
  subst eb
  rcases th with w | ⟨r, z⟩ | r <;> rcases e with ⟨s, last⟩ | ⟨c, z'⟩ | c <;> simp only [IsEnding] at he
  · obtain ⟨rfl, rfl⟩ := he
    exact .pure (lose_spec h (by omega) w b rfl hy)
  · obtain ⟨f1, f2, f3, f4⟩ := fit
    have sub : ∀ j ∈ rising V.val, j ∈ rising U := fun j m => mem_rising.2 ⟨(mem_rising.1 m).1, sub_iff.1 hV j (mem_rising.1 m).2⟩
    simp only [Std.lift, bind_tc_ok]
    exact tested_spec (y := { z' with blame := z'.blame.join (blamed b) }) h (by omega) nofun he.1 f1
      { z with blame := ⟨z.blame.named ||| b.named, z.blame.late ||| b.late⟩ }
      ⟨he.2.1, by have := he.2.2; subst this; simp [blamed, Blamed.join]⟩ V
      ⟨f2.1, f2.2.1, join_lt.2 ⟨f2.2.2.1, hy⟩, f2.2.2.2.imp_right fun k => ⟨k.1, fun j m => k.2 j (sub j m)⟩⟩
      (sub_iff.2 fun j c => sub_iff.1 f3 j (sub_iff.1 hV j c)) (fun j m => (f4 j (sub j m)).1) nofun
  · refine .pure (spec_bind (Pₘ := fun b' => blamed b' = ⟨(blamed b).named ||| if V.val = c.tale.signers then Office.byTags g c else 0, (blamed b).late⟩ ∧
      (blamed b').any < 2 ^ g.profile.n.val) ?_ fun b' k => dismiss_spec h (by omega) he.ends fit.1.cut_lt b' k.1 (k.1 ▸ k.2))
    rw [← he.reads.signers]
    split
    · rw [if_pos (by scalar_tac)]
      step with by_tags_spec h he fit as ⟨i, hi, lt⟩
      simp only [Std.lift, bind_tc_ok, spec_ok, blamed, UScalar.val_or, hi, true_and, any_lt, or_lt_iff] at hy ⊢
      exact ⟨⟨hy.1, hi ▸ lt⟩, hy.2⟩
    · rw [if_neg (by scalar_tac), spec_ok]
      exact ⟨by simp [blamed], hy⟩

/-! ## Summaries -/
omit X in
/-- The call keeps all but its rows. -/
def Keeps (I J : Inquiry) : Prop := J.provers = I.provers ∧ J.case = I.case ∧ J.beside = I.beside
theorem last_keeps {I J : Inquiry} {j y} (k : Keeps I J) (h : Inquiry.last J j = ok y) : Keeps I y.2 := by
  unfold Inquiry.last at h
  split at h
  · obtain ⟨_, -, h⟩ := ok_of_bind h
    obtain ⟨_, -, h⟩ := ok_of_bind h
    rw [← ok_inj h]; exact k
  · obtain ⟨_, -, h⟩ := ok_of_bind h
    rw [← ok_inj h]; exact k
/-- One prover. -/
def summing (g : Group) (R : Roster) (I : Inquiry) (got : Got) (s : Inquiry × List Account × Blamed) (j : ℕ) : Calling (Inquiry × List Account × Blamed) := do
  let y ← ask (Inquiry.last s.1 (word j))
  let z ← match got[j]?.join, y.1 with
    | none, _ => pure (none, ⟨0, 2 ^ j⟩)
    | some a, .Ok rows => Office.summary g R I rows a
    | some _, .Err _ => pure (none, {})
  pure (y.2, z.1.toList ++ s.2.1, s.2.2.join z.2)
theorem summaries_spec (h : St g t B R a β C O E) (I : Inquiry) (hI : I.provers.val < 2 ^ g.profile.n.val) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8)))
    (hg : FitGot g (gotIn got.val)) : Tracks (coordinator.trial.Coordinator.summaries C I got)
      (fun r x => ∃ y, x = .ok y ∧ r.2 = y.1 ∧ r.1.1.val = y.2.1 ∧ blamed r.1.2 = y.2.2 ∧ Keeps I r.2)
      ((rising I.provers.val).reverse.foldlM (summing g R I (gotIn got.val)) (I, [], {})) := by
  unfold coordinator.trial.Coordinator.summaries coordinator.trial.Coordinator.summaries_loop
  have M := h.ground.max
  refine .step (members_spec _) fun all e => .step default_spec fun b hb => ?_
  have n : all.val.length = (rising I.provers.val).length := by simpa using congrArg List.length e
  have := rising_le I.provers.val
  have lg : got.val.length = g.profile.n.val := by simpa using hg.1
  refine .last (P := fun r x => ∃ y, x = .ok y ∧ r.1 = y.1 ∧ r.2.2.val.reverse = y.2.1 ∧ blamed r.2.1 = y.2.2 ∧ Keeps I r.1) ?_ ?_
  swap
  · rintro ⟨J, b', l⟩ _ ⟨y, rfl, k⟩
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair, spec_ok]
    exact ⟨y, rfl, k.1, (Slice.from_val ..).trans k.2.1, k.2.2⟩
  refine .fold _ _ _ (fun k (r : Inquiry × Blame × alloc.vec.Vec Account) x => ∃ y, x = .ok y ∧
    (r.1 = y.1 ∧ r.2.2.val.reverse = y.2.1 ∧ blamed r.2.1 = y.2.2 ∧ Keeps I r.1) ∧ r.2.2.val.length ≤ k) _ _ _ (by simpa using n)
    ⟨_, rfl, ⟨rfl, rfl, hb, rfl, rfl, rfl⟩, by simp⟩ ?_ (by rintro _ _ _ _ _ _ _ ⟨_, ⟨⟩, _⟩) ?_
  swap
  · rintro it it' ⟨J, b', l⟩ _ e' ⟨y, rfl, k, -⟩
    simp only [coordinator.trial.Coordinator.summaries_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, y, rfl, k⟩
  rintro i it it' ⟨J, b', l⟩ ⟨J', l', y⟩ hi e' ⟨_, ⟨⟩, ⟨rfl, rfl, rfl, k⟩, ll⟩
  simp only [coordinator.trial.Coordinator.summaries_loop.body, e', bind_tc_ok, summing]
  rw [List.length_reverse] at hi
  dsimp only at k ll
  refine .step (P := fun x : Usize => x.val = all.val.length - 1) (by step*) fun i1 h1 => ?_
  refine .step (P := fun x : Usize => x.val = all.val.length - 1 - i.val) (by step as ⟨x, hx, _⟩ <;> omega) fun i2 h2 => ?_
  obtain ⟨_, m1, m2, m3, -⟩ := member_at e hI i2.val (by omega)
  refine .step (alloc.vec.Vec.index_usize_spec all i2 (by simp; omega)) fun j hj => ?_
  rw [← hj] at m1 m2 m3
  have ej : (rising I.provers.val).reverse[i.val]'(by simpa) = j.val := by rw [List.getElem_reverse, m1]; congr 1; omega
  refine .step (alloc.vec.Vec.index_usize_spec got j (by simp; omega)) fun o ho => ?_
  rw [ej, word_self, gotIn_at _ _ (by omega), ← ho]
  refine .ask fun ⟨rows, J1⟩ e1 => ?_
  have k1 : Keeps I J1 := last_keeps k e1
  have lt : l.val.length < Usize.max := by omega
  simp only [coordinator.trial.Coordinator.summary, e1, bind_tc_ok, uncurry_apply_pair, bind_assoc]
  rcases o with _ | x
  · simp only [Option.map_none, pure_bind, bind_assoc]
    refine .step (bit_spec j m3) fun u hu => .pure ?_
    simp only [coordinator.trial.note, Std.lift, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, _, rfl, ⟨rfl, rfl, by simp [blamed, Blamed.join, hu], k1⟩, by dsimp only; omega⟩
  rcases rows with rows | err
  swap
  · simp only [Option.map_some, pure_bind, coordinator.trial.note, bind_tc_ok, uncurry_apply_pair]
    exact .pure ((spec_ok _).2 ⟨_, rfl, _, rfl, ⟨rfl, rfl, by simp, k1⟩, by dsimp only; omega⟩)
  simp only [Option.map_some, Office.summary, bind_assoc, bytesOf_bytes]
  refine .ask fun z ez => ?_
  rw [h.roster, h.group, k1.2.1, show I.case.deref = sliceOf I.case from rfl, show x.deref = sliceOf x from rfl, ez]
  rcases z with acc | U | U | _ <;> simp only [pure_bind, coordinator.trial.note, Std.lift, bind_tc_ok, uncurry_apply_pair, bind_assoc] <;> refine .pure ?_
  · refine spec_bind (alloc.vec.Vec.push_spec l acc lt) fun w hw => (spec_ok _).2 ?_
    exact ⟨_, rfl, _, rfl, ⟨rfl, by simp [hw], by simp, k1⟩, by simp [hw]; omega⟩
  all_goals exact (spec_ok _).2 ⟨_, rfl, _, rfl, ⟨rfl, rfl, by simp [blamed, Blamed.join], k1⟩, by dsimp only; omega⟩

/-! ## The calls for values -/
omit X in
theorem joinUp_le (l : List Bytes) {n} (h : ∀ x ∈ l, x.length ≤ n) : (joinUp l).length ≤ l.length * (n + 3) := by
  induction l with
  | nil => simp [joinUp]
  | cons x l ih =>
    have := h x List.mem_cons_self
    have := ih fun y m => h y (List.mem_cons_of_mem _ m)
    cases l <;> simp only [joinUp, List.length_cons, List.length_append, le_length, Nat.add_mul] at * <;> omega
omit X in
abbrev tailsFor (l : List Account) (j : ℕ) : List Bytes := (l.filter (·.j.val ≠ j)).map (bytes ·.tail.val)
omit X in
abbrev partsFor (I : Inquiry) (l : List Account) (j : ℕ) : List Bytes :=
  bytes I.case.val :: (if I.provers.val.testBit j then [] else bytes I.beside.val) :: tailsFor l j
omit X in
theorem parts_for_spec (I : Inquiry) (l : Slice Account) (hl : l.val.length ≤ 32) (j : Usize) (hj : j.val < 32) :
    coordinator.trial.parts_for I l j ⦃ v => owned v.val = partsFor I l.val j.val ⦄ := by
  unfold coordinator.trial.parts_for coordinator.trial.parts_for_loop
  have := usize_big
  step with has_spec _ j hj as ⟨i, hi, _⟩
  simp only [Std.lift, bind_tc_ok, vec_clone]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U8 => bytes v.val = if I.provers.val.testBit j.val then [] else bytes I.beside.val)
    (by split <;> simp_all) fun v hv => ?_
  refine over_loop l.val _ (fun k (w : Strings) => owned w.val = partsFor I k j.val) _ _ _ (by simp)
    (by simp [alloc.slice.Slice.into_vec, owned, hv]) ?_ ?_
  · intro k it it' w hk e ew
    simp only [coordinator.trial.parts_for_loop.body, e, bind_tc_ok, vec_clone]
    have : w.val.length ≤ 2 + k.val := by
      have := congrArg List.length ew
      have := List.length_filter_le (fun x : Account => decide (x.j.val ≠ j.val)) (l.val.take k.val)
      simp only [owned, List.length_map, List.length_cons, List.length_take] at *; omega
    step as ⟨x, hx⟩
    rw [← hx]
    split
    · step as ⟨x', hx'⟩
      step with alloc.vec.Vec.push_spec w _ (by omega) as ⟨w', hw⟩
      have : x.j.val ≠ j.val := by scalar_tac
      exact ⟨_, rfl, by simp only [owned] at ew ⊢; simp [hw, ew, hx', ← hx, this, List.filter_append, tailsFor]⟩
    · have : x.j.val = j.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simp [ew, this, List.filter_append, tailsFor]⟩
  · intro it it' w e k
    simp only [coordinator.trial.parts_for_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k⟩
omit X in
theorem partsFor_le {I : Inquiry} {l : List Account} (hI : I.case.val.length + I.beside.val.length < 2 ^ 25) (hl : l.length ≤ 32)
    (ht : ∀ x ∈ l, x.tail.val.length < 2 ^ 24) (j : ℕ) : (tailsFor l j).length ≤ 32 ∧ (joinUp (partsFor I l j)).length < 2 ^ 32 := by
  have n : (tailsFor l j).length ≤ 32 := by simpa using (List.length_filter_le ..).trans hl
  have := joinUp_le (partsFor I l j) (n := 2 ^ 25) fun x m => by
    rcases List.mem_cons.1 m with rfl | m
    · simp; omega
    rcases List.mem_cons.1 m with rfl | m
    · split <;> simp; omega
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    have := ht y (List.mem_filter.1 my).1
    simp; omega
  simp only [List.length_cons] at this
  omega
theorem calls_spec (W : Words64) (I : Inquiry) (l : Slice Account) (hI : I.case.val.length + I.beside.val.length < 2 ^ 25) (hl : l.val.length ≤ 32)
    (ht : ∀ x ∈ l.val, x.tail.val.length < 2 ^ 24) (all : Slice Usize) {U} (e : nats all.val = rising U) (hU : U < 2 ^ 32) :
    coordinator.trial.calls I l all ⦃ V v => let H := (rising U).filter (tailsFor l.val · ≠ [])
      V.val = setOf H ∧ owned v.val = H.map fun j => le 1 (tailsFor l.val j).length ++ joinUp (partsFor I l.val j) ⦄ := by
  unfold coordinator.trial.calls coordinator.trial.calls_loop
  have M := usize_max W
  have n : all.val.length = (rising U).length := by simpa using congrArg List.length e
  have := rising_le U
  refine over_loop (rising U) _ (fun k (y : U32 × Strings) => let H := k.filter (tailsFor l.val · ≠ [])
    y.1.val = setOf H ∧ owned y.2.val = H.map fun j => le 1 (tailsFor l.val j).length ++ joinUp (partsFor I l.val j)) _ _ _ (by simpa using n)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨V, v⟩ hi e' ⟨k1, k2⟩
    simp only [coordinator.trial.calls_loop.body, e', bind_tc_ok, Std.lift]
    dsimp only at k1 k2
    obtain ⟨_, m1, -, m3, -⟩ := member_at e hU i.val (by omega)
    have : v.val.length ≤ i.val := by
      have := congrArg List.length k2
      have := List.length_filter_le (fun j => decide (tailsFor l.val j ≠ [])) ((rising U).take i.val)
      simp only [owned, List.length_map, List.length_take] at *; omega
    step as ⟨j, hj⟩
    rw [← hj] at m1 m3
    step with parts_for_spec I l hl j m3 as ⟨p, hp⟩
    have lp : p.val.length = (tailsFor l.val j.val).length + 2 := by simpa [owned] using congrArg List.length hp
    have b := partsFor_le hI hl ht j.val
    rw [← m1, List.filter_append]
    split
    · rw [List.filter_cons_of_pos (by simpa using List.ne_nil_of_length_pos (l := tailsFor l.val j.val) (by scalar_tac))]
      step as ⟨j', hj'⟩
      step with bit_spec j' (by rw [hj', ← hj]; exact m3) as ⟨u, hu⟩
      have c : (UScalar.cast .U8 p.len).val = p.val.length := by simp [UScalar.cast_val_eq]; omega
      step as ⟨x, hx⟩
      step with (letters_holds W).2.2.2 p.deref (by rw [deref_val, hp]; omega) as ⟨w, hw⟩
      rw [deref_val, hp] at hw
      step with led_spec W x w.deref (by rw [deref_val, ← bytes_length, hw]; omega) as ⟨z, hz, _⟩
      step with alloc.vec.Vec.push_spec v _ (by omega) as ⟨v', hv⟩
      refine ⟨_, rfl, by rw [UScalar.val_or, k1, hu, hj', ← hj, List.filter_nil, setOf_concat], ?_⟩
      simp only [owned] at k2 ⊢
      rw [hv, List.map_append, k2, List.map_append, List.map_singleton, hz, deref_val, hw, show x.val = (tailsFor l.val j.val).length by omega]
      rfl
    · rw [List.filter_cons_of_neg (by simpa using List.length_eq_zero_iff.1 (show (tailsFor l.val j.val).length = 0 by scalar_tac))]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using And.intro k1 k2⟩
  · rintro it it' ⟨V, v⟩ e k
    simp only [coordinator.trial.calls_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k⟩
theorem proved_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 49) (I : Inquiry)
    (hI : I.provers.val < 2 ^ g.profile.n.val ∧ I.case.val.length + I.beside.val.length < 2 ^ 25)
    (th : coordinator.trial.Then) {e} (he : IsEnding th e) (fit : FitEnding g I.provers.val e) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Turns' g t B R (coordinator.trial.Coordinator.proved C I th got) (O.proved g t R I e (gotIn got.val)) := by
  unfold coordinator.trial.Coordinator.proved Office.proved
  have W := h.ground.words
  have sz := h.ground.sizes
  have := h.inv.score.plain O.score.trials (by simp)
  have el : C.counts.trials.val = O.score.trials := congrArg Score.trials h.fields.score
  refine .step (count_up _ (by omega)) fun n hn => ?_
  have k := h.counts { C.counts with trials := n } (s := { O.score with trials := O.score.trials + 1 }) (a' := a + 1)
    (by simp only [← h.fields.score, scoreIn, hn]) ⟨by
      have := h.inv.score.plain
      simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, or_false, forall_eq] at this ⊢
      omega, (h.inv.score.mono (Nat.le_add_right a 1)).spent⟩ (by omega)
  refine .step (P := fun b : Bool => b = true ↔ ¬ (I.run.isNone ∧ I.shadows.val.length ≠ card I.provers.val)) ?_ fun b hb => ?_
  · unfold Inquiry.whole
    obtain ⟨c, ec, hc, lc⟩ := spec_imp_exists (ones_spec I.provers)
    have : (UScalar.cast .Usize c).val = c.val := by simp
    rcases I.run with _ | x <;> simp only [ec, Std.lift, bind_tc_ok, core.option.Option.is_some] <;> simp [← hc]
    scalar_tac
  dsimp only
  split
  swap
  · rw [if_pos (by_contra fun c => ‹¬ _› (hb.2 c))]
    exact .step default_spec fun b eb => judged_spec k (by omega) th he fit b eb (Nat.two_pow_pos _) 0#u32 (by simp)
  rw [if_neg (hb.1 ‹_›)]
  refine .both (summaries_spec k I hI.1 got hg) ?_ (by rintro _ _ ⟨_, ⟨⟩, _⟩)
  rintro ⟨⟨l, b⟩, J⟩ ⟨J', l', y⟩ ⟨_, ⟨⟩, rfl, rfl, rfl, k1, k2, k3⟩
  refine .demand fun ⟨d1, d2, d3⟩ => ?_
  dsimp only at d1 d2 d3 k1 k2 k3 ⊢
  have ll : l.val.length ≤ 32 := by simpa using d2.length_le.trans (rising_le _)
  simp only [Std.lift, bind_tc_ok]
  refine .step (h.group ▸ h.ground.all_spec) fun all ea => .step (members_spec _) fun v ev => ?_
  rw [unnamed_val h (h.group ▸ ea)] at ev
  have lt := unnamed_lt g O
  have lt' : O.unnamed g < 2 ^ 32 := lt.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  refine .step (calls_spec W { J with run := none } l.deref (by simpa [k2, k3] using hI.2) (by simpa) (by simpa using fun x m => (d3 x m).2.1) v.deref
    (by rwa [deref_val]) lt') fun ⟨V, w⟩ ⟨e1, e2⟩ => ?_
  simp only [deref_val, partsFor, k1, k2, k3] at e1 e2
  simp only [uncurry_apply_pair]
  generalize eH : List.filter _ (rising (O.unnamed g)) = H at e1 e2 ⊢
  have sub : H.Sublist (rising (O.unnamed g)) := eH ▸ List.filter_sublist
  have cd : card V.val = H.length := e1 ▸ card_setOf ((rising_nodup _).sublist sub) fun j m => (mem_rising.1 (sub.subset m)).1
  split
  · rw [if_pos (List.length_eq_zero_iff.1 (by rw [← cd, ‹V = _›]; simp))]
    exact judged_spec k (by omega) th he fit b rfl d1 0#u32 (by simp)
  rw [if_neg fun c => ‹¬ _› (UScalar.eq_of_val_eq (by rw [e1, c]; rfl))]
  refine Turns'.pure ?_
  have := send_spec (w := .trial { J with run := none } (some l.val) (blamed b) e) k (by omega) (.Trial ⟨{ J with run := none }, some l, b, th⟩) V
    letter.ANSWER w.deref ⟨rfl, he⟩ ⟨by simp, k1 ▸ hI.1, d1, by simpa [k2, k3] using hI.2, by simpa [k1] using And.intro d2 d3, by
      rw [← k1] at fit; cases e <;> exact fit⟩ (e1 ▸ setOf_lt fun j m => rising_lt lt (sub.subset m)) (by simp [letter.ANSWER, Answered])
    ⟨.inr (by simp [e2, cd]), fun x m => by
      rw [deref_val, e2] at m
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
      have := (partsFor_le hI.2 ll (fun x m => (d3 x m).2.1) j).2
      simp only [List.length_append, le_length, partsFor] at this ⊢; omega⟩
  rw [deref_val, e1, e2, show letter.ANSWER.val = 19 by simp [letter.ANSWER]] at this
  exact this

end Refine.FrazilRobust.Proof.Bureau
