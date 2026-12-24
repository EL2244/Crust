import Refine.FrazilRobust.Proof.Coordinator.Send
/-! # The answers of a round -/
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

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem place_spec (l : Slice coordinator.Answer) (j : Usize) (n : U64) : coordinator.place l j n ⦃ i =>
    (l.val.map replyIn).find? (fun a => a.1 = j.val ∧ a.2.1 = n.val) = l.val[i.val]?.map replyIn ⦄ := by
  unfold coordinator.place coordinator.place_loop
  refine loop.spec_decr_nat (fun b => l.val.length - b.val)
    (fun b => b.val ≤ l.val.length ∧ ∀ k (hk : k < l.val.length), k < b.val → ¬ (l.val[k].«from» = j ∧ l.val[k].number = n)) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro b ⟨h1, h2⟩
  have more : ∀ (hb : b.val < l.val.length) (b' : Usize), b'.val = b.val + 1 → ¬ (l.val[b.val].«from» = j ∧ l.val[b.val].number = n) →
      b'.val ≤ l.val.length ∧ (∀ k (hk : k < l.val.length), k < b'.val → ¬ (l.val[k].«from» = j ∧ l.val[k].number = n)) ∧
        l.val.length - b'.val < l.val.length - b.val := fun hb b' e c =>
    ⟨by omega, fun k hk lt => (Nat.lt_succ_iff_lt_or_eq.1 (show k < b.val + 1 by omega)).elim (h2 k hk) (by rintro rfl; exact c), by omega⟩
  unfold coordinator.place_loop.body
  dsimp only
  split
  · have hb : b.val < l.val.length := by scalar_tac
    step as ⟨x, hx⟩
    split
    · step as ⟨b', hb'⟩
      exact more hb b' hb' (by simp_all)
    step as ⟨y, hy⟩
    split
    · step as ⟨b', hb'⟩
      exact more hb b' hb' (by simp_all)
    rw [spec_ok]
    dsimp only
    rw [List.getElem?_eq_getElem hb, Option.map_some, List.find?_eq_some_iff_getElem]
    refine ⟨by simp_all [replyIn], b.val, by simpa, by simp, fun k lt => ?_⟩
    simpa [replyIn, ← UScalar.eq_equiv, ← not_and_or] using h2 k _ lt
  · rw [spec_ok]
    dsimp only
    rw [List.getElem?_eq_none (by scalar_tac), Option.map_none, List.find?_eq_none]
    intro y m
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 m
    simpa [replyIn, ← UScalar.eq_equiv] using h2 k (by simpa using hk) (by simp at hk; scalar_tac)
omit X in
theorem splitUp_sizes {n : ℕ} {b : Bytes} {l} (h : splitUp n b = some l) : l.length = n ∧ ∀ x ∈ l, x.length ≤ b.length := by
  induction n, b using splitUp.induct generalizing l with
  | case1 => cases h; simp
  | case2 b c => simp [splitUp, c] at h
  | case3 b => cases h; simp
  | case4 n b ih =>
    simp only [splitUp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, e, u, e', rfl⟩ := h
    simp only [nextPart, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨-, rfl⟩ := e
    obtain ⟨k1, k2⟩ := ih _ e'
    refine ⟨by simp [k1], fun y m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · simp
    · have := k2 y m; simp at this; omega
theorem parts_spec (W : Words64) (h : IsOffice g t B C O) (x : coordinator.Answer) (hx : x.«from».val < O.counted.length) 
    (pos : 0 < O.counted[x.«from».val]! ∧ O.counted[x.«from».val]! ≤ 256) :
    Coordinator.parts C x ⦃ r => owned r.val = ((splitUp O.counted[x.«from».val]! (bytes x.bytes.val)).filter fun y =>
      ¬ (O.beside = none ∧ 1 < y.length ∧ y[0]! ≠ [])).getD [[]] ∧ 0 < r.val.length ∧ ∀ y ∈ r.val, y.val.length ≤ x.bytes.val.length ⦄ := by
  have f := h.fields
  have : x.«from».val < C.counted.val.length := by simpa [← f.counted] using hx
  have one : ∀ y : alloc.vec.Vec (alloc.vec.Vec U8), y.val = [.new U8] → owned y.val = [[]] ∧ 0 < y.val.length ∧ ∀ z ∈ y.val, z.val.length ≤ x.bytes.val.length :=
    fun y e => by simp [e, owned]
  have nb : core.option.Option.is_none C.beside = true ↔ O.beside = none := by have := h.work.2; revert this; cases C.beside <;> cases O.beside <;> simp
  unfold Coordinator.parts
  step as ⟨n, hn⟩
  have en : n.val = O.counted[x.«from».val]! := hn ▸ map_at! f.counted _ this
  refine spec_bind (((letters_holds W).2.1 x.bytes.deref).2 n (by omega)) fun y hy => ?_
  rw [deref_val, en] at hy
  rcases e : splitUp O.counted[x.«from».val]! (bytes x.bytes.val) with _ | l <;> rw [e] at hy
  · rw [matches_err' hy]
    simp only [Std.lift, bind_tc_ok]
    exact (spec_ok _).2 (one _ (single_val _))
  obtain ⟨v, rfl, rfl⟩ := matches_ok' hy
  obtain ⟨s1, s2⟩ := splitUp_sizes e
  have lv : 0 < v.val.length := by rw [owned, List.length_map] at s1; omega
  have keep : ¬ (O.beside = none ∧ 1 < (owned v.val).length ∧ (owned v.val)[0]! ≠ []) → owned v.val = ((some (owned v.val)).filter fun y =>
      ¬ (O.beside = none ∧ 1 < y.length ∧ y[0]! ≠ [])).getD [[]] ∧ 0 < v.val.length ∧ ∀ y ∈ v.val, y.val.length ≤ x.bytes.val.length := fun c =>
    ⟨by rw [Option.filter_some, if_pos (decide_eq_true c)]; rfl, lv, fun y m => by simpa using s2 _ (List.mem_map_of_mem m)⟩
  dsimp only
  split
  swap; · exact (spec_ok _).2 (keep fun c => ‹¬ _› (nb.2 c.1))
  split
  swap; · exact (spec_ok _).2 (keep fun c => by simp [owned] at c; scalar_tac)
  step as ⟨u, hu⟩
  step as ⟨b, hb⟩
  have eu : bytes u.val = (owned v.val)[0]! := hu ▸ owned_at _ _ lv
  split
  · exact (spec_ok _).2 (keep fun c => c.2.2 (by rw [← eu, List.isEmpty_iff.1 (hb.symm.trans ‹b = true›)]; rfl))
  · rw [Option.filter_some, if_neg (by
      simp only [decide_eq_true_eq, not_not]
      exact ⟨nb.1 ‹_›, by simp [owned]; scalar_tac, fun c => ‹¬ b = true› (by rw [hb, List.isEmpty_iff]; exact List.map_eq_nil_iff.1 (eu.trans c))⟩)]
    simp only [Std.lift, bind_tc_ok]
    exact (spec_ok _).2 (one _ (single_val _))
omit X in
theorem drop_empty_spec (l : Slice (Option (alloc.vec.Vec U8))) : coordinator.drop_empty l ⦃ r => gotIn r.val = (gotIn l.val).map (·.filter (· ≠ [])) ⦄ := by
  unfold coordinator.drop_empty coordinator.drop_empty_loop
  refine index_loop _ (fun k (u : Slice _) => gotIn u.val = (gotIn l.val).mapIdx fun j x => if j < k then x.filter (· ≠ []) else x) _ _ _ _ (by simp)
    (mapIdx_none ..).symm ?_ ?_
  · intro i it it' u hi e hu
    have hi : i.val < (gotIn l.val).length := by simpa using hi
    obtain ⟨iu, eu⟩ := ahead_at hu hi
    simp only [coordinator.drop_empty_loop.body, e, bind_tc_ok]
    step as ⟨o, back, ho, hback⟩
    refine spec_bind (Pₘ := fun y => y.map (bytes ·.val) = (o.map (bytes ·.val)).filter (· ≠ [])) ?_ fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · unfold coordinator.unless_empty coordinator.empty
      rcases o with _ | x
      · simp
      · dsimp only
        step as ⟨b, hb⟩
        cases e : x.val <;> simp [hb, e, Option.filter_some]
    · rw [← mapIdx_take _ (fun _ x => x.filter (· ≠ [])) hi, ← hu, ← eu, ← ho, ← hy, hback]
      simp [gotIn, List.map_set]
  · intro it it' u e hu
    simp only [coordinator.drop_empty_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, hu.trans (List.ext_getElem (by simp) fun j h1 h2 => ?_)⟩
    rw [List.getElem_mapIdx, if_pos (by simpa using h1)]
    simp

omit X in
/-- The state after the answers of the holders k. -/
structure Heard (n : ℕ) (C : Coordinator) (O : Office) (l : List Reply) (k : List ℕ) (C' : Coordinator) (first last : alloc.vec.Vec (Option (alloc.vec.Vec U8))) : Prop where
  same : C' = { C with owed := C'.owed, riding := C'.riding }
  sizes : C'.owed.val.length = n ∧ C'.riding.val.length = n ∧ first.val.length = n ∧ last.val.length = n
  owed : ∀ j < n, (partsOf C'.owed)[j]! = if j ∈ k ∧ O.partsFrom l j = none then O.riding[j]! ++ O.owed[j]! else O.owed[j]!
  riding : ∀ j < n, (partsOf C'.riding)[j]! = if j ∈ k ∧ O.partsFrom l j = none then [] else O.riding[j]!
  heads : ∀ j < n, (gotIn first.val)[j]! = if j ∈ k then (O.partsFrom l j).map List.head! else none
  tails : ∀ j < n, (gotIn last.val)[j]! = if j ∈ k then (O.partsFrom l j).map List.getLast! else none
  small : ∀ x, some x ∈ gotIn first.val ∨ some x ∈ gotIn last.val → x.length < 2 ^ 40
theorem hear_from_spec (W : Words64) (h : IsOffice g t B C O) {n k C' first last} (l : Slice coordinator.Answer) (hl : ∀ x ∈ l.val, x.bytes.val.length < 2 ^ 40)
    (H : Heard n C O (l.val.map replyIn) k C' first last) (j : Usize) (hj : j.val < n) (new : j.val ∉ k) (hc : O.counted.length = n)
    (pos : 0 < O.counted[j.val]! ∧ O.counted[j.val]! ≤ 256)
    (few : O.riding[j.val]!.length + O.owed[j.val]!.length < 2 ^ 60) :
    Coordinator.hear_from C' l j first last ⦃ C'' u v => Heard n C O (l.val.map replyIn) (k ++ [j.val]) C'' u v ⦄ := by
  have f := h.fields; have M := usize_max W
  obtain ⟨same, ⟨s1, s2, s3, s4⟩, h1, h2, h3, h4, h5⟩ := H
  have mem : ∀ i, j.val ≠ i → (i ∈ k ++ [j.val] ↔ i ∈ k) := fun i c => by rw [List.mem_append, List.mem_singleton]; exact or_iff_left c.symm
  unfold Coordinator.hear_from
  step with place_spec as ⟨i, hi⟩
  have en : C'.number.val = O.number := by rw [same]; exact f.number
  rw [en] at hi
  split
  · have lt : i.val < l.val.length := by simpa using ‹i < l.len›
    step as ⟨x, hx⟩
    rw [List.getElem?_eq_getElem lt, ← hx, Option.map_some] at hi
    have ej : x.«from».val = j.val := by have := List.find?_some hi; exact (of_decide_eq_true this).1
    have h' : IsOffice g t B C' { O with owed := partsOf C'.owed, riding := partsOf C'.riding } := by
      rw [same]; exact h.move { f with owed := rfl, riding := rfl } rfl h.work
    step with parts_spec W h' x (by show _ < O.counted.length; omega) (ej ▸ pos) as ⟨p, hp, lp, sp⟩
    have ep : O.partsFrom (l.val.map replyIn) j.val = some (owned p.val) := by rw [Office.partsFrom, hi, hp, ← ej]; rfl
    step as ⟨v, hv⟩
    simp only [vec_clone, bind_tc_ok]
    step as ⟨_, back, _, hback⟩
    step as ⟨m, hm⟩
    have : m.val < p.val.length := by simp at hm; omega
    step as ⟨w, hw⟩
    step as ⟨_, back', _, hback'⟩
    have big := hl x (hx ▸ List.getElem_mem _)
    have e1 : gotIn (back (some v)).val = (gotIn first.val).set j.val (some (bytes v.val)) := by simp [hback, gotIn, List.map_set]
    have e2 : gotIn (back' (some w)).val = (gotIn last.val).set j.val (some (bytes w.val)) := by simp [hback', gotIn, List.map_set]
    refine ⟨same, ⟨s1, s2, by simp [hback, s3], by simp [hback', s4]⟩, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun y m => ?_⟩
    · by_cases c : j.val = i
      · subst c; simp only [h1 _ hi, ep, new, false_and, if_false, reduceCtorEq, and_false]
      · simp only [h1 _ hi, mem i c]
    · by_cases c : j.val = i
      · subst c; simp only [h2 _ hi, ep, new, false_and, if_false, reduceCtorEq, and_false]
      · simp only [h2 _ hi, mem i c]
    · rw [e1, set_get! _ (by simp; omega)]
      split
      · subst_vars; rw [if_pos (by simp), ep, owned_at, Option.map_some]; cases owned p.val <;> rfl
      · simp only [h3 _ hi, mem i ‹_›]
    · rw [e2, set_get! _ (by simp; omega)]
      split
      · subst_vars
        rw [if_pos (by simp), ep, owned_at, Option.map_some, List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, List.getElem!_eq_getElem?_getD, hm]
        simp [owned]
      · simp only [h4 _ hi, mem i ‹_›]
    · rw [e1, e2] at m
      have := sp v (hv ▸ List.getElem_mem _); have := sp w (hw ▸ List.getElem_mem _)
      rcases m with m | m <;> rcases List.mem_or_eq_of_mem_set m with m | m
      exacts [h5 y (.inl m), by cases m; simp; omega, h5 y (.inr m), by cases m; simp; omega]
  · rw [List.getElem?_eq_none (by simpa using ‹¬ i < l.len›), Option.map_none] at hi
    have ep : O.partsFrom (l.val.map replyIn) j.val = none := by rw [Office.partsFrom, hi]; rfl
    step as ⟨u, back, hu, hback⟩
    simp only [take_eq, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, back1, hv, hback1⟩
    have eu : partsIn u.val = O.riding[j.val]! := by
      rw [hu]; exact (map_at! (b := partsOf C'.riding) rfl _ (by omega)).trans ((h2 _ hj).trans (if_neg fun c => new c.1))
    have ev : partsIn v.val = O.owed[j.val]! := by
      rw [hv]; exact (map_at! (b := partsOf C'.owed) rfl _ (by omega)).trans ((h1 _ hj).trans (if_neg fun c => new c.1))
    step with append_spec u v (by rw [← eu, ← ev] at few; simp [partsIn] at few; omega) as ⟨w, w', hw, hw'⟩
    have : j.val < (back1 w').val.length := by simp [hback1]; omega
    step as ⟨_, back2, _, hback2⟩
    have e1 : partsOf (back2 w) = (partsOf C'.owed).set j.val (O.riding[j.val]! ++ O.owed[j.val]!) := by
      rw [← eu, ← ev, ← partsIn_append, ← hw, hback2, hback1]; simp [partsOf, List.map_set]
    have e2 : partsOf (back (.new _)) = (partsOf C'.riding).set j.val [] := by simp [hback, partsOf, List.map_set, partsIn]
    refine ⟨by rw [same], ⟨by simp [hback2, hback1, s1], by simp [hback, s2], s3, s4⟩, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, h5⟩
    · rw [e1, set_get! _ (by simp; omega)]
      split
      · subst_vars; rw [if_pos ⟨by simp, ep⟩]
      · simp only [h1 _ hi, mem i ‹_›]
    · rw [e2, set_get! _ (by simp; omega)]
      split
      · subst_vars; rw [if_pos ⟨by simp, ep⟩]
      · simp only [h2 _ hi, mem i ‹_›]
    · by_cases c : j.val = i
      · subst c; simp [h3 _ hi, ep, new]
      · simp only [h3 _ hi, mem i c]
    · by_cases c : j.val = i
      · subst c; simp [h4 _ hi, ep, new]
      · simp only [h4 _ hi, mem i c]
omit X in
theorem ext! {α : Type} [Inhabited α] {u v : List α} {n} (hu : u.length = n) (hv : v.length = n) (h : ∀ j < n, u[j]! = v[j]!) : u = v :=
  List.ext_getElem (hu.trans hv.symm) fun j a b => by rw [← getElem!_pos u j a, ← getElem!_pos v j b]; exact h j (hu ▸ a)
theorem gather_spec (G : Ground g t) (h : IsOffice g t B C O) (fit : FitOffice g t B O) (busy : O.work ≠ .none)
    (few : ∀ j : ℕ, O.riding[j]!.length + O.owed[j]!.length < 2 ^ 60) (l : Slice coordinator.Answer) (hl : ∀ x ∈ l.val, x.bytes.val.length < 2 ^ 40) :
    Coordinator.gather C l ⦃ got C' => let y := O.gather g (l.val.map replyIn)
      gotIn got.val = y.2 ∧ FitGot g y.2 ∧ (∀ x ∈ y.1.beside, FitGot g x.2) ∧ IsOffice g t B C' y.1 ∧ C'.roster = C.roster ∧ C'.job = C.job ⦄ := by
  have f := h.fields; have := G.sizes; have n := fit.holders
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n
  have lt : C.asked.val < 2 ^ g.profile.n.val := f.asked ▸ (or_lt_iff.1 fit.queue.1).2
  unfold Coordinator.gather Coordinator.gather_loop
  step with members_spec as ⟨all, hall⟩
  step with nones_spec as ⟨first, h1⟩
  step with nones_spec as ⟨last, h2⟩
  rw [h.fixed.2.1, show t.n.val = g.profile.n.val by omega] at h1 h2
  refine spec_bind (Pₘ := fun x => Heard g.profile.n.val C O (l.val.map replyIn) (rising C.asked.val) x.1 x.2.1 x.2.2) ?_ ?_
  · refine over_loop (rising C.asked.val) _ (fun k (x : Coordinator × _ × _) => Heard g.profile.n.val C O (l.val.map replyIn) k x.1 x.2.1 x.2.2) _ _ _
      (by simp [← hall]) ⟨rfl, ⟨by simpa [← f.owed] using n.2.1, by simpa [← f.riding] using n.2.2.2.1, by simp [h1], by simp [h2]⟩, by simp [f.owed],
        by simp [f.riding], fun j c => by simp [h1, gotIn, c], fun j c => by simp [h2, gotIn, c], by simp [h1, h2, gotIn]⟩ ?_ ?_
    · rintro i it it' ⟨C', u, v⟩ hi e H
      have hi' : i.val < all.val.length := by simpa [← hall] using hi
      obtain ⟨hi'', ej, lt', -, m⟩ := member_at hall lt _ hi'
      simp only [Coordinator.gather_loop.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      rw [← hj] at ej lt' m
      step with hear_from_spec G.words h l hl H j lt' (ej ▸ fresh_at _ hi) n.2.2.1 (fit.parts.2 busy _ (f.asked ▸ m)) (few _) as ⟨C'', u', v', H'⟩
      exact ⟨_, rfl, ej ▸ H'⟩
    · rintro it it' ⟨C', u, v⟩ e H
      simp only [Coordinator.gather_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, H⟩
  rintro ⟨C', u, v⟩ ⟨same, ⟨s1, s2, s3, s4⟩, k1, k2, k3, k4, k5⟩
  dsimp only at same s1 s2 s3 s4 k1 k2 k3 k4 k5
  simp only [uncurry_apply_pair]
  have mem : ∀ j < g.profile.n.val, j ∈ rising C.asked.val ↔ O.asked.testBit j := fun j c => by simp [mem_rising, f.asked]; omega
  have of : ∀ (w : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (F : List Bytes → Bytes), w.val.length = g.profile.n.val →
      (∀ j < g.profile.n.val, (gotIn w.val)[j]! = if j ∈ rising C.asked.val then (O.partsFrom (l.val.map replyIn) j).map F else none) →
      gotIn w.val = (List.range g.profile.n.val).map fun j => if O.asked.testBit j then (O.partsFrom (l.val.map replyIn) j).map F else none :=
    fun w F a b => ext! (by simpa) (by simp) fun j c => by simp [b j c, mem j c, c]
  have h' : IsOffice g t B C' { O with
      owed := O.owed.mapIdx fun j x => if O.asked.testBit j ∧ O.partsFrom (l.val.map replyIn) j = none then O.riding[j]! ++ x else x
      riding := O.riding.mapIdx fun j x => if O.asked.testBit j ∧ O.partsFrom (l.val.map replyIn) j = none then [] else x } := by
    rw [same]
    exact h.move { f with
      owed := ext! (by simpa) (by simpa using n.2.1) fun j c => by rw [k1 j c]; simp [mem j c, n.2.1, c]
      riding := ext! (by simpa) (by simpa using n.2.2.2.1) fun j c => by rw [k2 j c]; simp [mem j c, n.2.2.2.1, c] } rfl h.work
  have fu : FitGot g (gotIn u.val) := ⟨by simpa, fun x m => k5 x (.inl m)⟩
  have fv : FitGot g (gotIn v.val) := ⟨by simpa, fun x m => k5 x (.inr m)⟩
  have rj : C'.roster = C.roster ∧ C'.job = C.job := by rw [same]; exact ⟨rfl, rfl⟩
  have w := h'.work.2
  unfold Office.gather
  dsimp only at w ⊢
  rw [← of u _ s3 k3, ← of v _ s4 k4]
  rcases e1 : C'.beside with _ | ⟨r, z⟩ <;> rcases e2 : O.beside with _ | ⟨c, y⟩ <;> rw [e1, e2] at w <;> cases w
  · exact (spec_ok _).2 ⟨rfl, fv, by simp, by rw [e2] at h'; exact h', rj⟩
  · simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with drop_empty_spec as ⟨s, hs⟩
    refine ⟨fu, fun x m => ?_, h'.move { h'.fields with } rfl ⟨h'.work.1, .some ⟨‹_ ∧ _›.1, hs⟩⟩, rj⟩
    cases m
    refine ⟨by simpa, fun x m => ?_⟩
    obtain ⟨o, m, eo⟩ := List.mem_map.1 m
    exact fv.2 x ((Option.filter_eq_some_iff.1 eo).1 ▸ m)

end Refine.FrazilRobust.Proof.Bureau
