import Refine.FrazilRobust.Proof.Coordinator.Proved
import Refine.SeedEngineFirm.Proof.Certificate
/-! # The values on accounts -/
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

omit X in
theorem splitUp_len {n b l} (h : splitUp n b = some l) : l.length = n := by
  fun_induction splitUp n b generalizing l with
  | case1 => cases h; rfl
  | case2 => cases h
  | case3 => cases h; rfl
  | case4 n b ih =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, -, k, e, rfl⟩ := h
    rw [List.length_cons, ih x e]
omit X in
theorem others_spec (l : Slice Account) (j : Usize) :
    coordinator.trial.others l j ⦃ v => v.val.map (fun k => l.val[k.val]?) = (l.val.filter (·.j.val ≠ j.val)).map some ⦄ := by
  unfold coordinator.trial.others coordinator.trial.others_loop
  have := l.property
  refine over_loop l.val _ (fun k (v : alloc.vec.Vec Usize) => v.val.map (fun k => l.val[k.val]?) = (k.filter (·.j.val ≠ j.val)).map some ∧
    v.val.length ≤ k.length) _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' w hk e ⟨ew, n⟩
    simp only [coordinator.trial.others_loop.body, e, bind_tc_ok]
    rw [List.length_take] at n
    step as ⟨x, hx⟩
    rw [← hx, List.filter_append]
    split
    · step with alloc.vec.Vec.push_spec w _ (by omega) as ⟨w', hw⟩
      have : x.j.val ≠ j.val := by scalar_tac
      exact ⟨_, rfl, by simp [hw, ew, this, ← hx, List.getElem?_eq_getElem hk], by simp [hw]; omega⟩
    · have : x.j.val = j.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simp [ew, this], by simp; omega⟩
  · intro it it' w e k
    simp only [coordinator.trial.others_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k.1⟩
omit X in
/-- The values of holder j on the account x, among pairs of accounts and values. -/
abbrev onAccount (j : ℕ) (u : List (Account × Bytes)) (x : Account) : List (Usize × alloc.vec.Vec U8) :=
  (u.filter (·.1.j = x.j)).map fun v => (word j, bytesOf v.2)
omit X in
abbrev valuesFrom (l : List Account) (j : ℕ) (answer : Option Bytes) : Option (List Bytes) := answer.bind (splitUp (l.filter (·.j.val ≠ j)).length)
omit X in
theorem take_spec (W : Words64) (l : Slice Account) (hn : (l.val.map (·.j.val)).Nodup) (hl : l.val.length ≤ 32) (j : Usize) (answer)
    (v : alloc.vec.Vec (alloc.vec.Vec (Usize × alloc.vec.Vec U8))) (F) (hF : v.val.map (·.val) = l.val.map F) (small : ∀ x, (F x).length < 2 ^ 32) :
    coordinator.trial.take l j answer v ⦃ b w => let y := valuesFrom l.val j.val (answer.map (bytes ·.val))
      (b = true ↔ y ≠ none) ∧ w.val.map (·.val) = l.val.map fun x => F x ++ onAccount j.val ((l.val.filter (·.j.val ≠ j.val)).zip (y.getD [])) x ⦄ := by
  unfold coordinator.trial.take coordinator.trial.take_loop
  have M := usize_max W
  step with others_spec l j as ⟨o, ho⟩
  have lo : o.val.length = (l.val.filter (·.j.val ≠ j.val)).length := by simpa using congrArg List.length ho
  rcases answer with _ | x
  · simp [hF]
  have := List.length_filter_le (fun x : Account => decide (x.j.val ≠ j.val)) l.val
  refine spec_bind (((letters_holds W).2.1 x.deref).2 o.len (by rw [vec_len_val]; omega)) fun y hy => ?_
  simp only [valuesFrom, Option.map_some, Option.bind_some]
  rw [deref_val, vec_len_val, lo] at hy
  rcases e : splitUp (l.val.filter (·.j.val ≠ j.val)).length (bytes x.val) with _ | p <;> rw [e] at hy ⊢
  · rw [matches_err' hy]; simp [hF]
  obtain ⟨q, rfl, rfl⟩ := matches_ok' hy
  have lq : q.val.length = o.val.length := by simpa [owned, lo] using splitUp_len e
  refine spec_bind (over_loop ((l.val.filter (·.j.val ≠ j.val)).zip (owned q.val)) _
    (fun k (w : alloc.vec.Vec (alloc.vec.Vec _)) => w.val.map (·.val) = l.val.map fun x => F x ++ onAccount j.val k x) _ _ _
    (by simp [owned, lq, lo]) (by simpa [onAccount] using hF) ?_ ?_) fun w hw => (spec_ok _).2 ⟨by simp, hw⟩
  · intro k it it' w hk e' ew
    simp only [coordinator.trial.take_loop.body, e', bind_tc_ok, vec_clone]
    have hk' : k.val < o.val.length := by simp [owned] at hk; omega
    step as ⟨i, hi⟩
    obtain ⟨li, ei⟩ : ∃ h : i.val < l.val.length, l.val[i.val] = (l.val.filter (·.j.val ≠ j.val))[k.val] := by
      have := map_at ho k.val hk'
      rw [← hi, List.getElem_map] at this
      exact List.getElem?_eq_some_iff.1 this
    have lw : w.val.length = l.val.length := by simpa using congrArg List.length ew
    step as ⟨u, back, hu, hb⟩
    step as ⟨z, hz⟩
    have eu := map_at ew i.val (by omega)
    rw [← hu, List.getElem_map] at eu
    have : u.val.length < Usize.max := by
      have := small l.val[i.val]
      have := List.length_filter_le (fun v : Account × Bytes => decide (v.1.j = l.val[i.val].j))
        (((l.val.filter (·.j.val ≠ j.val)).zip (owned q.val)).take k.val)
      rw [eu]; simp only [List.length_append, List.length_map, List.length_take] at *; omega
    step with alloc.vec.Vec.push_spec u _ this as ⟨u', hu'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, List.map_set, ew, hu', eu, List.getElem_zip, ← ei]
    refine List.ext_getElem (by simp) fun m h1 h2 => ?_
    have h3 : m < l.val.length := by simpa using h2
    rw [List.getElem_set, List.getElem_map, List.getElem_map]
    split
    · subst m; simp [onAccount, List.filter_append, owned, hz, word_self]
    · have : l.val[i.val].j ≠ l.val[m].j := fun c => ‹¬ _› ((hn.getElem_inj_iff (hi := by simpa) (hj := by simpa)).1 (by simp [c]))
      simp [onAccount, List.filter_append, this]
  · intro it it' w e' k
    simp only [coordinator.trial.take_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k⟩

/-! ## Decisions -/
omit X in
/-- What the accounts in work meet. -/
def FitAccount (x : Account) : Prop := 4627 ≤ x.tail.val.length ∧ x.tail.val.length < 2 ^ 24 ∧ x.rings.val ≠ [] ∧ x.rings.val.Sublist SeedEngineFirm.accountRings
omit X in
abbrev exhibitOn (I : Inquiry) (x : Account) : Exhibit := exhibitOf (le 1 0 ++ joinUp [bytes I.case.val, bytes I.beside.val, bytes x.tail.val])
  ([0] ++ le 1 x.j.val ++ bytes x.summary.val ++ (bytes x.tail.val).drop ((bytes x.tail.val).length - 4627) ++ le 1 (SeedEngineFirm.ringMark x.rings.val))
  .Value (bytes x.summary.val) x.rings.val
omit X in
theorem exhibit_spec (W : Words64) (I : Inquiry) (hI : I.case.val.length + I.beside.val.length < 2 ^ 25) (x : Account) (hx : FitAccount x) :
    coordinator.trial.exhibit I x ⦃ y => y = exhibitOn I x ∧ Filed y ⦄ := by
  unfold coordinator.trial.exhibit
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have sb : seed_engine.firm.claims.SIGNATURE_BYTES.val = 4627 := by simp [seed_engine.firm.claims.SIGNATURE_BYTES]
  simp only [vec_clone, bind_tc_ok, Std.lift, clone_vec seed_engine.program.Ring.Insts.CoreCloneClone fun _ => rfl]
  step as ⟨i, hi, _⟩
  step with vecFrom_spec x.tail i (by scalar_tac) as ⟨s, hs⟩
  have ls : s.val.length = 4627 := by rw [hs, List.length_drop]; scalar_tac
  step with ((SeedEngineFirm.Proof.certifies_holds W).2 (Std.Array.empty _).to_slice).1 x.j x.summary s x.rings.deref (by omega)
    (by simp [SeedEngineFirm.Brief, Std.Array.empty]) as ⟨head, hh⟩
  rw [show (Std.Array.empty seed_engine.firm.spot.Signed).to_slice.val = [] by simp [Std.Array.empty], List.flatMap_nil, List.append_nil] at hh
  have e3 : owned (Array.make 3#usize [I.case, I.beside, x.tail]).to_slice.val = [bytes I.case.val, bytes I.beside.val, bytes x.tail.val] := by simp [owned]
  have lj : (joinUp [bytes I.case.val, bytes I.beside.val, bytes x.tail.val]).length < 2 ^ 27 := by simp [joinUp]; omega
  step with (letters_holds W).2.2.2 _ (by rw [e3]; omega) as ⟨w, hw⟩
  rw [e3] at hw
  have lw : w.val.length < 2 ^ 27 := by rw [← bytes_length, hw]; exact lj
  step with led_spec W 0#u8 w.deref (by rw [deref_val]; omega) as ⟨b, hb, lb⟩
  have lh := congrArg List.length hh
  simp only [deref_val, bytes_length, List.length_append, le_length, ls] at lh lb
  refine ⟨?_, ⟨List.ne_nil_of_length_pos (by dsimp only; omega), by simp at lh ⊢; omega, h4.length_le, fun r m => h4.subset m⟩, by dsimp only; omega⟩
  rw [exhibitOn, exhibitOf, bytesOf_of (hb.trans (by rw [deref_val, hw])), bytesOf_of (v := head), digestOf_bytes, toVec_self]
  rw [hh, hs, bytes_drop, hi, sb, deref_val]; simp; rfl
omit X in
theorem option_eq (x y : Option Bool) : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool x y = ok (decide (x = y)) := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rfl
theorem decide_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (I : Inquiry) (hI : I.case.val.length + I.beside.val.length < 2 ^ 25) (x : Account)
    (hx : FitAccount x) (hj : x.j.val < 32) (v) {d} (e : seed_engine.firm.account.holder.decide t x v = ok d) :
    coordinator.trial.Coordinator.decide C I x v ⦃ y C' => y.1 = d.named ∧ y.2.val = (if d.cleared = some true then 2 ^ x.j.val else 0) ∧
      St g t B R (a + 1) β C' { O with docket := O.docket ++ if d.cleared = some false ∧ O.choice.certify then [exhibitOn I x] else [] } E ⦄ := by
  unfold coordinator.trial.Coordinator.decide
  have M := h.ground.max
  simp only [h.terms, e, bind_tc_ok, option_eq, Std.lift]
  refine spec_bind (Pₘ := fun y => y.2 = C.choice ∧ y.1.val = O.docket ++ (if d.cleared = some false ∧ O.choice.certify then [exhibitOn I x] else []) ∧
    ∀ z ∈ (if d.cleared = some false ∧ O.choice.certify then [exhibitOn I x] else []), Filed z) ?_ ?_
  · rw [← h.fields.choice, ← h.fields.docket]
    split
    swap; · simp_all
    split
    swap
    · have c : C.choice.certify = false := by simp_all
      simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨by rw [← c], by simp [c], by simp [c]⟩
    simp only [bind_assoc]
    step with exhibit_spec h.ground.words I hI x hx as ⟨y, hy, fy⟩
    step with alloc.vec.Vec.push_spec C.docket y (by have := h.inv.docket.1; rw [h.fields.docket]; omega) as ⟨w, hw⟩
    rw [if_pos (by simp_all)]
    exact ⟨by rw [← ‹C.choice.certify = true›], by rw [hw, hy], by simpa [← hy] using fy⟩
  rintro ⟨w, _⟩ ⟨rfl, k1, k2⟩
  simp only [uncurry_apply_pair]
  step with flag_spec _ x.j hj as ⟨u, hu⟩
  exact ⟨by simpa using hu, h.terms ▸ (h.file w k1 k2).mono (by split <;> simp)⟩
/-- One account. -/
def deciding (t : Terms) (O : Office) (I : Inquiry) (l : List Account) (got : Got) (s : Office × ℕ × ℕ) (x : Account) : Calling (Office × ℕ × ℕ) := do
  let d ← ask (seed_engine.firm.account.holder.decide t x (sliceOf (vec ((rising O.asked).flatMap fun j =>
    onAccount j ((l.filter (·.j.val ≠ j)).zip ((valuesFrom l j got[j]?.join).getD [])) x))))
  pure ({ s.1 with docket := s.1.docket ++ if d.cleared = some false ∧ O.choice.certify then [exhibitOn I x] else [] }, s.2.1 ||| d.named.val,
    s.2.2 ||| if d.cleared = some true then 2 ^ x.j.val else 0)
theorem answered_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 48) (I : Inquiry) (l : alloc.vec.Vec Account) (b : Blame) (th) {e} (he : IsEnding th e)
    (fit : FitWork g t O.asked False (.trial I (some l.val) (blamed b) e)) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Turns' g t B R (coordinator.trial.Coordinator.answered C (I, l) b th got) (O.answered g t I l.val (blamed b) e (gotIn got.val)) := by
  unfold coordinator.trial.Coordinator.answered Office.answered coordinator.trial.Coordinator.answered_loop0 coordinator.trial.Coordinator.answered_loop1
  obtain ⟨-, f1, f2, f3, f4, f5⟩ := fit
  obtain ⟨sub, acc⟩ := f4 _ rfl
  replace f5 : FitEnding g I.provers.val e := by cases e <;> exact f5
  have W := h.ground.words; have sz := h.ground.sizes
  have ll : l.val.length ≤ 32 := by simpa using sub.length_le.trans (rising_le _)
  have lg : got.val.length = g.profile.n.val := by simpa using hg.1
  simp only [uncurry_apply_pair]
  refine .step (members_spec _) fun all ea => .step (empties_spec _ clone_pair _) fun v0 e0 => ?_
  rw [h.fields.asked] at ea
  have n : all.val.length = (rising O.asked).length := by simpa using congrArg List.length ea
  have := rising_le O.asked
  set F := fun (k : List ℕ) (x : Account) => k.flatMap fun j =>
    onAccount j ((l.val.filter (·.j.val ≠ j)).zip ((valuesFrom l.val j (gotIn got.val)[j]?.join).getD [])) x with hF
  refine .step (P := fun y => blamed y.1 = (blamed b).join ((gotIn got.val).blame (rising O.asked) fun j => valuesFrom l.val j (gotIn got.val)[j]?.join = none) ∧
    y.2.val.map (·.val) = l.val.map (F (rising O.asked))) ?_ ?_
  · refine over_loop (rising O.asked) _ (fun k (y : Blame × alloc.vec.Vec (alloc.vec.Vec _)) =>
      blamed y.1 = (blamed b).join ((gotIn got.val).blame k fun j => valuesFrom l.val j (gotIn got.val)[j]?.join = none) ∧
      y.2.val.map (·.val) = l.val.map (F k)) _ _ _ (by simpa using n) ⟨by simp, by simp [e0, hF, List.map_const']⟩ ?_ ?_
    · rintro i it it' ⟨b1, v⟩ hi e' ⟨k1, k2⟩
      simp only [coordinator.trial.Coordinator.answered_loop0.body, e', bind_tc_ok]
      obtain ⟨_, m1, m2, m3, -⟩ := member_at ea h.inv.asked i.val (by omega)
      obtain ⟨j, ej, hj⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec all i (by simp; omega))
      rw [← hj] at m1 m2 m3
      obtain ⟨o, eo, ho⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec got j (by simp; omega))
      simp only [uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ej, eo, bind_tc_ok]
      have small : ∀ x, (F ((rising O.asked).take i.val) x).length < 2 ^ 32 := fun x => by
        have : ∀ k : List ℕ, (F k x).length ≤ 32 * k.length := fun k => by
          induction k with
          | nil => simp [hF]
          | cons j k ih =>
            have := List.length_filter_le (fun x : Account => decide (x.j.val ≠ j)) l.val
            have := List.length_filter_le (fun v : Account × Bytes => decide (v.1.j = x.j))
              ((l.val.filter (·.j.val ≠ j)).zip ((valuesFrom l.val j (gotIn got.val)[j]?.join).getD []))
            simp only [hF, List.flatMap_cons, List.length_append, List.length_map, List.length_zip, List.length_cons] at *
            omega
        have := this ((rising O.asked).take i.val)
        rw [List.length_take] at this; omega
      refine spec_bind (take_spec W l.deref (by rw [deref_val]; exact (rising_nodup _).sublist sub) (by simpa) j o v _ (by rwa [deref_val]) small) ?_
      rintro ⟨c, w⟩ ⟨q1, q2⟩
      rw [deref_val, ho, ← gotIn_at _ _ (by omega)] at q1 q2
      rw [blame_concat, ← m1, ← k1]
      have q3 : w.val.map (·.val) = l.val.map (F ((rising O.asked).take i.val ++ [j.val])) := by simpa [hF] using q2
      simp only [uncurry_apply_pair]
      split
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (q1.1 ‹_›)], q3⟩
      · step with fault_spec b1 j _ m3 as ⟨b2, hb⟩
        exact ⟨_, rfl, by rw [if_pos (by simpa using mt q1.2 ‹_›), hb, ho, ← is_some_got (by omega)]; rfl, q3⟩
    · rintro it it' ⟨b1, v⟩ e' k
      simp only [coordinator.trial.Coordinator.answered_loop0.body, e', bind_tc_ok, spec_ok]
      exact ⟨_, rfl, k⟩
  rintro ⟨b1, v⟩ ⟨k1, k2⟩
  dsimp only at k1 k2
  have lv : v.val.length = l.val.length := by simpa using congrArg List.length k2
  simp only [uncurry_apply_pair]
  refine .both (x := l.val.reverse.foldlM (deciding t O I l.val (gotIn got.val)) (O, 0, 0)) (P := fun r x => ∃ y, x = .ok y ∧
    St g t B R (a + 32) none r.1 y.1 [] ∧ blamed r.2.1 = (blamed b1).join ⟨y.2.1, 0⟩ ∧ r.2.2.val = y.2.2 ∧ y.2.2 &&& I.provers.val = y.2.2)
    ?_ ?_ (by rintro _ _ ⟨_, ⟨⟩, _⟩)
  swap
  · rintro ⟨C1, b2, V⟩ y ⟨_, ⟨⟩, q1, q2, q3, q4⟩
    refine .demand fun d => ?_
    rw [← q3] at q4
    rw [← k1, ← q3]
    exact judged_spec q1 (by omega) th he f5 b2 q2 (join_lt.2 ⟨k1 ▸ join_lt.2 ⟨f2, blame_lt _ _ fun j => rising_lt h.inv.asked⟩, by simpa [Blamed.any]⟩) V q4
  refine .fold _ _ _ (fun k (r : Coordinator × Blame × U32) x => ∃ y, x = .ok y ∧ St g t B R (a + k) none r.1 y.1 [] ∧ y.1.choice = O.choice ∧
    blamed r.2.1 = (blamed b1).join ⟨y.2.1, 0⟩ ∧ r.2.2.val = y.2.2 ∧ y.2.2 &&& I.provers.val = y.2.2) _ _ _ (by simp)
    ⟨_, rfl, h, rfl, by simp [Blamed.join], rfl, by simp⟩ ?_ (by rintro _ _ _ _ _ _ _ ⟨_, ⟨⟩, _⟩) ?_
  swap
  · rintro it it' ⟨C1, b2, V⟩ _ e' ⟨y, rfl, q1, -, q⟩
    simp only [coordinator.trial.Coordinator.answered_loop1.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, y, rfl, q1.mono (by simpa), q⟩
  rintro i it it' ⟨C1, b2, V⟩ ⟨N, U, U'⟩ hi e' ⟨_, ⟨⟩, q1, q2, q3, q4, q5⟩
  simp only [coordinator.trial.Coordinator.answered_loop1.body, e', bind_tc_ok, deciding]
  rw [List.length_reverse] at hi
  dsimp only at q1 q2 q3 q4 q5
  obtain ⟨i1, e1, h1⟩ := spec_imp_exists (show (l.len - 1#usize : Result Usize) ⦃ x => x.val = l.val.length - 1 ⦄ by step*)
  obtain ⟨i2, e2, h2⟩ := spec_imp_exists (show (i1 - i : Result Usize) ⦃ x => x.val = l.val.length - 1 - i.val ⦄ by step as ⟨x, hx, _⟩ <;> omega)
  simp only [uncurry_apply_pair, e1, e2, bind_tc_ok]
  refine .step (alloc.vec.Vec.index_usize_spec l i2 (by simp; omega)) fun x hx => .step (alloc.vec.Vec.index_usize_spec v i2 (by simp; omega)) fun w hw => ?_
  have ex : l.val.reverse[i.val]'(by simpa) = x := by rw [List.getElem_reverse, hx]; congr 1; omega
  have ew := map_at k2 i2.val (by omega)
  rw [← hw, List.getElem_map, ← hx] at ew
  have mx : x ∈ l.val := hx ▸ List.getElem_mem _
  have mj := mem_rising.1 (sub.subset (List.mem_map_of_mem (f := fun x : Account => x.j.val) mx))
  rw [ex]
  refine .ask fun d ed => .pure ?_
  rw [show (rising O.asked).flatMap _ = w.val from ew.symm, toVec_self] at ed
  step with decide_spec q1 (by omega) I f3 x (acc x mx) mj.1 w.deref ed as ⟨y1, y2, C2, r1, r2, r3⟩
  simp only [Std.lift, bind_tc_ok, spec_ok]
  refine ⟨_, rfl, _, rfl, q2 ▸ r3, q2, ?_, by rw [UScalar.val_or, q4, r2], sub_iff.2 fun j c => ?_⟩
  · simp only [blamed, Blamed.join, Blamed.mk.injEq] at q3 ⊢
    simp [q3.1, q3.2, r1, Nat.lor_assoc]
  · rw [Nat.testBit_or, Bool.or_eq_true] at c
    refine c.elim (sub_iff.1 q5 j) fun c => ?_
    split at c
    · rw [Nat.testBit_two_pow, decide_eq_true_iff] at c; exact c ▸ mj.2
    · simp at c
theorem try_on_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 48) (x : coordinator.trial.Trial) {w} (hw : IsWork (.Trial x) w)
    (fit : FitWork g t O.asked False w) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Turns' g t B R (coordinator.trial.Coordinator.try_on C x got) (O.go g t B R w (gotIn got.val)) := by
  obtain ⟨I, l, b, th⟩ := x
  cases w <;> simp only [IsWork, Prod.mk.injEq] at hw
  obtain ⟨⟨rfl, rfl, rfl⟩, he⟩ := hw
  rcases l with _ | l
  · rename_i e
    exact proved_spec h (by omega) I ⟨fit.2.1, fit.2.2.2.1⟩ th he (by have := fit.2.2.2.2.2; cases e <;> exact this) got hg
  · exact answered_spec h ha I l b th he fit got hg

end Refine.FrazilRobust.Proof.Bureau
