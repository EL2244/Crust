import Refine.FrazilRobust.Proof.Coordinator.Next
/-! # Parts that go ahead, and the call for accounts -/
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
/-- What accounts of the provers U end. -/
def FitEnding (g : Group) (U : ℕ) : Ending → Prop
  | .batch s last => IsSource g s ∧ last.length = 64
  | .lanes c z => HasPassed g c ∧ FitSumming g z U ∧ U &&& c.tale.signers = U ∧ ∀ j ∈ rising U, z.sums[j]!.length = lanes g.profile ∧ ¬ c.torn.testBit j
  | .dispute c => Ended g c
omit X in
theorem owe_one (O : Office) {j} (h : j < O.owed.length) (k : ℕ) (b : Bytes) :
    O.owe (2 ^ j) k b = { O with owed := O.owed.set j (O.owed[j] ++ [(k, b)]) } := by
  unfold Office.owe
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_mapIdx, List.getElem_set, Nat.testBit_two_pow]
  by_cases c : j = i
  · subst c; simp
  · simp [c]
theorem owe_each_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (all : Slice Usize) {U} (hU : U < 2 ^ g.profile.n.val) (e : nats all.val = rising U)
    (kind : U8) (hk : kind.val < 128) (l : Strings) (hl : Bodies U l) : coordinator.trial.Coordinator.owe_each C all kind l.deref ⦃ C' =>
      St g t B R (a + 32) β C' ((rising U).zipIdx.foldl (fun N x => N.owe (2 ^ x.1) kind.val (Office.bodyFor (owned l.val) x.2)) O) E ⦄ := by
  unfold coordinator.trial.Coordinator.owe_each coordinator.trial.Coordinator.owe_each_loop
  have M := h.ground.max
  have n : all.val.length = card U := by simpa [card] using congrArg List.length e
  have := rising_le U
  refine over_loop (rising U).zipIdx _ (fun k C' => St g t B R (a + k.length) β C'
    (k.foldl (fun N x => N.owe (2 ^ x.1) kind.val (Office.bodyFor (owned l.val) x.2)) O) E) _ _ _ (by simpa [card] using n) h ?_ ?_
  · intro i it it' C1 hi e' k
    simp only [coordinator.trial.Coordinator.owe_each_loop.body, e', bind_tc_ok]
    have hi' : i.val < all.val.length := by simpa [n, card] using hi
    obtain ⟨_, m1, m2, -⟩ := member_at e hU i.val hi'
    rw [List.foldl_append, List.length_append]
    generalize List.foldl _ O (List.take _ _) = N at k ⊢
    have lo : C1.owed.val.length = N.owed.length := by simp [← k.fields.owed]
    have := k.inv.holders.2.1
    step as ⟨j, hj⟩
    rw [← hj] at m1 m2
    step as ⟨v, back, hv, hb⟩
    step with body_for_spec l.deref i (by rw [deref_val]; have := hl.1; omega) as ⟨b, eb, mb⟩
    rw [deref_val] at eb mb
    have ev : partsIn v.val = N.owed[j.val] := hv ▸ map_at (f := fun x : alloc.vec.Vec (U8 × alloc.vec.Vec U8) => partsIn x.val) k.fields.owed _ _
    have old := k.inv.owed _ (List.getElem_mem (show j.val < _ by omega))
    have lv : v.val.length = N.owed[j.val].length := by simp [← ev, partsIn]
    rw [List.length_take, List.length_zipIdx] at old k
    step with alloc.vec.Vec.push_spec v _ (by omega) as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    simp only [List.foldl_cons, List.foldl_nil, List.getElem_zipIdx, zero_add, ← m1, ← eb]
    rw [owe_one N (by omega), List.length_take, List.length_zipIdx]
    refine k.owing _ (by rw [← ev, ← k.fields.owed]; simp [hb, partsOf, hw, partsIn]) (by simpa) (fun x m => ?_) (by simp)
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact (k.inv.owed.mono (by simp)) x m
    · refine ⟨by simp; omega, fun y my => (List.mem_append.1 my).elim (old.2 y) fun c => ?_⟩
      have := List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun s : alloc.vec.Vec U8 => bytes s.val) mb) |>.length_le
      have := hl.2
      rw [List.mem_singleton.1 c]
      exact ⟨hk, by simp only [owned] at *; omega⟩
  · intro it it' C1 e' k
    simp only [coordinator.trial.Coordinator.owe_each_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k.mono (by simpa)⟩
theorem before_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (U : U32) (hU : U.val < 2 ^ g.profile.n.val) (l : Slice (U8 × Strings))
    (hl : Leads U.val l.val) : coordinator.trial.Coordinator.before C U l ⦃ C' => St g t B R (a + 32) β C' (O.ahead U.val l.val) E ⦄ := by
  unfold coordinator.trial.Coordinator.before coordinator.trial.Coordinator.before_loop Office.ahead
  step with members_spec U as ⟨all, e⟩
  refine over_loop l.val _ (fun k C' => St g t B R (a + 32 * k.length) β C' (O.ahead U.val k) E) _ _ _ (by simp) h ?_ ?_
  · intro i it it' C1 hi e' k
    simp only [coordinator.trial.Coordinator.before_loop.body, e', bind_tc_ok]
    have := hl.1
    have z : i.val = 0 := by omega
    obtain ⟨x, hx⟩ : ∃ x, x = l.val[i.val] := ⟨_, rfl⟩
    have m := hl.2 x (hx ▸ List.getElem_mem _)
    rw [← hx]
    rw [z] at k ⊢
    step as ⟨x1, x2, e1⟩
    step as ⟨x3, x4, e2⟩
    obtain ⟨rfl, rfl⟩ : x1 = x.1 ∧ x4 = x.2 := ⟨by rw [hx, ← e1], by rw [hx, ← e2]⟩
    refine spec_bind (owe_each_spec k (by simpa) all.deref hU (by rw [deref_val, e]) x.1 m.1 x.2 m.2) fun C2 k' => (spec_ok _).2 ⟨_, rfl, k'⟩
  · intro it it' C1 e' k
    simp only [coordinator.trial.Coordinator.before_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k.mono (by have := hl.1; omega)⟩
omit X in
theorem ahead_choice (O : Office) (U l) : (O.ahead U l).choice = O.choice := by
  unfold Office.ahead
  induction l generalizing O with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    induction (rising U).zipIdx generalizing O with
    | nil => rfl
    | cons y k ih => rw [List.foldl_cons, ih]; rfl
omit X in
theorem owned_one (v : alloc.vec.Vec U8) : owned (Array.make 1#usize [v]).to_slice.val = [bytes v.val] := by simp [owned]
theorem summon_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 56) (l : Slice (U8 × Strings)) (I : Inquiry) (hl : Leads I.provers.val l.val)
    (hI : I.provers.val < 2 ^ g.profile.n.val ∧ I.ask.val.length < 2 ^ 24 ∧ I.case.val.length + I.beside.val.length < 2 ^ 25)
    (th : coordinator.trial.Then) {e} (he : IsEnding th e) (fit : FitEnding g I.provers.val e) :
    coordinator.trial.Coordinator.summon C l I th ⦃ Gave g t B R (O.summon l.val I e) ⦄ := by
  unfold coordinator.trial.Coordinator.summon Office.summon
  rw [vec_clone, bind_tc_ok]
  step with before_spec h (by omega) I.provers hI.1 l hl as ⟨C1, k⟩
  step with default_spec as ⟨b, hb⟩
  simp only [Std.lift, bind_tc_ok]
  have := send_spec (w := .trial I none {} e) k (by omega) (.Trial ⟨I, none, b, th⟩) I.provers letter.ACCOUNT (Array.make 1#usize [I.ask]).to_slice
    ⟨by simp [hb], he⟩ ⟨by simp, hI.1, by simp, hI.2.2, by simp, by cases e <;> exact fit⟩ hI.1 (by simp [letter.ACCOUNT, Answered])
    (fills_one _ _ (by omega)).2
  simpa [letter.ACCOUNT, owned] using this

end Refine.FrazilRobust.Proof.Bureau
