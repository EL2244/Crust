import Refine.FrazilRobust.Proof.Coordinator.Gather
import Refine.FrazilRobust.Proof.Coordinator.Pair
import Refine.FrazilRobust.Proof.Coordinator.Sketched
import Refine.FrazilRobust.Proof.Coordinator.Follow
/-! # A round -/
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
theorem flat_le {α : Type} (f : α → ℕ) {L : List (List α)} {l} (m : l ∈ L) : l.length ≤ (L.flatten.map (f · + 1)).sum ∧ ∀ x ∈ l, f x < (L.flatten.map (f · + 1)).sum := by
  have k := ((List.sublist_flatten_of_mem m).map (f · + 1)).sum_le_sum (by simp)
  refine ⟨le_trans ?_ k, fun x hx => lt_of_lt_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (f · + 1)) hx)) k⟩
  simpa using List.length_le_sum_of_one_le (l.map (f · + 1)) (by simp)
omit X in
theorem tags_le {n H} (h : FitCourse g c n H) : (tags c).length ≤ 33 := by have := h.sizes; simp [tags]; omega
omit X in
/-- A state that fits and has room meets the invariant, less its job. -/
theorem fit_inv (h : FitOffice g t B O) (k : Room O) : Inv g t B 0 O.beside { O with work := .none } (listedIn O.work) ∧
    ∀ l ∈ O.owed ++ O.riding ++ O.again, l.length < 2 ^ 40 := by
  obtain ⟨k1, k2⟩ := k
  have n := h.holders
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.mem_append, or_imp, forall_and] at n k1
  have short : ∀ l ∈ O.owed ++ O.riding ++ O.again, l.length < 2 ^ 40 ∧ ∀ x ∈ l, x.1 < 128 ∧ x.2.length < 2 ^ 44 := fun l m =>
    ⟨by have := (flat_le (·.2.length) m).1; omega, fun x hx => ⟨h.parts.1 l m x hx, by have := (flat_le (·.2.length) m).2 x hx; omega⟩⟩
  have light : ∀ L, L ⊆ O.owed ++ O.riding ++ O.again → Light 0 L := fun L s l m => ⟨by have := (short l (s m)).1; omega, (short l (s m)).2⟩
  have l1 : (aside O.beside).length ≤ 33 := by
    rcases e : O.beside with _ | x
    exacts [by simp [aside], tags_le (h.work.2.1 x e).1.1]
  have l2 : (listedIn O.work).length ≤ 33 := by
    have w := h.work.1
    cases e : O.work <;> simp only [listedIn, List.length_nil, Nat.zero_le]
    rw [e] at w
    exact tags_le (w.resolve_right (by simp)).1.1
  have dk : O.docket.length ≤ _ ∧ _ := flat_le (fun x : Exhibit => x.body.val.length + x.head.val.length) (List.mem_singleton_self O.docket)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at dk
  refine ⟨⟨h.fixed, n, ⟨(or_lt_iff.1 h.queue.1).1, h.queue.2.1, h.queue.2.2.1, k1.2⟩, h.queue.2.2.2.2, (or_lt_iff.1 h.queue.1).2, light _ (by simp [List.subset_def]; tauto),
    light _ (by simp [List.subset_def]; tauto), light _ (by simp [List.subset_def]; tauto), h.stock.1, (stock_iff O).2 ⟨h.stock.2, h.items⟩, ?_, rfl,
    ⟨rfl, h.work.2.1⟩, ⟨by show O.docket.length < _; omega, fun x m => ⟨h.work.2.2.1 x m, by have := dk.2 x m; omega⟩⟩, h.work.2.2.2.1,
    by dsimp only; omega, ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega, h.queue.2.2.2.1, k1.1.2⟩⟩,
    fun l m => (short l m).1⟩
  have := loose_length h.stock.1
  simp only [List.length_append, loose] at this ⊢
  omega
theorem go_spec {w} (h : St g t B R a β C O (listedIn w)) (ha : a < 2 ^ 47) (few : O.batches.length + O.free.flatten.length < 2 ^ 40)
    (hβ : ∀ x ∈ β, FitGot g x.2) (job : Job) (hw : IsWork job w) (fit : FitWork g t O.asked β.isSome w) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Turns' g t B R (Coordinator.go C job got) (O.go g t B R w (gotIn got.val)) := by
  have none' : ¬ β.isSome → β = none := by simp
  unfold Coordinator.go
  rcases job with _ | ⟨o, U⟩ | y | r | ⟨r, z | b | q | ⟨q, ⟨j, l⟩, n, s⟩ | ⟨q, n, s, b⟩⟩ | x | x <;> cases w <;> try exact hw.elim
  · obtain rfl := none' fit
    exact Turns'.pure ((spec_ok _).2 ⟨rfl, h.is, h.roster, h.inv.fit (.inl rfl)⟩)
  · obtain rfl := none' fit.2
    obtain ⟨rfl, rfl⟩ := hw
    exact request_spec h (by omega) o U (fit.1 ▸ h.inv.asked) got hg
  · obtain rfl := none' fit.2.2
    obtain rfl := hw
    exact watched_spec h (by omega) few y (by simpa using fit) got hg
  · obtain rfl := none' fit.2.2.2
    exact Turns'.rich fun z e => step_spec h (by omega) hw fit.1 fit.2.2.1 got hg e
  · exact summed_spec h (by omega) hβ hw.1 z hw.2 fit got hg
  · obtain rfl := none' fit.2.2.2
    obtain ⟨hr, rfl⟩ := hw
    exact Turns'.pure (placed_spec h (by omega) hr b (by simpa using fit) got hg)
  · obtain rfl := none' fit.2.2
    obtain ⟨hr, rfl⟩ := hw
    exact sketched_spec h (by omega) hr q (by simpa using fit) got hg
  · obtain rfl := none' fit.2.2.2.2.2.2.2
    obtain ⟨hr, e⟩ := hw
    simp only [pairIn, Prod.mk.injEq] at e
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, e⟩ := e
    exact Turns'.pure (signs_spec h (by omega) hr q j l n s e (by simpa using fit) got hg)
  · obtain rfl := none' fit.2.2.2.2.1
    obtain ⟨hr, e⟩ := hw
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    have := paired_spec h (by omega) hr q n s.deref b (by simpa [deref_val] using fit) got hg
    rwa [deref_val] at this
  · obtain rfl := none' fit.1
    exact try_on_spec h (by omega) x hw (by simpa using fit) got hg
  · obtain rfl := none' fit.2
    obtain rfl := hw
    exact sealed_spec h (by omega) x fit.1 got hg
omit X in
/-- A stop drops the job. -/
theorem fit_drop (h : FitOffice g t B O) (k : O.broken) : FitOffice g t B { O with work := .none } := by
  have s := (stock_iff { O with work := .none }).1 (((stock_iff O).2 ⟨h.stock.2, h.items⟩).drop
    ((List.Sublist.refl _).append ((List.Sublist.refl _).append (List.nil_sublist _))) (by simpa using k))
  exact { h with parts := ⟨h.parts.1, by simp⟩, stock := ⟨h.stock.1, s.1⟩, items := s.2, work := ⟨.inr ⟨k, rfl⟩, h.work.2.1, h.work.2.2.1, h.work.2.2.2.1, nofun⟩ }
omit X in
theorem job_none (h : IsWork C.job O.work) : C.job = .None ↔ O.work = .none :=
  ⟨fun e => by rw [e] at h; revert h; cases O.work <;> simp [IsWork], fun e => idle_job (e ▸ h)⟩
theorem round_spec : Rounds := fun aes hs g t B C O l h fit room hl => by
  have G : Ground g t := ⟨⟨aes, hs⟩, fit.fixed.1, fit.fixed.2.1, fit.fixed.2.2.1⟩
  rw [does_iff]
  unfold Coordinator.round rounds
  refine Follows.get (Follows.step (P := fun x => x.1 = C.job ∧ (x.2 = true ↔ O.work = .none)) ?_ ?_)
  · rw [← job_none h.work.1]; split <;> simp [*]
  rintro ⟨_, b⟩ ⟨rfl, hb⟩
  simp only [uncurry_apply_pair]
  refine Follows.test (fun busy => ?_) fun c => ?_
  swap; · rw [if_pos (hb.2 (not_not.1 c))]; exact (spec_ok _).2 ⟨rfl, h, fit, rfl⟩
  rw [if_neg (mt hb.1 busy)]
  obtain ⟨inv, short⟩ := fit_inv fit room
  have few : ∀ j : ℕ, O.riding[j]!.length + O.owed[j]!.length < 2 ^ 41 := fun j => by
    have get : ∀ L : List (List Part), (∀ l ∈ L, l.length < 2 ^ 40) → L[j]!.length < 2 ^ 40 := fun L k => by
      by_cases c : j < L.length
      exacts [getElem!_pos L j c ▸ k _ (List.getElem_mem c), by rw [getElem!_neg L j c]; show 0 < _; omega]
    have := get O.riding fun l m => short l (by simp [m]); have := get O.owed fun l m => short l (by simp [m])
    omega
  refine Follows.step (gather_spec G h fit busy (fun j => (few j).trans (by omega)) l fun x m => ?_) ?_
  · have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun x : coordinator.Answer => x.bytes.val.length + 1) m); omega
  rintro ⟨got, C1⟩ ⟨e1, e2, e3, e4, e5, e6⟩
  obtain ⟨N, y, eN⟩ : ∃ N y, O.gather g (l.val.map replyIn) = (N, y) := ⟨_, _, rfl⟩
  have frame : N = { O with owed := N.owed, riding := N.riding, beside := N.beside } ∧ aside N.beside = aside O.beside ∧
      (∀ x ∈ N.beside, ∃ z ∈ O.beside, z.1 = x.1) ∧ N.beside.isSome = O.beside.isSome ∧ Light 0 N.owed ∧ Light 0 N.riding ∧
      N.owed.length = O.owed.length ∧ N.riding.length = O.riding.length := by
    have a1 : Light 0 (O.owed.mapIdx fun j x => if O.asked.testBit j ∧ O.partsFrom (l.val.map replyIn) j = none then O.riding[j]! ++ x else x) := fun x m => by
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 m
      have := inv.owed _ (List.getElem_mem hj)
      split
      · exact ⟨by have := few j; rw [getElem!_pos O.owed j hj] at this; rw [List.length_append]; omega, fun p m => (List.mem_append.1 m).elim ((inv.riding.get j).2 p) (this.2 p)⟩
      · exact this
    have a2 : Light 0 (O.riding.mapIdx fun j x => if O.asked.testBit j ∧ O.partsFrom (l.val.map replyIn) j = none then [] else x) := fun x m => by
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 m
      split
      exacts [⟨by simp, nofun⟩, inv.riding _ (List.getElem_mem hj)]
    unfold Office.gather at eN
    rcases e : O.beside with _ | z <;> simp only [e, Prod.mk.injEq] at eN <;> rw [← eN.1]
    exacts [⟨by simp [e], by simp [e], by simp [e], by simp [e], a1, a2, by simp, by simp⟩, ⟨rfl, rfl, by simp, rfl, a1, a2, by simp, by simp⟩]
  rw [eN] at e1 e2 e3 e4 ⊢
  dsimp only at e1 e2 e3 e4 e5 e6 ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := frame
  have st : St g t B C.roster 0 N.beside { C1 with job := .None } { N with work := .none } (listedIn O.work) := by
    refine ⟨G.sound, e4.move { e4.fields with } rfl ⟨trivial, e4.work.2⟩, e5, ?_⟩
    rw [f1]
    exact { inv with
      holders := ⟨inv.holders.1, f7 ▸ inv.holders.2.1, inv.holders.2.2.1, f8 ▸ inv.holders.2.2.2.1, inv.holders.2.2.2.2⟩
      owed := f5, riding := f6, stock := f2 ▸ inv.stock, few := f2 ▸ inv.few
      beside := ⟨rfl, fun x m => by obtain ⟨z, m, e⟩ := f3 x m; exact e ▸ inv.beside.2 z m⟩ }
  have go := go_spec st (by omega) (by have := room.2; rw [f1]; dsimp only; omega) e3 C1.job (e6 ▸ h.work.1)
    (by rw [f4, f1]; exact fit.work.1.resolve_right fun c => busy c.2) got (e1 ▸ e2)
  rw [e1] at go
  simp only [core.mem.replace, uncurry_apply_pair]
  refine Follows.inside (fun z e => Follows.step (go _ e) ?_) fun z e => ?_
  swap; · obtain ⟨_, -, _, ⟨⟩, -⟩ := spec_imp_exists (go _ e)
  rintro ⟨u, C2⟩ ⟨_, ⟨⟩, g1, g2, g3, g4⟩
  have eb : C2.broken = z.1.broken := g2.fields.broken
  have ok' : Follows (ok (core.result.Result.Ok u, C2)) (fun y r => Matches (said · = ·) y.1 r.1 ∧ Holds' g t B C y.2 r.2)
      (do becomes z.1; pure z.2) O := Follows.becomes (Follows.pure ((spec_ok _).2 ⟨g1, g2, g4, g3⟩))
  simp only [uncurry_apply_pair]
  split
  swap; · rw [if_neg fun c => ‹¬ _› (eb.trans c.1)]; exact ok'
  have bz : z.1.broken := eb ▸ ‹_›
  have no : (∀ σ n, u ≠ .Signed σ n) → Follows (ok (core.result.Result.Err Abort.Test, { C2 with job := .None }))
      (fun y r => Matches (said · = ·) y.1 r.1 ∧ Holds' g t B C y.2 r.2)
      (if z.1.broken ∧ ¬ ∃ σ n u, z.2 = .signed σ n u then do becomes { z.1 with work := .none }; throw .Test else do becomes z.1; pure z.2) O := fun c => by
    rw [if_pos ⟨bz, by rw [← g1]; revert c; cases u <;> simp [said]⟩]
    exact Follows.becomes (Follows.throw ((spec_ok _).2 ⟨rfl, g2.move { g2.fields with } rfl ⟨trivial, g2.work.2⟩, fit_drop g4 bz, g3⟩))
  cases u <;> simp only [bind_tc_ok, if_true, if_false, Bool.false_eq_true]
  exacts [no nofun, no nofun, by rw [if_neg fun c => c.2 ⟨_, _, _, g1.symm⟩]; exact ok', no nofun]

end Refine.FrazilRobust.Proof.Bureau
