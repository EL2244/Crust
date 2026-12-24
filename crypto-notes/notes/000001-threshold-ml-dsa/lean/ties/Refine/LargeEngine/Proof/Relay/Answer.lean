import Refine.LargeEngine.Proof.Relay.Heads
import Refine.LargeEngine.Proof.Relay.Deal
import Refine.LargeEngine.Proof.Relay.Places
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [W : Fact Words64]
/-- What the middle of a round gives. -/
def Read (r : relay.Relay) (d : Desk) (y : Except Abort (Table × Bits)) (o : core.result.Result Unit Abort) (r' : relay.Relay)
    (T p : Slice Text) (out : Text) : Prop := match y with
  | .ok y => o = .Ok () ∧ OnTable r' d T.val p.val y.1 (callsBefore d.plan (d.round + 1)) (2 ^ 40) ∧ r'.view = r.view ∧ HeldOk d.plan y.1.held ∧
      Wrote out y.2 ∧ y.2.length ≤ 2 ^ 33
  | .error e => o = .Err e ∧ r'.plan = r.plan ∧ r'.view = r.view

theorem read_spec (r : relay.Relay) (d : Desk) (T p : Slice Text) (out : Text) (z : Table) (hP : Formed d.plan) (h1 : 1 ≤ d.round)
    (h : OnTable r d T.val p.val z (callsBefore d.plan d.round) 0) (hz : if d.round = 1 then z.held = [] else HeldOk d.plan z.held)
    (ho : Wrote out []) : relay.Relay.read r (stage d.plan d.round) T p out ⦃ o r' T' p' out' =>
      Read r d (d.read (stage d.plan d.round) z) o r' T' p' out' ⦄ := by
  unfold relay.Relay.read Desk.read
  simp only [stageEq, bind_tc_ok, decide_eq_true_eq]
  by_cases c : stage d.plan d.round = .Deal
  · have one := stage_deal.1 c
    simp only [eq_true c, if_true]
    rw [if_pos one] at hz
    step with pools_spec r d T p z hP hz (by simpa [one, callsBefore] using h) as ⟨o, r1, T1, p1, e⟩
    unfold Phase at e
    split at e <;> rename_i ev <;> rw [ev]
    · obtain ⟨rfl, e1, e2, e3⟩ := e
      simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]
      step with chosen_spec r1 d T1 p1 _ hP e1 as ⟨o, r2, T2, p2, e⟩
      unfold Phase at e
      change Read r d (_ <$> (chosenAt d.plan).foldlM d.chosen _) _ _ _ _ _
      split at e <;> rename_i ev <;> rw [ev]
      · obtain ⟨rfl, e4, e5, e6⟩ := e
        exact ⟨rfl, e4.mono (by simp [one, callsBefore]) le_rfl, e5.trans e2, e6 ▸ e3, ho, by simp⟩
      · exact ⟨e.1, e.2.1.trans (e1.names.1.trans h.names.1.symm), e.2.2.trans e2⟩
    · obtain ⟨rfl, e⟩ := e
      simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]
      exact ⟨rfl, e⟩
  have two : 2 ≤ d.round := by have := mt stage_deal.2 c; omega
  rw [if_neg (by omega)] at hz
  by_cases f : stage d.plan d.round = .Places
  · simp only [eq_false c, eq_true f, if_true, if_false]
    step with places_spec r d T p z hP f two hz h as ⟨o, r1, T1, p1, e⟩
    unfold Phase at e
    split at e <;> rename_i ev <;> rw [ev]
    · obtain ⟨rfl, e1, e2, e3⟩ := e
      exact ⟨rfl, e1, e2, e3 ▸ hz, ho, by simp⟩
    · exact e
  · simp only [eq_false c, eq_false f, if_false]
    step with check_spec r d _ z T out hP h.names.1 h.held (fun _ => hz) ho h.texts.1 h.texts.2 as ⟨o, T1, out1, e⟩
    unfold Shows' at e
    split at e <;> rename_i ev <;> rw [ev]
    · obtain ⟨rfl, e1, e2, e3⟩ := e
      exact ⟨rfl, OnTable.mono { h with texts := e3 } (by rw [callsBefore_succ _ two]; omega) (by omega), rfl, hz, e1, e2⟩
    · exact ⟨e, rfl, rfl⟩

theorem blanks_spec (n : Usize) (v : alloc.vec.Vec Text) (hv : v.val = []) :
    relay.Relay.answer_loop0 ⟨0#usize, n⟩ v ⦃ r => AreWritten r.val (List.replicate n.val []) ⦄ := by
  have um := Calls.wide
  have := n.hBounds
  unfold relay.Relay.answer_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec Text) => AreWritten x.val (List.replicate i [])) _ _ _ _ (by simp) (hv ▸ .nil) ?_ ?_
  · intro j it it' x hj e h
    have : x.val.length = j.val := by simpa using h.length_eq
    simp only [relay.Relay.answer_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨t, et⟩
    step as ⟨x', ex⟩
    exact ⟨_, rfl, by rw [ex, List.replicate_succ']; exact List.rel_append h (.cons et .nil)⟩
  · intro it it' x e h
    simp only [relay.Relay.answer_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem notes_spec (n : Usize) (m : Slice (alloc.vec.Vec U8)) (v : alloc.vec.Vec U8) (hv : v.val.length ≤ 2 ^ 33) (hn : n.val ≤ m.val.length)
    (h8 : n.val ≤ 256) (hm : ∀ b ∈ m.val, b.val.length < 2 ^ 48) : relay.Relay.answer_loop1 ⟨0#usize, n⟩ m v ⦃ r =>
      bytes r.val = bytes v.val ++ (owned (m.val.take n.val)).flatten ∧ r.val.length < 2 ^ 58 ⦄ := by
  have um := Calls.wide
  unfold relay.Relay.answer_loop1
  refine index_loop _ (fun i (x : alloc.vec.Vec U8) => bytes x.val = bytes v.val ++ (owned (m.val.take i)).flatten ∧
    x.val.length ≤ 2 ^ 33 + i * 2 ^ 48) _ _ _ _ (by simp) ⟨by simp [owned], by simpa using hv⟩ ?_ ?_
  · intro j it it' x hj e ⟨h, h'⟩
    simp only [relay.Relay.answer_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ea⟩
    have := hm a (ea ▸ List.getElem_mem _)
    step with extend_spec x a.deref (by simp; omega) as ⟨x', ex⟩
    refine ⟨_, rfl, ?_, by simp [ex]; omega⟩
    rw [List.take_succ_eq_append_getElem (by omega), ← ea]
    simp [ex, h, owned]
  · intro it it' x e h
    simp only [relay.Relay.answer_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h.1, by omega⟩

theorem ends_spec (n : Usize) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (p : alloc.vec.Vec Text) (tail : alloc.vec.Vec U8) (L : List Bits)
    (hp : AreWritten p.val L) (hn : out.val.length = n.val) (hL : L.length = n.val) (ho : ∀ b ∈ out.val, b.val.length < 2 ^ 59)
    (hl : ∀ l ∈ L, l.length ≤ 2 ^ 50) (ht : tail.val.length < 2 ^ 58) : relay.Relay.answer_loop2 ⟨0#usize, n⟩ out p tail ⦃ r =>
      owned r.val = List.zipWith (fun a l => a ++ textBytes l ++ bytes tail.val) (owned out.val) L ⦄ := by
  have um := Calls.wide
  have lp := hp.length_eq
  unfold relay.Relay.answer_loop2
  refine index_loop _ (fun i (x : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec Text) => x.1.val.length = n.val ∧ x.2.val.length = n.val ∧
    ∀ j (hj : j < n.val), (i ≤ j → x.2.val[j]? = p.val[j]? ∧ x.1.val[j]? = out.val[j]?) ∧
      (j < i → (x.1.val[j]?.map (bytes ·.val)) = some (bytes (out.val[j]'(by omega)).val ++ textBytes (L[j]'(by omega)) ++ bytes tail.val)))
    _ _ _ _ (by simp) ⟨hn, lp.trans hL, fun j hj => ⟨fun _ => ⟨rfl, rfl⟩, by simp⟩⟩ ?_ ?_
  · rintro j it it' ⟨x, q⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨a1, a2⟩ := (h3 j.val hj).1 le_rfl
    rw [List.getElem?_eq_getElem (l := q.val) (by omega), List.getElem?_eq_getElem (l := p.val) (by omega), Option.some.injEq] at a1
    rw [List.getElem?_eq_getElem (l := x.val) (by omega), List.getElem?_eq_getElem (l := out.val) (by omega), Option.some.injEq] at a2
    simp only [relay.Relay.answer_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨t, back, et, eb⟩
    obtain ⟨d, ed, -⟩ := spec_imp_exists Calls.Text.default_spec
    simp only [core.mem.take, ed, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, back1, ev, eb1⟩
    have wt : Wrote t (L[j.val]'(by omega)) := by
      rw [et, a1, ← List.getD_eq_getElem _ [] (by omega)]; exact forall₂_at hp (by omega) _
    have := hl _ (List.getElem_mem (show j.val < L.length by omega))
    have := ho _ (List.getElem_mem (show j.val < out.val.length by omega))
    rw [← a2, ← ev] at this
    step with Calls.Text.end_spec t _ wt v (by omega) (by omega) as ⟨v1, e1⟩
    have : v1.val.length ≤ 2 ^ 60 := by have := congrArg List.length e1; simp at this; omega
    subst eb eb1
    step as ⟨v2, back2, ev2, eb2⟩
    obtain rfl : v2 = v1 := by simpa using ev2
    step with extend_spec v2 tail.deref (by simp; omega) as ⟨v3, e3⟩
    subst eb2
    refine ⟨_, rfl, by simp [h1], by simp [h2], fun k hk => ⟨fun c => ?_, fun c => ?_⟩⟩
    · simpa [List.getElem?_set_ne (show j.val ≠ k by omega)] using (h3 k hk).1 (by omega)
    · by_cases g : k = j.val
      · subst g; simp [h1, hj, e3, e1, ev, a2]
      · simpa [List.getElem?_set_ne (Ne.symm g)] using (h3 k hk).2 (by omega)
  · rintro it it' ⟨x, q⟩ e ⟨h1, h2, h3⟩
    simp only [relay.Relay.answer_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by dsimp only at h1; simp [owned]; omega) fun j a b => ?_⟩
    have hj : j < n.val := by simpa [owned, ← h1] using a
    have := (h3 j hj).2 hj
    rw [List.getElem?_eq_getElem (by omega)] at this
    simpa [owned] using this

end Refine.LargeEngine
