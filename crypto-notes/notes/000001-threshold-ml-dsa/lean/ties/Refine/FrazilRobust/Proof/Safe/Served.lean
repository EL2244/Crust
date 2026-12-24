import Refine.FrazilRobust.Proof.Safe.Served.Office
import Refine.FrazilRobust.Proof.Coordinator
/-! # A coordinator returns in all states that calls reach -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngineFirm (Board IsRoster)
open frazil_robust.coordinator (Coordinator)
variable {g : Group} {t : Terms} {B : Board} {C : Coordinator} {O N : Office}

/-! ## The answers of a round -/
theorem split_le : ∀ {n b l}, splitUp n b = some l → ∀ x ∈ l, x.length ≤ b.length
  | 0, _, _, h => by rw [splitUp] at h; split at h <;> cases h; nofun
  | 1, _, _, h => by cases h; simp
  | n + 2, b, _, h => by
    simp only [splitUp, nextPart, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨_, ⟨-, ⟨⟩⟩, l, e, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨by simp, fun x m => (split_le e x m).trans (by simp)⟩
theorem parts_lt {l : List Reply} {k} (h : ∀ a ∈ l, a.2.2.length < k) (j) : ∀ x ∈ O.partsFrom l j, ∀ b ∈ x, b.length < k := by
  intro x m b mb
  obtain ⟨a, e, rfl⟩ := Option.mem_map.1 m
  have := h a (List.mem_of_find?_eq_some e)
  cases c : Option.filter _ (splitUp O.counted[j]! a.2.2) <;> rw [c] at mb
  · rw [List.mem_singleton.1 mb]; exact this.trans_le' (Nat.zero_le _)
  · exact (split_le (Option.filter_eq_some_iff.1 c).1 b mb).trans_lt this
theorem gathered {l : List Reply} (h : ∀ a ∈ l, a.2.2.length < 2 ^ 40) : let x := O.gather g l
    (x.2.length = g.profile.n.val ∧ ∀ a, some a ∈ x.2 → a.length < 2 ^ 40) ∧ x.1.batches = O.batches := by
  have one (f : List Bytes → Bytes) (hf : ∀ x, f x = [] ∨ f x ∈ x) (a) (m : some a ∈ (List.range g.profile.n.val).map fun j =>
      if O.asked.testBit j then (O.partsFrom l j).map f else none) : a.length < 2 ^ 40 := by
    obtain ⟨j, -, e⟩ := List.mem_map.1 m
    obtain ⟨x, c, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e).2
    exact (hf x).elim (fun z => by simp [z]) (parts_lt h j x c _)
  unfold Office.gather
  cases O.beside
  · exact ⟨⟨by simp, one _ fun x => by rcases x.eq_nil_or_concat' with rfl | ⟨_, _, rfl⟩ <;> simp [default]⟩, rfl⟩
  · exact ⟨⟨by simp, one _ fun x => by cases x <;> simp [default]⟩, rfl⟩

variable [X : Ext] {aes : Cipher} (out : Outside aes)
include out
/-- **A round returns,** and the job after it is live. -/
theorem round_runs {R} (hR : IsRoster R B) (fit : FitOffice g t B O) (live : LiveWork g O.work) (apart : O.Unclashed) {l : Slice coordinator.Answer}
    (fair : (Call.round l).Fair) : ∃ x, (rounds g t B R (l.val.map replyIn)).run O = .ok x ∧ LiveWork g x.2.work := by
  obtain ⟨⟨len, small⟩, same⟩ := gathered (g := g) (O := O) (l := l.val.map replyIn) (List.forall_mem_map.2 fun a m => by
    have := (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem m)).trans_lt (fair l rfl)
    simp only [replyIn, bytes, List.length_map]; omega)
  rw [rounds, acts_bind, acts_get, bind_tc_ok]
  dsimp only
  rw [acts_bind, inside_run, run_test, thenMap, map_eq_pure_bind, bind_tc_ok, pure_bind, need]
  split_ifs with c
  swap; · exact ⟨_, rfl, live⟩
  obtain ⟨r, e, k⟩ := go_ends (O := { (O.gather g (l.val.map replyIn)).1 with work := .none }) out fit.fixed.1 fit.fixed.2.1 rfl fit.fixed.2.2.1 hR
    (fit.work.1.resolve_right fun z => c z.2) live (fun o V z => (fit.work.2.2.2.2 o V z).2) (fun w z => same ▸ apart w z) len small
  dsimp only
  rw [acts_bind, inside_run, e, thenMap, map_eq_pure_bind, bind_tc_ok, pure_bind]
  rcases r with _ | y
  · exact ⟨_, rfl, live⟩
  dsimp only
  split
  all_goals rw [acts_bind, becomes_run, bind_tc_ok]
  exacts [⟨_, rfl, trivial⟩, ⟨_, rfl, k y rfl⟩]

omit out X in
/-- Two readings of one coordinator have the same counts and the same batch in work. -/
theorem same_room (h : IsOffice g t B C O) (k : IsOffice g t B C N) (room : Room O) (apart : O.Unclashed) : Room N ∧ N.Unclashed := by
  have e : N = { O with work := N.work, beside := N.beside } := by rw [k.rest, h.rest]
  refine ⟨by rw [e]; exact room, fun w z => ?_⟩
  have a := h.work.1
  have b := k.work.1
  rw [z] at b
  rw [e]
  refine apart w ?_
  generalize O.work = v at a
  rcases hj : C.job with _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ | _ | _ <;> rw [hj] at a b <;> try exact b.elim
  cases v <;> first | exact a.elim | exact congrArg _ (a.symm.trans b)
omit out X in
theorem then_eq {α β : Type} {x : Result α} {f : α → β} {P y} (h : x ⦃ P ⦄) (e : thenMap x f = .ok y) : ∃ a, P a ∧ y = f a := by
  obtain ⟨a, u, rfl⟩ := thenMap_ok e
  obtain ⟨b, v, k⟩ := spec_imp_exists h
  exact ⟨a, ok_inj (v.symm.trans u) ▸ k, rfl⟩
omit out in
/-- The state fits, and its job is live. -/
def Lively (g : Group) (t : Terms) (B : Board) (C : Coordinator) : Prop := ∃ O, IsOffice g t B C O ∧ FitOffice g t B O ∧ LiveWork g O.work
omit out in
theorem turned {x r C'} (h : Lively g t B C) (k : Turned' g t B C x r C') (q : ∀ y, x = .ok y → Quiet y.1.work) : Lively g t B C' := by
  rcases r with _ | _ <;> rcases x with _ | y <;> try exact k.elim
  exacts [⟨_, k.2.1, k.2.2.1, (q y rfl).live⟩, k.2 ▸ h]
omit out X in
theorem resume_quiet {y} (e : O.resume g = .ok y) : Quiet y.1.work := by
  unfold Office.resume need at e
  split at e <;> cases e
  exact next_quiet
theorem lively (h : FrazilRobust.Served g t B C) : Lively g t B C := by
  induction h with
  | @new H s fresh C hg ht few eB e =>
    obtain ⟨r, u, k⟩ := spec_imp_exists (newOffice_holds aes out.1 g t H s fresh few ht { hg with row := trivial })
    obtain rfl := ok_inj (u.symm.trans e)
    split at k
    · obtain ⟨_, ⟨⟩, a, b⟩ := k
      subst eB
      exact ⟨_, a, b, trivial⟩
    · cases k
  | @call C x C' _ _ is room apart fair e ih =>
    obtain ⟨O, a, fit, live⟩ := id ih
    obtain ⟨room, apart⟩ := same_room is a room apart
    have S := officeStarts_holds aes out.1 g t B C O a fit room
    have T := tells_holds aes out.1 g t B C O a fit room
    have kept {C' N} (k : Holds' g t B C C' N) (z : N.work = O.work) : Lively g t B C' := ⟨N, k.1, k.2.1, z ▸ live⟩
    cases x with
    | round l =>
      obtain ⟨x, u, k⟩ := round_runs out a.fixed.2.2.1 fit live apart fair
      obtain ⟨y, q, rfl⟩ := then_eq (rounds_holds aes out.1 g t B C O l a fit room (fair l rfl) x u) e
      exact ⟨_, q.2.1, q.2.2.1, k⟩
    | prepare n short =>
      obtain ⟨y, q, rfl⟩ := then_eq (S.1 n short).2 e
      refine turned ih q fun y z => ?_
      unfold Office.prepare at z
      cases c : O.order g n.val short <;> rw [c] at z <;> cases z
      trivial
    | «begin» ctx M =>
      obtain ⟨y, q, rfl⟩ := then_eq (S.2.2.1 ctx M) e
      refine turned ih q fun y z => ?_
      unfold need at z
      split at z
      exacts [resume_quiet z, nomatch z]
    | resume => obtain ⟨y, q, rfl⟩ := then_eq S.2.1 e; exact turned ih q fun _ => resume_quiet
    | rest => obtain ⟨y, q, rfl⟩ := then_eq S.2.2.2 e; exact kept q.2 rest_work
    | reschedule s =>
      obtain ⟨⟨_, _⟩, q, rfl⟩ := then_eq (T.1 s) e
      dsimp only [uncurry'] at q
      split at q
      exacts [kept q.2 rfl, q.2 ▸ ih]
    | choose c =>
      obtain ⟨⟨_, _⟩, q, rfl⟩ := then_eq (T.2.1 c) e
      dsimp only [uncurry'] at q
      split at q
      exacts [kept q.2 rfl, q.2 ▸ ih]
    | «name» b =>
      obtain ⟨v, c⟩ := Option.isSome_iff_exists.1 (named_some out.2.2.1 g t B (bytes b.val))
      obtain ⟨⟨_, _⟩, q, rfl⟩ := then_eq (T.2.2.1 b v c) e
      dsimp only [uncurry'] at q
      split at q
      · exact q.2 ▸ ih
      cases v
      exacts [q.2 ▸ ih, kept q.1 (settle_work _)]
    | relink j =>
      obtain ⟨⟨_, _⟩, q, rfl⟩ := then_eq (T.2.2.2.2.2.2.2.2.2.2.2 j) e
      dsimp only [uncurry'] at q
      split at q
      · exact q.2 ▸ ih
      split at q
      exacts [kept q.2 (settle_work _), q.2 ▸ ih]
    | discard =>
      obtain ⟨y, u, q⟩ := spec_imp_exists T.2.2.2.1
      exact ok_inj (u.symm.trans e) ▸ ⟨_, q.1, q.2.1, trivial⟩
    | certificates => obtain ⟨y, q, rfl⟩ := then_eq T.2.2.2.2.1 e; exact kept q.2 rfl
omit out in
theorem coordinatorRuns : CoordinatorRuns := fun _ out g t B _ h =>
  let ⟨O, a, fit, live⟩ := lively out h
  ⟨O, a, fit, named_some out.2.2.1 g t B, fun _ apart _ fair => (round_runs out a.fixed.2.2.1 fit live apart fair).imp fun _ => And.left⟩

end Refine.FrazilRobust.Proof.Served
