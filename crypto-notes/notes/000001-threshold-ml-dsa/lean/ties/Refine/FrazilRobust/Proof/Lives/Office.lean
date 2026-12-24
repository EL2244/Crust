import Refine.FrazilRobust.Proof.Safe.Served
import Refine.FrazilRobust.Proof.Verifies
/-! # The lists of a coordinator stay on the message in work -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Tasks
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open _root_.Refine.FrazilRobust.Proof.Served (lively same_room then_eq round_runs named_some)
open frazil.key (Group)
open seed_engine.keys (Terms)
open Common (Bytes)
open Refine.SeedEngineFirm (Board)
open frazil_robust.coordinator (Coordinator)
variable {g : Group} {t : Terms} {B : Board} {C : Coordinator} {O N : Office}

/-! ## Two readings of one coordinator -/
theorem same_mu {r c d} (h : IsCourse r c) (k : IsCourse r d) : c.mu = d.mu := by rw [h.2.2, k.2.2]
theorem same_lists {j v w} (h : IsWork j v) (k : IsWork j w) : (lists v).map (·.mu) = (lists w).map (·.mu) := by
  have one {r c d} (h : IsCourse r c) (k : IsCourse r d) : [c].map (·.mu) = [d].map (·.mu) := congrArg ([·]) (same_mu h k)
  rcases j with _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ | ⟨y⟩ | _ <;> cases v <;> (try exact h.elim) <;> cases w <;> (try exact k.elim) <;>
    first | rfl | exact one h k | exact one h.1 k.1 | skip
  obtain ⟨-, h⟩ := h
  obtain ⟨-, k⟩ := k
  rename_i e _ _ _ f
  generalize y.«then» = z at h k
  cases z <;> cases e <;> (try exact h.elim) <;> cases f <;> (try exact k.elim) <;> first | rfl | exact one h k | exact one h.1 k.1
theorem same_tasked (h : IsOffice g t B C O) (k : IsOffice g t B C N) (T : O.Tasked) : N.Tasked := by
  have e : N.task = O.task := by rw [k.rest, h.rest]
  obtain ⟨side, job⟩ := tasked_iff.1 T
  refine tasked_iff.2 ⟨fun x m => ?_, fun c m => ?_⟩
  · have a := h.work.2
    have b := k.work.2
    rw [Option.mem_def.1 m] at b
    generalize C.beside = z at a b
    generalize O.beside = y at a side
    cases b
    cases a with | some a => exact e.trans ((side _ rfl).trans (congrArg some (same_mu a.1 (And.left ‹_›))))
  · obtain ⟨d, u, v⟩ := List.mem_map.1 (same_lists h.work.1 k.work.1 ▸ List.mem_map_of_mem (f := Course.mu) m)
    exact e.trans (v ▸ job d u)

/-! ## The steps -/
theorem idle (F : FitOffice g t B O) (T : O.Tasked) : At g O.task O.beside O.named { O with work := .none } :=
  ⟨rfl, rfl, rfl, (tasked_iff.1 T).1, Nat.and_self _, le_of_add_le_left F.queue.2.2.2.2.2⟩
theorem resting (F : FitOffice g t B O) (T : O.Tasked) (e : O.work = .none) : At g O.task O.beside O.named O := (idle F T).same (by simp [seen, e])
theorem At.tasked {μ β m} (h : At g μ β m O) : O.Tasked := (h.idle (s := .empty) nofun).1
theorem rest_tasked (F : FitOffice g t B O) (T : O.Tasked) : (O.rest g).1.Tasked := by
  by_cases e : O.work = .none
  · exact (resting F T e).rest.tasked
  · rwa [Office.rest, if_pos e]
/-- A new message finds no list. -/
theorem begin_tasked (F : FitOffice g t B O) {μ y} (e : { O with task := μ }.resume g = .ok y) : y.1.Tasked := by
  unfold Office.resume need at e
  split at e <;> cases e
  rename_i c
  have free : O.work = .none := by_contra fun a => c.1 (.inr a)
  have alone : O.beside = none := by simpa [free, FitWork] using F.work.1.resolve_right fun a => c.1 (.inl a.1)
  exact (At.next (g := g) (μ := μ) (β := none) (m := O.named) (O := { O with task := μ, signing := true }) ⟨free, rfl, alone, nofun, Nat.and_self _, le_of_add_le_left F.queue.2.2.2.2.2⟩).1
/-- A round keeps the lists on the message, also if it stops. -/
theorem round_tasked [Ext] (F : FitOffice g t B O) (T : O.Tasked) {R l x} (e : (rounds g t B R l).run O = .ok x) : x.2.Tasked := by
  unfold rounds at e
  rw [acts_bind, acts_get, bind_tc_ok] at e
  obtain ⟨_, _, u, rfl⟩ | ⟨_, _, u, e⟩ := acts_ok e <;> obtain ⟨_, k, ⟨⟩⟩ := inside_ok u
  · exact T
  obtain ⟨busy, -⟩ | ⟨-, ⟨⟩⟩ := test_ok k
  obtain ⟨_, _, u, rfl⟩ | ⟨y, _, u, e⟩ := acts_ok e <;> obtain ⟨_, k, ⟨⟩⟩ := inside_ok u
  · exact T
  obtain ⟨β, heard, same⟩ := (idle F T).gather l
  have fine := (heard.go (tasked_iff.1 T).2 (same ▸ F.work.1.resolve_right fun a => busy a.2) _ y k).1
  split at e <;> obtain ⟨_, _, u, _⟩ | ⟨_, _, u, e⟩ := acts_ok e <;> cases ok_inj u <;> cases ok_inj e
  exacts [tasked_iff.2 ⟨(tasked_iff.1 fine).1, nofun⟩, fine]

/-! ## The calls -/
/-- A reading of C is on its task. -/
def OnTask (g : Group) (t : Terms) (B : Board) (C : Coordinator) : Prop := ∃ O, IsOffice g t B C O ∧ O.Tasked
theorem turned {x r C'} (h : OnTask g t B C) (k : Turned' g t B C x r C') (q : ∀ y, x = .ok y → y.1.Tasked) : OnTask g t B C' := by
  rcases r with _ | _ <;> rcases x with _ | y <;> try exact k.elim
  exacts [⟨_, k.2.1, q y rfl⟩, k.2 ▸ h]
variable [X : Ext]
theorem onTask {aes} (out : Outside aes) (h : FrazilRobust.Served g t B C) : OnTask g t B C := by
  induction h with
  | @new H s fresh C hg ht few eB e =>
    obtain ⟨r, u, k⟩ := spec_imp_exists (newOffice_holds aes out.1 g t H s fresh few ht { hg with row := trivial })
    obtain rfl := ok_inj (u.symm.trans e)
    split at k
    · obtain ⟨_, ⟨⟩, a, -⟩ := k
      subst eB
      exact ⟨_, a, tasked_iff.2 ⟨nofun, nofun⟩⟩
    · cases k
  | @call C x C' _ h is room apart fair e ih =>
    obtain ⟨O, a, fit, live⟩ := lively out h
    obtain ⟨room, apart⟩ := same_room is a room apart
    have on : O.Tasked := let ⟨_, b, c⟩ := ih; same_tasked b a c
    have S := officeStarts_holds aes out.1 g t B C O a fit room
    have T := tells_holds aes out.1 g t B C O a fit room
    have V := verifies_holds g t B C.roster O fit on
    cases x with
    | round l =>
      obtain ⟨x, u, -⟩ := round_runs out a.fixed.2.2.1 fit live apart fair
      obtain ⟨y, q, rfl⟩ := then_eq (rounds_holds aes out.1 g t B C O l a fit room (fair l rfl) x u) e
      exact ⟨_, q.2.1, round_tasked fit on u⟩
    | prepare n short => obtain ⟨y, q, rfl⟩ := then_eq (S.1 n short).2 e; exact turned ih q (V.2.1 _ _)
    | «begin» ctx M =>
      obtain ⟨y, q, rfl⟩ := then_eq (S.2.2.1 ctx M) e
      refine turned ih q fun y z => ?_
      unfold need at z
      split at z
      exacts [begin_tasked fit z, nomatch z]
    | resume => obtain ⟨y, q, rfl⟩ := then_eq S.2.1 e; exact turned ih q V.1
    | rest => obtain ⟨y, q, rfl⟩ := then_eq S.2.2.2 e; exact ⟨_, q.2.1, rest_tasked fit on⟩
    | reschedule s =>
      obtain ⟨⟨_, _⟩, q, rfl⟩ := then_eq (T.1 s) e
      dsimp only [uncurry'] at q
      split at q
      exacts [⟨_, q.2.1, on⟩, q.2 ▸ ih]
    | choose c =>
      obtain ⟨⟨_, _⟩, q, rfl⟩ := then_eq (T.2.1 c) e
      dsimp only [uncurry'] at q
      split at q
      exacts [⟨_, q.2.1, on⟩, q.2 ▸ ih]
    | «name» b =>
      obtain ⟨v, c⟩ := Option.isSome_iff_exists.1 (named_some out.2.2.1 g t B (bytes b.val))
      obtain ⟨⟨_, _⟩, q, rfl⟩ := then_eq (T.2.2.1 b v c) e
      dsimp only [uncurry'] at q
      split at q
      · exact q.2 ▸ ih
      rename_i free
      cases v
      exacts [q.2 ▸ ih, ⟨_, q.1.1, (resting fit on (by_contra fun z => free (.inr z))).settle.tasked⟩]
    | relink j =>
      obtain ⟨⟨_, _⟩, q, rfl⟩ := then_eq (T.2.2.2.2.2.2.2.2.2.2.2 j) e
      dsimp only [uncurry'] at q
      split at q
      · exact q.2 ▸ ih
      split at q
      · rename_i free
        exact ⟨_, q.2.1, (resting fit on (by_contra fun z => free.1 (.inr z))).settle.tasked⟩
      · exact q.2 ▸ ih
    | discard =>
      obtain ⟨y, u, q⟩ := spec_imp_exists T.2.2.2.1
      exact ok_inj (u.symm.trans e) ▸ ⟨_, q.1, tasked_iff.2 ⟨nofun, nofun⟩⟩
    | certificates => obtain ⟨y, q, rfl⟩ := then_eq T.2.2.2.2.1 e; exact ⟨_, q.2.1, on⟩
theorem tasks : FrazilRobust.Tasks := fun _ out _ _ _ _ _ h a => let ⟨_, b, c⟩ := onTask out h; same_tasked b a c

end Refine.FrazilRobust.Proof.Tasks
