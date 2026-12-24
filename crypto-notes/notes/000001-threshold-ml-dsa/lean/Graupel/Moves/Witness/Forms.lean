import Graupel.Moves.Witness.Logs
import Graupel.Moves.Witness.Move
import Graupel.Proof.Resharing.BookSign
import Graupel.Proof.Resharing.LiveStep
/-! # The record of handles lists the handles of the stored shares -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_skip chance_one)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α : Type} {g : (z : Query kem.CT) → z.Ans}
attribute [local irreducible] rings AfterKeygen.dealing Tamper.Short

/-- A step that stores nothing keeps the secrets, and a step stores only in round 7, after its tests. -/
theorem step_stores (c : Core E L) (r) (x : Input' L kem) : Leaves (fun y => ((∀ t, y.1 ≠ .inr (.stored t)) →
    y.2.held.map (·.secrets) = c.held.map (·.secrets)) ∧ ∀ t, y.1 = .inr (.stored t) → ∃ l o rid view z v, x = .inr (.inr (.lists l)) ∧
      c.runs r = .listed o rid view z v ∧ On (·.val < L.n o.q.new) l ∧ l o.me.party = some v ∧
        Passes (L.t o.q.new) (L.n o.q.new) (fun k => (l k).getD 0) ∧ c.held.isNone) (c.step r x) := by
  unfold Core.step
  dsimp only
  split
  · exact ⟨fun _ => rfl, nofun⟩
  · cases e : c.held with
    | none => exact ⟨fun _ => congrArg _ e, nofun⟩
    | some s => exact .map _ (Proof.Text.leaves_via ((Runs.step_secrets s r _).mono fun _ u => ⟨fun _ => congrArg some u, nofun⟩) _)
  · rename_i q _
    split_ifs; swap; · exact ⟨fun _ => rfl, nofun⟩
    cases c.role q; · exact ⟨fun _ => rfl, nofun⟩
    exact .map _ (skip fun _ => skip fun _ => skip fun _ => skip fun _ => ⟨fun _ => rfl, nofun⟩)
  · rename_i m e
    obtain rfl := Runs.action_msg e
    refine .map _ ?_
    unfold advance
    dsimp only
    split
    all_goals repeat' first
      | split_ifs | with_reducible refine skip fun _ => ?_ | with_reducible refine .map _ (.of_forall (fun _ => ?_) _)
      | exact ⟨fun _ => rfl, nofun⟩ | exact ⟨fun n => (n _ rfl).elim, fun _ _ => ⟨_, _, _, _, _, _, rfl, ‹_›, ‹_›⟩⟩
variable (F) in
/-- The share of the core is named by the handle h. -/
def Named' (c : Core E L) (h : Digest) : Prop :=
  ∃ s ∈ c.held, s.secrets.handle = F.hash (.inr (.group s.secrets.table.toPublished s.secrets.T s.secrets.N h))
theorem named_same {c c' : Core E L} (e : c'.held.map (·.secrets) = c.held.map (·.secrets)) {h} : Named' F c' h ↔ Named' F c h := by
  unfold Named'
  cases a : c'.held <;> cases b : c.held <;> simp_all
/-- The record and the cores fit, where committee 0 holds a share all along. -/
def Listed (core : Seat L → Core E L) (f : List Digest) : Prop := (∀ j, (core (0, j)).held.isSome) ∧ (∀ h ∈ f, ∃ i : Seat L, i.1 ≠ 0 ∧ Named' F (core i) h) ∧
  ∀ i : Seat L, i.1 ≠ 0 → (core i).held.isSome → ∃ h ∈ f, i.1 ≠ 0 ∧ Named' F (core i) h
theorem listed_answer {w : Conf F} {f} (h : Listed (F := F) (coresOf w) f) (x) :
    Sure g ((model F).answer x w) fun r => Listed (F := F) (coresOf r.2) (handles F (coresOf w) x r.1 ++ f) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact h
  · by_cases ok : Steps F w.log i run x
    swap; · erw [Model.answer.eq_2, if_neg ok]; rcases x with _ | _ | (_ | _ | _ | _ | _) <;> exact h
    have near {o m} (s) : coresOf (stepped w i run x o m) s = if s = i then m.1 else coresOf w s := by
      split_ifs with e
      · subst e; exact congrArg (fun m : History E L kem => m.1.1) stepped_same
      · exact congrArg (fun m : History E L kem => m.1.1) (stepped_ne e)
    by_cases st : ∃ l o rid view z v, x = .inr (.inr (.lists l)) ∧ (coresOf w i).runs run = .listed o rid view z v ∧ On (·.val < L.n o.q.new) l ∧
        l o.me.party = some v ∧ Passes (L.t o.q.new) (L.n o.q.new) (fun k => (l k).getD 0) ∧ (coresOf w i).held.isNone
    · obtain ⟨l, o, rid, view, z, v, rfl, listed, tests⟩ := st
      refine (answer_step (Q := fun y => (∃ t, y.1 = .inr (.stored t)) ∧ Named' F y.2.1 (F.hash (.inr (.handle view l)))) ok
        (Reshare.Control.Acts.next (acts_keep (c := knowing F _ (coresOf w i)) listed tests) fun y u =>
          ⟨u.1.imp fun _ => congrArg _, _, congrArg (·.held) u.2.1, rfl⟩)).mono ?_
      rintro _ ⟨_, m, ⟨⟨t, rfl⟩, named⟩, rfl⟩
      have none : ¬ (coresOf w i).held.isSome := by simpa using tests.2.2.2
      have later : i.1 ≠ 0 := fun e => none ((Prod.ext e rfl : i = (0, i.2)) ▸ h.1 i.2)
      simp only [handles, listed, Listed, near, List.singleton_append, List.forall_mem_cons]
      refine ⟨fun j => by rw [if_neg fun e : (0, j) = i => later (e ▸ rfl)]; exact h.1 j, ⟨⟨i, later, by rwa [if_pos rfl]⟩, fun y n => ?_⟩, fun s p u => ?_⟩
      · obtain ⟨s, p, u⟩ := h.2.1 y n
        exact ⟨s, p, by rwa [if_neg fun e => none (let ⟨_, a, _⟩ := u; e ▸ Option.isSome_of_mem a)]⟩
      · split_ifs at u ⊢
        exacts [⟨_, .head _, p, named⟩, (h.2.2 s p u).imp fun _ => .imp_left (.tail _)]
    · refine (answer_step (Q := fun y => (∀ t, y.1 ≠ .inr (.stored t)) ∧ y.2.1.held.map (·.secrets) = (coresOf w i).held.map (·.secrets)) ok
        (Sure.mono (sure_of_leaves (Proof.Text.leaves_serve (step_stores _ run x) _ _)) fun _ u =>
          ⟨fun t e => st (u.2 t e), u.1 fun t e => st (u.2 t e)⟩)).mono ?_
      rintro _ ⟨o, m, ⟨no, same⟩, rfl⟩
      have e : handles F (coresOf w) (.step i run x) (some (o, notes (w.state i).1.1.table.pk o)) = [] := by
        unfold handles
        split
        next e e' => cases e; cases e'; exact (no _ rfl).elim
        rfl
      have some' (s) : (coresOf (stepped w i run x o m) s).held.isSome = (coresOf w s).held.isSome := by
        rw [near]; split_ifs with e
        exacts [e ▸ by simpa using congrArg Option.isSome same, rfl]
      have named (s y) : Named' F (coresOf (stepped w i run x o m) s) y ↔ Named' F (coresOf w s) y := by
        rw [near]; split_ifs with e
        exacts [e ▸ named_same same, .rfl]
      erw [e]
      simpa only [Listed, some', named, List.nil_append] using h
  · rw [answer_fall]
    split_ifs <;> exact h
  · erw [Model.answer.eq_4]
    split_ifs <;> exact h
theorem listed_first {k t name x} : Listed (F := F) (fun s => (first F k t name x s).1.1) [] :=
  ⟨fun _ => rfl, nofun, fun i p u => by rw [show (first F k t name x i).1.1.held = none from congrArg (Option.map _) (if_neg p)] at u; cases u⟩
theorem forms : Forms := fun _ _ _ F S test A => chance_one _ fun g => by
  have keep {x} (p : Prog (Call F S) (Replies F S) (Bytes × Sig)) (s : Play F) (h : Listed (F := F) (coresOf s.g) s.formed ∧ (¬ s.changed → s.formed = [])) :
      Sure g (p.serve (answer F S test x) s) fun r => Listed (F := F) (coresOf r.2.g) r.2.formed := by
    induction p generalizing s with
    | ret => exact h.1
    | draw _ _ ih => exact fun b _ => ih b s h
    | ask y _ ih =>
      refine sure_bind.2 (Sure.mono (P := fun r => Listed (F := F) (coresOf r.2.g) r.2.formed ∧ (¬ r.2.changed → r.2.formed = [])) ?_ fun r => ih _ _)
      obtain ⟨a, b, κ, d, w, l, f⟩ := s
      rcases y with (y | d) | c
      · cases b
        swap; · exact sure_map.2 ((listed_answer h.1 y).mono fun _ u => ⟨u, fun n => (n rfl).elim⟩)
        rcases y with z | ⟨i, run, y⟩ | i | ⟨c, y⟩
        iterate 2 exact h
        exacts [sure_map.2 (sure_map.2 ((listed_answer h.1 (.corrupt i)).mono fun _ u => ⟨u, h.2⟩)),
          sure_map.2 ((listed_answer h.1 (.ideal c y)).mono fun _ u => ⟨u, h.2⟩)]
      · cases a <;> cases b
        any_goals exact h
        exact ⟨(show f = [] from h.2 nofun) ▸ listed_first, fun n => (n rfl).elim⟩
      · cases a
        exacts [fun _ _ => h, h]
  exact sure_map.2 (sure_skip fun _ => sure_skip fun _ => (keep _ _ ⟨listed_first, fun _ => rfl⟩).mono fun _ u => u.2)
end Graupel.Reshare.Moves.Control
