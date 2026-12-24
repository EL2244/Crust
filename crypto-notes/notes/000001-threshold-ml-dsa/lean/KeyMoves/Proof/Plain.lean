import KeyMoves.Proof.Course

/-! # The code of each step draws nothing -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {α β : Type}

theorem noDraw_bind {Z : Type} {V : Z → Type} {p : Prog Z V α} {f : α → Prog Z V β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact hp.elim
  | ask z k ih => exact fun v => ih v (hp v)
theorem noDraw_map {Z : Type} {V : Z → Type} {p : Prog Z V α} (f : α → β) (hp : NoDraw p) : NoDraw (f <$> p) := noDraw_bind hp fun _ => trivial
/-- A program that draws nothing has a value on each table. -/
theorem tabVal_some (t : Pos T → Val T) {p : Tab T α} (hp : NoDraw p) : ∃ a, tabVal t p = some a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw p k ih => exact hp.elim
  | ask z k ih => exact ih _ (hp _)

namespace Plain
theorem pure (a : α) : Plain (pure a : Code T α) := trivial
theorem failure : Plain (failure : Code T α) := trivial
theorem bind {c : Code T α} {f : α → Code T β} (hc : Plain c) (hf : ∀ a, Plain (f a)) : Plain (c >>= f) := by
  unfold Plain; rw [run_bind]; exact noDraw_bind hc fun | none => trivial | some a => hf a
theorem map (f : α → β) {c : Code T α} (hc : Plain c) : Plain (f <$> c) := by
  rw [← bind_pure_comp]; exact hc.bind fun _ => pure _
theorem guard (p : Prop) [Decidable p] : Plain (guard p : Code T Unit) := by
  unfold _root_.guard; split <;> trivial
theorem some? (x : Option α) : Plain (some? x : Code T α) := trivial
theorem read (D : Design T) (k : Key T) (w : Word T) : Plain (read D k w) := fun _ => trivial
theorem readOwn (D : Design T) (w : Word T) : Plain (readOwn D w) := fun _ => trivial
theorem orElse {c d : Code T α} (hc : Plain c) (hd : Plain d) : Plain (c <|> d) := by
  unfold Plain; rw [run_orElse]; exact noDraw_bind hc fun | none => hd | some _ => trivial
theorem ite (p : Prop) [Decidable p] {c d : Code T α} (hc : Plain c) (hd : Plain d) : Plain (if p then c else d) := by split <;> assumption
theorem mapM {X : Type} (l : List X) {g : X → Code T α} (h : ∀ x, Plain (g x)) : Plain (l.mapM g) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _
theorem sumOver {X M : Type} [AddCommGroup M] (l : List X) {g : X → Code T M} (h : ∀ x, Plain (g x)) : Plain (sumOver l g) :=
  (mapM l h).map _
end Plain

variable (D : Design T) (C : Picks T) (k k₀ : ℕ → T.V) (st : State T)
theorem plain_drawn {M : Type} [AddCommGroup M] [Module T.A M] (s : Setup T) (R su y j use) (part : Val T → M) : Plain (s.drawn D R su y j use part) :=
  .sumOver _ fun _ => .map _ (.read _ _ _)
theorem plain_padding {M : Type} [AddCommGroup M] (s : Setup T) (su P j use) (part : Val T → M) : Plain (s.padding D su P j use part) :=
  .sumOver _ fun _ => .map _ (.read _ _ _)
theorem plain_pads (r : Run T) (l i j c) : Plain (r.pads D l i j c) :=
  (Plain.mapM _ fun _ => .map _ (.read _ _ _)).bind fun _ => .bind (.read _ _ _) fun _ => .pure _
theorem plain_parts : (∀ p, Plain (st.seat D p)) ∧ (∀ p, Plain (st.member D p)) ∧ (∀ p n s, Plain (st.run D p n s)) ∧
    (∀ p n s, Plain (st.rowsRun D p n s)) ∧ (∀ p n s, Plain (st.setupRun D p n s)) ∧ (∀ p su, Plain (st.admitted D p su)) ∧
    (∀ p su U, Plain (st.seed D p su U)) ∧ (∀ R s f f' l, Plain (dealt D R s f f' l)) ∧ (∀ p K j row s, Plain (st.keepRow D p K j row s)) ∧
    (∀ p R su, Plain (st.barePoint D p R su)) ∧ (∀ p K kid Q w, Plain (st.hold D p K kid Q w)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
  simp only [State.seat, State.member, State.run, State.rowsRun, State.setupRun, State.admitted, State.seed, dealt, State.keepRow, State.barePoint, State.hold] <;>
  repeat' first
    | with_reducible first
      | apply Plain.pure | apply Plain.failure | apply Plain.guard | apply Plain.some? | apply Plain.read | apply Plain.readOwn
      | apply Plain.bind | apply Plain.map | apply Plain.orElse | apply Plain.mapM | apply Plain.sumOver | apply plain_drawn
    | intro _ | split
theorem plain_seat (p) : Plain (st.seat D p) := (plain_parts D st).1 p
theorem plain_member (p) : Plain (st.member D p) := (plain_parts D st).2.1 p
theorem plain_run (p n s) : Plain (st.run D p n s) := (plain_parts D st).2.2.1 p n s
theorem plain_rowsRun (p n s) : Plain (st.rowsRun D p n s) := (plain_parts D st).2.2.2.1 p n s
theorem plain_setupRun (p n s) : Plain (st.setupRun D p n s) := (plain_parts D st).2.2.2.2.1 p n s
theorem plain_admitted (p su) : Plain (st.admitted D p su) := (plain_parts D st).2.2.2.2.2.1 p su
theorem plain_seed (p su U) : Plain (st.seed D p su U) := (plain_parts D st).2.2.2.2.2.2.1 p su U
theorem plain_dealt (R s f f' l) : Plain (dealt D R s f f' l) := (plain_parts D {}).2.2.2.2.2.2.2.1 R s f f' l
theorem plain_keepRow (p K j row s) : Plain (st.keepRow D p K j row s) := (plain_parts D st).2.2.2.2.2.2.2.2.1 p K j row s
theorem plain_barePoint (p R su) : Plain (st.barePoint D p R su) := (plain_parts D st).2.2.2.2.2.2.2.2.2.1 p R su
theorem plain_hold (p K kid Q w) : Plain (st.hold D p K kid Q w) := (plain_parts D st).2.2.2.2.2.2.2.2.2.2 p K kid Q w
set_option maxHeartbeats 1000000 in
theorem plain_step (x : Act T) : Plain (step D C k x st) := by
  cases x <;> simp only [step, enter, bear, keepFirst, badPoint, publish, takeGenesis, invite, hear, openCoins, takeTask, disclose, complain, send, roots, accept,
    admit, dropSetup, deal, KeyMoves.bind, openCoin, combine, commit, openShare, echoShare, passOffset, confirm, store, ask, answer, file,
    mend, testCell, bare, vouch, holdBare, drawSalt, sendTerm, sendVerdict, testVerdict, holdPadded, grow, see, KeyMoves.erase, restart, lose] <;>
  repeat' first
    | with_reducible first
      | apply Plain.pure | apply Plain.failure | apply Plain.guard | apply Plain.some? | apply Plain.read | apply Plain.readOwn
      | apply Plain.bind | apply Plain.map | apply Plain.orElse | apply Plain.mapM | apply Plain.sumOver | apply plain_seat
      | apply plain_member | apply plain_run | apply plain_rowsRun | apply plain_setupRun | apply plain_admitted | apply plain_seed
      | apply plain_dealt | apply plain_keepRow | apply plain_barePoint | apply plain_hold | apply plain_drawn | apply plain_padding
      | apply plain_pads
    | intro _ | split
theorem plain_idealStep (x : Act T) (z) : Plain (idealStep D C k x z) := by
  cases x
  case point | piece | stream | link =>
    simp only [idealStep]
    repeat' first
      | with_reducible first
        | apply Plain.pure | apply Plain.failure | apply Plain.guard | apply Plain.some? | apply Plain.read | apply Plain.readOwn
        | apply Plain.bind | apply Plain.map | apply Plain.orElse | apply Plain.mapM | apply Plain.sumOver | apply plain_member
        | apply plain_seed | apply plain_admitted
      | intro _ | split
  all_goals exact (plain_step D C 0 z.1 _).map _
theorem plain_midStep (own : Bool) (x : Act T) (z) : Plain (midStep D C k k₀ own x z) := by
  cases x
  case point => exact plain_idealStep D C k (.point _ _) z
  case piece => exact plain_idealStep D C k (.piece _ _ _) z
  case stream =>
    exact .ite _ (plain_idealStep ..) ((plain_seed ..).bind fun _ => .bind (.guard _) fun _ => .bind (.read _ _ _) fun _ => .pure _)
  case link => exact .ite _ (plain_idealStep ..) ((plain_step ..).map _)
  all_goals exact (plain_step D C k₀ z.1 _).map _

end KeyMoves
