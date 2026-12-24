import Refine.Rime.Statement.Reasons
import Refine.Rime.Proof.AdaptiveModel
import Rime.Reasons.Proof.Formulas
import Rime.Reasons.Proof.Base
/-! # The model's reasons at fixed tables -/
noncomputable section
namespace Rime.Tie.Told
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Rime.Masked Common Common.Hop
attribute [local irreducible] keyCheck accept
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type} (O : Oracles φ κ)

theorem ev_value {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : ∀ p : Prog Z V α, Live.ev g p = value g () p
  | .ret _ => rfl
  | .ask z k => ev_value g (k (g z))
  | .draw (β := γ) p k => by
    rw [Live.ev, value, ev_value g]; congr 2; split
    · rename_i h; subst h; rfl
    · rfl
theorem val_run (y : Y (T φ κ) α) : Live.val (oracle O) y = run O () y := ev_value _ _
theorem still_why (C y m) : NoDraw (Reasons.why (ρ := ρ) (W := φ.world κ) C y m).run := Reasons.sure_why C y m

/-! ## The formulas are the tie's reasons -/
theorem of_naming (l : List (Party (G φ κ))) (P : Party (G φ κ) → Prop) : (Reasons.Formulas.naming l P).map (ofModel none) = Tie.naming l P := by
  rw [Reasons.Formulas.naming, Option.map_map]; rfl
theorem of_hidden (l : List (Party (G φ κ))) (P : Party (G φ κ) → Prop) :
    (Reasons.Formulas.naming l P).map (ofModel (some .nobody)) = Tie.unnamed l P := by
  rw [Reasons.Formulas.naming, Option.map_map]; rfl
theorem of_unnamed (w) (l : List (Party (G φ κ))) (P : Party (G φ κ) → Prop) : (Reasons.Formulas.unnamed l P).map (ofModel w) = Tie.unnamed l P := by
  rw [Reasons.Formulas.unnamed, Option.map_map]; rfl
theorem of_below (i : Party (G φ κ)) (P : Party (G φ κ) → Prop) :
    (Reasons.Formulas.namingBelow i P).map (ofModel (some .nobody)) = Tie.unnamed (parties _) P := by
  rw [Reasons.Formulas.namingBelow, Option.map_map]
  exact congrArg (Option.map · _) (funext fun j => by simp only [comp_def]; split <;> rfl)
theorem of_or (w) (a b : Option Reasons.Why) : (a <|> b).map (ofModel w) = (a.map (ofModel w) <|> b.map (ofModel w)) := by cases a <;> rfl
theorem of_getD (v) (a : Option Reasons.Why) (w) : ofModel v (a.getD w) = (a.map (ofModel v)).getD (ofModel v w) := by cases a <;> rfl
theorem of_load (P i secret) : ofModel (some .nobody) (Reasons.Formulas.load (oracle O) P i secret) = loadBlame O P i secret := by
  simp only [Reasons.Formulas.load, loadBlame, val_run, apply_ite (ofModel _), of_getD, of_or, of_below]; rfl
theorem of_round (p i a y) : ofModel (atReply (roundOf a)) (Reasons.Formulas.round (oracle O) p i a y) = roundBlame O p i a y := by
  have r1 : atReply 1 = some .nobody := rfl
  have r2 : atReply 2 = none := rfl
  have r3 : atReply 3 = some .nobody := rfl
  have r4 : atReply 4 = some .nobody := rfl
  cases a <;> cases y <;> simp only [roundOf, r1, r2, r3, r4, Reasons.Formulas.round, roundBlame, Reasons.Formulas.first,
    Reasons.Formulas.second, Reasons.Formulas.fourth, firstBlame, secondBlame, fourthBlame, apply_ite (ofModel _), of_getD, of_or, of_naming,
    of_hidden, of_unnamed, of_load] <;> rfl
theorem of_recover (p seed i r) : ofModel (some .nobody) (Reasons.Formulas.recover (oracle O) p seed i r) = recoverBlame O p seed i r := by
  simp only [Reasons.Formulas.recover, recoverBlame, val_run]
  cases (run O () (check p r)).bind fun k => run O () (unbox seed k.gid (number i) (r.certifications i).1)
  exacts [rfl, of_load ..]
theorem of_sign (gid i c sd) : ofModel (some .coordinator) (Reasons.Formulas.sign (oracle O) gid i c sd) = signBlame O gid c sd := by
  rw [Reasons.Formulas.sign, signBlame, listOf]
  cases List.find? _ _
  · rfl
  · simp only [Option.elim_some]; split <;> rfl
theorem shaped {i n} {y : Reply (G φ κ)} (h : Fits i n y) : Reasons.Formulas.Shaped i y := by
  cases y; exacts [h.2, trivial, ⟨h.2.2, h.2.1⟩, h.2]

/-! ## The reason of a move, and the handles -/
variable (C : Finset (Fin ρ.n)) (τ : Key × Seed) (m : Model.State ρ (φ.world κ))
def said (y : Model.Move ρ (φ.world κ)) : Option Reasons.Why := run O () (Reasons.why C y m)
def told (y : Model.Move ρ (φ.world κ)) (r : y.Reply) : Option Reasons.Why := if Reasons.refuses y r then said O C m y else none
theorem said_start (i) : said O C m (.start i) = if m.description.isSome ∧ i ∉ C then some .nobody else none := by
  simp only [said, Reasons.why, Reasons.whyWith, run_bind, run_test, run_pure]; split <;> rfl
theorem said_ack (i gid) : said O C m (.ack i gid) = if i ∉ C then some .nobody else none := by
  simp only [said, Reasons.why, Reasons.whyWith, run_bind, run_test, run_pure]; split <;> rfl
theorem said_dead (n r) (h : ∀ i x, m.runs[n]? ≠ some (i, some x)) : said O C m (.deliver n r) = none := by
  simp only [said, Reasons.why, Reasons.whyWith, run_bind, run_need]
  cases m.description with
  | none => rfl
  | some p =>
    cases e : m.runs[n]? with
    | none => rfl
    | some x => obtain ⟨i, _ | a⟩ := x; exacts [by simp [run_bind], absurd e (h i a)]
theorem said_deliver {n r p i a} (h : m.description = some p) (h' : m.runs[n]? = some (i, some a)) (hi : i ∉ C) :
    said O C m (.deliver n r) = some (if Reasons.Formulas.Shaped i r then Reasons.Formulas.round (oracle O) p i a r else .coordinator) :=
  (val_run O _).symm.trans ((Reasons.Formulas.values ρ _ (oracle O) C m).1 p h n i a r h' hi)
theorem said_recover {i r p b} (h : m.description = some p) (hr : IsRecord p b r) :
    said O C m (.recover i r) = if i ∈ C then none else some (Reasons.Formulas.recover (oracle O) p (m.seed i) i r) := by
  split
  · simp [said, Reasons.why, Reasons.whyWith, run_bind, h, *]
  · exact (val_run O _).symm.trans (((Reasons.Formulas.values ρ _ (oracle O) C m).2.1 p h i r ‹_›).trans (by rw [if_pos hr.1]))
theorem said_none {n} (y) (h : m.processes[n]? = none) : said O C m (.request n y) = none := by
  simp only [said, Reasons.why, Reasons.whyWith, run_bind, run_need, h]; rfl
theorem said_request {n g a} (y) (h : m.processes[n]? = some (g, a)) (hi : a.i ∉ C) :
    said O C m (.request n y) = run O () (Reasons.sessionWhy a.i g.gid y (m.kept n)) := by
  simp [said, Reasons.why, Reasons.whyWith, run_bind, h, hi]
theorem said_commit {n g a} (hd salt) (h : m.processes[n]? = some (g, a)) (hi : a.i ∉ C) :
    said O C m (.request n (.commit hd salt)) = if (m.kept n).offered hd then some .nobody else none := by
  rw [said_request O C m _ h hi]; simp only [Reasons.sessionWhy, run_bind, run_test, run_pure]; split <;> rfl
theorem said_reveal {n g a} (hd S cms sum ctx msg) (h : m.processes[n]? = some (g, a)) (hi : a.i ∉ C) :
    said O C m (.request n (.reveal hd S cms sum ctx msg)) = if ((m.kept n).committed hd).isSome then
      some (if a.i ∈ S.1 ∧ List.length ctx < 256 then .coordinator else .malformed) else none := by
  rw [said_request O C m _ h hi]; simp only [Reasons.sessionWhy, run_bind, run_test, run_pure]; split <;> rfl
theorem said_sign {n g a} (hd sd) (h : m.processes[n]? = some (g, a)) (hi : a.i ∉ C) :
    said O C m (.request n (.sign hd sd)) = ((m.kept n).revealed hd).map fun x => Reasons.Formulas.sign (oracle O) g.gid a.i x.2 sd := by
  cases e : (m.kept n).revealed hd with
  | none => rw [said_request O C m _ h hi]; simp only [Reasons.sessionWhy, run_bind, run_need, e]; rfl
  | some x => exact (val_run O _).symm.trans ((Reasons.Formulas.values ρ _ (oracle O) C m).2.2 n g a hd sd x.1 x.2 h hi e)

def shape (m : Model.State ρ (φ.world κ)) : Seen :=
  ⟨fun n => (m.kept n).offered, fun n hd => ((m.kept n).committed hd).map (·.commit), fun n hd => ((m.kept n).revealed hd).isSome⟩
theorem shape_after (n gid i st l) : shape (after m n gid i st l) = ⟨update (shape m).offered n st.offered,
    update (shape m).commits n fun hd => (st.committed hd).map (·.commit), update (shape m).revealed n fun hd => (st.revealed hd).isSome⟩ := by
  simp only [shape, after]
  congr 1 <;> funext k <;> by_cases e : k = n <;> simp [e, update_of_ne]
theorem map_update {γ δ : Type} (F : γ → δ) (f : Dig → γ) (hd x) : (fun k => F (update f hd x k)) = update (fun k => F (f k)) hd (F x) :=
  funext fun k => by by_cases e : k = hd <;> simp [e, update_of_ne]
theorem after_sign (t : Seen) (n hd sd) (r : Option (Fin ρ.K → Option (Vec 5 Fq))) (w x) (e : w = if r.isNone then some x else none) :
    t.after (φ := φ) (κ := κ) (.request n (.sign hd sd)) r w = { t with revealed := put t.revealed n hd false } :=
  if_pos (by subst e; cases r <;> simp)
def asked : Model.Move ρ (φ.world κ) → Option (Fin ρ.n) | .request n _ => (m.processes[n]?).map (·.2.i) | _ => none
theorem after_shape (y : Model.Move ρ (φ.world κ)) (h : ∀ j ∈ asked m y, j ∉ C) :
    (shape m).after y (answerAt O τ y m).1 (told O C m y (answerAt O τ y m).1) = shape (answerAt O τ y m).2 := by
  cases y with
  | «name» p => rw [at_name]; split <;> rfl
  | start i => rw [at_start]; cases m.description; rfl; simp only [Option.elim_some]; split <;> rfl
  | deliver n r => simp only [answerAt, Model.answer]; split <;> simp only [value_bind, value_pure] <;> rfl
  | recover i r => simp only [answerAt, Model.answer]; repeat' split
                   all_goals simp only [value_bind, value_pure]; rfl
  | ack i gid => rw [at_ack]; rfl
  | request n z =>
    cases e : m.processes[n]? with
    | none => rw [at_request_none O τ m n z e, told, said_none O C m z e, ite_self]; cases z <;> simp [Seen.after]
    | some x =>
      obtain ⟨g, a⟩ := x
      have hi : a.i ∉ C := h _ (by rw [asked, e]; rfl)
      rw [at_request O τ m n z g a e]
      cases z with
      | offer => rw [step_offer]; simp [Seen.after, shape_after, put]; simp [shape]
      | commit hd salt =>
        rw [step_commit, told, said_commit O C m hd salt e hi]
        split
        · split <;> simp [Seen.after, shape_after, put, Reasons.refuses, map_update (Option.map _)] <;> simp [shape]
        · simp [Seen.after, after_nil]
      | reveal hd S cms sum ctx msg =>
        rw [told, said_reveal O C m hd S cms sum ctx msg e hi]
        by_cases c : a.i ∈ S.1 ∧ List.length ctx < 256
        · rw [step_reveal _ _ _ _ _ _ _ _ _ _ _ c.1 c.2]
          cases (m.kept n).committed hd with
          | none => simp [Seen.after, after_nil]
          | some v =>
            simp only [Option.elim_some]
            split <;> simp [Seen.after, shape_after, put, Reasons.refuses, c, map_update (Option.map _), map_update Option.isSome] <;> simp [shape]
        · have : step O g a τ.2 (.reveal hd S cms sum ctx msg) (m.kept n) = (none, m.kept n, []) := by
            simp only [step, Model.session]; split
            · rw [if_neg c]; rfl
            · rfl
          rw [this]; simp [Seen.after, after_nil, c]
      | sign hd sd =>
        rw [step_sign, told, said_sign O C m hd sd e hi]
        cases (m.kept n).revealed hd with
        | none => simp only [Option.elim_none, after_nil, Option.map_none, ite_self]; rfl
        | some v =>
          refine (after_sign _ n hd sd (signAt O g a v.2 v.1 sd) _ _ rfl).trans ?_
          simp [shape_after, put, map_update Option.isSome]; simp [shape]

/-- What listen keeps after a program of the front. -/
def trail : Below φ κ α → Seen × Option (Option Reasons.Why) → Model.State ρ (φ.world κ) → Seen × Option (Option Reasons.Why)
  | .ret _, t, _ => t
  | .draw p k, t, m => trail (k p.support_nonempty.some) t m
  | .ask (.inl (.inl _)) k, t, m => trail (k fun _ => 0) t m
  | .ask (.inl (.inr _)) k, t, m => trail (k fun _ => 0) t m
  | .ask (.inr y) k, t, m => trail (k (answerAt O τ y m).1)
      (t.1.after y (answerAt O τ y m).1 (told O C m y (answerAt O τ y m).1), some (told O C m y (answerAt O τ y m).1)) (answerAt O τ y m).2
theorem trail_pure (x : α) (t) : trail O C τ (pure x) t m = t := rfl
theorem trail_map (y : Model.Move ρ (φ.world κ)) (f : y.Reply → α) (t) :
    trail O C τ (@Functor.map (Below φ κ) _ (no_index y.Reply) α f (move y)) t m =
      (t.1.after y (answerAt O τ y m).1 (told O C m y (answerAt O τ y m).1), some (told O C m y (answerAt O τ y m).1)) := rfl
theorem trail_bind (y : Model.Move ρ (φ.world κ)) (f : y.Reply → Below φ κ α) (t) :
    trail O C τ (@Bind.bind (Below φ κ) _ (no_index y.Reply) α (move y) f) t m = trail O C τ (f (answerAt O τ y m).1)
      (t.1.after y (answerAt O τ y m).1 (told O C m y (answerAt O τ y m).1), some (told O C m y (answerAt O τ y m).1)) (answerAt O τ y m).2 := rfl
theorem same_processes (n z) : (answerAt O τ (.request n z) m).2.processes = m.processes := by
  cases e : m.processes[n]? with
  | none => rw [at_request_none _ _ _ n _ e]
  | some x => rw [at_request _ _ _ n _ x.1 x.2 e]; rfl
/-- The call names its party. -/
def byName : Call φ κ → Bool | .start _ | .recover .. | .ack .. => true | _ => false
theorem trail_shape (vk) (y : Call φ κ) (f : Front φ κ) (w)
    (h : ∀ j ∈ Adaptive.party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y, byName y = true ∨ j ∉ C) :
    (trail O C τ (Tie.front vk (.inr y) f) (shape m, w) m).1 = shape (under O τ (Tie.front vk (.inr y) f) m).2 := by
  have own {n : ℕ} (e : Adaptive.party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y = (m.processes.map (·.2.i))[n]?)
      (e' : byName y = false) : ∀ j ∈ (m.processes[n]?).map (·.2.i), j ∉ C := fun j hj =>
    (h j (by rw [e, List.getElem?_map]; exact hj)).resolve_left (by simp [e'])
  cases y <;> simp only [Tie.front, Option.elim]
  case pair n b u c e =>
    have own := own (n := n) rfl rfl
    split
    swap
    · rfl
    split
    swap
    · rfl
    rename_i hd S cms sum ctx msg _ _
    rw [trail_bind, under_bind]; dsimp only
    rw [after_shape O C τ m (.request n (.reveal hd S cms sum ctx msg)) own]
    have := same_processes O τ m n (.reveal hd S cms sum ctx msg)
    generalize answerAt O τ _ m = r at this ⊢
    obtain ⟨_ | x, m'⟩ := r
    · rfl
    · simp only [Option.elim_some, trail_map, under_map]
      exact after_shape O C τ m' _ (by rw [asked, show m'.processes = _ from this]; exact own)
  all_goals repeat' split
  all_goals first | (rw [trail_pure, under_pure]; done) | (rw [trail_map, under_map]; dsimp only; refine after_shape O C τ m _ ?_; first | exact own rfl rfl | nofun)
end Rime.Tie.Told
