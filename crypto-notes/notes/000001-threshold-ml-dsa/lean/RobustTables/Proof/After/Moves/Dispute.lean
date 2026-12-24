import RobustTables.Proof.After.Eval
import RobustTables.Proof.After.Stable

/-! # After the message: the answer to a dispute -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {τ : Type} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {ν : Shares → PMF Pair} {key : Key} {G : Hasher τ}
  {γ : Wires X} {α : Lates X} {c : Cells p}

namespace Dispute
variable (C C') (γ α)
section
variable (j : p.Party) (n h : ℕ) (dl : p.Party → X.Opens) (ch : Chain X.R) (o : Open p)
/-- The record after an answer. -/
def noted (W : X.Held) (d : X.Dispute) (mine : X.Opens) (ψ : p.Party → X.Both) : X.Held :=
  { W with answered := update W.answered j (update (W.answered j) n (some (d, ψ))), told := update W.told j (insert (.row d mine ψ) (W.told j)) }
/-- The test on the chain. -/
def Passes (W : Desk X.R) : Prop :=
  h = 0 ∨ ch = (W.setting o.chals).chain C' (bodyView o.view (h - 1)) (secs γ o.view) (.ofNat 16 (h - 1)) j
/-- The same test in the translator. -/
def testLow (D : X.Core) : X.AfterCode Prop := if h = 0 then pure True else
  if j ∈ C' then pure (ch = (D.desk.setting []).chain C' (bodyView o.view (h - 1)) 0 (.ofNat 16 (h - 1)) j)
  else low (.probe (bodyView o.view (h - 1)) (.ofNat 16 (h - 1)) j (.chain ch))
/-- The open elements that the translator forms from the streams `b`. -/
def opensLow (mail : Mail X) (b : Fin 16 → (p.Party → X.R.K) × Vec 5 Fq) : X.Opens :=
  below h (((trail o.view).map fun l => spread l (mail j l)).sum - (0, 0, 0, 0, fun i g => if g ∈ o.view.list.signers then (b i).1 g else 0))
/-- The sketches that the translator forms. -/
def sketchesLow (ω : X.Weights) (π : p.Party → X.Opens) (r : Sym2 p.Party → X.Both) (l : p.Party) : X.Both :=
  if l ∈ o.view.list.signers.erase j then (if l ∈ C then sketch ⟨o.view, o.chals, h, dl⟩ ω (π l) (r s(j, l)) else r s(j, l)) else 0
/-- The answer of the translator. -/
def answerLow (W : X.Held) (mail : Mail X) : X.AfterCode (Option (X.Opens × (p.Party → X.Both)) × X.Held × Mail X) := do
  let _ ← low (.wire (.call (.close j n) fun _ => {}))
  let ω : X.Weights ← drawnLate (.weights ⟨o.view, o.chals, h, dl⟩); let r ← drawnMasks ⟨o.view, o.chals, h, dl⟩
  let π : p.Party → X.Opens ← List.sum <$> (trail o.view).mapM fun l =>
    (fun (π : Sym2 p.Party → l.Msg X.R) i => spread l (l.gather j fun _ => π s(j, i))) <$> drawnLate (.known l)
  let b : Fin 16 → (p.Party → X.R.K) × Vec 5 Fq ← each 16 fun i => if i.val < h then
    low (.wire (.hash (.body (bodyView o.view i) i j (earlier (bodyView o.view i) i ch)))) else pure 0
  pure (some (opensLow j h o mail b, sketchesLow C j h dl o ω π r),
    noted j n W ⟨o.view, o.chals, h, dl⟩ (opensLow j h o mail b) (sketchesLow C j h dl o ω π r), mail)
/-- The true open elements. -/
def opens (key : Key) (W : Desk X.R) (V : Vault p) : X.Opens := below h (terms C' W (values key V) (secs γ o.view) o.view o.chals j +
  ∑ l ∈ o.view.list.signers.erase j, signed j l (padSum C γ α o.view s(j, l)))
/-- The true sketches. -/
def sketches (l : p.Party) : X.Both := if l ∈ o.view.list.signers.erase j then sketchOf C γ α ⟨o.view, o.chals, h, dl⟩ s(j, l) else 0
/-- The streams under the earlier chains. -/
def streamsLow (i : Fin 16) : (p.Party → X.R.K) × Vec 5 Fq :=
  if i.val < h then γ (.hash (.body (bodyView o.view i) i j (earlier (bodyView o.view i) i ch))) else 0
/-- The pads with a corrupt end. -/
def padsLow (i : p.Party) : X.Opens := gathered j o.view fun l _ => α (.inl (.known l)) s(j, i)
end

theorem after_eq (j n h dl ch) (W : X.Held) (mail : Mail X) : afterStep C C' (.dispute j n h dl ch) (W, mail) = low .core >>= fun D : X.Core =>
    (D.seen j n).elim (pure (none, W, mail)) fun o => if (j, n) ∈ W.holds ∧ W.answered j n = none ∧ h ≤ o.sent then
      testLow C' j h ch o D >>= fun t : Prop => if t then answerLow C j n h dl ch o W mail else pure (none, W, mail) else pure (none, W, mail) := by
  simp only [afterStep]
  refine congrArg _ (funext fun D => congrArg _ (funext fun o => ?_))
  refine if_congr Iff.rfl ?_ rfl
  unfold testLow
  split
  · rfl
  · split <;> rfl

variable {C C' γ α} {j : p.Party} {n h : ℕ} {dl : p.Party → X.Opens} {ch : Chain X.R} {o : Open p}
theorem law_test (U : Spare) (D : X.Core) (V : Vault p) (t : τ) :
    lawWith (codeBy C C' Q ν key G γ α c) (testLow C' j h ch o D.still) ((U, D, V), t) = .pure (Passes C' γ j h ch o D.desk, (U, D, V), t) := by
  unfold testLow Passes
  split_ifs with a b
  · rw [lawWith_pure, eq_true (Or.inl a)]
  · rw [lawWith_pure, still_chain, chain_mem b _ _ 0 (secs γ o.view), chain_chals D.desk [] o.chals]
    simp only [a, false_or]
  · rw [law_probe, secs_list γ (bodyView_list o.view _)]
    simp only [a, b, false_or, not_false_eq_true, true_and, Keyed.Right, chain_chals D.desk [] o.chals]
theorem sum_apply_list {ι A B : Type} [AddCommMonoid B] (l : List ι) (f : ι → A → B) (a : A) : (l.map f).sum a = (l.map fun i => f i a).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
theorem law_answer (U : Spare) {D : X.Core} (hk : D.desk.book.key ≠ none) (V : Vault p) (t : τ) (W : X.Held) (mail : Mail X) :
    lawWith (codeBy C C' Q ν key G γ α c) (answerLow C j n h dl ch o W mail) ((U, D, V), t) =
      let mine := opensLow j h o mail (streamsLow γ j h ch o)
      let ψ := sketchesLow C j h dl o (α (.inl (.weights ⟨o.view, o.chals, h, dl⟩))) (padsLow α j o) (α (.inr ⟨o.view, o.chals, h, dl⟩))
      .pure ((some (mine, ψ), noted j n W ⟨o.view, o.chals, h, dl⟩ mine ψ, mail),
        (U, { D with desk := { D.desk with book := D.desk.book.leave j n fun _ => False } }, V), t) := by
  have pads : Gives (codeBy C C' Q ν key G γ α c) (List.sum <$> (trail o.view).mapM fun l =>
      (fun (π : Sym2 p.Party → l.Msg X.R) i => spread l (l.gather j fun _ => π s(j, i))) <$> drawnLate (.known l)) (padsLow α j o) := by
    have := (Gives.mapM (l := trail o.view) fun l _ => (gives_drawnLate C C' Q ν key G γ α c (.known l)).map
      fun (π : Sym2 p.Party → l.Msg X.R) i => spread l (l.gather j fun _ => π s(j, i))).map List.sum
    convert this using 1
    funext i
    rw [sum_apply_list]; rfl
  have streams : Gives (codeBy C C' Q ν key G γ α c) (each 16 fun i : Fin 16 => if i.val < h then
      low (.wire (.hash (.body (bodyView o.view i) i j (earlier (bodyView o.view i) i ch)))) else pure 0) (streamsLow γ j h ch o) :=
    Gives.each fun i => Gives.ite (fun _ => gives_hash C C' Q ν key G γ α c _) fun _ => Gives.pure _
  unfold answerLow
  rw [lawWith_seq, law_close C C' Q ν key G γ α c U D V t hk, PMF.pure_bind]
  dsimp only
  rw [(gives_drawnLate C C' Q ν key G γ α c _).seq, (gives_drawnMasks C C' Q ν key G γ α c _).seq, pads.seq, streams.seq, lawWith_pure]
theorem law_step {W : X.Held} (ho : W.seen j n = some o) (V : Vault p) (t : τ) :
    lawWith (rearBy G γ α) (step C C' Q key (.dispute j n h dl ch) (W, V)) t =
      if ((j, n) ∈ W.holds ∧ W.answered j n = none ∧ h ≤ o.sent) ∧ Passes C' γ j h ch o W.desk then
        .pure ((some (opens C C' γ α j h o key W.desk V, sketches C γ α j h dl o),
          noted j n { W with desk := { W.desk with book := W.desk.book.leave j n fun _ => False } } ⟨o.view, o.chals, h, dl⟩
            (opens C C' γ α j h o key W.desk V) (sketches C γ α j h dl o), V), t)
      else .pure ((none, W, V), t) := by
  simp only [step, ho, Option.elim]
  by_cases a : (j, n) ∈ W.holds ∧ W.answered j n = none ∧ h ≤ o.sent
  · rw [if_pos a, (gives_secrets G γ α o.view).seq]
    by_cases b : Passes C' γ j h ch o W.desk
    · rw [if_pos (And.intro a b)]
      refine (congrArg (lawWith _ · t) (if_pos b)).trans ?_
      rw [(gives_asked G γ α _).seq, (gives_masksOf G γ α _).seq, (gives_pairPads C G γ α j o.view).seq, lawWith_pure]
      rfl
    · rw [if_neg fun e : _ ∧ _ => b e.2]
      exact congrArg (lawWith _ · t) (if_neg b)
  · rw [if_neg a, if_neg fun e : _ ∧ _ => a e.1]; rfl

/-- Both games give the same sketches. -/
theorem sketches_eq (hj : j ∉ C) :
    sketchesLow C j h dl o (α (.inl (.weights ⟨o.view, o.chals, h, dl⟩))) (padsLow α j o) (α (.inr ⟨o.view, o.chals, h, dl⟩)) =
      sketches C γ (turned C C' γ α c) j h dl o := by
  funext l
  unfold sketchesLow sketches
  refine if_congr Iff.rfl ?_ rfl
  split_ifs with a
  · have m : Meets C s(j, l) := ⟨l, Sym2.mem_mk_right _ _, a⟩
    rw [sketchOf, turned_meets C C' γ α c _ m, padSum_eq]
    simp only [pad_turned, pad, if_pos m]
    rfl
  · refine (sketch_turned C C' γ α c _ ?_).symm
    rintro ⟨i, e, b⟩
    rcases Sym2.mem_iff.1 e with rfl | rfl
    exacts [hj b, a b]
/-- The messages less the streams under the earlier chains are the open elements. -/
theorem opens_eq {W : Desk X.R} {V : Vault p} {mail : Mail X} (hm : ∀ l ∈ trail o.view, mail j l = mailOf C C' γ α (W.setting o.chals) (values key V) j l)
    (hh : h ≤ done o.view) (short : done o.view ≤ 16) (pass : Passes C' γ j h ch o W) :
    opensLow j h o mail (streamsLow γ j h ch o) = opens C C' γ α j h o key W V := by
  unfold opensLow opens
  rw [List.map_congr_left fun l e => congrArg (spread l) (hm l e), mail_sum, below_sub, below_add, streams_below γ _ j hh, add_sub_assoc]
  refine add_eq_left.2 (sub_eq_zero.2 ?_)
  simp only [below]
  refine congrArg (fun f => ((0, 0, 0, 0, f) : X.Opens)) (funext fun i => if_ctx_congr Iff.rfl (fun lt => ?_) fun _ => rfl)
  obtain e := pass.resolve_left (by omega)
  have val : (Fin.ofNat 16 (h - 1)).val = h - 1 := Nat.mod_eq_of_lt (by omega)
  have := earlier_chain (C' := C') (W.setting o.chals) (secs γ o.view) j (v := o.view) (i := i) (k := .ofNat 16 (h - 1))
    (Fin.le_def.2 (by omega)) (by omega)
  rw [val, ← e] at this
  simp only [streamsLow, if_pos lt]
  rw [this]
end Dispute
open Dispute

theorem matches_dispute (fine : X.Fine C C' ε) (j n h dl ch) : Matches C C' Q ν key G γ α c (.inr (.late (.dispute j n h dl ch))) := by
  rintro ⟨⟨U, W, V⟩, t⟩ ⟨⟨W', mail⟩, u⟩ ⟨⟨e₁, e₂⟩, ml⟩ sd
  dsimp only at e₁ e₂ ml sd
  subst e₁ e₂
  have same : Tied C C' key γ (turned C C' γ α c) ((U, W, V), t) (({ W with toCore := {} }, mail), (U, W.toCore, V), t) := ⟨⟨rfl, rfl⟩, ml⟩
  rw [left_late C C' Q ν key G γ _ U V t _ (fun _ _ e => by cases e), right_late, after_eq, lawWith_seq, law_core, PMF.pure_bind]
  refine Coupled.map ?_
  rw [show W.toCore.still.seen j n = W.seen j n from rfl]
  cases ho : W.seen j n with
  | none =>
    simp only [step, ho, Option.elim, lawWith_pure]
    exact Coupled.pure ⟨rfl, same⟩
  | some o =>
    obtain ⟨coin, st, -, sent⟩ := sd.seen j n o ho
    obtain ⟨hj, -, -, -, hk⟩ := sd.marks j _ (st.marked _ (.inl rfl))
    rw [law_step ho, Option.elim]
    by_cases a : (j, n) ∈ W.holds ∧ W.answered j n = none ∧ h ≤ o.sent
    · refine (congrArg (fun q => Coupled _ 1 0 _ (lawWith _ q _)) (if_pos a)).mpr ?_
      rw [lawWith_seq, law_test, PMF.pure_bind]
      by_cases b : Passes C' γ j h ch o W.desk
      · rw [if_pos (And.intro a b), if_pos b, law_answer U hk, sketches_eq (γ := γ) (C' := C') (c := c) hj,
          opens_eq (ml j n o ho) (sent ▸ a.2.2) ((Ends.done_le _).trans (st.total.trans st.short)) b]
        exact Coupled.pure ⟨rfl, ⟨rfl, rfl⟩, ml.grows sd.toBooked (Grows.leave _ _ j n _) rfl⟩
      · rw [if_neg fun e : _ ∧ _ => b e.2, if_neg b]
        exact Coupled.pure ⟨rfl, same⟩
    · rw [if_neg fun e : _ ∧ _ => a e.1]
      refine (congrArg (fun q => Coupled _ 1 0 _ (lawWith _ q _)) (if_neg a)).mpr ?_
      exact Coupled.pure ⟨rfl, same⟩

end RobustTables.After
