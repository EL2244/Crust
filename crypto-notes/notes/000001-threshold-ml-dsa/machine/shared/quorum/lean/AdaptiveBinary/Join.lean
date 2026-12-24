import AdaptiveBinary.WrapLe
import AdaptiveBinary.Stmt
import MoulinBinary.JoinSure
/-! Security of machine code under adaptive corruption, from that of the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor
open E2E (Y)

variable {C X τ F F' : Type} {an : C × X → Ans → Option Ans}
/-- As Steps, where both sides keep values related by R beside the world. -/
structure StepsR (O : Oracle) (bad : C × X → Nat) (an : C × X → Ans → Option Ans) (R : τ → τ → Prop)
    (st : (Num → Com) → World Store × τ → C × X → Orc (Ans × World Store × τ))
    (st' : (Num → Com) → World Store × τ → C → Orc (Ans × World Store × τ)) : Prop where
  nil : ∀ c, an c (.seen []) = some (.seen [])
  le : ∀ W w t t' c (g g' : Ans × World Store × τ → Rat), (∀ d, (W d).Fit) → bad c = 0 → Short w → R t t' → (∀ r, g r ≤ 1) →
    (∀ a a' w t t', Short w → R t t' → an c a = some a' → g (a', w, t') ≤ g' (a, w, t)) →
    (∀ a w t, an c a = none → w.flag = true → 1 ≤ g' (a, w, t)) → (under O (st W (w, t') c)).E g ≤ (under O (st' W (w, t) c.1)).E g'
theorem Steps.rel {O : Oracle} {bad st st'} (h : Steps (τ := τ) O bad an st st') : StepsR O bad an Eq st st' :=
  ⟨h.nil, fun W w t _ c g g' hW hc hw e h1 h2 h3 => e ▸ h.le W (w, t) c g g' hW hc hw h1 (fun a a' w t z => h2 a a' w t t z rfl) h3⟩
/-- fin ends the game on the machine, fin' that on the program. -/
structure Ends (O : Oracle) (R : τ → τ → Prop) (φ : F → F') (fin : F → State Store τ → Orc Bool) (fin' : F' → State Store τ → Orc Bool) : Prop where
  le : ∀ o W w t t', (∀ d, (W d).Fit) → Short w → R t t' → (under O (fin o (W, w, t'))).E ind ≤ (under O (fin' (φ o) (W, w, t))).E ind
  flag : ∀ o s, s.2.1.flag = true → 1 ≤ (under O (fin' o s)).E ind
theorem Short.shed {w : World Store} (h : Short w) (p : Id) : Short (w.shed p) := by
  unfold World.shed; split
  · refine ⟨fun q b e => ?_, fun q => ?_, h.files, h.procs⟩ <;> dsimp only [E2E.upd] at *
    · split at e; cases e; exact h.ek q b e
    · split; exact .nil; exact h.secret q
  · exact h
theorem late_leR [Inhabited F'] {O : Oracle} {bad R st st'} (h : StepsR (τ := τ) O bad an R st st') (cmd : C → Option (Cmd XQ)) {φ : F → F'}
    {fin fin'} (hf : Ends O R φ fin fin') (A : AdvA (C × X) F) : ∀ W w t t', A.Budget (·.cost bad 0) 0 → (∀ d, (W d).Fit) → Short w → R t t' →
    (under O ((A.via (adaptive (fun c => cmd c.1) st) (W, w, t')).bind fun r => fin r.1 r.2)).E ind ≤
      (under O (((wrapL an (A.bind fun o => .ret (φ o))).via (adaptive cmd st') (W, w, t)).bind fun r => fin' r.1 r.2)).E ind := by
  induction A with
  | ret o => exact fun W w t t' _ => hf.le o W w t t'
  | coin d k ih =>
    intro W w t t' hA hW hw r
    simp only [wrapL, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b W w t t' (hA b hb) hW hw r
  | ask c k ih =>
    intro W w t t' hA hW hw r
    have go := fun a W w t t' => ih a W w t t' ((hA.2 a).mono (Nat.sub_le ..))
    simp only [wrapL, Prog.via, Prog.bind]
    rw [bind_assoc', bind_assoc', under_bind, under_bind]
    cases c with
    | corrupt p =>
      simp only [bare, adaptive, under_ret, answerL, Option.elim]
      split
      · next e => exact go _ _ _ _ _ (fit_corruptible hW e) (hw.shed p) r
      · exact go _ _ _ _ _ hW hw r
    | base c =>
      simp only [bare, adaptive]
      split
      · rw [under_map, under_map]
        refine h.le _ _ _ _ _ _ _ hW (Nat.le_zero.1 hA.1) hw r (fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b)
          (fun a a' w t t' z r e => ?_) fun a w t e f => ?_
        · simp only [answerL, e, Option.map_some, Option.elim]
          exact go _ _ _ _ _ hW z r
        · simp only [answerL, e, Option.map_none, Option.elim, Prog.via, Prog.bind]
          exact hf.flag _ (W, w, t) f
      · simp only [under_ret, answerL, h.nil, Option.map_some, Option.elim]
        exact go _ _ _ _ _ hW hw r
theorem wins_leR [Inhabited F'] {bad R st st'} (h : ∀ O, StepsR (τ := τ) O bad an R st st') (cmd : C → Option (Cmd XQ)) {φ : F → F'}
    {fin fin'} (hf : ∀ O, Ends O R φ fin fin') (A : AdvA (C × X) F) {W t} (hA : A.Budget (·.cost bad 0) 0) (hW : ∀ d, (W d).Fit) (r : R t t) :
    chance (adaptive (fun c => cmd c.1) st) (W, start _, t) fin A ≤ chance (adaptive cmd st') (W, start _, t) fin' (wrapL an (A.map φ)) :=
  lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => late_leR (h O) cmd (hf O) A _ _ _ _ hA hW short_start r
theorem within_wrap [Inhabited F'] {cmd : C → Option (Cmd XQ)} {W z ν γ} {A : AdvA (C × X) F} (φ : F → F')
    (h : Within (fun c => cmd c.1) W A z ν γ) : Within cmd W (wrapL an (A.map φ)) z ν γ :=
  have ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨a, b, c, d, budget_wrapL (budget_map h1 _), budget_wrapL (budget_map h2 _), budget_wrapL (budget_map h3 _), budget_wrapL (budget_map h4 _),
    budget_wrapL (budget_map h5 _), budget_wrapL (budget_map h6 _)⟩
theorem below_le {x x' y D z e γ} (h : x ≤ x') (b : Below x' y D z e γ) : Below x y D z e γ := ⟨Rat.le_trans h b.1, b.2⟩
theorem bounds_le {x x' y D z ν γ} (h : x ≤ x') (b : Bounds x' y D z ν γ) : Bounds x y D z ν γ := ⟨below_le h b.1, b.2⟩

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
/-- The reductions for machine code: those for the program, on the wrapped adversary. -/
def liftA (an : C × X → Ans → Option Ans) [Inhabited F'] (φ : F → F') {R : Type 1} (red : (Num → Com) → AdvA C F' → Size → R) (W : Num → Com)
    (A : AdvA (C × X) F) : Size → R := red W (wrapL an (A.map φ))
variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hB hT
theorem stepsL (O : Oracle) : StepsR O (off B code) (answer tr) Twins (fun W s c => stepL (machine B code c.2) W s c.1) (stepL (prog code)) where
  nil _ := answer_nil
  le W w t t' c g g' hW hc hw r h1 h2 h3 := by
    simp only [stepL, under_map]
    refine step_le hB hT hW hc hw ⟨fun _ => h1 _, fun a a' w' s z e => h2 a a' w' _ _ s ?_ e, fun a w e f => h3 a w _ e f⟩
    cases c.1 <;> first | exact r | skip
    cases a <;> cases a' <;> first | exact r | exact z.elim | exact r.add _ fun _ => ⟨rfl, rfl, z⟩
/-- **Security of machine code.** -/
theorem secureA_on {red} (h : SecureA (fun e => opened (code e)) red) : SecureOnA B code (liftA (answer tr) id red) := fun W A z ν γ a b =>
  bounds_le (wins_leR (fun O => (steps0 hB hT O).rel) some (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
    simp only [won, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b (fun d => (a.1 d).1) rfl) (h W _ z ν γ (within_wrap id a))
theorem secureTA_on {red} (h : SecureTA (fun e => opened (code e)) red) :
    SecureOnTA B code fun W K => liftA (answerT tr) id (red · K) W := fun W K A z ν γ c a b =>
  bounds_le (wins_leR (fun O => (stepsT hB hT O K).rel) Timed.cmd (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
    simp only [wonT, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b (fun d => (a.1 d).1) rfl) (h W K _ z ν γ c (within_wrap id a))
end Threshold.Moulin.On
