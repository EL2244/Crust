import Sylvanite.Proof.Math.Uc.QIdealStart
import Sylvanite.Proof.Math.Uc.QIdealEval
import Sylvanite.Proof.Math.Uc.QIdealInv
import Sylvanite.Proof.Math.Uc.QIdealPlumb
import Sylvanite.Proof.Math.Uc.QIdealRare
/-! The POPRF ideal world of the wrapper is bounded by the ideal world of the functionality, up to guessed values. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak} {lim : ℕ∞} {α β γ : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {v : Bool} {T : Triple → O}

theorem answered (q) : Answered K X lim v T q := by
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
  exacts [h.elim, alike_key _, alike_corrupt _, alike_upkeep _, alike_eval _ _ _, alike_value _ _ _,
    alike_check _ _ _ _, alike_load _, alike_start _ _ _, alike_finish _ _]

variable (T) in
def RZ (a : ZP (S := S) X) (b : ZU (S := S) (O := O) X) : Prop :=
  b.1.1.1 = a.1.core ∧ RM S T (exS a.1.core) a.1.low.2 a.1.f a.2.1 b.1.1.2 b.1.2 b.2

theorem rel_step (q) {a : ZP (S := S) X} {b : ZU (S := S) (O := O) X} (hb : ¬ a.Bad) (hi : a.Inv₀)
    (h : RZ T a b) : Lift (fun o o' => o.2.Bad ∨ DM S (exS o.2.1.core) o.2.1.low.2 o.2.2.1 ∨
      (o.1 = o'.1 ∧ RZ T o.2 o'.2)) 0 ((zP K X lim q a).eval T) ((zU K X lim v q b).eval T) := by
  obtain ⟨o, s, m⟩ := a
  obtain ⟨⟨⟨_, n⟩, F⟩, u⟩ := b
  obtain ⟨rfl, h⟩ := h
  rw [zP, zU, eval_map, eval_map]
  refine Lift.map_iff ?_
  rcases q with q | q
  · have e₁ : ((wrapH (outer K lim) (.inl q) o).sim (stepP K X) s).eval T =
        (evS K X T (alone (ask q)) s).map fun x => ((x.1, o), x.2) := evS_map ..
    have e₂ : ((idealH K X lim v (.inl q) ((o.core, n), F)).sim (up K) u).eval T =
        (exU K T (inner (S := S) X (.inl q) n) F u).map
          fun x => ((x.1.1.1, (o.core, x.1.1.2), x.1.2), x.2) := by
      refine (evW_sim ..).trans ?_
      erw [exU_map, PMF.map_comp]; rfl
    rw [e₁, e₂]
    exact Lift.map_iff ((hash_lift h q).mono
      (fun _ _ e => .inr (e.imp_right fun e => ⟨e.1, rfl, e.2⟩)) le_rfl)
  · refine (answered q o s n F u (by simpa using fun e => hb (.inl e)) hi h).mono ?_ le_rfl
    rintro x y (e | e | e | e)
    exacts [.inl (.inl e), .inl (.inr (.inr (.inr e))), .inr (.inl e), .inr (.inr e)]

theorem couple {Z : Env M (fun _ => False) Leak α} (T : Triple → O) :
    Lift (fun a b => a.2.Bad ∨ (a.1 = b.1 ∧ ¬ Twice b.2.2.2)) 0 ((runP K X lim Z).eval T)
      ((runU K X lim v Z).eval T) := by
  obtain ⟨I, h₀, hI, hs⟩ := exists_inv (K := K) (X := X) (lim := lim) T
  rw [runP, runU, eval_sim, eval_sim]
  refine (run_until_bad (fun a b => I a ∧ RZ T a b) (ZP.Bad X) (fun _ => False) (bad_step T) (by simp)
    ?_ Z ⟨h₀, rfl, rfl, ?_⟩).mono ?_ le_rfl
  · rintro q a b ⟨hi, h⟩ hb -
    refine (rel_step q hb (hI a hi) h).mono_support fun o ho o' _ e => ?_
    rcases hs q a hi o ho with c | c
    · exact .inl c
    rcases e with e | ⟨i, hc, t, e⟩ | e
    exacts [.inl e, absurd ((hI _ c).safe i hc t) (not_le.2 e), .inr (.inr ⟨e.1, c, e.2⟩)]
  · constructor <;> simp [cntU, exS, cntS]
  · rintro a b (e | e | e)
    exacts [.inl e, e.elim, .inr ⟨e.1, e.2.2.2.2.once⟩]

theorem ideal_le {C : S.ClientSim} {L : S.Last} {reply setLens} {cKey cLoad cBlind cEval cFin cVal : ℕ}
    (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal)
    {Z : Env M (fun _ => False) Leak α} {qH u qU qE qV qL qS qF : ℕ}
    (X : Final.Simulator M (rom Q' R') Leak) (v : Bool) (hZ : Bound Z qH u qU qE qV qL qS qF)
    (E : α → Prop) :
    Pr (S.ideal X (wrapper K lim Z)) (fun o => E o.1 ∧ o.2 = false) ≤
      Pr (ideal S (lifted (W := World.rom Q R K.bytes) K X) v lim Z) E +
        (nIdeal S.nOut qE qV qS qF : ℕ) / (Fintype.card O : ℝ≥0∞) := by
  rw [ideal_runP h.out, Privacy.Pr_map, nIdeal, Nat.cast_add, ENNReal.add_div, ← add_assoc]
  refine (Privacy.Pr_mono (F := fun o => ((E o.1 ∧ ¬ o.2.Bad) ∨ o.2.2.1.2.2) ∨
    (o.2.2.2 ∧ o.2.1.Bad = false)) _ fun o _ e => ?_).trans ?_
  · have e₂ : o.2.1.Bad = false := e.2
    have e₁ : E o.1 := e.1
    simp only [ZP.Bad, e₁, e₂, Bool.false_eq_true]; tauto
  refine (Privacy.Pr_or ..).trans (add_le_add ((Privacy.Pr_or ..).trans (add_le_add ?_
    (guess_le h.out h.inj hZ))) (meet_le h.out h.inj hZ))
  refine le_trans ?_ (runU_ideal (v := v) E)
  refine ro_le_of_eval _ fun T _ => ?_
  simpa using (couple (v := v) T).pr_le fun a b e c => (e.resolve_left c.2).imp_left (· ▸ c.1)

end Sylvanite.Final.Uc.Wrap
