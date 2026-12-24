import Sylvanite.Proof.Math.Oracle.Hidden
import Sylvanite.Proof.Math.Protocol.Omu.IdealAlg
import Sylvanite.Proof.Math.Protocol.Omu.IdealEager
import Sylvanite.Proof.Math.Protocol.Omu.IdealWeight
import Sylvanite.Proof.Math.Protocol.Omu.IdealWin
import Sylvanite.Proof.Math.Protocol.Omu.Hard
/-! One-more unforgeability when the symbols are uniform and independent. -/
open ENNReal
namespace Sylvanite.Suite
open Params Hidden
variable {S : Suite} {ε₁ εT : ℝ≥0∞}

/-- With random symbols, a forger must guess a symbol or an output, or find a collision. -/
theorem extPlay_ideal_le (hS : S.H.Spread ε₁ εT)
    (hl : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l) {A : S.OmuAdv} {qH qE qV : ℕ}
    (hA : A.Bounded qH qE qV) (ext : S.Ext) (k : S.Pub) {L : S.Logs} (hL : Fresh L) :
    Pr ((PMF.uniformOfFintype (S.SymQ → S.P.Mu)).bind fun G =>
        (S.extPlay A ext k L).eval fun q => (G q : S.P.F)) (· = true)
      ≤ idealBound S ε₁ εT qH qE qV := by
  rw [eagerEq A ext k L hL]
  exact (ex_mono _ fun ω _ => realWin_le (validBets hS hl) ω A ext k L).trans
    (betsLe _ _ _ (weightLe S ε₁ εT A ext k L qH qE qV hA hL))

theorem Setup.play_ideal_le (hS : S.H.Spread ε₁ εT)
    (hl : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l) (C : S.Setup) {qH qE qV T₀ : ℕ}
    (hA : C.A.Bounded qH qE qV) (hL : ∀ L ∈ C.DL.support, S.Leftover T₀ L) (A : S.P.MatA) (mat : S.P.PubMat) :
    (Ex (PMF.uniformOfFintype (S.SymQ → S.P.Mu)) fun G =>
        Pr ((C.play A mat).eval fun q => (G q : S.P.F)) (· = true))
      ≤ idealBound S ε₁ εT qH qE qV := by
  simp only [Setup.play, Comp.eval_bind, Comp.eval_coin, pr_bind_ex]
  iterate 6 (rw [ex_comm]; refine ex_le_of_le _ fun _ _ => ?_)
  rename_i L₀ hL₀ seed _ raw _ ρ _ z _ o _
  obtain ⟨_ | π, Lpk⟩ := o
  · simp [ex_const]
  · simp only [onLogs, Comp.eval_bind, Comp.eval_coin, pr_bind_ex]
    rw [ex_comm]
    refine ex_le_of_le _ fun o ho => ?_
    rw [← pr_bind_ex]
    refine extPlay_ideal_le hS hl hA _ _ fun x hx => ?_
    simp only [hash, Comp.run_ask, rom, sumH, PMF.support_map, Set.mem_image] at ho
    obtain ⟨u, hu, rfl⟩ := ho
    have base : ∀ x ∈ (⟨.expA seed, raw⟩ :: L₀.1 : Log S.HQ S.HR),
        (∃ s, x.1 = .expA s) ∨ ∃ pk π, x.1 = .kid pk π := fun x hx =>
      Or.inl ((List.mem_cons.1 hx).elim (fun e => ⟨seed, by rw [e]⟩) ((hL L₀ hL₀).1 x))
    rcases mem_support_ro _ hu with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp only [e] at hx
    · exact base x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr ⟨_, _, rfl⟩
      · exact base x hx

theorem Setup.ideal_le (hS : S.H.Spread ε₁ εT)
    (hl : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l) (C : S.Setup) {qH qE qV T₀ : ℕ}
    (hA : C.A.Bounded qH qE qV) (hL : ∀ L ∈ C.DL.support, S.Leftover T₀ L) :
    C.ideal true ≤ idealBound S ε₁ εT qH qE qV := by
  rw [← pr_true_eq]
  simp only [Setup.ideal, Setup.playUniform, Comp.eval_bind, Comp.eval_coin, pr_bind_ex]
  iterate 4 (rw [ex_comm]; refine ex_le_of_le _ fun _ _ => ?_)
  exact C.play_ideal_le hS hl hA hL _ _

end Sylvanite.Suite
