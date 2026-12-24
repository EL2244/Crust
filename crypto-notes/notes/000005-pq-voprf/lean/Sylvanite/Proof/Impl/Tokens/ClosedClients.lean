import Sylvanite.Spec.Tokens.Claims
import Sylvanite.Proof.Math.Tokens.MacQrom
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Spec.Final.Spent
import Sylvanite.Proof.Impl.Tokens.Unlink
import Sylvanite.Proof.Impl.Tokens.Hide
import Sylvanite.Proof.Math.Tokens.Proxy
/-!
The client claim `Unlinkable` from bounds on request privacy and verifiability (`Bounds`). Those bounds are given in
the ROM and the QROM.
-/
open ENNReal
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Final Final.Model Final.Scheme Sylvanite.Comp
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R} {S : Scheme Q R Leak} {k : Kind}

theorem drive_congr {G σ τ} {RG : G → Type} {g g' : ∀ q, σ → M.Prog (RG q × σ)}
    {st : ∀ q : M.E ⊕ Q, τ → PMF (SumR M.RE R q × τ)} (h : ∀ q s t, (g q s).run st t = (g' q s).run st t)
    (A : M.Adv G RG α) (s t) : (drive g A s).run st t = (drive g' A s).run st t := by
  rw [drive, drive, run_sim, run_sim]; congr 2; funext q s
  cases q
  exacts [rfl, congrArg _ (h ..)]

theorem ideal_same {S' S₀ : Scheme Q R Leak} (hM : M.Pointwise fun _ => True)
    (e : ∀ H pk r t x, (S'.fn pk r t x).eval H = (S.fn pk r t x).eval H) (lim) (A : M.Adv UQ (UQ.Ans Leak) Bool) :
    S₀.withClients lim (idealTokens S' k lim A) = S₀.withClients lim (idealTokens S k lim A) := by
  have f H s t x : (Tok.fresh S' s t x).eval H = (Tok.fresh S s t x).eval H := by
    simp only [Tok.fresh, eval_bind]; congr 1; funext n; congr 1
    cases s.valid.lookup _
    exacts [rfl, e ..]
  have r H s h : (renew S' s h).eval H = (renew S s h).eval H := by
    unfold renew; split
    exacts [by rw [eval_map, eval_map, f], rfl]
  have a H s q x : (renewAll S' s q x).eval H = (renewAll S s q x).eval H := by
    unfold renewAll; split
    exacts [by rw [eval_map, eval_map, r], by simp only [eval_bind, r], rfl]
  refine hM.run_eq fun H _ τ v t₀ => ?_
  simp only [idealTokens, serve_map, serve_wrap, at_run, run_map]
  rw [drive_congr fun q s t => ?_]
  simp only [through, idealClients, drive_bind, drive_map, drive_alone, run_map, run_bind]
  congr 2; funext o; congr 2
  exact (at_hon H v t₀ ..).trans ((congrArg _ (a ..)).trans (at_hon H v t₀ ..).symm)

/-- Bounds on the two games for adversaries within `stepCount`. -/
structure Bounds (S : Scheme Q R Leak) (M : Model Q R) (w : ℕ) (ε : Count → ℕ → ℝ≥0∞) (δ : ℕ → ℕ → ℝ≥0∞) : Prop where
  priv : ∀ (B : M.Adv (Cli Sides) (Cli.Ans Leak) Bool) h m t T, Model.Hashes B (h + 2 ^ 31 * t) → Calls B Cli.wLoad m →
    Calls B Cli.wStart m → Calls B Cli.wFinish m → (stepCount h m t).work + w * m ≤ T →
    S.privAdv B ≤ 2 * ε (stepCount h m t) T
  verif : ∀ (r : ℕ) (B : Env M Leak Unit) h m t T, EnvBound B (h + 2 ^ 31 * t) m m m →
    (stepCount h m t).work + w * m + r ≤ T → S.verifAdv r B ≤ δ r T + ε (stepCount h m t) T

theorem verif_unit (lim) (B : Env M Leak α) : S.verifAdv lim B = S.verifAdv lim ((fun _ => ()) <$> B) := by
  simp only [verifAdv, serve_map, bind_map_left]

theorem unlinkable (hM : M.Pointwise fun _ => True) (h : Laws S (2 ^ 31)) (x : Matches k S) {w ε δ}
    (b : Bounds S M w ε δ) (good) : Unlinkable (S.play good M) S k w ε δ := by
  obtain ⟨g, gc, ge⟩ := h.cheap
  have ρ := h.refines ge
  have cnt H : Counted (proxy S g) k.outputs H := x.outputs ▸ h.counted H
  have law H (_ : True) : Lawful (proxy S g) k H :=
    ⟨fun _ _ _ _ => (h.fn H ..).imp fun _ e => (ge ..).trans e, h.validate H, h.stored H, cnt H⟩
  have half (r : ℕ) (c : Bool) (A : M.Adv UQ (UQ.Ans Leak) Bool) {n m t T} (h₁ : Model.Hashes A n) (h₂ : Calls A UQ.steps m)
      (h₃ : Calls A UQ.shows t) (hT : (stepCount n m t).work + w * m + r ≤ T) :
      (proxy S g).verifAdv r (Un.toVerifR (proxy S g) k c A) + (proxy S g).privAdv (Un.toPrivR (proxy S g) k r c A) ≤
        δ r T + 3 * ε (stepCount n m t) T := by
    have s : Calls A Un.wStep m := h₂.mono_weight fun q => by cases q <;> rfl
    obtain ⟨p₁, p₂, p₃, p₄⟩ := Un.toPrivR_bound (proxy S g) k r c gc h₁ s
      (h₃.mono_weight fun q => by cases q <;> rfl)
    obtain ⟨v₁, v₂, v₃, v₄⟩ := Un.toVerifR_bound (proxy S g) k c h₁ s
    rw [verifAdv_same hM ρ, privAdv_same hM ρ, verif_unit]
    refine (add_le_add (b.verif r _ n m t T ⟨(v₁.mono le_self_add).map _, v₂.map _, v₃.map _, v₄.map _⟩ hT)
      (b.priv _ n m t T p₁ p₂ p₃ p₄ (by omega))).trans_eq (by ring)
  refine ⟨fun r c A n m t T h₁ h₂ h₃ hm hT => ?_, fun r A n m t T h₁ h₂ h₃ hT => ?_, fun A n m T h₁ h₂ hT => ?_⟩
  · have := Un.ideal_le (proxy S g) k r c hM law A (h₂.mono_weight fun q => by cases q <;> rfl) hm
    rw [withClients_same hM ρ, withClients_same hM ρ, ideal_same (S := S) hM ge] at this
    exact this.trans (half r c A h₁ h₂ h₃ hT)
  · have := Un.unlink_le (proxy S g) k r hM law A
    rw [unlinkAdv, withClients_same hM ρ, withClients_same hM ρ] at this
    refine this.trans (le_trans (le_of_eq ?_) ((add_le_add (half r false A h₁ h₂ h₃ hT)
      (half r true A h₁ h₂ h₃ hT)).trans_eq (two_mul _).symm))
    ring
  · have := Hd.hide_eq (proxy S g) hM (fun H _ => cnt H) A
    rw [hideAdv, hideGame, hideGame, withClients_same hM ρ, withClients_same hM ρ, privAdv_same hM ρ] at this
    have s : Calls A Hd.wStep m := h₂.mono_weight fun q => by cases q <;> rfl
    refine this.trans_le (b.priv _ n m 0 T (Hd.hideRed_hashes h₁) ?_ ?_ ?_ hT) <;>
      exact Hd.hideRed_calls (fun q => by cases q <;> simp [Cli.wLoad, Cli.wStart, Cli.wFinish]) s

theorem atClients {M : Model Bytes (Bridge.RB Bytes Block)} {I} {B : M.Adv (Cli I) (Cli.Ans Leak) α} {h m t}
    (a : Model.Hashes B (h + 2 ^ 31 * t)) (b : Calls B Cli.wLoad m) (c : Calls B Cli.wStart m) (d : Calls B Cli.wFinish m) :
    AtClients B (stepCount h m t) :=
  have z := Calls.zero B
  ⟨a, z, z, z, z, z, z, z, b.mono_weight fun q => by cases q <;> simp [Cli.shape, Cli.wLoad],
    c.mono_weight fun q => by cases q <;> simp [Cli.shape, Cli.wStart],
    d.mono_weight fun q => by cases q <;> simp [Cli.shape, Cli.wFinish]⟩

variable {S : Scheme Bytes (Bridge.RB Bytes Block) Leak} {X : S.ClientSim} {good} {x : Numbers}

theorem Bounds.rom {Z : Suite} [Nonempty (Fin Z.P.m)] {L Y} {C : Z.Setup} {red}
    (p : Secure (S.play good Rom) S X L Y C red x) (v : Verifiable (S.play good Rom) S X x) :
    Bounds S Rom (2 ^ 14) (fun n => x.client n.start) fun r _ => r / 2 ^ x.e where
  priv B _ _ _ T a b c d hT := p.priv B _ T (atClients a b c d) (by omega)
  verif r B _ _ _ T a hT := v.verif r B _ T (atClients a.hash a.load a.start a.finish) hT

theorem Bounds.qrom {Y w} (p : QPrivate (S.play good (Qrom Y)) S X x w) (v : QVerifiable (S.play good (Qrom Y)) S X x w) :
    Bounds S (Qrom Y) (2 ^ 14) (fun n => x.qsessions n.start (n.light w)) fun r _ => x.qtries r where
  priv B _ _ _ T a b c d hT := p.priv B _ T (atClients a b c d) (by omega)
  verif r B _ _ _ T a hT := v.verif r B _ T (atClients a.hash a.load a.start a.finish) hT

end Sylvanite.Impl.Tok
