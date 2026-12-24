import Sylvanite.Proof.Math.Quantum.OmuNum
/-!
One-more unforgeability with a finer count: the terms in `2 ^ -level` are charged only for the calls
that can complete a bad challenge or guess a symbol.
-/
open ENNReal
namespace Sylvanite

theorem Comp.Cost.div {Q α : Type} {R : Q → Type} {w : Q → ℕ} {c : Comp Q R α} {a n : ℕ} (ha : 0 < a)
    (h : c.Cost (fun q => a * w q) n) : c.Cost w (n / a) := by
  induction h with
  | pure => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ ih
  | query q k n _ ih => rw [Nat.mul_add_div ha]; exact .query _ _ _ ih

namespace Suite
open Quantum Params Privacy
open Sylvanite.Comp hiding pure
variable {S : Suite} {M : Reg S.Q}

/-- Four for a final or check hash, `c q` for a query to the client proof's oracle. -/
def heat (c : S.cl.Q → ℕ) : S.Q → ℕ
  | .inr (.inl q) => c q
  | q => 4 * G9.wLast q

def OQ.heat (c : S.cl.Q → ℕ) (e : ℕ) : S.OQ → ℕ
  | .hash q => Suite.heat c q
  | q => e * q.wE

/-- These weights, with four for a superposition query and `e` for a request, add up to at most `H`. -/
def QOmuAdv.Hot (A : S.QOmuAdv M) (c : S.cl.Q → ℕ) (e H : ℕ) : Prop :=
  ∀ pk π, (A pk π).Cost (weight 4 (OQ.heat c e)) H

variable {A : S.QOmuAdv M} {E : S.QExtractor} {c : S.cl.Q → ℕ} {cc e H qH qE qV T₀ cp' cv' : ℕ}
  {dl₀ cm δ : ℕ → ℕ → ℝ≥0∞} {dl : ℕ → ℕ → ℕ → ℝ≥0∞}

theorem QOmuAdv.whole_hot (hA : A.Hot c e H) (he : cc ≤ e) (k) :
    (A.whole k).Cost (weight 4 (ProofSys.wHot c cc)) H :=
  (cost_trans _ _ (cost_transC _ _ _ _
    (by rintro (q | q | q) <;> simp [ProofSys.wHot, toV, heat, OQ.heat])
    (fun _ _ _ _ _ => by simpa [ProofSys.wHot, OQ.wE, OQ.heat] using he) fun _ _ _ => Nat.zero_le _)
    (hA _ _) _).bind (m := 0) fun o => (cost_finalC (fun _ => rfl) o).liftR

theorem QOmuAdv.extract_last (hE : E.Sound S.RelCl dl₀ cm) (hA : A.Hot c e H) (k) :
    (A.extract E k).Cost (weight 1 (Sum.elim G9.wLast fun _ => 0)) (H / 4) := by
  let v : S.OQ → ℕ := fun | .hash q => G9.wLast q | _ => 0
  refine (Cost.sim (cost_step hE _ 1 le_rfl _) (cost_trans (v := v) _ _ (cost_transC _ _ _
    v ?_ ?_ ?_) (Cost.div (by omega)
      ((hA k.pk k.π).mono_weight ?_)) _) _).map _
  · rintro (q | q | q) <;> simp [wOut, toV, v]
  · intros; simp [wOut, G9.wLast]
  · intros; simp [wOut]
  · rintro ((_ | _) | ((q | q | q) | _ | _)) <;> simp [weight, heat, G9.wLast, OQ.heat, v]

theorem omuPlay_le_fine (sk : S.ServerKey) (hE : E.Sound S.RelCl dl₀ cm) (hF : E.Fine c cc dl cm)
    (hk : Decrypts sk) (hA : A.Bounded qH qE qV) (hH : A.Hot c e H) (he : cc ≤ e) {L : S.Logs}
    (hL : L.2.1 = []) :
    rt (Pr ((S.omuPlay A.den sk).run S.rom L) (·.1 = true)) ≤
      rt (Pr (((A.extract E).play.sym sk.pub L).eval (symK sk.coins.k)) (· = true)
        + dl H qH qE ^ 2) + cm qH qE := by
  refine (rt_mono (omuPlay_le_whole sk A hL)).trans ((hF _ _ _ _ _ _ (A.whole_hot hH he _)
    (A.whole_hash hA _) (A.whole_ver hA _) (decServer sk) () L.one (·.1 = true)).trans ?_)
  gcongr
  refine rt_mono ?_
  gcongr
  have h := needP (fun H => eval_extract sk H hE hk A) L.one
  rw [After.eval_sym, rom_out]
  rwa [Sylvanite.out, Pr_map] at h

theorem rt_omuAdv_fine {X : S.pk.Sim} {Z : PMF X.Z} {r : S.P.MatA → PMF S.H.RA} (hN : S.P.NoWrap)
    (hE : E.Sound S.RelCl dl₀ cm) (hF : E.Fine c cc dl cm) (hA : A.Bounded qH qE qV)
    (hH : A.Hot c e H) (he : cc ≤ e) (DL) :
    rt (S.omuAdv A.den) ≤ rt (Ex (S.keyGen.run S.rom S.noLogs)
      (pwon ((A.extract E).play.toPlay X Z r DL)) + dl H qH qE ^ 2) + cm qH qE := by
  rw [omuAdv, run_bind, pr_bind_ex, ← ex_const (S.keyGen.run S.rom S.noLogs) (dl H qH qE ^ 2),
    ← ex_add]
  refine rt_Ex_le_add _ fun o ho => ?_
  have h₁ := keyGen_cl_nil o ho
  have h₂ := Ends.support keyGen_ends _ _ o ho
  obtain ⟨_ | sk, L⟩ := o
  · rw [pr_eq_zero (by simp)]; simp [rt]
  · exact omuPlay_le_fine sk hE hF (keysDecrypt hN sk (h₂ sk rfl).1 (h₂ sk rfl).2) hA hH he h₁

end Suite
end Sylvanite
