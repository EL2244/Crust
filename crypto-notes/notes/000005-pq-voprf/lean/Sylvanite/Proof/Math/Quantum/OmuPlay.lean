import Sylvanite.Spec.Math.Quantum.OmuPlay
import Sylvanite.Proof.Math.Quantum.OmuAt
import Sylvanite.Proof.Math.Quantum.OmuNeeds
import Sylvanite.Proof.Math.Quantum.PlayKey
/-!
Pieces of the quantum step from KeyGen to uniform symbols: the experiment with fixed symbols, the view from the key
proof's oracle, the zero-knowledge step, and the hypotheses `QKeyHyp` it asks of a suite.
-/
open ENNReal
namespace Sylvanite.Suite
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {M : Reg S.Q}

/-- Symbol calls answered by `G`. -/
def fixSym (G : S.SymQ → S.P.F) : ∀ x : S.HS, S.M (S.HSR x)
  | .inl q => ask q
  | .inr s => pure (G s)

/-- The experiment with the symbols `G`. -/
def After.withSym (B : S.After M) (G : S.SymQ → S.P.F) (k : S.Pub) : Prog S.R M S.Q S.R Bool :=
  (B k).subst (underS (fixSym G))

theorem After.eval_sym (B : S.After M) (G) (k : S.Pub) (L : S.Logs) :
    (B.sym k L).eval G = ((den ask (B.withSym G k)).run S.rom L).map Prod.fst := by
  have h := den_subst (hash := fun q => ask (Q := S.HS) (R := S.HSR) (.inl q)) (fixSym G) (B k)
  rw [After.sym, eval_map, eval_sim]
  refine Eq.trans ?_ (congrArg (fun c => (c.run S.rom L).map Prod.fst) h)
  rw [run_subst]
  congr 2
  funext x L
  rcases x with q | s <;> simp [keepR, fixSym, PMF.pure_map]

theorem After.sym_qbound {B : S.After M} {T n : ℕ} (h : B.Bounded T n) (k L) :
    (B.sym k L).QBound n :=
  (cost_keepR _ (cost_den (fun q => Cost.ask (w := Sum.elim (fun _ => 0) fun _ => 1)
    (R := S.HSR) (.inl q)) (h k).2) _).map _

/-- Seen from the key proof's oracle, a quantum program is a quantum program. -/
theorem exists_pk (M : Reg S.Q) : ∃ M' : Reg S.pk.Q, ∀ (c : Prog S.R M S.Q S.R Bool) (T : ℕ),
    c.Cost (weight 1 wPk) T → ∀ L₁ L₂, ∃ c' : Prog S.pk.R M' S.pk.Q S.pk.R Bool,
      c'.Cost (weight 1 fun _ => 1) T ∧ ∀ L₃, ((den ask c).run S.rom (L₁, L₂, L₃)).map Prod.fst =
        ((den ask c').run S.pk.ro L₃).map Prod.fst := by
  let _ : ∀ q, Fintype (SumR S.cl.R S.pk.R q) := fun q => by cases q <;> infer_instance
  have _ : ∀ q, Nonempty (SumR S.cl.R S.pk.R q) := fun q => by cases q <;> infer_instance
  obtain ⟨M₁, h₁⟩ := needRestrict (R₁ := S.HR) (R₂ := SumR S.cl.R S.pk.R) M
  obtain ⟨M₂, h₂⟩ := needRestrict (R₁ := S.cl.R) (R₂ := S.pk.R) M₁
  refine ⟨M₂, fun c T hc L₁ L₂ => ?_⟩
  obtain ⟨c₁, hc₁, e₁⟩ := h₁ c (Sum.elim (fun _ => 0) fun _ => 1) T (by
    convert hc using 2; funext q; rcases q with q | q | q <;> rfl) L₁
  obtain ⟨c₂, hc₂, e₂⟩ := h₂ c₁ _ T hc₁ L₂
  refine ⟨c₂, hc₂, fun L₃ => ?_⟩
  rw [rom_out, Logs.one, out_join, e₁, out_join, e₂]
  rfl

variable {X : S.pk.Sim} {δ : ℕ → ℕ → ℝ≥0∞} {T₀ T n : ℕ}

theorem After.zkStep {B : S.After M} (hB : B.Bounded T n) (hz : X.ZKFirst S.HonPk δ) (Z r DL) :
    (B.toPlay X Z r DL).ZkStep T₀ (δ T₀ T) := by
  intro pk A c hon m L hL
  obtain ⟨M', hM⟩ := exists_pk M
  let P : Option S.pk.Proof → Prog S.R M S.Q S.R Bool := fun
    | none => pure false
    | some π => liftR (hash (.kid pk π)) >>= fun kid => B.withSym (symK c.k) ⟨pk, π, kid, A⟩
  have hP : ∀ π, (P π).Cost (weight 1 wPk) T := by
    rintro (_ | π)
    · exact .pure _ _
    · refine (cost_hash (w := wPk) (fun _ => rfl) _).liftR.bind' (fun kid => ?_) (Nat.zero_add _).le
      refine cost_underS (fun x => ?_) (hB _).1
      rcases x with (q | q | q) | s
      exacts [Cost.ask (w := wPk) _, Cost.ask (w := wPk) _, Cost.ask (w := wPk) _, .pure _ _]
  have eP : ∀ π L, (pafter (B.toPlay X Z r DL) pk A π L).eval (symK c.k) =
      ((den ask (P π)).run S.rom L).map Prod.fst := by
    rintro (_ | π) L
    · simp [pafter, P, den, PMF.pure_map]
    · simp only [pafter, P, den_liftR_bind, onLogs, eval_bind, eval_coin, run_bind, PMF.map_bind,
        After.toPlay, After.eval_sym]
  choose D hD eD using fun π => hM (P π) T (hP π) L.1 L.2.1
  have h := (hz.close pk A c.wit m hon T₀ T L.2.2 hL M' D hD (· = true)).1
  simp only [run_bind, PMF.map_bind, pr_bind_ex, ← eD] at h
  simp only [run_liftPk, ex_map, eP]
  exact h

variable {cp' cv' : ℕ} {b Ck : ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞} {Z : PMF X.Z}
  {r : S.P.MatA → PMF S.H.RA}

/-- What the steps from KeyGen to uniform symbols ask of a suite. -/
structure QKeyHyp (X : S.pk.Sim) (Z : PMF X.Z) (r : S.P.MatA → PMF S.H.RA) (cp' cv' : ℕ)
    (δ : ℕ → ℕ → ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞) (Ck : ℝ≥0∞) : Prop where
  pkCosts : S.pk.Costs cp' cv'
  zk : X.ZKFirst S.HonPk δ
  mono : Monotone φ
  hides : S.PkHides X Z φ
  expands : S.ExpandsUniformly r
  key : ∀ a, S.Dk a ≤ Ck * PMF.uniformOfFintype S.P.F a

end Sylvanite.Suite
