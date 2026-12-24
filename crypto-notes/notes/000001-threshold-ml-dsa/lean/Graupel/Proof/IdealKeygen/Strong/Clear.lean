import Graupel.Proof.IdealKeygen.Ranged
import Graupel.Proof.IdealKeygen.Strong.MsisCounts
import Graupel.Proof.Tamper.Strong.Clear
open Common.Hop
/-! # Graupel after the ideal key generation: the record in the clear -/
noncomputable section
namespace Graupel.IdealKeygen.Strong.Reading
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Release (Entry)
open Graupel.Release.Marks (Mark)
open Graupel.Tamper (Change Short bm)
open Graupel.Tamper.Release (Test Opens Clear)
open Graupel.Tamper.Release.Reading (Now)
open Graupel.Tamper.Strong.Reading (pr_le rest_eq)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type} (win : List Mark → Goal (scheme F T N) α)
attribute [local irreducible] Short

/-- The rest of the game, from the state s. -/
def rest (test : Test E) (p : Prog (Call F T N) (Reply F T N) α) (s : Bool × Now F T N × List Entry) :
    Prog Oracle Oracle.Ans Prop :=
  p.serve (answer F T N C test) s >>= fun r => Tamper.Strong.Reading.gated F T N win r.1 r.2.2
theorem rest_live (test p u) : rest F T N C win test p (true, u) = Tamper.Strong.Reading.rest F T N C win test (erase p) u := by
  induction p generalizing u with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b u)
  | ask x k ih =>
    rcases x with x | c
    · refine (Law.bind_assoc ..).trans ((bm ..).trans (Eq.trans ?_ (Law.bind_assoc (Tamper.Release.answer F T N C test x u) ..).symm))
      exact bind_congr fun r => ih r.1 r.2
    · exact ih none u
/-- The evaluator is right after each draw and each change that passes. -/
def Right (κ : Keys) : Prop := ∀ c : Choice, ∀ κ' ∈ (c.draw κ).support, ∀ d : Change, Short (d.moved κ') → E.Right (d.moved κ')
theorem before_eq (g) {κ : Keys} (right : Right (E := E) κ) {w : Config (scheme F T N)} {p : Party → Secrets}
    (table : ∀ i, (p i).table = κ.table) (idle : ∀ i, w.state i = (⟨p i, fun _ => .idle, fun _ => none⟩ : State E)) (q) :
    fixed g (rest F T N C win Clear q (false, (false, κ, w), [])) = fixed g (rest F T N C win Opens q (false, (false, κ, w), [])) := by
  induction q with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih =>
    have step (test) : rest F T N C win test (.ask x k) (false, (false, κ, w), []) =
      answer F T N C test x (false, (false, κ, w), []) >>= fun r => rest F T N C win test (k r.1) r.2 := Law.bind_assoc ..
    rw [step, step]
    rcases x with ((z | _ | _ | _) | _) | c
    · rw [answer_oracle, answer_oracle]; exact ih _
    any_goals exact ih _
    refine PMF.ext fun v => (PMF.bind_apply ..).trans (Eq.trans (tsum_congr fun κ' => ?_) (PMF.bind_apply ..).symm)
    by_cases m : κ' ∈ (c.draw κ).support
    swap; · rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]
    refine congrArg (fun u => _ * fixed g u v) ((rest_live ..).trans ((rest_eq F T N C win _ _ [] [] ?_).trans (rest_live ..).symm))
    obtain ⟨b, Γ, u, -, e⟩ := of_draw m
    refine .inr ⟨rfl, fun i => { p i with table := fill b (p i).table }, fun i => ?_, (if_neg nofun).mpr ⟨right c κ' m, fun i => ?_⟩⟩
    · rw [e]; exact congrArg (fill b) (table i)
    · rw [e]; exact congrArg (fillState b) (idle i)
variable (A : Given E → Prog (Call F T N) (Reply F T N) α)
/-- The game from the dealer's keys on. -/
def fromKeys (test : Test E) (κ : Keys) : Prog Oracle Oracle.Ans Prop := do
  let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E := ⟨Graupel.Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩
  rest F T N C win test (A (hide (κ.table, fun i => if i ∈ C then some (state i) else none)))
    (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩), [])
theorem success_eq (test : Test E) : (course F T N C test).success C win A =
    (Env.random Oracle.dist).Pr (keyGen >>= fromKeys F T N C win A test) := by
  let p := Tamper.opening F T N C >>= fun y => (A (hide y.1)).serve (answer F T N C test) (false, (false, y.2), [])
  have e : (course F T N C test).success C win A = (Env.random Oracle.dist).Pr (p >>= fun r =>
      (fun won => (r.2.2.1.1 ∧ Short r.2.2.1.2.1) ∧ won) <$> win (Tamper.Strong.blank r.2.2.2) r.1 r.2.2.1.2.2) :=
    congrArg (Env.random Oracle.dist).Pr ((bm ..).trans (Law.bind_assoc ..).symm)
  have last (g) (r : α × Bool × Now F T N × List Entry) : fixed g ((fun won => (r.2.2.1.1 ∧ Short r.2.2.1.2.1) ∧ won) <$>
      win (Tamper.Strong.blank r.2.2.2) r.1 r.2.2.1.2.2) =
      fixed g (Tamper.Strong.Reading.gated F T N win r.1 r.2.2) := by
    unfold Tamper.Strong.Reading.gated
    split_ifs with u
    · simp only [u, and_self, true_and, id_map']
    · simp only [u, false_and, fixed_map]
      exact PMF.map_const ..
  refine e.trans ((le_antisymm (pr_le (leaves_true _) fun g r _ => (congrArg (· True) (last g r)).le)
    (pr_le (leaves_true _) fun g r _ => (congrArg (· True) (last g r)).ge)).trans ?_)
  exact congrArg (Env.random Oracle.dist).Pr ((Law.bind_assoc _ _ _).trans ((Law.bind_assoc _ _ _).trans
    ((Law.bind_assoc keyGen _ _).trans rfl)))
omit F T N C win A in
/-- Two games that agree at each table on all keys outside a set of chance ε. -/
theorem near {f f' : Keys → Prog Oracle Oracle.Ans Prop} {bad : Keys → Prop} {ε : ℝ} (pos : 0 ≤ ε)
    (same : ∀ g κ, ¬ bad κ → fixed g (f κ) = fixed g (f' κ)) (h : keyGenDist.toOuterMeasure {κ | bad κ} ≤ .ofReal ε) :
    (Env.random Oracle.dist).Pr (keyGen >>= f) ≤ (Env.random Oracle.dist).Pr (keyGen >>= f') + ε := by
  refine le_trans (pr_le (f' := fun κ => if bad κ then f κ else f' κ) (leaves_true _) fun g κ _ => ?_)
    (Tamper.Release.Reading.near pos (fun κ u => if_neg u) h)
  split_ifs with u
  exacts [le_rfl, (congrArg (· True) (same g κ u)).le]
end Graupel.IdealKeygen.Strong.Reading
namespace Graupel.IdealKeygen.Strong
open Common Reading
theorem inClear : InClear := fun E F T N C A ε pos right => by
  have same (g) (κ : Keys) (u : ¬ ∃ b Γ w, let κ' : Keys := { κ with table := fill b κ.table, Γ, sk := (κ.sk.1, w) }
      ∑ k, (Γ k - gammaCentre κ.s k) ^ 2 ≤ 12230 ^ 2 ∧ Tamper.Short κ' ∧ ¬ E.Right κ') :
      fixed g (fromKeys F T N C (Graupel.Release.Marks.pointGoal F T N) A Tamper.Release.Clear κ) =
        fixed g (fromKeys F T N C (Graupel.Release.Marks.pointGoal F T N) A Tamper.Release.Opens κ) := by
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun K => before_eq F T N C _ g
      (p := Graupel.Release.dealt F T N κ a K) (fun c κ' m d pass => ?_) (fun _ => rfl) (fun _ => rfl) _))
    obtain ⟨b, Γ, w, near, rfl⟩ := of_draw m
    exact by_contra fun v => u ⟨(b.1 + d.sk, b.2 + d.ok), Γ + d.gamma.1, w + d.seed, moved_near near d.gamma, pass, v⟩
  have a := near pos same right
  have b := near pos (fun g κ u => (same g κ u).symm) right
  rw [← success_eq, ← success_eq] at a b
  exact abs_le.2 ⟨by unfold forge; linarith, by unfold forge; linarith⟩
end Graupel.IdealKeygen.Strong
