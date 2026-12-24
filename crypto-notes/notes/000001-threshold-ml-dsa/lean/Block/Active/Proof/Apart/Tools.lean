import Block.Active.Proof.Apart.Plan
import Common.OracleGames.Proof.Mean
/-! # Guessed tests, and functions drawn whole -/
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels Classical Function
open scoped ENNReal
variable {O X Y τ : Type} {RO : O → Type} {RX : X → Type} (E : Env O RO)

/-- The verdict is the program's own result. -/
abbrev closing (E : Env O RO) (p : Prog (O ⊕ X) (Two RO RX) Prop) (e : E.σ) : Prog X RX Prop := inside E.answer (fun a _ => .pure a) p e
/-- A host that passes the oracles on, and draws its other answers by `h`. -/
theorem serve_closing {k : (y : O ⊕ X) → τ → Prog O RO (Two RO RX y × τ)} (h : (x : X) → τ → PMF (RX x × τ))
    (e₁ : ∀ y t, k (.inl y) t = (·, t) <$> call y) (e₂ : ∀ x t e, lawWith E.answer (k (.inr x) t) e = (h x t).map (·, e))
    (p : Prog (O ⊕ X) (Two RO RX) Prop) (t : τ) (e : E.σ) :
    mean (lawWith E.answer (Prod.fst <$> p.serve k t) e) (fun r => ind r.1) = win h (closing E p e) t := by
  rw [mean_lawWith_map, mean_lawWith_serve]
  refine win_inside E.answer _ h (under E.answer k) (fun a b => (b, a)) (fun x a b => ?_) (fun x a b => ?_) _ (fun x a b => ?_) p e t
  · simp only [under, e₁, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · simp only [under, e₂, PMF.map_comp]; rfl
  · exact (mean_pure a fun _ => ind x).symm.trans (by simp only [mean_pure])
theorem via_closing {k : (y : O ⊕ X) → Prog O RO (Two RO RX y)} (g : (x : X) → RX x) (e₁ : ∀ y, k (.inl y) = call y)
    (e₂ : ∀ x, k (.inr x) = pure (g x)) (p : Prog (O ⊕ X) (Two RO RX) Prop) (e : E.σ) :
    mean (lawWith E.answer (p.via k) e) (fun r => ind r.1) = win (fun x (_ : Unit) => .pure (g x, ())) (closing E p e) () := by
  rw [← serve_closing E (k := fun y t => (·, t) <$> k y) _ (fun y t => by rw [e₁]) fun x t e => by
    rw [e₂]; exact (PMF.pure_map (·, e) (g x, ())).symm, serve_still, Functor.map_map, id_map']
theorem lookup_law [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X) (e : E.σ) :
    lawWith E.answer (Suite.lookup T x) e = (value (unif Y) T x).map (·, e) := by
  unfold Suite.lookup
  cases h : T x with
  | some v => rw [value_some_r _ h, PMF.pure_map]; rfl
  | none => rw [value_none_r _ h]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl

theorem guess : Guess := fun O X Tag RO _ _ E p n hp => by
  let tst (y : X × Tag) : Prog (Tags.Call X Tag) Tags.Call.Ans Prop := call (Tags.Call.test y.1 y.2)
  have ideal (D : Prog (X × Tag) (fun _ => Prop) Prop) :
      win (Tags.host false) (D.via tst) (fun _ => none) = win (fun _ (_ : Unit) => .pure (False, ())) D () := by
    induction D with
    | ret a => exact (win_ret ..).trans (win_ret ..).symm
    | draw l k ih => exact (win_draw ..).trans (.trans (mean_congr _ fun b _ => ih b) (win_draw ..).symm)
    | ask x k ih =>
      refine (win_ask _ (Tags.Call.test x.1 x.2) _ _).trans (.trans ?_ (win_ask ..).symm)
      simp only [Tags.host, Bool.false_eq_true, if_false, mean_pure, reduceCtorEq]
      exact ih _
  have step (e : E.σ) : mean (lawWith E.answer (Prod.fst <$> p.serve probe fun _ => none) e) (fun r => ind r.1) ≤
      mean (lawWith E.answer (p.via refuse) e) (fun r => ind r.1) + n * (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
    rw [serve_closing E (fun y T => Tags.host true (.test y.1 y.2) T) (fun _ _ => rfl) fun x t e => by
        simp only [probe, lawWith_map, lookup_law, Tags.host, if_true, PMF.map_comp]; rfl,
      via_closing E (fun _ => False) (fun _ => rfl) fun _ => rfl, ← ideal]
    refine le_of_eq_of_le ?_ (Tags.win_le ((closing E p e).via tst) (n := n) ?_ _)
    · simp only [win, lawWith_via, tst, lawWith_call]
    · exact (Prog.Calls.via (k := 1) (o := fun _ => true) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
        (calls_inside _ _ (hp.of_le fun y => by cases y <;> exact id) e)).mono (one_mul n).le
  have fin : (n * (Fintype.card Tag : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine (toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) fin ((mean_mono _ fun e _ => step e).trans_eq (mean_add_const ..))).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
theorem fixed : Fixed := fun O X Y RO _ _ E p p' h => by
  have lazily (q : Prog (O ⊕ X) (Two RO fun _ => Y) Prop) (e : E.σ) : mean (lawWith E.answer (aside (fun _ => unif Y) q) e) (fun r => ind r.1) =
      avg (lazy (fun _ => unif Y) (closing E q e) fun _ => none) ind := by
    rw [aside, serve_closing E (ro fun _ => unif Y) (fun _ _ => rfl) fun x t e => ?_, lazy_eq_lawWith, avg_eq_mean, mean_map, win]
    · rfl
    cases c : t x with
    | some v => rw [ro_some _ c, PMF.pure_map]; simp only [keeps, c]; rfl
    | none => rw [ro_none _ c]; simp only [keeps, c, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  have still (g : X → Y) (q : Prog (O ⊕ X) (Two RO fun _ => Y) Prop) (e : E.σ) :
      avg (Common.fixed g (closing E q e)) ind = mean (lawWith E.answer (q.via (fixing g)) e) fun r => ind r.1 := by
    rw [via_closing E g (fun _ => rfl) fun _ => rfl, fixed_eq_lawWith, avg_eq_mean, mean_map]; rfl
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  rw [lazily, lazily]
  exact averaged X Prop Prop _ _ _ _ ind ind fun g => (still g p e).trans_le ((h g _ E.answer e).trans (still g p' e).ge)
end MoulinBlock.EngineWire.Apart
