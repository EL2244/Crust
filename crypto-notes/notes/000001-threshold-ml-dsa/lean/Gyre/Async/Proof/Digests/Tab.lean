import Gyre.Async.Proof.Arith.Base4
import Gyre.Async.Proof.Digests.Run
import Gyre.Async.Proof.Digests.TabSwap
import Gyre.Async.Proof.Keys.GoodAll
import Gyre.Async.Proof.Signing.Reduce
open Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical Filter
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L)

theorem lies_plain {τ : Place (V L) → V L} (h : Lies sidOf τ) : Lies sidOf (plain τ) := fun x c => by
  cases x <;> first | exact h _ c | exact zero_mem _
theorem fits_of (hp : p.Ok) (hB : Blind p) (t : Tabs L) (hu : ¬ Clash t.u.1) (hτ : Lies sidOf t.τ) (hυ : Lies (·.s) t.υ) :
    Fits p t := by
  refine ⟨hB, good_game p t.u t.H _ t.υ t.π (fun r => ?_) (lies_plain hτ) hυ ⟨hp.2.2.1, hp.2.2.2.1⟩ (binds_of hu)⟩
  rcases degree_cases r with e | e <;> rw [e]
  exacts [hp.2.2.2.2.1, hp.2.2.2.2.2]

theorem le_add_unbound {f g : Com → Coin.P Bool} (h : ∀ B, ¬ Clash B → Eqv (f B) (g B)) :
    Coin.Pr (Coin.unif Com >>= f) ≤ Coin.Pr (Coin.unif Com >>= g) + unbound := by
  have e : unbound = Coin.Pr (Coin.unif Com >>= fun B => pure (decide (Clash B))) := by
    rw [unbound_eq, Pr_eq, prob_unif]
    simp only [prob_decide]
  have top (y : Coin.P Bool) : prob y (fun _ => none) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one _ _)
  rw [e, Pr_eq, Pr_eq, Pr_eq, ← ENNReal.toReal_add (top _) (top _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, top _⟩) ?_
  simp only [prob_unif_bind, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun B => mul_le_mul' le_rfl ?_
  by_cases hu : Clash B
  · refine (prob_le_one _ _).trans (le_add_left ?_)
    rw [prob_decide]
    simp [ind, hu]
  · rw [(h B hu).prob]
    exact le_self_add

variable [Fintype L] (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (𝒜 : Adv L)
theorem gap_closed (hp : p.Ok) (hB : Blind p) (test : Test) {S : Game.Inputs L} (hS : Closed S.1.1 S.1.2.1) :
    |Coin.Pr (real p H Ex S 𝒜 test) - Coin.Pr (p.real H Ex S (wrap p 𝒜) test)| ≤ unbound := by
  let draw (Q : (Place (V L) → V L) → (MulCall (V L) → V L) → (SaltName (V L) → ℕ) → (PadName L → V L) → Coin.P Bool) : Coin.P Bool := do
    let a ← Coin.unif (S.1.1 → V L); let b ← Coin.unif (S.1.2.1 → V L); let c ← Coin.unif (S.1.2.2 → Fin (2 ^ 256))
    let d ← Coin.unif (S.2 → V L)
    Q (inField sidOf (table S.1.1 a)) (inField (·.s) (table S.1.2.1 b)) (bytes S.1.2.2 c) (table S.2 d)
  let f (u : Public) := draw fun τ υ ς π => do
    let (f, σ) ← (𝒜 u).serve (fun x σ => pure (serveS p ⟨u, H, τ, υ, ς, π⟩ x σ)) .init
    test (fun x => pure (H x)) (p.keysIn u (first p ⟨u, H, τ, υ, ς, π⟩) σ) f
  let g (u : Public) := draw fun τ υ ς π => do
    let (f, σ) ← (wrap p 𝒜 u).serve (fun x σ => pure (p.reply H τ υ ς ((p.game u H τ υ π).step .none) x σ)) .init
    test (fun x => pure (H x)) (p.keysIn u (p.game u H τ υ π) σ) f
  have h (u : Public) (hu : ¬ Clash u.1) : Eqv (f u) (g u) := by
    refine Eqv.symm ((Eqv.unif_bijective (turn_bij p hS) _).trans (Eqv.bind_right fun a _ => ?_))
    refine (Eqv.unif_bijective (turnMul_bij p (inField sidOf (table S.1.1 a)) hS) _).trans (Eqv.of_eq ?_)
    refine congrArg _ (funext fun b => congrArg _ (funext fun c => congrArg _ (funext fun d => ?_)))
    rw [table_turn p hS, table_turnMul p _ hS, field_retable p _ (lies_inField _ _), field_reMul]
    exact (run_key (fits_of p hp hB ⟨u, _, _, _, _, _⟩ hu (lies_inField _ _) (lies_inField _ _)) (𝒜 u) test).symm
  let f' (B : Com) : Coin.P Bool := Coin.unif (Omega → Game.Rho) >>= fun y => f (B, y, Ex)
  let g' (B : Com) : Coin.P Bool := Coin.unif (Omega → Game.Rho) >>= fun y => g (B, y, Ex)
  have h' (B : Com) (hu : ¬ Clash B) : Eqv (f' B) (g' B) := Eqv.bind_right fun y _ => h (B, y, Ex) hu
  have h1 := le_add_unbound h'
  have h2 := le_add_unbound fun B hu => (h' B hu).symm
  show |Coin.Pr (Coin.unif Com >>= f') - Coin.Pr (Coin.unif Com >>= g')| ≤ unbound
  rw [abs_le]
  constructor <;> linarith
theorem gap_often (hp : p.Ok) (hB : Blind p) (test : Test) :
    ∃ᶠ S in atTop, |Coin.Pr (real p H Ex S 𝒜 test) - Coin.Pr (p.real H Ex S (wrap p 𝒜) test)| ≤ unbound := by
  have _ : IsDirectedOrder (Game.Inputs L) := ⟨fun a b => ⟨((a.1.1 ∪ b.1.1, a.1.2.1 ∪ b.1.2.1, a.1.2.2 ∪ b.1.2.2),
    a.2 ∪ b.2), ⟨⟨Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left⟩,
      Finset.subset_union_left⟩, ⟨⟨Finset.subset_union_right, Finset.subset_union_right,
      Finset.subset_union_right⟩, Finset.subset_union_right⟩⟩⟩
  refine frequently_atTop.2 fun S => ?_
  obtain ⟨S', M', h1, h2, hc⟩ := exists_closed S.1.1 S.1.2.1
  exact ⟨((S', M', S.1.2.2), S.2), ⟨⟨h1, h2, le_rfl⟩, le_rfl⟩, gap_closed p H Ex 𝒜 hp hB test hc⟩
end Gyre.Async.Digests
