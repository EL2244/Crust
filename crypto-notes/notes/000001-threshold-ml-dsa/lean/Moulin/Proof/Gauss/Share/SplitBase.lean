import Common.Hops.Proof.Logged
import Common.Tools.Prog
import Shared.Gauss.Text
open Common.Hop
noncomputable section
namespace Shared.Gauss.Share
open Classical Function Common
open scoped ENNReal
variable {I Q Z α β γ σ τ D : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

variable (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β) (A : I → Prog Q R α)
theorem chance_map (E : β → Bool) : (Game.on ν f h fun a s => E <$> l a s).chance A =
    (avg (lazy ν (play f h l A) fun _ => none) fun b => indB (E b)).toReal := by
  rw [chance_on, play_map, lazy_map, map_true]
theorem on_split (E E₁ E₂ : β → Bool) (e : ∀ b, E b → E₁ b ∨ E₂ b) : (Game.on ν f h fun a s => E <$> l a s).chance A ≤
    (Game.on ν f h fun a s => E₁ <$> l a s).chance A + (Game.on ν f h fun a s => E₂ <$> l a s).chance A := by
  have fin (E : β → Bool) (q : PMF β) : (avg q fun b => indB (E b)) ≠ ⊤ := map_true q E ▸ PMF.apply_ne_top _ _
  rw [chance_map, chance_map, chance_map, ← ENNReal.toReal_add (fin _ _) (fin _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _ _, fin _ _⟩) ?_
  unfold avg
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  rw [← mul_add]
  have one (x y z : Bool) (h : x → y ∨ z) : indB x ≤ indB y + indB z := by
    revert h; cases x <;> cases y <;> cases z <;> simp [indB]
  exact mul_le_mul_right (one _ _ _ (e b)) _
variable (watch : Z → Bool)
theorem leaves_logger {P : β → Prop} {p : Prog Z V β} (hp : Leaves P p) (L : Seen V) :
    Leaves (fun r => P r.1 ∧ L ⊆ r.2) (p.serve (logger watch) L) := by
  induction p generalizing L with
  | ret a => exact ⟨hp, fun _ h => h⟩
  | draw q k ih => exact fun b => ih b (hp b) L
  | ask z k ih =>
    intro y
    refine leaves_imp (ih y (hp y) _) fun r hr => ⟨hr.1, fun e he => hr.2 ?_⟩
    split_ifs
    · exact List.mem_cons_of_mem _ he
    · exact he
theorem calls_lower {p : Prog Z V β} {n : ℕ} (c : Empty ⊕ Z → Bool) (h : Law.Calls (fun _ => true) p n) : Law.Calls c (lower p) n := by
  exact Law.calls_mono (calls_via (k := 1) (c' := c) h fun x => (calls_one _ : Law.Calls c (call (R := Two Nothing V) (Sum.inr x)) 1))
    (one_mul n).le

theorem mass_dig {Y : Type} (p : PMF Y) (m : Y → Dig) (e : p.map m = unif Dig) (d : Dig) :
    p.toOuterMeasure {y | m y = d} ≤ .ofReal (1 / 2 ^ 512) := by
  have : p.toOuterMeasure {y | m y = d} = (p.map m) d := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [this, e, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_of_eq (congrArg _ ?_)
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
end Shared.Gauss.Share
