import Graupel.Proof.WeightsNum
import Graupel.Moves.Quantum.Proof.WalkRead
/-! # Coins and keys that are drawn at the start -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Function Common
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Z Z' ι K α : Type} {R : Z → Type} {R' : Z' → Type} {n : L.Place → ℕ}

/-! ## A finite table beside random oracles -/
section
variable [Fintype K] [Nonempty K] (ν : (z : Z) → PMF (R z))
/-- Random oracles, and a second table of uniform values. -/
def paired : (y : Z ⊕ ι) → Tab R × (ι → Option K) → PMF (Two R (fun _ => K) y × Tab R × (ι → Option K))
  | .inl z, u => (ro ν z u.1).map fun r => (r.1, r.2, u.2)
  | .inr e, u => (ro (fun _ => unif K) e u.2).map fun r => (r.1, u.1, r.2)
/-- The second table holds the values c. -/
def fixing (c : ι → K) : (y : Z ⊕ ι) → Prog Z R (Two R (fun _ => K) y) | .inl z => call z | .inr e => pure (c e)
theorem paired_mean [Fintype ι] {j : Fintype (ι → K)} (p : Prog (Z ⊕ ι) (Two R fun _ => K) α) (φ : α → ℝ≥0∞) (T : Tab R) (C : ι → Option K) :
    mean (lawWith (paired ν) p (T, C)) (fun r => φ r.1) = mean (unif (ι → K)) fun c =>
      mean (lawWith (ro ν) (p.via (fixing fun e => (C e).getD (c e))) T) fun r => φ r.1 := by
  obtain rfl : j = Pi.instFintype := Subsingleton.elim ..
  induction p generalizing T C with
  | ret a => exact (mean_pure ..).trans ((mean_const ..).symm.trans (congrArg _ (funext fun _ => Eq.symm (mean_pure ..))))
  | draw q k ih =>
    refine (mean_bind ..).trans ((congrArg _ (funext fun b => ih b T C)).trans ((mean_comm ..).trans ?_))
    exact congrArg _ (funext fun _ => Eq.symm (mean_bind ..))
  | ask y k ih =>
    rcases y with z | e
    · refine (mean_bind ..).trans ((mean_map ..).trans ((congrArg _ (funext fun r : R z × Tab R => ih r.1 r.2 C)).trans ((mean_comm ..).trans ?_)))
      exact congrArg _ (funext fun _ => Eq.symm (mean_bind ..))
    refine (mean_bind ..).trans ((mean_map ..).trans ?_)
    rcases u : C e with _ | v
    · rw [ro_none (V := fun _ => K) _ u, mean_map, Rare.mean_redraw e]
      refine (congrArg _ (funext fun y => ih y T _)).trans ((mean_comm ..).trans (congrArg _ (funext fun c => congrArg _ (funext fun y => ?_))))
      have : (fun d => (update C e (some y) d).getD (c d)) = fun d => (C d).getD (update c e y d) := funext fun d => by
        by_cases o : d = e <;> simp [o, u]
      rw [this]
      show _ = mean (lawWith (ro ν) ((k ((C e).getD (update c e y e))).via _) T) _
      rw [u, update_self]; rfl
    · rw [ro_some (V := fun _ => K) _ u, mean_pure, ih]
      refine congrArg _ (funext fun c => ?_)
      show _ = mean (lawWith (ro ν) ((k ((C e).getD (c e))).via _) T) _
      rw [u]; rfl
end

/-! ## The stores under a route -/
variable (F : Prims E L kem.CT) (i : ℕ) (read : (z : Spot L kem.CT) → Prog Z R z.Ans) (coin : Slot L n → Prog Z R Key)
  (r : (z : Z) → Prog Z' R' (R z))
theorem routed_coined (t : Shell kem n) (now) : Rare.Cca.routed r (coined i read coin t now) =
    coined i (fun z => (read z).via r) (fun e => (coin e).via r) t now := by
  have a := Rare.Cca.routed_tabled r read
  have b (v h k x) : ((upTo (Shut i) read).secret v h k x).via r = (upTo (Shut i) fun z => (read z).via r).secret v h k x := by
    simp only [upTo, ← a]; exact via_ite ..
  simp only [Rare.Cca.routed, coined]
  congr 1
  funext v h k x
  split
  · cases x <;> try exact b ..
    cases now; swap; · rfl
    simp only [Option.map_none, Option.getD_none]
    cases Option.bind _ _; exacts [b .., rfl]
  · exact b ..
theorem slotted_via (x) (t : Shell kem n) : (slotted F i read coin x t).via r =
    slotted F i (fun z => (read z).via r) (fun e => (coin e).via r) x t := by
  have fold (s : Seat L) (U : List (Slot L n × Seat L × PrfIn kem.CT)) (c : Slot L n → Option Key) :
      (U.foldlM (fun (c : Slot L n → Option Key) y => if y.1.1 = s ∨ y.2.1 = s then
        (fun (u : Key) => update c y.1 (some u)) <$> coin y.1 else pure c) c).via r = U.foldlM (fun (c : Slot L n → Option Key) y => if y.1.1 = s ∨ y.2.1 = s then
        (fun (u : Key) => update c y.1 (some u)) <$> (coin y.1).via r else pure c) c := by
    induction U generalizing c with
    | nil => rfl
    | cons y U ih => simp only [List.foldlM_cons, via_bind, ih, via_ite, via_map, via_pure]
  rcases x with (⟨s, ek, x⟩ | _ | _ | _ | _) | z
  · cases x <;> simp only [slotted]
    case send d =>
      by_cases h : d ∉ t.v.fallen ∧ t.v.toward d < if d.2.val < L.n d.1 then n d.1 else 0
      · rw [dif_pos h, dif_pos h, via_map, Rare.Cca.stores_via, routed_coined]
      · rw [dif_neg h, dif_neg h, via_map, Rare.Cca.stores_via, routed_coined]
    all_goals rw [via_map, Rare.Cca.stores_via, routed_coined]
  all_goals simp only [slotted, via_map, via_bind, fold]
  case inr => rw [peek_eq, peek_eq, ← routed_coined]; cases t.v.shown z.1 z.2 <;> rfl
  case fall => rfl
  all_goals rw [Rare.Cca.stores_via, routed_coined]
theorem booked_via (h : Host L kem R (Shell kem n)) (x s) : (booked F h x s).via r = booked F (fun x t => (h x t).via r) x s := by
  cases x <;> exact via_map ..

/-! ## Key pairs from seeds -/
theorem rings_mean (φ : _ → ℝ≥0∞) : mean (ringsLaw L kem) φ = mean (Rare.pairsLaw L kem) fun κ => mean (unif (Rare.Early L → Key)) fun f =>
    φ (Rare.publics κ, Rare.ringOf κ f) := by
  have := Rare.mean_rings (L := L) (kem := kem) (Z := Empty) (V := Nothing) (fun e => e.elim) pure (fun _ => none) φ
  rw [bind_pure, lazy_ro, lawWith_closed, mean_map, mean_map] at this
  exact this.trans (congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_pure ..)))
theorem seeds_mean (σ : Seeded kem) (φ : _ → ℝ≥0∞) : mean (Rare.pairsLaw L kem) φ =
    mean (unif (Seat L → σ.Sd)) fun a => φ fun c j => σ.gen (a (c, j)) := by
  simp only [Rare.pairsLaw, σ.law, Proof.Weights.each_push, Proof.Weights.each_unif, mean_map]
  exact (mean_unif_congr (Equiv.curry ..) fun a => φ fun c j => σ.gen (a c j)).symm
theorem rings_seeds (σ : Seeded kem) (φ : _ → ℝ≥0∞) : mean (ringsLaw L kem) φ = mean (unif (Seat L → σ.Sd)) fun a =>
    mean (ringsLaw L kem) fun k => φ (fun s => (σ.gen (a s)).1, fun s => { k.2 s with dk := (σ.gen (a s)).2 }) := by
  rw [rings_mean, seeds_mean σ]
  refine congrArg _ (funext fun a => ?_)
  rw [rings_mean]
  exact (mean_const ..).symm
end Graupel.Reshare.Moves.Steady.Walk
