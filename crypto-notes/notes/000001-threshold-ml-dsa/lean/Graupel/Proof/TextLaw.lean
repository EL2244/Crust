import Common.Tools.Prog
import Graupel.LockHides.Proof.Each
import Graupel.Proof.TextTerms
open Graupel.Lock
noncomputable section
namespace Graupel.Proof.Text
open Classical Finset Function Common Graupel.Proof.Up
open Graupel.Lock (each_pmf_map unif_each)
open scoped ENNReal
variable {n N : ℕ} {β : Type}

theorem value_each (p : PMF ℤ) : ∀ (ws : List ℕ) (acc : PMF ℤ),
    ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) acc =
      acc.bind fun v => (each ws.length fun _ => p).map fun x => v + ∑ j : Fin ws.length, (ws.getD j 0 : ℤ) * x j
  | [], acc => by
    rw [List.foldl_nil]; conv_lhs => rw [← PMF.bind_pure acc]
    refine congrArg _ (funext fun v => ?_)
    show PMF.pure v = (PMF.pure Fin.elim0).map _
    rw [PMF.pure_map]; simp
  | k :: ws, acc => by
    rw [List.foldl_cons, value_each p ws]
    show (acc.bind fun v => p.bind fun x => PMF.pure (v + k * x)).bind _ = acc.bind fun v => (each (ws.length + 1) fun _ => p).map
      fun x => v + ∑ j : Fin (ws.length + 1), (((k :: ws).getD j 0 : ℕ) : ℤ) * x j
    simp only [each_cons, PMF.bind_bind, PMF.map_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, add_assoc]
theorem value_sum (p : PMF ℤ) (ws : List ℕ) (h : ws.length = n) :
    weightedSum p ws = (each n fun _ => p).map fun x => ∑ j : Fin n, (ws.getD j 0 : ℤ) * x j := by
  subst h
  rw [weightedSum, value_each]
  exact (PMF.pure_bind ..).trans (congrArg (PMF.map · _) (funext fun x => zero_add _))
theorem each_first (p : PMF β) (h : n ≤ N) : (each N fun _ => p).map (fun x (i : Fin n) => x (Fin.castLE h i)) = each n fun _ => p :=
  each_restrict p (Fin.castLE_injective h)
theorem each_append {a b : ℕ} (P : Fin (a + b) → PMF β) : each (a + b) P =
    (each a fun i => P (i.castAdd b)).bind fun x => (each b fun i => P (i.natAdd a)).map (Fin.append x) := by
  ext y
  simp only [PMF.bind_apply, PMF.map_apply, each_apply, Fin.prod_univ_add]
  rw [tsum_eq_single (fun i => y (i.castAdd b)) fun x hx => ?_]
  · rw [tsum_eq_single (fun i => y (i.natAdd a)) fun z hz => ?_]
    · rw [if_pos (funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i)]
    · rw [if_neg fun e => hz (funext fun i => by rw [e, Fin.append_right])]
  · rw [ENNReal.tsum_eq_zero.2 fun z => if_neg fun e => hx (funext fun i => by rw [e, Fin.append_left]), mul_zero]
theorem unif_pi [Fintype β] [Nonempty β] [Fintype (Fin n → β)] : unif (Fin n → β) = each n fun _ => unif β := by
  convert unif_each n β
theorem draw_scan : tableDraw 13.2 155 16 = (unif (Fin 16 → Fin 256)).map tableScan := rfl
theorem chainOf_length (d : NoiseDraw) (h : d ≠ .blind) : (NoiseDraw.weights d).length = 20 := by
  cases d <;> first | exact (h rfl).elim | simp [NoiseDraw.weights, chainWeights]
theorem sums_law [Fintype β] [Nonempty β] [Fintype (Fin n → β)] (f : β → ℤ) (ws : List ℕ) (h : ws.length = n) :
    (unif (Fin n → β)).map (fun v => ∑ j : Fin n, (ws.getD j 0 : ℤ) * f (v j)) = weightedSum ((unif β).map f) ws := by
  rw [value_sum _ _ h, each_pmf_map (fun _ => unif β) fun _ => f, unif_pi, PMF.map_comp]; rfl
theorem chain_law (d : NoiseDraw) (h : d ≠ .blind) : (unif (Fin 20 → Fin 16 → Fin 256)).map
    (fun v => ∑ j : Fin 20, ((NoiseDraw.weights d).getD j 0 : ℤ) * tableScan (v j)) = NoiseDraw.noise d :=
  (sums_law tableScan _ (chainOf_length d h)).trans (congrArg (weightedSum · _) draw_scan.symm)
theorem ofNat_lt [NeZero N] (p : Fin n) (h : n ≤ N) : Fin.ofNat N p.val = Fin.castLE h p :=
  Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le p.2 h)])
theorem map_first [Fintype β] [Nonempty β] [Fintype (Fin N → β)] (g : β → ℤ) (l : n ≤ N) :
    (unif (Fin N → β)).map (fun u (p : Fin n) => g (u (Fin.castLE l p))) = each n fun _ => (unif β).map g := by
  rw [each_pmf_map (fun _ => unif β) fun _ => g, ← each_first _ l, ← unif_pi, PMF.map_comp]; rfl
theorem map_first' [Fintype β] [Nonempty β] [Fintype (Fin N → β)] (l : n ≤ N) :
    (unif (Fin N → β)).map (fun u (p : Fin n) => u (Fin.castLE l p)) = each n fun _ => unif β := by rw [unif_pi, each_first _ l]
theorem decodes_le (d : NoiseDraw) (h : d ≠ .blind) [NeZero N] (l : n ≤ N) :
    (unif (Chains N)).map (fun u (p : Fin n) => chained d u p) = each n fun _ => NoiseDraw.noise d :=
  (congrArg (PMF.map · _) (funext fun u => funext fun p => by simp only [chained, ofNat_lt p l])).trans
    ((map_first (fun v : Fin 20 → Fin 16 → Fin 256 => ∑ j : Fin 20, ((NoiseDraw.weights d).getD j 0 : ℤ) * tableScan (v j)) l).trans
      (congrArg (fun q => each n fun _ => q) (chain_law d h)))
end Graupel.Proof.Text
