import Pingo.Engine.Proof.IdealHost
/-! The coins of all names may be drawn at the start. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


variable (G) in
/-- Fair bits for each name and attempt. -/
abbrev Fairs := G.Dg → G.Att → G.circ.Fair → Bit

instance : Fintype (G.Att → G.circ.Fair → Bit) := inferInstance
instance : Fintype (Fairs G) := inferInstance

/-- The coins that fixed fair bits give. -/
def eager (r : Fairs G) : G.Dg → PMF (G.Att → ℤ) := fun pid => .pure fun a => (G.circ.coin (r pid a) : ℤ)

theorem pi_unif {κ β : Type} [Fintype κ] [Fintype β] [Nonempty β] [Fintype (κ → β)] :
    Subgaussian.pi (fun _ : κ => unif β) = unif (κ → β) := by
  ext y
  rw [Subgaussian.pi_apply, unif_apply]
  simp only [unif_apply, prod_const, card_univ]
  rw [← ENNReal.inv_pow, ← Nat.cast_pow, ← Fintype.card_fun]
  congr
  exact Subsingleton.elim _ _

theorem pi_law : Subgaussian.pi (fun _ : G.Att => G.circ.law) =
    (unif (G.Att → G.circ.Fair → Bit)).map fun x a => (G.circ.coin (x a) : ℤ) := by
  rw [← pi_unif]
  exact Subgaussian.pi_map (fun _ : G.Att => unif (G.circ.Fair → Bit)) fun _ r => (G.circ.coin r : ℤ)

theorem mean_redraw {κ β : Type} [DecidableEq κ] [Fintype β] [Nonempty β] [Fintype (κ → β)] (k : κ) (f : (κ → β) → ℝ≥0∞) :
    mean (unif (κ → β)) f = mean (unif β) fun x => mean (unif (κ → β)) fun r => f (update r k x) := by
  let e : β × (κ → β) ≃ β × (κ → β) :=
    ⟨fun p => (p.2 k, update p.2 k p.1), fun p => (p.2 k, update p.2 k p.1), fun p => by simp, fun p => by simp⟩
  have h := mean_unif_equiv e fun p => f p.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

/-- The fair bits `ρ` at names that have a pool, and `r` at the others. -/
def merge (φ : G.Func) (ρ r : Fairs G) : Fairs G := fun pid => if (φ.pools pid).isSome then ρ pid else r pid

theorem merge_congr {φ φ' : G.Func} (h : ∀ pid, (φ'.pools pid).isSome = (φ.pools pid).isSome) : merge φ' = merge φ := by
  funext ρ r pid; simp only [merge, h]

theorem judge_pools (φ : G.Func) (i ν g) (pid : G.Dg) : ((judge φ i ν g).pools pid).isSome = (φ.pools pid).isSome := by
  unfold judge
  split
  · split
    · next v _ _ _ P g e =>
      split_ifs
      · by_cases k : pid = v.pid
        · simp [k, e]
        · simp [update_of_ne k]
      · rfl
    · rfl
  · rfl

theorem eager_le {α : Type} (A : Prog G.Call (Call.Ans G) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (t : Both G)
    (ht : ∀ pid, t.2.1.pools pid = none) :
    mean (unif (Fairs G)) (fun r => val (host (eager r)) (fun _ => True) g A t) ≤
      val (host fun _ => Subgaussian.pi fun _ => G.circ.law) (fun _ => True) g A t := by
  have step : ∀ c (z : Both G × Fairs G), Step (family fun r => host (eager r))
      (host fun _ => Subgaussian.pi fun _ => G.circ.law) (fun _ => True) (fun _ => True)
      (fun z : Both G × Fairs G => (unif (Fairs G)).map fun r => (z.1, merge z.1.2.1 z.2 r)) (fun z => .pure z.1) c z 0
      fun _ => 0 := by
    rintro c ⟨t, ρ⟩ u u' hu hz
    simp only [mean_pure, ind_pos trivial, one_mul, add_zero, mean_map, family] at hz ⊢
    have one : ∀ a (t' : Both G), (∀ pid, (t'.2.1.pools pid).isSome = (t.2.1.pools pid).isSome) →
        mean (unif (Fairs G)) (fun r => u a (t', merge t.2.1 ρ r)) ≤ u' a t' := fun a t' h => by
      have := hz a (t', ρ)
      rwa [merge_congr h] at this
    have plain : ∀ p : PMF (Call.Ans G c × Both G),
        (∀ o ∈ p.support, ∀ pid, (o.2.2.1.pools pid).isSome = (t.2.1.pools pid).isSome) →
        mean (unif (Fairs G)) (fun r => mean p fun o => u o.1 (o.2, merge t.2.1 ρ r)) ≤ mean p fun o => u' o.1 o.2 :=
      fun p h => by rw [mean_comm]; exact mean_mono _ fun o ho => one _ _ (h o ho)
    have pure : ∀ {a o : Call.Ans G c × Both G}, o ∈ (PMF.pure a).support → o = a := fun h => by simpa using h
    cases c with
    | hash z => exact plain _ fun o ho => by obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact fun _ => rfl
    | fix k => exact plain _ fun o ho => by obtain rfl := pure ho; exact fun _ => rfl
    | result i ν => exact plain _ fun o ho => by obtain rfl := pure ho; exact fun _ => rfl
    | bits A pid => exact plain _ fun o ho => by obtain rfl := pure ho; exact fun _ => rfl
    | draw i =>
      refine plain (host (fun _ => Subgaussian.pi fun _ => G.circ.law) (.draw i) t) fun o ho => ?_
      by_cases k : i ∉ G.corrupt ∧ t.2.1.known.isSome
      · simp only [host, if_pos k] at ho
        obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact fun _ => rfl
      · simp only [host, if_neg k] at ho
        obtain rfl := pure ho; exact fun _ => rfl
    | reply i ν e =>
      refine plain _ fun o ho => ?_
      simp only [host] at ho
      split at ho
      · split_ifs at ho
        · obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
          split at ho
          · obtain rfl := pure ho; exact fun _ => rfl
          · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact fun _ => rfl
        · obtain rfl := pure ho; exact fun _ => rfl
      · obtain rfl := pure ho; exact fun _ => rfl
    | verdict i ν y =>
      refine plain _ fun o ho => ?_
      simp only [host] at ho
      split at ho
      · next L j v _ =>
        by_cases lt : v.len < last L
        · rw [if_pos lt] at ho; obtain rfl := pure ho; exact fun _ => rfl
        · rw [if_neg lt] at ho; obtain rfl := pure ho; exact judge_pools _ _ _ _
      · obtain rfl := pure ho; exact fun _ => rfl
    | start i ν x =>
      simp only [host]
      split_ifs
      · cases opens i ν x with
        | none => exact plain _ fun o ho => by obtain rfl := pure ho; exact fun _ => rfl
        | some y =>
          obtain ⟨L, j⟩ := y
          simp only [mean_bind, mean_map]
          rw [mean_comm]
          refine mean_mono _ fun r _ => ?_
          obtain ⟨pid, T⟩ : G.Dg × Tb G := r
          simp only [poolOf]
          cases e : t.2.1.pools pid with
          | some P =>
            simp only [mean_pure]
            rw [mean_comm]
            refine mean_mono _ fun o _ => one _ _ fun pid' => ?_
            by_cases k : pid' = pid
            · simp [begun, k, e]
            · simp [begun, update_of_ne k]
          | none =>
            simp only [eager, pi_law, mean_map, mean_pure]
            rw [mean_redraw pid]
            refine mean_mono _ fun x _ => ?_
            have m : ∀ r, merge t.2.1 ρ (update r pid x) pid = x := fun r => by simp [merge, e]
            simp only [m]
            rw [mean_comm]
            refine mean_mono _ fun o _ => le_trans (le_of_eq (mean_congr _ fun r _ => ?_)) (hz _ (_, update ρ pid x))
            congr 2
            funext pid'
            by_cases k : pid' = pid
            · simp [merge, begun, k, e]
            · simp [merge, begun, update_of_ne k]
      · exact plain _ fun o ho => by obtain rfl := pure ho; exact fun _ => rfl
  have := link_exact step hg A (t, fun _ _ _ => 0)
  simp only [mean_map, mean_pure] at this
  refine le_trans (le_of_eq (mean_congr _ fun r _ => ?_)) this
  rw [show merge t.2.1 (fun _ _ _ => 0) r = r from funext fun pid => by simp [merge, ht]]
  exact (val_family (fun r => host (eager r)) (fun _ => True) g A t r).symm

end Pingo.Engine.Proof
