import GyreHelped.Links.Statement.Kem
import Common.Tools.Law
/-! # The KEM service: from real secrets to uniform ones, one link at a time -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels
open scoped ENNReal BigOperators

section Draws
variable {ι α : Type} [Fintype ι]
/-- One coordinate of independent draws over a finite type may be drawn anew. -/
theorem mean_eachOf_update (p : ι → PMF α) (i : ι) (g : (ι → α) → ℝ≥0∞) :
    mean (eachOf p) g = mean (p i) fun a => mean (eachOf p) fun v => g (update v i a) := by
  unfold eachOf
  simp only [mean_map']
  rw [mean_each_update _ (Fintype.equivFin ι i), Equiv.symm_apply_apply]
  refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg g ?_))
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [update_of_ne h, update_of_ne (fun e => h ((Fintype.equivFin ι).injective e))]
/-- One entry of a uniform table may be drawn apart. -/
theorem mean_unif_entry [Fintype α] [Nonempty α] [Fintype (ι → α)] (i : ι) (g : (ι → α) → ℝ≥0∞) :
    mean (unif (ι → α)) g = mean (unif α) fun a => mean (unif (ι → α)) fun v => g (update v i a) := by
  let e : α × (ι → α) ≃ α × (ι → α) := ⟨fun x => (x.2 i, update x.2 i x.1), fun x => (x.2 i, update x.2 i x.1),
    fun x => by simp, fun x => by simp⟩
  rw [← mean_unif_prod (fun x : α × (ι → α) => g (update x.2 i x.1))]
  have := mean_unif_equiv e fun x => g x.2
  rw [mean_unif_prod (fun x : α × (ι → α) => g x.2)] at this
  simp only [mean_const] at this
  exact this.symm
end Draws

namespace Kem
variable {κ : Capsule Key} {K X : Type} [Fintype K] [Fintype X] (host : X → K) (B : Client κ K X)

theorem law_sample {β : Type} (l : PMF β) (f : β → Prog Empty Nil Prop) :
    Env.closed.law (sample l >>= f) True = mean l fun a => Env.closed.law (f a) True := by
  rw [Env.law_sample_seq, PMF.bind_apply]; rfl
theorem mean_seeds (φ : Seeds κ K X → ℝ≥0∞) : mean (seeds κ host) φ = mean (eachOf fun _ : K => κ.keygen) fun keys =>
    mean (eachOf fun x => κ.encaps (keys (host x)).1) fun links => mean (unif (X → Key)) fun u => φ ⟨keys, links, u⟩ := by
  simp only [seeds, mean_bind', mean_pure']
theorem owner_some {ct : X → κ.CT} {k c x} (h : owner host ct k c = some x) : host x = k ∧ ct x = c := by
  have := List.find?_some h
  exact @of_decide_eq_true _ (_) this
theorem owner_none {ct : X → κ.CT} {k c} (h : owner host ct k c = none) (x) (hx : host x = k) : ct x ≠ c := fun e => by
  have := List.find?_eq_none.1 h x (by simp)
  simp [hx, e] at this
theorem owner_self (ct : X → κ.CT) (x : X) : ∃ y, owner host ct (host x) (ct x) = some y := by
  cases h : owner host ct (host x) (ct x) with
  | none => exact (owner_none host h x rfl rfl).elim
  | some y => exact ⟨y, rfl⟩

/-- The chance of true when ciphertexts of links stand for the secrets `sec`. -/
def val (keys : K → κ.EK × κ.DK) (ct : X → κ.CT) (sec : X → Key) : ℝ≥0∞ :=
  Env.closed.law ((B fun k => (keys k).1).via (spared host ct sec fun k c => pure (κ.decaps (keys k).2 c))) True
theorem val_le_one (keys ct sec) : val host B keys ct sec ≤ 1 := PMF.coe_le_one _ _
/-- The first `i` links have uniform secrets. -/
def stage (i : ℕ) : ℝ≥0∞ := mean (seeds κ host) fun z => val host B z.keys (fun x => (z.links x).1)
  fun x => if (Fintype.equivFin X x).val < i then z.uniform x else (z.links x).2
theorem stage_ne_top (i) : stage host B i ≠ ⊤ := mean_ne_top _ fun _ => val_le_one ..

theorem fails (x : X) : mean (seeds κ host) (fun z => ind (κ.decaps (z.keys (host x)).2 (z.links x).1 ≠ (z.links x).2)) =
    .ofReal κ.failure := by
  rw [Capsule.failure, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true, mean_seeds, mean_eachOf_update _ (host x)]
  refine (mean_congr _ fun k _ => ?_).trans (mean_bind ..).symm
  refine Eq.trans ?_ (mean_bind ..).symm
  refine (mean_congr _ fun keys _ => ?_).trans (mean_const ..)
  rw [mean_eachOf_update _ x]
  simp only [update_self, mean_const]
  exact mean_congr _ fun c _ => (mean_pure _ ind).symm
theorem real_le : (chance host false B) ≤ (stage host B 0).toReal + Fintype.card X * κ.failure := by
  have f : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  refine toReal_le_add_ofReal (stage_ne_top host B 0) (by positivity) ?_
  rw [law_sample, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine (mean_le_add_bad _ (B := fun z => ∃ x ∈ univ, κ.decaps (z.keys (host x)).2 (z.links x).1 ≠ (z.links x).2)
    (fun _ => PMF.coe_le_one _ _) fun z _ ok => le_of_eq ?_).trans (add_le_add le_rfl ((mean_ind_exists_le ..).trans_eq ?_))
  · push Not at ok
    refine congrArg (fun h => Env.closed.law (Prog.via h _) True) (funext fun q => ?_)
    simp only [Bool.false_eq_true, if_false, Nat.not_lt_zero]
    cases q with
    | link x =>
      obtain ⟨y, hy⟩ := owner_self host (fun x => (z.links x).1) x
      obtain ⟨a, b⟩ := owner_some host hy
      simp only [real, spared, hy, Option.getD_some]
      rw [← ok y (mem_univ _), a, b, ok x (mem_univ _)]
    | «open» k c =>
      simp only [real, spared]
      cases h : owner host (fun x => (z.links x).1) k c with
      | none => rfl
      | some y =>
        obtain ⟨a, b⟩ := owner_some host h
        simp only [Option.elim]
        rw [← ok y (mem_univ _), a, b]
  · simp only [fails, sum_const, card_univ, nsmul_eq_mul]
theorem stage_last : stage host B (Fintype.card X) = .ofReal (chance host true B) := by
  rw [chance, Env.ofReal_pr, law_sample]
  exact mean_congr _ fun z _ => by simp only [Fin.is_lt, if_true]; rfl

theorem opener_via (m : X) (k : κ.EK × κ.DK) (c : κ.CT) (b : Key)
    (g : (x : Empty ⊕ κ.CT) → Prog Empty Nil (Two Nil (fun _ => Option Key) x))
    (g2 : ∀ y ≠ c, g (.inr y) = pure (some (κ.decaps k.2 y))) : Env.closed.law ((opener host B m (k.1, c, b)).via g) True =
    mean (eachOf fun _ : K => κ.keygen) fun keys => mean (eachOf fun x => κ.encaps (update keys (host m) k (host x)).1) fun links =>
      mean (unif (X → Key)) fun u => val host B (update keys (host m) k) (update (fun x => (links x).1) m c)
        fun x => if Fintype.equivFin X x < Fintype.equivFin X m then u x else if x = m then b else (links x).2 := by
  have ek (keys : K → κ.EK × κ.DK) : update (fun j => (keys j).1) (host m) k.1 = fun j => (update keys (host m) k j).1 :=
    (comp_update Prod.fst keys _ k).symm
  simp only [opener, via_bind, via_sample, law_sample, ek, via_via]
  refine mean_congr _ fun keys _ => mean_congr _ fun links _ => mean_congr _ fun u _ => ?_
  refine congrArg (fun h => Env.closed.law (Prog.via h _) True) (funext fun q => ?_)
  cases q with
  | link x => rfl
  | «open» j c' =>
    simp only [spared]
    cases h : owner host (update (fun x => (links x).1) m c) j c' with
    | some y => rfl
    | none =>
      simp only [Option.elim]
      split_ifs with e
      · have := owner_none host h m e.symm
        rw [update_self] at this
        simp only [via_map, via_call, g2 _ this.symm, e, update_self]; rfl
      · rw [update_of_ne e]; rfl
theorem stage_eq (m : X) (i : ℕ) : stage host B i = mean κ.keygen fun k => mean (κ.encaps k.1) fun c =>
    mean (eachOf fun _ : K => κ.keygen) fun keys => mean (eachOf fun x => κ.encaps (update keys (host m) k (host x)).1) fun links =>
      mean (unif (X → Key)) fun u => val host B (update keys (host m) k) (update (fun x => (links x).1) m c.1)
        fun x => if (Fintype.equivFin X x).val < i then u x else (update links m c x).2 := by
  rw [stage, mean_seeds, mean_eachOf_update _ (host m)]
  refine mean_congr _ fun k _ => (mean_congr _ fun keys _ => ?_).trans (mean_comm ..)
  rw [mean_eachOf_update _ m, update_self]
  refine mean_congr _ fun c _ => mean_congr _ fun links _ => ?_
  dsimp only
  rw [show (fun x => (update links m c x).1) = update (fun x => (links x).1) m c.1 from comp_update Prod.fst links m c]
theorem cca_eq (m : X) : κ.kem.cca Env.closed (opener host B m) =
    (stage host B (Fintype.equivFin X m)).toReal - (stage host B (Fintype.equivFin X m + 1)).toReal := by
  rw [stage_eq host B m, stage_eq host B m (_ + 1)]
  simp only [Kem.cca, Env.Pr, Capsule.kem, law_sample, if_true, Bool.false_eq_true, if_false]
  congr 2 <;> refine mean_congr _ fun k _ => mean_congr _ fun c _ => ?_
  · refine (mean_congr _ fun _ _ => opener_via host B m k c.1 c.2 _ fun _ h => if_neg h).trans ((mean_const ..).trans ?_)
    refine mean_congr _ fun keys _ => mean_congr _ fun links _ => mean_congr _ fun u _ => ?_
    congr 1; funext x
    by_cases e : x = m
    · simp [e]
    · simp only [e, if_false, update_of_ne e, Fin.lt_def]
  · refine (mean_congr _ fun b _ => opener_via host B m k c.1 b _ fun _ h => if_neg h).trans
      ((mean_comm ..).trans (mean_congr _ fun keys _ => (mean_comm ..).trans (mean_congr _ fun links _ => ?_)))
    rw [mean_unif_entry m]
    refine mean_congr _ fun b _ => mean_congr _ fun u _ => ?_
    congr 1; funext x
    by_cases e : x = m
    · simp [e]
    · have : (Fintype.equivFin X x).val ≠ (Fintype.equivFin X m).val :=
        fun h => e ((Fintype.equivFin X).injective (Fin.ext h))
      simp only [e, if_false, update_of_ne e, Fin.lt_def]
      exact if_congr (by omega) rfl rfl

/-- **The KEM provides uniform secrets.** -/
theorem provides : Provides := fun κ K X _ _ host B => by
  have h1 := real_le host B
  have h2 : ∑ m, κ.kem.cca Env.closed (opener host B m) = (stage host B 0).toReal - (stage host B (Fintype.card X)).toReal := by
    simp only [cca_eq]
    rw [Equiv.sum_comp (Fintype.equivFin X) fun i : Fin (Fintype.card X) => (stage host B i).toReal - (stage host B (i + 1)).toReal,
      Fin.sum_univ_eq_sum_range (fun i => (stage host B i).toReal - (stage host B (i + 1)).toReal), sum_range_sub']
  rw [stage_last, ENNReal.toReal_ofReal (show 0 ≤ chance host true B from Env.pr_nonneg _ _)] at h2
  linarith
end Kem
end GyreHelped.Links
