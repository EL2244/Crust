import GyreHelped.Links.Proof.Kem
/-! # Witnesses and controls for the KEM service

One key and one link, on toy KEMs whose ciphertext is the secret. If decapsulation adds a fixed value `d ≠ 0`, the bound needs
its term for failures; if it adds nothing, the bound needs its term of IND-CCA security. -/
noncomputable section
namespace GyreHelped.Links.Kem.Witness
open Classical Finset Function Common Common.Channels
open scoped BigOperators ENNReal

/-- A toy KEM: a ciphertext is its secret, and decapsulation adds `d`. -/
def toy (d : Key) : Capsule Key := ⟨Unit, Unit, Key, pure ((), ()), fun _ => (unif Key).map fun k => (k, k), fun _ c => c + d⟩
/-- One link under one key. -/
abbrev one : Unit → Unit := id
theorem toy_failure : (toy 0).failure = 0 := by
  simp [Capsule.failure, toy, ← mean_ind_true, ind]
theorem toy_link {d} {z : Seeds (toy d) Unit Unit} (hz : z ∈ (seeds (toy d) one).support) : (z.links ()).1 = (z.links ()).2 := by
  by_contra h
  have : mean (seeds (toy d) one) (fun z => ind (¬ @Eq Key (z.links ()).1 (z.links ()).2)) = 0 := by
    rw [mean_seeds]
    refine le_antisymm (mean_le _ fun keys _ => ?_) zero_le
    rw [mean_eachOf_update _ ()]
    refine mean_le _ fun c hc => ?_
    have hk : @Eq Key c.1 c.2 := by obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc; rfl
    refine mean_le _ fun v _ => mean_le _ fun u _ => (ind_neg fun e => e ?_).le
    dsimp only
    simpa only [update_self] using hk
  exact (mean_ind_eq_zero _ _).1 this z hz h
theorem chance_eq {κ : Capsule Key} (b : Bool) (B : Client κ Unit Unit) : chance one b B = (mean (seeds κ one) fun z =>
    Env.closed.law ((B fun k => (z.keys k).1).via (if b then ideal one z else real z)) True).toReal := by
  rw [chance, Env.Pr, law_sample]
theorem owner_one {κ : Capsule Key} (ct : Unit → κ.CT) : owner one ct () (ct ()) = some () := by
  obtain ⟨y, h⟩ := owner_self one ct (); exact h
theorem law_pure (a : Prop) : Env.closed.law (pure a : Prog Empty Nil Prop) True = ind a := by
  rw [Env.law_pure, ← mean_ind_true, mean_pure]

/-- The client that compares the two ends of the link. -/
def ends (κ : Capsule Key) : Client κ Unit Unit := fun _ => do
  let e : κ.CT × Key ← call (R := Ask.Reply) (.link ())
  let s : Key ← call (R := Ask.Reply) (.open () e.1)
  pure (s ≠ e.2)
theorem ends_val {κ : Capsule Key} (keys ct sec) : val one (ends κ) keys ct sec = 0 := by
  simp only [val, ends, via_bind, via_call, spared, one, id, owner_one, pure_bind, Option.elim, Option.getD_some, via_pure]
  rw [law_pure]; simp
/-- Witness: on a KEM that never fails, the two ends of a link agree in the real service. -/
theorem agree : chance one false (ends (toy 0)) = 0 := by
  rw [chance_eq, mean_congr _ (g' := fun _ => 0) fun z hz => ?_, mean_const, ENNReal.toReal_zero]
  simp only [ends, via_bind, via_call, Bool.false_eq_true, if_false, real, pure_bind, via_pure]
  rw [law_pure, ind_neg]
  exact fun h => h ((add_zero _).trans (toy_link hz))
/-- Control: with a KEM that always fails, the bound fails without the term of failures. -/
theorem needs_failure : ∃ B : Client (toy 1) Unit Unit,
    ¬ chance one false B ≤ chance one true B + ∑ m, (toy 1).kem.cca Env.closed (opener one B m) := by
  refine ⟨ends _, ?_⟩
  have real1 : chance one false (ends (toy 1)) = 1 := by
    rw [chance_eq, mean_congr _ (g' := fun _ => 1) fun z hz => ?_, mean_const, ENNReal.toReal_one]
    simp only [ends, via_bind, via_call, Bool.false_eq_true, if_false, real, pure_bind, via_pure]
    rw [law_pure, ind_pos]
    rw [← toy_link hz]
    exact fun e => absurd (congrFun (add_eq_left.1 e) 0) (by decide)
  have stage0 (i) : stage one (ends (toy 1)) i = 0 := by simp only [stage, ends_val, mean_const]
  have ideal0 : chance one true (ends (toy 1)) = 0 := by
    have := stage_last one (ends (toy 1))
    rw [stage0] at this
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 this.symm) (Env.pr_nonneg _ _)
  simp [real1, ideal0, cca_eq, stage0]
/-- The client that reads the secret from the ciphertext. -/
def reads : Client (toy 0) Unit Unit := fun _ =>
  (fun (e : (toy 0).CT × Key) => @Eq Key e.2 e.1) <$> call (R := Ask.Reply) (Ask.link (κ := toy 0) ())
theorem one_key (c : Key) : mean (unif Key) (fun u => ind (u = c)) ≤ 2⁻¹ := by
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, ENNReal.inv_le_inv]; norm_num
/-- Control: with a KEM whose ciphertext shows the secret, the bound fails without the term of IND-CCA security. -/
theorem needs_cca : ∃ B : Client (toy 0) Unit Unit,
    ¬ chance one false B ≤ chance one true B + Fintype.card Unit * (toy 0).failure := by
  refine ⟨reads, ?_⟩
  have real1 : chance one false reads = 1 := by
    rw [chance_eq, mean_congr _ (g' := fun _ => 1) fun z hz => ?_, mean_const, ENNReal.toReal_one]
    simp only [reads, via_map, via_call, Bool.false_eq_true, if_false, real, map_pure]
    rw [law_pure]; exact ind_pos (toy_link hz).symm
  have half : chance one true reads ≤ 2⁻¹ := by
    rw [chance_eq]
    refine (ENNReal.toReal_mono (b := 2⁻¹) (by simp) ?_).trans (by norm_num)
    rw [mean_seeds]
    refine mean_le _ fun keys _ => mean_le _ fun links _ => ?_
    refine (@mean_unif_entry Unit Key _ _ _ (_) () _).le.trans ?_
    refine le_trans (mean_mono _ fun a _ => mean_le _ fun u _ => ?_) (one_key (links ()).1)
    simp only [reads, via_map, via_call, if_true, ideal, spared, one, id, owner_one, map_pure, Option.getD_some, update_self]
    rw [law_pure]
  rw [real1, toy_failure, not_le]
  linarith
end GyreHelped.Links.Kem.Witness
