import Gyre.Links.Proof.ServiceKem
/-! # The service: from real keys to ideal ones -/
noncomputable section
namespace Gyre.Links
open Common Classical Finset Function
open scoped ENNReal BigOperators
variable {n : ℕ} {π : Primitives} (C : Finset (Fin n))

/-- The chance of a true result when the links in `P` carry uniform keys. -/
def mixed (B : Client n π) (P : Fin n × Fin n → Prop) : ℝ≥0∞ := mean (dist (seeds π)) fun z => val C True True B (z.mix P)
theorem val_le_one (logs S : Prop) (B : Client n π) (z) : val C logs S B z ≤ 1 := mean_ind_le_one _ _
theorem mixed_congr (B : Client n π) {P P' : Fin n × Fin n → Prop} (h : ∀ x ∈ Cᶜ ×ˢ Cᶜ, P x ↔ P' x) : mixed C B P = mixed C B P' :=
  congrArg (mean _) (funext fun z => val_congr C B rfl rfl rfl fun i a l b => by
    simp only [Seeds.mix, h (i, l) (by simp [a, b])])
theorem serveWith_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (logs S : Prop) (z : Seeds n π)
    (signer opener) (x : Service n π) (b) : (serveWith C logs S z signer opener x b).via g =
      serveWith C logs S z (fun i m => (signer i m).via g) (fun l c => (opener l c).via g) x b := by
  cases x with
  | enrol => rfl
  | verify => rfl
  | sign i m => simp only [serveWith]; split <;> simp
  | link i l =>
    simp only [serveWith]; split; · rfl
    split; · rfl
    cases b.enrolled l with
    | none => rfl
    | some k =>
      simp only [Option.elim]; split; · rfl
      simp only [via_map, via_closed]
  | decaps l c =>
    simp only [serveWith]; split; · rfl
    cases uniformKey C S z l c <;> simp

theorem serveWith_congr {Q : Type} {R : Q → Type} {z z' : Seeds n π} {signer opener opener'} (e₁ : z.public = z'.public)
    (e₂ : ∀ a b, (z.link a b).1 = (z'.link a b).1) (u : z.uniform = z'.uniform)
    (o : ∀ l c, (∀ i ∉ C, (z.link i l).1 ≠ c) → opener l c = opener' l c) :
    serveWith (Q := Q) (R := R) C True True z signer opener = serveWith C True True z' signer opener' := by
  have k (l c) : uniformKey C True z l c = uniformKey C True z' l c := by
    rw [uniformKey, uniformKey, u]; congr 2; funext i; rw [e₂]
  have a (i) : (z.id i).1 = (z'.id i).1 := congrArg (fun f : Public n π => (f i).1) e₁
  have a' (i) : (z.kem i).1 = (z'.kem i).1 := congrArg (fun f : Public n π => (f i).2) e₁
  have none' {z : Seeds n π} {l c} (h : uniformKey C True z l c = none) : ∀ i ∉ C, (z.link i l).1 ≠ c := fun i hi e => by
    have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) i (List.mem_finRange i)
    simp [hi, e] at this
  funext x b
  cases x with
  | link i l =>
    simp only [serveWith, k, e₂]
    by_cases hi : i ∈ C; · simp only [hi, if_true]
    cases h : uniformKey C True z' l (z'.link i l).1 with
    | none => exact (none' h i hi rfl).elim
    | some K => rfl
  | decaps l c =>
    simp only [serveWith, ← k]
    cases h : uniformKey C True z l c with
    | none => simp only [Option.elim, o l c (none' h)]
    | some K => rfl
  | _ => simp only [serveWith, a, a']
/-- The distinguisher under the game's decapsulation, on the key `K`. -/
theorem opener_run (B : Client n π) {i l : Fin n} (hi : i ∉ C) (k : π.kem.EK × π.kem.DK) (c : π.kem.CT × Key) (K : Key)
    (g : (x : Empty ⊕ π.kem.CT) → Prog Empty Nil (Two Nil (fun _ => Option Key) x))
    (hg : ∀ y, g (.inr y) = if y = c.1 then pure none else some <$> π.kem.decaps k.2 y) :
    mean (dist ((opener C B i l (k.1, c.1, K)).via g)) ind =
    mean (dist (seeds π)) fun z => mean (each n fun _ => dist (π.kem.encaps k.1)) fun fresh => val C True True B
      { z.relink i l k c fresh with uniform := fun a b => if (a, b) = (i, l) then K else
        ((z.relink i l k c fresh).mix fun x => toLex x < toLex (i, l)).uniform a b } := by
  simp only [opener, via_bind, via_closed, via_map, via_serve, serveWith_via, closed_self, dist_bind, mean_bind, dist_map,
    mean_map, dist_serve, dist_each]
  refine congrArg _ (funext fun z => congrArg _ (funext fun fresh => ?_))
  have pub : ∀ (k' : π.kem.DK) (L U), Seeds.public (π := π) ⟨z.id, update z.kem l (k.1, k'), L, U⟩ =
      (z.relink i l k c fresh).public := fun k' L U => by
    funext j; by_cases j = l <;> simp [Seeds.public, Seeds.relink, *]
  rw [val, pub, serveWith_congr C (z' := { z.relink i l k c fresh with uniform := fun a b => if (a, b) = (i, l) then K else
      ((z.relink i l k c fresh).mix fun x => toLex x < toLex (i, l)).uniform a b })
    (opener' := fun j y => pure (π.opens ((z.relink i l k c fresh).kem j).2 y)) (pub _ _ _)]
  · unfold hostOf service; simp only [closed_self]; rfl
  · intro a b; simp only [Seeds.relink]; split_ifs <;> rfl
  · funext a b; simp only [Seeds.relink, Seeds.mix]
    by_cases h : (a, b) = (i, l); · simp only [h, if_true]
    simp only [h, if_false]; split; · rfl
    by_cases hb : b = l
    · subst hb; have : a ≠ i := fun e => h (by rw [e])
      simp [this]
    · simp [hb]
  · intro j y h
    by_cases hj : j = l
    · subst hj
      have : y ≠ c.1 := fun e => h i hi (by simp [e])
      simp [this, hg, π.decaps_eq, Seeds.relink]
    · simp [hj, Seeds.relink]
theorem cca_eq (B : Client n π) {i l : Fin n} (hi : i ∉ C) : π.kem.cca Env.closed (opener C B i l) =
    (mixed C B fun x => toLex x < toLex (i, l)).toReal - (mixed C B fun x => toLex x ≤ toLex (i, l)).toReal := by
  simp only [Kem.cca, pr_closed, dist_bind, mean_bind, dist_sample, if_true, Bool.false_eq_true, if_false]
  congr 2
  · rw [mixed, seeds_relink i l]
    refine congrArg (mean _) (funext fun k => congrArg (mean _) (funext fun c => ?_))
    rw [mean_const]
    refine (opener_run C B hi k c c.2 _ fun _ => rfl).trans ?_
    refine congrArg (mean _) (funext fun z => congrArg (mean _) (funext fun fresh => val_congr C B rfl rfl rfl fun a _ b _ => ?_))
    by_cases h : (a, b) = (i, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp [Seeds.mix, Seeds.relink]
    · simp only [h, if_false]
  · rw [mixed, seeds_key i l]
    simp only [seeds_relink i l fun z => val C True True B _]
    rw [mean_comm (unif Key)]
    refine congrArg (mean _) (funext fun k => ?_)
    rw [mean_comm (unif Key)]
    refine congrArg (mean _) (funext fun c => congrArg (mean _) (funext fun u => ?_))
    refine (opener_run C B hi k c u _ fun _ => rfl).trans ?_
    refine congrArg (mean _) (funext fun z => congrArg (mean _) (funext fun fresh => val_congr C B rfl rfl rfl fun a _ b _ => ?_))
    by_cases h : (a, b) = (i, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp [Seeds.mix]
    · have : toLex (a, b) ≤ toLex (i, l) ↔ toLex (a, b) < toLex (i, l) :=
        ⟨fun e => lt_of_le_of_ne e fun e => h (toLex.injective e), le_of_lt⟩
      simp only [h, if_false, Seeds.mix, this]
      split_ifs <;> rfl
theorem telescope {ι : Type} [LinearOrder ι] (F : Finset ι → ℝ) (s : Finset ι) :
    ∑ x ∈ s, (F (s.filter (· < x)) - F (s.filter (· ≤ x))) = F ∅ - F s := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have na : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [sum_insert na, sum_congr rfl fun x hx => by
      rw [filter_insert, if_neg (ha x hx).not_gt, filter_insert, if_neg (ha x hx).not_ge], ih,
      filter_insert, if_neg (lt_irrefl a), filter_true_of_mem ha,
      filter_true_of_mem fun x hx => (mem_insert.1 hx).elim le_of_eq fun h => (ha x h).le]
    ring
theorem links_step (B : Client n π) : (mixed C B fun _ => False).toReal =
    (mean (dist (seeds π)) (val C True True B)).toReal + ∑ x ∈ Cᶜ ×ˢ Cᶜ, π.kem.cca Env.closed (opener C B x.1 x.2) := by
  have := telescope (fun S : Finset (Lex (Fin n × Fin n)) => (mixed C B fun x => toLex x ∈ S).toReal) ((Cᶜ ×ˢ Cᶜ).map toLex.toEmbedding)
  have mem (x) (hx : x ∈ Cᶜ ×ˢ Cᶜ) : toLex x ∈ (Cᶜ ×ˢ Cᶜ).map toLex.toEmbedding := mem_map_of_mem _ hx
  rw [sum_map] at this
  rw [sum_congr rfl fun x hx => cca_eq C B (mem_compl.1 (mem_product.1 hx).1)]
  have top : mean (dist (seeds π)) (val C True True B) = mixed C B fun x => toLex x ∈ (Cᶜ ×ˢ Cᶜ).map toLex.toEmbedding :=
    congrArg (mean _) (funext fun z => val_congr C B rfl rfl rfl fun i a l b => by
      simp only [Seeds.mix, mem (i, l) (by simp [a, b]), if_true])
  rw [top, mixed_congr C B (P' := fun x => toLex x ∈ (∅ : Finset _)) fun x _ => by simp, ← sub_eq_iff_eq_add', ← this]
  refine sum_congr rfl fun x _ => ?_
  congr 2 <;> exact mixed_congr C B fun y hy => by simp only [mem_filter, mem y hy, true_and]; rfl

theorem provides : Provides := fun n π _ C B => by
  have lookup : (mean (dist (seeds π)) (val C True False B)).toReal ≤ (mixed C B fun _ => False).toReal + #(Cᶜ ×ˢ Cᶜ) * π.failure := by
    have f : 0 ≤ π.failure := Env.pr_nonneg _ _
    refine toReal_le_add_ofReal (mean_ne_top _ fun _ => val_le_one ..) (by positivity) ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    refine (mean_le_add_bad _ (B := Fails C) (val_le_one C _ _ B) fun z _ h => (val_lookup C B z h).le).trans ?_
    exact add_le_add le_rfl (fails_le C)
  have := signs_step C B
  rw [chance_eq, chance_eq]; rw [links_step] at lookup; linarith
end Gyre.Links
