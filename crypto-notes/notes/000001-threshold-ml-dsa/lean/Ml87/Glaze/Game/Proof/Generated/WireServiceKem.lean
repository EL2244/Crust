import Ml87.Glaze.Game.Proof.Generated.WireServiceSign
import Ml87.Glaze.Common.Tools.Product
-- A copy of `Glaze.Game.Proof.Generated.WireServiceKem` at the constants of ML-DSA-87.
/-! # The service: the step to listed keys, and draws made apart -/
noncomputable section
namespace Glaze.Game.Generated.WireService
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (dist_pure dist_bind dist_map dist_sample closed_self via_closed closed_serve dist_each dist_serve pr_closed mean_le_until)
open Gyre.Links renaming dist → dist₀
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ))
open Common.Subgaussian (pi pi_apply pi_bind pi_map pi_eq_each map_equiv_apply mean_pi_apart)

section Draws
variable {ι α : Type} [Fintype ι]
theorem dist_across (f : ι → Prog Empty Nil α) : dist₀ (across f) = pi fun x => dist₀ (f x) := by
  rw [across, dist_map, dist_each, ← pi_eq_each]
  ext z
  refine (map_equiv_apply _ (Equiv.arrowCongr (Fintype.equivFin ι).symm (Equiv.refl α)) z).trans ?_
  simp only [pi_apply]
  exact (Fintype.equivFin ι).symm.prod_comp fun x => dist₀ (f x) (z x)
/-- Two independent families of draws may be merged place by place. -/
theorem mean_pi_merge (P P' : ι → PMF α) (c : ι → Prop) [DecidablePred c] (g : (ι → α) → ℝ≥0∞) :
    mean (pi fun a => if c a then P a else P' a) g = mean (pi P) fun u => mean (pi P') fun v => g fun a => if c a then u a else v a := by
  have : (fun a => if c a then P a else P' a) = fun a => (P a).bind fun u => (P' a).map fun v => if c a then u else v := by
    funext a; split
    · exact (PMF.bind_pure _).symm.trans (congrArg _ (funext fun u => (PMF.map_const _ _).symm))
    · rw [PMF.bind_const]; exact (PMF.map_id _).symm
  rw [this, pi_bind, mean_bind]
  simp only [pi_map, mean_map]
/-- One draw may be made apart. -/
theorem mean_pi_update [DecidableEq ι] (P : ι → PMF α) (j : ι) (g : (ι → α) → ℝ≥0∞) :
    mean (pi P) g = mean (P j) fun c => mean (pi P) fun v => g (update v j c) := by
  have a := mean_pi_merge P P (· = j) g
  have b := mean_pi_apart P j (fun c => mean (pi P) fun v => g (update v j c)) (fun _ => 1) fun _ _ => rfl
  simp only [ite_self] at a
  simp only [mul_one, mean_const] at b
  rw [← b, a]
  refine congrArg _ (funext fun u => congrArg _ (funext fun v => congrArg g (funext fun x => ?_)))
  by_cases h : x = j
  · subst h; simp
  · simp [h]
/-- One entry of a uniform table may be drawn apart. -/
theorem mean_entry [DecidableEq ι] [Fintype α] [Nonempty α] [Fintype (ι → α)] [Nonempty (ι → α)] (j : ι) (g : (ι → α) → ℝ≥0∞) :
    mean (Common.unif (ι → α)) g = mean (Common.unif α) fun u => mean (Common.unif (ι → α)) fun v => g (update v j u) := by
  rw [← mean_unif_prod (fun x : α × (ι → α) => g (update x.2 j x.1))]
  let e : α × (ι → α) ≃ α × (ι → α) := Function.Involutive.toPerm (fun x => (x.2 j, update x.2 j x.1)) fun x => by simp
  have := mean_unif_equiv e fun x => g x.2
  rw [mean_unif_prod (fun x : α × (ι → α) => g x.2)] at this
  simp only [mean_const] at this
  first | exact this | exact this.symm
end Draws

variable (π R₀) in
/-- The draws of the service, with one uniform key for each encapsulation. -/
def seeds : Prog Empty Nil (Stock π R₀) := do
  let id ← each _ fun _ => π.sig.keygen; let kem ← each _ fun _ => π.kem.keygen
  let link ← across fun x : Link Γ R₀ => π.kem.encaps (kem x.2.2).1
  pure ⟨id, kem, link, ← sample (Common.unif (Link Γ R₀ → Shared32))⟩
/-- The encapsulations in `P` to a greater party keep their uniform keys, and the others get their true keys in that place. -/
def mix (z : Stock π R₀) (P : Link Γ R₀ → Prop) : Stock π R₀ :=
  { z with key a := if a.2.1 < a.2.2 ∧ P a then z.key a else (z.link a).2 }
theorem mean_stock (φ : Stock π R₀ → ℝ≥0∞) : mean (dist₀ (stock π R₀)) φ = mean (dist₀ (seeds π R₀)) fun z => φ (mix z fun _ => True) := by
  simp only [stock, seeds, dist_bind, mean_bind, dist_pure, mean_pure, mix, and_true]
theorem of_listed {S : Prop} {z : Stock π R₀} {l c K} (e : z.listed C S l c = some K) :
    ∃ x : Link Γ R₀, S ∧ x.2.1 ∉ C ∧ x.2.2 = l ∧ (z.link x).1 = c ∧ z.key x = K := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  have f := List.find?_some hx
  obtain ⟨s, a, b, c⟩ := @of_decide_eq_true _ (_) f
  exact ⟨x, s, a, b, c, rfl⟩
theorem of_unlisted {z : Stock π R₀} {l c} (e : z.listed C True l c = none) (x : Link Γ R₀) (a : x.2.1 ∉ C) (b : x.2.2 = l) :
    (z.link x).1 ≠ c := fun h => by
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 e) x (by simp)
  simp [a, b, h] at this
theorem listed_congr {z z' : Stock π R₀} (e : ∀ x, (z.link x).1 = (z'.link x).1) (l : Party Γ.ρ)
    (u : ∀ x : Link Γ R₀, x.2.1 ∉ C → x.2.2 = l → z.key x = z'.key x) (c) : z.listed C True l c = z'.listed C True l c := by
  unfold Stock.listed
  refine (Option.map_congr (g := z'.key) fun x hx => ?_).trans (by congr 2; funext x; rw [e])
  have f := List.find?_some hx
  obtain ⟨-, a, b, -⟩ := @of_decide_eq_true _ (_) f
  exact u x a b
theorem serving_congr {Q : Type} {R : Q → Type} {z z' : Stock π R₀} {signer opener opener'} (e₁ : z.public = z'.public)
    (e₂ : ∀ x, (z.link x).1 = (z'.link x).1) (e₃ : ∀ x : Link Γ R₀, x.2.1 ∈ C ∨ x.2.2 ∈ C → z.link x = z'.link x)
    (u : ∀ x : Link Γ R₀, x.2.1 ∉ C → x.2.2 ∉ C → z.key x = z'.key x)
    (o : ∀ l c, (∀ x : Link Γ R₀, x.2.1 ∉ C → x.2.2 = l → (z.link x).1 ≠ c) → opener l c = opener' l c) :
    serving (Q := Q) (R := R) C True True z signer opener = serving C True True z' signer opener' := by
  have k (l) (hl : l ∉ C) (c) : z.listed C True l c = z'.listed C True l c := listed_congr C e₂ l (fun x a b => u x a (b ▸ hl)) c
  have a (i) : (z.id i).1 = (z'.id i).1 := congrArg (fun f : Party Γ.ρ → π.sig.PK × π.kem.EK => (f i).1) e₁
  funext x b
  cases x with
  | link x =>
    simp only [serving]
    by_cases h : x.2.1 ∈ C ∨ x.2.2 ∈ C
    · simp only [h, if_true, e₃ x h]
    · rw [if_neg h, if_neg h, k _ (fun c => h (.inr c)), e₂]
      cases e : z'.listed C True x.2.2 (z'.link x).1 with
      | none => exact (of_unlisted C e x (fun c => h (.inl c)) rfl rfl).elim
      | some K => rfl
  | decaps l c =>
    simp only [serving]
    by_cases h : l ∈ C; · simp only [h, if_true]
    rw [if_neg h, if_neg h, ← k l h]
    cases e : z.listed C True l c with
    | none => simp only [Option.elim, o l c (of_unlisted C e)]
    | some K => rfl
  | _ => simp only [serving, a]
theorem val_congr (B : Client π R₀) {z z' : Stock π R₀} (e₁ : z.id = z'.id) (e₂ : z.kem = z'.kem) (e₃ : z.link = z'.link)
    (u : ∀ x : Link Γ R₀, x.2.1 ∉ C → x.2.2 ∉ C → z.key x = z'.key x) : val C True True B z = val C True True B z' := by
  have pub : z.public = z'.public := by funext i; simp only [Stock.public, e₁, e₂]
  have : hostOf C True True z = hostOf C True True z' := by
    funext x b
    simp only [hostOf, own, e₁, e₂]
    rw [serving_congr C pub (fun x => by rw [e₃]) (fun x _ => by rw [e₃]) u fun _ _ _ => rfl]
  simp only [val, this, pub]
/-- Some encapsulation between honest parties does not decapsulate to its key. -/
def Fails (z : Stock π R₀) : Prop := ∃ x ∈ (univ ×ˢ Cᶜ ×ˢ Cᶜ : Finset (Link Γ R₀)), π.opens (z.kem x.2.2).2 (z.link x).1 ≠ (z.link x).2
theorem val_lookup (B : Client π R₀) (z : Stock π R₀) (h : ¬ Fails C z) :
    val C True False B (mix z fun _ => True) = val C True True B (mix z fun _ => False) := by
  have ok (x : Link Γ R₀) (a : x.2.1 ∉ C) (b : x.2.2 ∉ C) : π.opens (z.kem x.2.2).2 (z.link x).1 = (z.link x).2 := by
    by_contra u; exact h ⟨x, by simp [a, b], u⟩
  have key (l) (hl : l ∉ C) (c) (K) (e : (mix z fun _ => False).listed C True l c = some K) : K = π.opens (z.kem l).2 c := by
    obtain ⟨x, -, a, rfl, rfl, rfl⟩ := of_listed C e
    simpa [mix] using (ok x a hl).symm
  have none' (l c) : (mix z fun _ => True).listed C False l c = none := by simp [Stock.listed]
  have : hostOf C True False (mix z fun _ => True) = hostOf C True True (mix z fun _ => False) := by
    funext x b
    cases x with
    | link x =>
      simp only [hostOf, own, serving, none']
      by_cases a : x.2.1 ∈ C ∨ x.2.2 ∈ C; · simp only [a, if_true]; rfl
      simp only [a, if_false, Option.getD_none]
      cases e : (mix z fun _ => False).listed C True x.2.2 ((mix z fun _ => False).link x).1 with
      | none => rfl
      | some K =>
        rw [key _ (fun c => a (.inr c)) _ K e]
        exact congrArg (fun k => dist₀ (pure (((z.link x).1, k), b))) (ok x (fun c => a (.inl c)) fun c => a (.inr c)).symm
    | decaps l c =>
      simp only [hostOf, own, serving, none']
      by_cases a : l ∈ C; · simp only [a, if_true]
      cases e : (mix z fun _ => False).listed C True l c with
      | none => rfl
      | some K => rw [key l a c K e]; rfl
    | _ => rfl
  simp only [val, this]; rfl

/-- The draws with the key of the receiver of `y` and all encapsulations to it drawn apart. -/
def relink (z : Stock π R₀) (y : Link Γ R₀) (k : π.kem.EK × π.kem.DK) (c : π.kem.CT × Shared32) (fresh : Link Γ R₀ → π.kem.CT × Shared32) :
    Stock π R₀ := { z with kem := update z.kem y.2.2 k, link a := if a.2.2 ≠ y.2.2 then z.link a else if a = y then c else fresh a }
theorem seeds_relink (y : Link Γ R₀) (φ : Stock π R₀ → ℝ≥0∞) : mean (dist₀ (seeds π R₀)) φ =
    mean (dist₀ π.kem.keygen) fun k => mean (dist₀ (π.kem.encaps k.1)) fun c => mean (dist₀ (seeds π R₀)) fun z =>
      mean (pi fun _ => dist₀ (π.kem.encaps k.1)) fun fresh => φ (relink z y k c fresh) := by
  simp only [seeds, dist_bind, mean_bind, dist_each, dist_across, dist_pure, mean_pure, dist_sample]
  have row (kem : Party Γ.ρ → π.kem.EK × π.kem.DK) (k) (g : (Link Γ R₀ → π.kem.CT × Shared32) → ℝ≥0∞) :
      mean (pi fun x : Link Γ R₀ => dist₀ (π.kem.encaps (update kem y.2.2 k x.2.2).1)) g =
      mean (dist₀ (π.kem.encaps k.1)) fun c => mean (pi fun x : Link Γ R₀ => dist₀ (π.kem.encaps (kem x.2.2).1)) fun link =>
        mean (pi fun _ : Link Γ R₀ => dist₀ (π.kem.encaps k.1)) fun fresh =>
          g fun a => if a.2.2 ≠ y.2.2 then link a else if a = y then c else fresh a := by
    have e : (fun x : Link Γ R₀ => dist₀ (π.kem.encaps (update kem y.2.2 k x.2.2).1)) =
        fun x => if x.2.2 ≠ y.2.2 then dist₀ (π.kem.encaps (kem x.2.2).1) else dist₀ (π.kem.encaps k.1) := by
      funext x; by_cases h : x.2.2 = y.2.2
      · simp [h]
      · simp [h]
    rw [e, mean_pi_merge, mean_comm (dist₀ (π.kem.encaps k.1))]
    refine congrArg _ (funext fun link => ?_)
    rw [mean_pi_update _ y]
    simp only [update_apply]
  calc _ = mean (each Γ.ρ.N fun _ => dist₀ π.sig.keygen) fun id => mean (dist₀ π.kem.keygen) fun k =>
        mean (each Γ.ρ.N fun _ => dist₀ π.kem.keygen) fun kem => mean (dist₀ (π.kem.encaps k.1)) fun c =>
        mean (pi fun x : Link Γ R₀ => dist₀ (π.kem.encaps (kem x.2.2).1)) fun link =>
        mean (pi fun _ : Link Γ R₀ => dist₀ (π.kem.encaps k.1)) fun fresh => mean (Common.unif (Link Γ R₀ → Shared32)) fun u =>
          φ (relink (⟨id, kem, link, u⟩ : Stock π R₀) y k c fresh) := by
        refine congrArg _ (funext fun id => ?_)
        rw [mean_each_update _ y.2.2]; simp only [row]; rfl
    _ = _ := by
        rw [mean_comm]
        refine congrArg _ (funext fun k => ?_)
        simp only [mean_comm (each Γ.ρ.N fun _ => dist₀ π.kem.keygen) (dist₀ (π.kem.encaps k.1))]
        rw [mean_comm]
        refine congrArg _ (funext fun c => congrArg _ (funext fun id => congrArg _ (funext fun kem =>
          congrArg _ (funext fun link => mean_comm _ _ _))))
theorem fails_le : mean (dist₀ (seeds π R₀)) (fun z => ind (Fails C z)) ≤ (R₀ * #Cᶜ ^ 2 : ℕ) * ENNReal.ofReal π.failure := by
  refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ (ENNReal.ofReal π.failure) fun x _ => le_of_eq ?_).trans
    (by rw [nsmul_eq_mul, card_product, card_product, card_univ, Fintype.card_fin, sq]))
  rw [seeds_relink x, Primitives.failure, pr_closed, ENNReal.ofReal_toReal (mean_ne_top _ ind_le_one)]
  simp [dist_bind, mean_bind, relink, dist_map, mean_map]
/-- One uniform key may be drawn apart. -/
theorem seeds_key (y : Link Γ R₀) (φ : Stock π R₀ → ℝ≥0∞) : mean (dist₀ (seeds π R₀)) φ = mean (Common.unif Shared32) fun u =>
    mean (dist₀ (seeds π R₀)) fun z => φ { z with key := update z.key y u } := by
  simp only [seeds, dist_bind, mean_bind, dist_pure, mean_pure, dist_sample]
  simp only [fun id kem link => mean_entry y fun u => φ ⟨id, kem, link, u⟩]
  simp only [fun (l : PMF (Link Γ R₀ → π.kem.CT × Shared32)) => mean_comm l (Common.unif Shared32),
    fun (l : PMF (Party Γ.ρ → π.kem.EK × π.kem.DK)) => mean_comm l (Common.unif Shared32)]
  exact mean_comm _ _ _

end Glaze.Game.Generated.WireService
