import Gyre.Links.Proof.ServiceSign
import Common.Ladder.Proof.Each
/-! # The steps to uniform link keys -/
noncomputable section
namespace Gyre.Links
open Common Classical Finset Function
open scoped ENNReal BigOperators
variable {n : ℕ} {π : Primitives} (C : Finset (Fin n)) {α β γ : Type}

theorem mean_each_cons (p : Fin (n + 1) → PMF α) (g : (Fin (n + 1) → α) → ℝ≥0∞) :
    mean (each (n + 1) p) g = mean (p 0) fun a => mean (each n fun i => p i.succ) fun v => g (Fin.cons a v) := by
  rw [Ladder.each_succ', mean_bind]; simp only [mean_map]
theorem mean_each_two (p : Fin n → PMF α) (p' : Fin n → PMF β) (f : α → β → γ) (g : (Fin n → γ) → ℝ≥0∞) :
    mean (each n fun i => (p i).bind fun a => (p' i).map (f a)) g =
      mean (each n p) fun u => mean (each n p') fun v => g fun i => f (u i) (v i) := by
  induction n with
  | zero =>
    have e {δ : Type} (r : Fin 0 → PMF δ) : each 0 r = PMF.pure Fin.elim0 := rfl
    simp only [e, mean_pure]; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [mean_each_cons, mean_bind, mean_map, ih]
    refine congrArg _ (funext fun a => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun u => congrArg _ (funext fun b => congrArg _ (funext fun v => congrArg g ?_)))
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem mean_column (p : Fin n → PMF α) (κ : PMF α) (i l : Fin n) (g : (Fin n → Fin n → α) → ℝ≥0∞) :
    mean (each n fun _ => each n (update p l κ)) g = mean κ fun c => mean (each n fun _ => each n p) fun link =>
      mean (each n fun _ => κ) fun fresh => g fun a b => if b ≠ l then link a b else if a = i then c else fresh a := by
  rw [Ladder.each_update]
  refine (mean_each_two (fun _ => κ) (fun _ => each n p) (fun x v => update v l x) g).trans ?_
  rw [mean_each_update _ i]
  refine congrArg _ (funext fun c => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun link => congrArg _ (funext fun fresh => congrArg g ?_))
  funext a b; by_cases h : b = l
  · subst h; by_cases a = i <;> simp [*]
  · simp [h]
/-- One entry of a uniform table may be drawn apart. -/
theorem mean_entry [Fintype α] [Nonempty α] (i l : Fin n) (g : (Fin n → Fin n → α) → ℝ≥0∞) : mean (unif (Fin n → Fin n → α)) g =
    mean (unif α) fun u => mean (unif (Fin n → Fin n → α)) fun v => g fun a b => if (a, b) = (i, l) then u else v a b := by
  rw [← mean_unif_prod (fun x : α × (Fin n → Fin n → α) => g fun a b => if (a, b) = (i, l) then x.1 else x.2 a b)]
  let e : α × (Fin n → Fin n → α) ≃ α × (Fin n → Fin n → α) := Function.Involutive.toPerm
    (fun x => (x.2 i l, fun a b => if (a, b) = (i, l) then x.1 else x.2 a b)) fun x => by
      refine Prod.ext (by simp) (funext fun a => funext fun b => ?_)
      by_cases h : (a, b) = (i, l)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp
      · simp only [h, if_false]
  have := mean_unif_equiv e fun x => g x.2
  rw [mean_unif_prod (fun x : α × (Fin n → Fin n → α) => g x.2)] at this
  simp only [mean_const] at this
  first | exact this | exact this.symm

/-- The links in `P` keep their uniform keys, and the others get their true keys in that place. -/
def Seeds.mix (z : Seeds n π) (P : Fin n × Fin n → Prop) : Seeds n π :=
  { z with uniform := fun a b => if P (a, b) then z.uniform a b else (z.link a b).2 }
theorem uniformKey_congr {z z' : Seeds n π} (e : z.link = z'.link) (l : Fin n) (u : ∀ i ∉ C, z.uniform i l = z'.uniform i l) (c) :
    uniformKey C True z l c = uniformKey C True z' l c := by
  rw [uniformKey, uniformKey, e]
  refine Option.map_congr fun i hi => u i ?_
  have := List.find?_some hi
  exact (@of_decide_eq_true _ (_) this).1
theorem val_congr (B : Client n π) {z z' : Seeds n π} (e₁ : z.id = z'.id) (e₂ : z.kem = z'.kem) (e₃ : z.link = z'.link)
    (u : ∀ i ∉ C, ∀ l ∉ C, z.uniform i l = z'.uniform i l) : val C True True B z = val C True True B z' := by
  have : hostOf C True True z = hostOf C True True z' := by
    funext x b
    cases x <;> simp only [hostOf, service, serveWith, e₁, e₂]
    next i l => by_cases c : l ∈ C
                · simp only [c, not_true, if_false]
                · rw [uniformKey_congr C e₃ l (u · · l c), e₃]
    next l c => by_cases h : l ∈ C
                · simp only [h, if_true]
                · rw [uniformKey_congr C e₃ l (u · · l h)]
  have pub : z.public = z'.public := by funext i; simp only [Seeds.public, e₁, e₂]
  simp only [val, this, pub]
/-- Some honest link does not decapsulate to its key. -/
def Fails (z : Seeds n π) : Prop := ∃ x ∈ Cᶜ ×ˢ Cᶜ, π.opens (z.kem x.2).2 (z.link x.1 x.2).1 ≠ (z.link x.1 x.2).2
theorem val_lookup (B : Client n π) (z : Seeds n π) (h : ¬ Fails C z) :
    val C True False B z = val C True True B (z.mix fun _ => False) := by
  have key (l) (hl : l ∉ C) (c) (K) (e : uniformKey C True (z.mix fun _ => False) l c = some K) : K = π.opens (z.kem l).2 c := by
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 e
    have f := List.find?_some hi
    obtain ⟨a, -, rfl⟩ := @of_decide_eq_true _ (_) f
    by_contra u
    exact h ⟨(i, l), by simp [a, hl], fun e => u (by simpa [Seeds.mix] using e.symm)⟩
  have none' (l c) : uniformKey C False z l c = none := by simp [uniformKey]
  have : hostOf C True False z = hostOf C True True (z.mix fun _ => False) := by
    funext x b
    cases x with
    | link i l =>
      simp only [hostOf, service, serveWith, none']
      by_cases a : i ∈ C; · simp only [a, if_true]
      by_cases c : l ∈ C; · simp only [c, not_true, if_false]
      simp only [a, c, if_false, not_false_eq_true, if_true, Option.getD_none]
      have ok : π.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2 := by
        by_contra u; exact h ⟨(i, l), by simp [a, c], u⟩
      cases e : uniformKey C True (z.mix fun _ => False) l ((z.mix fun _ => False).link i l).1 with
      | none => rfl
      | some K => rw [key l c _ K e]; exact congrArg (fun k => dist (pure (some ((z.link i l).1, k), b))) ok.symm
    | decaps l c =>
      simp only [hostOf, service, serveWith, none']
      by_cases a : l ∈ C; · simp only [a, if_true]
      cases e : uniformKey C True (z.mix fun _ => False) l c with
      | none => rfl
      | some K => rw [key l a c K e]; rfl
    | _ => rfl
  simp only [val, this]; rfl

/-- The seeds with the key of `l` and all links to it drawn apart. -/
def Seeds.relink (z : Seeds n π) (i l : Fin n) (k : π.kem.EK × π.kem.DK) (c : π.kem.CT × Key) (fresh : Fin n → π.kem.CT × Key) :
    Seeds n π := { z with kem := update z.kem l k, link := fun a b => if b ≠ l then z.link a b else if a = i then c else fresh a }
theorem seeds_relink (i l : Fin n) (φ : Seeds n π → ℝ≥0∞) : mean (dist (seeds π)) φ =
    mean (dist π.kem.keygen) fun k => mean (dist (π.kem.encaps k.1)) fun c => mean (dist (seeds π)) fun z =>
      mean (each n fun _ => dist (π.kem.encaps k.1)) fun fresh => φ (z.relink i l k c fresh) := by
  simp only [seeds, dist_bind, mean_bind, dist_each, dist_pure, mean_pure, dist_sample]
  have row (kem : Fin n → π.kem.EK × π.kem.DK) (k) (g : (Fin n → Fin n → π.kem.CT × Key) → ℝ≥0∞) :
      mean (each n fun _ => each n fun b => dist (π.kem.encaps (update kem l k b).1)) g =
      mean (dist (π.kem.encaps k.1)) fun c => mean (each n fun _ => each n fun b => dist (π.kem.encaps (kem b).1)) fun link =>
        mean (each n fun _ => dist (π.kem.encaps k.1)) fun fresh =>
          g fun a b => if b ≠ l then link a b else if a = i then c else fresh a := by
    have e : (fun b => dist (π.kem.encaps (update kem l k b).1)) =
        update (fun b => dist (π.kem.encaps (kem b).1)) l (dist (π.kem.encaps k.1)) := by
      funext b; by_cases h : b = l
      · subst h; simp
      · simp [h]
    rw [e]; exact mean_column _ _ i l g
  calc _ = mean (each n fun _ => dist π.sig.keygen) fun id => mean (dist π.kem.keygen) fun k =>
        mean (each n fun _ => dist π.kem.keygen) fun kem => mean (dist (π.kem.encaps k.1)) fun c =>
        mean (each n fun _ => each n fun b => dist (π.kem.encaps (kem b).1)) fun link =>
        mean (each n fun _ => dist (π.kem.encaps k.1)) fun fresh => mean (unif (Fin n → Fin n → Key)) fun u =>
          φ ((⟨id, kem, link, u⟩ : Seeds n π).relink i l k c fresh) := by
        refine congrArg _ (funext fun id => ?_)
        rw [mean_each_update _ l]; simp only [row]; rfl
    _ = _ := by
        rw [mean_comm]
        refine congrArg _ (funext fun k => ?_)
        simp only [mean_comm (each n fun _ => dist π.kem.keygen) (dist (π.kem.encaps k.1))]
        rw [mean_comm]
        refine congrArg _ (funext fun c => congrArg _ (funext fun id => congrArg _ (funext fun kem =>
          congrArg _ (funext fun link => mean_comm _ _ _))))
theorem fails_le : mean (dist (seeds π)) (fun z => ind (Fails C z)) ≤ #(Cᶜ ×ˢ Cᶜ) * ENNReal.ofReal π.failure := by
  refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ => le_of_eq ?_).trans (by rw [nsmul_eq_mul]))
  rw [seeds_relink x.1 x.2, Primitives.failure, pr_closed, ENNReal.ofReal_toReal (mean_ne_top _ ind_le_one)]
  simp [dist_bind, mean_bind, Seeds.relink, dist_map, mean_map]
/-- One uniform key may be drawn apart. -/
theorem seeds_key (i l : Fin n) (φ : Seeds n π → ℝ≥0∞) : mean (dist (seeds π)) φ = mean (unif Key) fun u =>
    mean (dist (seeds π)) fun z => φ { z with uniform := fun a b => if (a, b) = (i, l) then u else z.uniform a b } := by
  simp only [seeds, dist_bind, mean_bind, dist_pure, mean_pure, dist_sample]
  simp only [fun id kem link => mean_entry i l fun u => φ ⟨id, kem, link, u⟩]
  simp only [fun (l : PMF (Fin n → Fin n → π.kem.CT × Key)) => mean_comm l (unif Key),
    fun (l : PMF (Fin n → π.kem.EK × π.kem.DK)) => mean_comm l (unif Key)]
  exact mean_comm _ _ _
end Gyre.Links
