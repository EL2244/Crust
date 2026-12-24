import MoulinCores.Proof.Late.Steps
import MoulinCores.Proof.Gauss
import MoulinCores.Proof.Fit

/-! # Facts for the last simulation: shifts, the window, and uniform openings -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly Common.Gauss Finset Function Classical
open scoped ENNReal
variable {p : Profile} {α β : Type}

theorem pmf_bind (d : PMF α) (f : α → PMF β) : d >>= f = d.bind f := rfl
theorem map_equiv_apply (d : PMF α) (e : α ≃ β) (y : β) : d.map e y = d (e.symm y) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm y) fun x hx => if_neg fun h => hx (by simp [h]), if_pos (by simp)]
theorem given_map_equiv (d : PMF α) (e : α ≃ β) (P : β → Prop) : given (d.map e) P = (given d fun x => P (e x)).map e := by
  have m : (d.map e).toOuterMeasure {y | P y} = d.toOuterMeasure {x | P (e x)} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  by_cases h : d.toOuterMeasure {x | P (e x)} = 0
  · rw [given_of_null h, given_of_null (m.trans h)]
  · ext y
    rw [given_apply (m ▸ h), map_equiv_apply, map_equiv_apply, given_apply h, m, e.apply_symm_apply]

theorem rest_shift (ok : p.Ok) {π : Plan p} (hs : p.sure ≤ #π.honest) (z t : Vec 5 ℤ) :
    π.rest (z + t) = (π.rest z).map (· + (t, 0)) := ext_mean fun g => by
  have : √(#π.honest * p.dev.1 ^ 2 - smoothing p.k) ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (ok.rest_ge hs).1).ne'
  simp only [Plan.rest]
  rw [mean_map, mean_indep₂, mean_indep₂]
  simp only [Pi.add_apply, Int.cast_add]
  rw [← each_gauss_map_add fun _ => this, mean_map]
  simp only [Prod.mk_add_mk, add_zero]
/-- The noise on a coset, shifted, is the shifted noise on the shifted coset. -/
theorem coset_shift (ok : p.Ok) {π : Plan p} (hs : p.sure ≤ #π.honest) (A : Mat) (z t : Vec 5 ℤ) (Ω : Vec 6 Fq) :
    given (π.rest (z + t)) (image A · = Ω + A.app (modq t)) = (given (π.rest z) (image A · = Ω)).map (· + (t, 0)) := by
  rw [rest_shift ok hs]
  refine (given_map_equiv (π.rest z) (Equiv.addRight (t, 0)) _).trans (congrArg (fun P => (given _ P).map _) (funext fun y => ?_))
  have : image A (t, 0) = A.app (modq t) := by simp [Common.image, modq_zero]
  simp only [Equiv.coe_addRight, Common.image_add, this, add_left_inj]

/-- Inside the window, the lift is the opened value modulo 16. -/
theorem lift_inside {i : Place} {n m : ℤ} {x ψ : Fq} (hn : (n : Fq) = x) (lo : -(p.below i : ℤ) ≤ n) (hi : n < q + p.above i)
    (hm : |m| ≤ 196) (hψ : ψ = x - 16 * m) (ins : p.Inside i ψ) : (n : ZMod 16) = ψ.val := by
  have e : ((n - (ψ.val + 16 * m) : ℤ) : Fq) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val, hn, hψ]; ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e
  obtain ⟨h1, h2⟩ := ins
  have hq : (q : ℤ) = 8380417 := rfl
  have h2 : ψ.val + p.below i + 16 * 196 < 8380417 := h2
  rw [abs_le] at hm
  have : k = 0 := by rw [hq] at hk hi; omega
  have : n = ψ.val + 16 * m := by rw [this] at hk; omega
  rw [this]; push_cast
  rw [show (16 : ZMod 16) = 0 from rfl]; ring

/-! ## Uniform openings -/
theorem coupled_each {n : ℕ} {d : Fin n → PMF α} {d' : Fin n → PMF β} {Rel : Fin n → α → β → Prop}
    (h : ∀ i, Coupled (Rel i) 1 0 (d i) (d' i)) : Coupled (fun v v' => ∀ i, Rel i (v i) (v' i)) 1 0 (each n d) (each n d') := by
  induction n with
  | zero => exact Coupled.pure fun i => i.elim0
  | succ n ih =>
    refine coupled_seq (h 0) fun a b r => coupled_seq (ih fun i => h i.succ) fun v v' r' => Coupled.pure fun i => ?_
    cases i using Fin.cases with
    | zero => exact r
    | succ i => exact r' i
/-- A map onto a finite group that respects sums carries the uniform distribution to the uniform one. -/
theorem unif_map_onto {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] (φ : G →+ H) (onto : Surjective φ) :
    (unif G).map φ = unif H := by
  have e (h : H) : ((unif G).map φ).map (h + ·) = (unif G).map φ := by
    obtain ⟨g, rfl⟩ := onto h
    conv_rhs => rw [← unif_map_add g]
    simp only [PMF.map_comp, comp_def, map_add]
  calc (unif G).map φ = (unif H).bind fun h => ((unif G).map φ).map (h + ·) := by simp only [e, PMF.bind_const]
    _ = ((unif G).map φ).bind fun x => (unif H).map (x + ·) := by
      simp only [PMF.map, comp_def]; rw [PMF.bind_comm]; simp only [add_comm]
    _ = unif H := by simp only [unif_map_add, PMF.bind_const]
theorem coupled_core (v : p.Named) : Coupled (fun (c : Vec 6 Fq × p.Coins) ξ => c.1 = ξ) 1 0 (coreLaw v) (unif _) := by
  have := coupled_binds (Rel := fun (c : Vec 6 Fq × p.Coins) ξ => c.1 = ξ) (unif (Vec 6 Fq))
    (f := fun ξ => (p.coins v ξ).map (ξ, ·)) (g := PMF.pure) fun ξ _ => coupled_left _ fun _ _ => Coupled.pure rfl
  rwa [PMF.bind_pure] at this
/-- New blocks show uniform values on their places, under any shift. -/
theorem coupled_blocks (key : Key) (S : p.Slot → Prop) (b : p.Slot → Block p) (v : p.Slot → p.Named) (t : Vec 6 Fq) :
    Coupled (fun cs ψ => ∀ i, S (p.slot i) → Pub.residue cs i + t i = ψ i) 1 0
      (each p.slots fun l => if S l then (Cell.core (b l) (v l)).law key else PMF.pure {}) (unif (Vec 6 Fq)) := by
  have a := coupled_each (d := fun l => if S l then (Cell.core (b l) (v l)).law key else PMF.pure {})
    (d' := fun _ => unif (Vec 6 Fq)) (Rel := fun l w ξ => S l → w.core.1 = ξ) fun l => by
      split_ifs with h
      · have := (coupled_core (v l)).mono (Rel' := fun c ξ => S l → (Val.core { core := c }).1 = id ξ) (fun _ _ r _ => r) le_rfl le_rfl
        have := this.map (Rel := fun (w : Val p) ξ => S l → w.core.1 = ξ)
        rwa [PMF.map_id] at this
      · exact Coupled.of_forall _ fun _ _ _ h' => absurd h' h
  rw [← unif_pi] at a
  let φ : (p.Slot → Vec 6 Fq) →+ Vec 6 Fq := ⟨⟨fun ξ i => ξ (p.slot i) i, rfl⟩, fun _ _ => rfl⟩
  have c := coupled_maps (Rel := fun (ξ : p.Slot → Vec 6 Fq) ψ => t + φ ξ = ψ) (unif (p.Slot → Vec 6 Fq)) (f := id)
    (g := fun ξ => t + φ ξ) fun _ _ => rfl
  rw [PMF.map_id, show (fun ξ => t + φ ξ) = (t + ·) ∘ φ from rfl, ← PMF.map_comp,
    unif_map_onto φ fun ψ => ⟨fun _ => ψ, rfl⟩, unif_map_add] at c
  refine (a.trans c).mono ?_ (by simp) (by simp)
  rintro cs _ ⟨ξ, h, rfl⟩ i hi
  rw [Pub.residue, h _ hi, add_comm]; rfl

end MoulinCores.Late
