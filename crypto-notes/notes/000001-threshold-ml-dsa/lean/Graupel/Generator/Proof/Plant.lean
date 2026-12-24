import Graupel.Generator.Proof.Ramp
/-! One LWE sample gives one vector with the value of a step map: at the inner product with `(1, s)` if the sample is
real, and at a uniform residue if it is uniform. -/
noncomputable section
namespace Graupel.Generator
open Common Classical Matrix
open scoped ENNReal
variable {p n w : ℕ} {J γ : Type} [Fact p.Prime] [NeZero w]

/-- The places of the arcs are the residues. -/
def Steps.places (f : Steps p w J) : ((c : Fin f.arcs) × Fin (f.len c)) ≃ ZMod p :=
  (finSigmaFinEquiv.trans ((finCongr f.total).trans (ZMod.finEquiv p).toEquiv)).trans (Equiv.addLeft f.lo)

omit [NeZero w] in
theorem Steps.places_apply (f : Steps p w J) (x) : f.places x = f.first x.1 + (x.2.val : ℕ) := by
  have h (i : Fin p) : (ZMod.finEquiv p).toEquiv i = (i.val : ZMod p) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
    exact (Fin.cast_val_eq_self i).symm
  simp only [Steps.places, Equiv.trans_apply, Equiv.coe_addLeft, h, Steps.first, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply, Nat.cast_add, add_assoc]
  congr 3
  refine Finset.sum_bij (fun i _ => Fin.castLE x.1.2.le i) ?_ ?_ ?_ ?_
  · intro i _; simp [Fin.lt_def]
  · intro i _ j _ h; simpa [Fin.ext_iff] using h
  · intro d hd; exact ⟨⟨d.val, (Finset.mem_Iio.mp hd : d < x.1)⟩, Finset.mem_univ _, rfl⟩
  · intro i _; rfl

omit [NeZero w] in
theorem Steps.arc_places (f : Steps p w J) (x) : f.arc (f.places x) = x.1 := by
  have : Fin.cast f.total.symm ⟨(f.places x - f.lo).val, ZMod.val_lt _⟩ = finSigmaFinEquiv x := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
    ext
    simp only [Steps.places, Equiv.trans_apply, Equiv.coe_addLeft, add_sub_cancel_left, Fin.val_cast]
    rfl
  rw [Steps.arc, this, Equiv.symm_apply_apply]

/-- The residue at which the ramp ends is uniform, and it lies in the arc that was picked. -/
theorem cover (f : Steps p w J) (g : ZMod p → Fin f.arcs → PMF γ) :
    (unif (ZMod p)).bind (fun u => (split w (f.len (f.arc u))).bind fun y => (ramp w).bind fun e =>
      g (f.first (f.arc u) + (land y e.val : ℤ)) (f.arc u)) = (unif (ZMod p)).bind fun y => g y (f.arc y) := by
  have hl (c) : NeZero (f.len c) := ⟨by have := f.wide c; have := NeZero.pos w; omega⟩
  have : Nonempty ((c : Fin f.arcs) × Fin (f.len c)) := ⟨f.places.symm 0⟩
  rw [← unif_bind_equiv f.places, ← unif_bind_equiv f.places, ← unif_sigma f.len hl fun x => g (f.places x) (f.arc (f.places x))]
  congr 1; funext x
  simp only [f.arc_places]
  have := congrArg (fun μ : PMF ℤ => μ.bind fun i => g (f.first x.1 + (i : ℤ)) x.1) (split_ramp (f.wide x.1))
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Int.cast_natCast] at this
  simp only [f.places_apply]
  exact this

/-- The vectors in dimension `n + 1` as pairs. -/
def cons (p n : ℕ) : ZMod p × (Fin n → ZMod p) ≃ (Fin (n + 1) → ZMod p) := Fin.consEquiv fun _ => ZMod p

/-- For a uniform residue `y` and uniform `a`, the vector with inner product `y` is uniform. -/
theorem vector_uniform (s : Fin n → ZMod p) (g : (Fin (n + 1) → ZMod p) → ZMod p → PMF γ) :
    (unif (ZMod p)).bind (fun y => (unif (Fin n → ZMod p)).bind fun a => g (vecCons (y - a ⬝ᵥ s) a) y) =
      (unif _).bind fun v => g v (v ⬝ᵥ vecCons 1 s) := by
  let e : ZMod p × (Fin n → ZMod p) ≃ ZMod p × (Fin n → ZMod p) :=
    ⟨fun x => (x.1 - x.2 ⬝ᵥ s, x.2), fun x => (x.1 + x.2 ⬝ᵥ s, x.2), fun x => by simp, fun x => by simp⟩
  rw [← unif_bind_equiv (e.trans (cons p n)), unif_prod]
  congr 1; funext y; congr 1; funext a
  have : (e.trans (cons p n)) (y, a) = vecCons (y - a ⬝ᵥ s) a := rfl
  rw [this]; simp

theorem plant_real (f : Steps p w J) (s : Fin n → ZMod p) (g : (Fin (n + 1) → ZMod p) × J → PMF γ) :
    (unif (Fin n → ZMod p)).bind (fun a => (ramp w).bind fun e => (plant f (a, a ⬝ᵥ s + e.val)).bind g) =
      (unif _).bind fun v => g (v, f.at (v ⬝ᵥ vecCons 1 s)) := by
  rw [← vector_uniform s fun v y => g (v, f.at y)]
  simp only [Steps.at]
  rw [← cover f fun y c => (unif (Fin n → ZMod p)).bind fun a => g (vecCons (y - a ⬝ᵥ s) a, f.val c)]
  simp only [plant, bind, pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  conv_lhs => enter [2, e]; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  congr 1; funext u
  conv_lhs => enter [2, e]; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  congr 1; funext ⟨falls, z⟩; congr 1; funext e
  cases falls
  · congr 1; funext a
    simp only [land]; congr 3; push_cast; simp; ring
  · rw [← unif_bind_equiv (Equiv.neg (Fin n → ZMod p))]
    congr 1; funext a
    simp only [land]; congr 2; simp; ring

theorem plant_ideal (f : Steps p w J) (g : (Fin (n + 1) → ZMod p) × J → PMF γ) :
    (unif (Sample p n)).bind (fun ab => (plant f ab).bind g) =
      (unif _).bind fun v => (unif (ZMod p)).bind fun u => g (v, f.at u) := by
  simp only [plant, bind, pure, PMF.bind_bind, PMF.pure_bind, Steps.at]
  rw [PMF.bind_comm, PMF.bind_comm (unif (Fin (n + 1) → ZMod p))]
  congr 1; funext u
  rw [PMF.bind_comm]
  rw [← PMF.bind_const (split w (f.len (f.arc u))) ((unif (Fin (n + 1) → ZMod p)).bind _)]
  congr 1; funext ⟨falls, z⟩
  cases falls
  · let e : Sample p n ≃ ZMod p × (Fin n → ZMod p) :=
      ⟨fun x => (f.first (f.arc u) + z - x.2, x.1), fun x => (x.2, f.first (f.arc u) + z - x.1), fun x => by simp, fun x => by simp⟩
    exact unif_bind_equiv (e.trans (cons p n)) fun v => g (v, f.val (f.arc u))
  · let e : Sample p n ≃ ZMod p × (Fin n → ZMod p) :=
      ⟨fun x => (f.first (f.arc u) + z + x.2, -x.1), fun x => (-x.2, x.1 - (f.first (f.arc u) + z)), fun x => by simp, fun x => by simp⟩
    exact unif_bind_equiv (e.trans (cons p n)) fun v => g (v, f.val (f.arc u))
end Graupel.Generator
