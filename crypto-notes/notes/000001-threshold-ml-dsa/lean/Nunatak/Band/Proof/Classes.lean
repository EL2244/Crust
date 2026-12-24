import Nunatak.Band.Proof.Fourier
/-! # A density on classes of points

Let a sample space be cut into classes, and let two coordinates map each class one to one onto a product of translated
shapes, with the shapes and their translates fixed on the class. Then the density of the relation `w = A y` against a uniform
point, summed over a class, is the class's size times the whole Fourier sum of its shapes at its centre. So against any
test that is fixed on classes, the density less one is the Fourier sum without the frequency 0. -/
noncomputable section
set_option maxRecDepth 20000
namespace Nunatak.Band
open Classical Finset Common Common.Regularity
open scoped BigOperators

/-- The class of a point under a key. -/
def keyClass {Ω K : Type} [Fintype Ω] (key : Ω → K) (ω : Ω) : Finset Ω := univ.filter (key · = key ω)

/-- Classes whose points the coordinates `y` and `w` map one to one onto the product of the shapes, translated by `c` and `c'`. -/
structure Classed {Ω K : Type} [Fintype Ω] (key : Ω → K) (y : Ω → Vec 5 Fq) (w : Ω → Vec 6 Fq)
    (Y : Ω → Vec 5 (Finset Fq)) (W : Ω → Vec 6 (Finset Fq)) (c : Ω → Vec 5 Fq) (c' : Ω → Vec 6 Fq) : Prop where
  fixed : ∀ ω ω', key ω' = key ω → Y ω' = Y ω ∧ W ω' = W ω ∧ c ω' = c ω ∧ c' ω' = c' ω
  maps : ∀ ω, ∀ ω' ∈ keyClass key ω, y ω' - c ω ∈ Fintype.piFinset (Y ω) ∧ w ω' - c' ω ∈ Fintype.piFinset (W ω)
  inj : ∀ ω, ∀ ω₁ ∈ keyClass key ω, ∀ ω₂ ∈ keyClass key ω, y ω₁ = y ω₂ → w ω₁ = w ω₂ → ω₁ = ω₂
  card : ∀ ω, #(keyClass key ω) = #(Fintype.piFinset (Y ω)) * #(Fintype.piFinset (W ω))

/-- The density of `w = A y` against a uniform `w`. -/
def relDensity (A : Mat) (y : Vec 5 Fq) (w : Vec 6 Fq) : ℝ := if A.app y = w then (q : ℝ) ^ 1536 else 0

section
variable {Ω K : Type} [Fintype Ω] {key : Ω → K} {y : Ω → Vec 5 Fq} {w : Ω → Vec 6 Fq} {Y : Ω → Vec 5 (Finset Fq)}
  {W : Ω → Vec 6 (Finset Fq)} {c : Ω → Vec 5 Fq} {c' : Ω → Vec 6 Fq}

theorem mem_keyClass_self (ω : Ω) : ω ∈ keyClass key ω := by simp [keyClass]

theorem mem_keyClass {ω ω' : Ω} : ω' ∈ keyClass key ω ↔ key ω' = key ω := by simp [keyClass]

/-- A sum over a class is a sum over the product of the shapes. -/
theorem sum_class (h : Classed key y w Y W c c') (ω : Ω) (F : Vec 5 Fq × Vec 6 Fq → ℂ) :
    ∑ ω' ∈ keyClass key ω, F (y ω' - c ω, w ω' - c' ω) =
      ∑ p ∈ Fintype.piFinset (Y ω) ×ˢ Fintype.piFinset (W ω), F p := by
  have inj : Set.InjOn (fun ω' => (y ω' - c ω, w ω' - c' ω)) (keyClass key ω) := fun ω₁ h₁ ω₂ h₂ e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have f1 : y ω₁ = y ω₂ := by
      have := congrArg (· + c ω) e1
      simpa only [sub_add_cancel] using this
    have f2 : w ω₁ = w ω₂ := by
      have := congrArg (· + c' ω) e2
      simpa only [sub_add_cancel] using this
    exact h.inj ω ω₁ h₁ ω₂ h₂ f1 f2
  have maps : ∀ ω' ∈ keyClass key ω,
      (y ω' - c ω, w ω' - c' ω) ∈ Fintype.piFinset (Y ω) ×ˢ Fintype.piFinset (W ω) := by
    intro ω' h'
    rw [mem_product]
    exact h.maps ω ω' h'
  have surj : Set.SurjOn (fun ω' => (y ω' - c ω, w ω' - c' ω)) (keyClass key ω)
      ((Fintype.piFinset (Y ω) ×ˢ Fintype.piFinset (W ω) : Finset (Vec 5 Fq × Vec 6 Fq)) : Set (Vec 5 Fq × Vec 6 Fq)) := by
    intro p hp
    rw [mem_coe] at hp
    obtain ⟨ω', h', e⟩ := surj_on_of_inj_on_of_card_le (fun ω' _ => (y ω' - c ω, w ω' - c' ω))
      (fun ω' h' => maps ω' h') (fun ω₁ ω₂ h₁ h₂ e => inj h₁ h₂ e) (by rw [card_product, h.card]) p hp
    exact ⟨ω', h', e.symm⟩
  exact sum_nbij _ maps inj surj fun _ _ => rfl


/-- The density summed over a class is the class's size times the Fourier sum of its shapes at its centre. -/
theorem class_density (h : Classed key y w Y W c c') (A : Mat) (hY : ∀ ω i, (Y ω i).Nonempty)
    (hW : ∀ ω k, (W ω k).Nonempty) (ω : Ω) :
    ∑ ω' ∈ keyClass key ω, (relDensity A (y ω') (w ω') : ℂ) =
      #(keyClass key ω) * waveOn A univ (Y ω) (W ω) (A.app (c ω) - c' ω) := by
  have e (ω' : Ω) : (relDensity A (y ω') (w ω') : ℂ) =
      (fun p : Vec 5 Fq × Vec 6 Fq => if A.app (c ω + p.1) = c' ω + p.2 then (q : ℂ) ^ 1536 else 0)
        (y ω' - c ω, w ω' - c' ω) := by
    simp only [relDensity, add_sub_cancel]
    split_ifs <;> push_cast <;> rfl
  rw [sum_congr rfl fun ω' _ => e ω',
    sum_class h ω (fun p : Vec 5 Fq × Vec 6 Fq => if A.app (c ω + p.1) = c' ω + p.2 then (q : ℂ) ^ 1536 else 0),
    ← density A (Y ω) (W ω) (c ω) (c' ω) (hY ω) (hW ω), h.card, sum_product]
  simp only [expect_eq_sum_div_card, ← sum_div]
  have c1 : (#(Fintype.piFinset (Y ω)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.piFinset_nonempty.2 (hY ω)).card_pos.ne'
  have c2 : (#(Fintype.piFinset (W ω)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.piFinset_nonempty.2 (hW ω)).card_pos.ne'
  push_cast
  field_simp

/-- The whole Fourier sum is one plus the sum without the frequency 0. -/
theorem waveOn_univ (A : Mat) (Y : Vec 5 (Finset Fq)) (W : Vec 6 (Finset Fq)) (b : Vec 6 Fq) (hY : ∀ i, (Y i).Nonempty)
    (hW : ∀ k, (W k).Nonempty) : waveOn A univ Y W b = 1 + waveOn A (univ.erase 0) Y W b := by
  rw [waveOn, ← add_sum_erase _ _ (mem_univ (0 : Vec 6 Fq)), waveOn]
  congr 1
  have m (S : Finset Fq) (hS : S.Nonempty) : meanChar S 0 = 1 := by
    rw [meanChar, hat]
    simp only [zero_mul, AddChar.map_zero_eq_one, sum_const, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast hS.card_pos.ne')
  have a0 : ∀ i, adj A 0 i = 0 := fun i => by simp [adj]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, AddChar.map_zero_eq_one, neg_zero, a0, m _ (hY _), m _ (hW _),
    prod_const_one, mul_one]

/-- **The density less one against a test fixed on classes** is the Fourier sum without the frequency 0. -/
theorem class_wave (h : Classed key y w Y W c c') (A : Mat) (hY : ∀ ω i, (Y ω i).Nonempty)
    (hW : ∀ ω k, (W ω k).Nonempty) (D : Ω → ℝ) (hD : ∀ ω ω', key ω' = key ω → D ω' = D ω) :
    ∑ ω, ((relDensity A (y ω) (w ω) : ℂ) - 1) * D ω =
      ∑ ω, waveOn A (univ.erase 0) (Y ω) (W ω) (A.app (c ω) - c' ω) * D ω := by
  have fib (G : Ω → ℂ) : ∑ ω, G ω = ∑ k ∈ univ.image key, ∑ ω ∈ univ.filter (key · = k), G ω :=
    (sum_fiberwise_of_maps_to (fun ω _ => mem_image_of_mem key (mem_univ ω)) G).symm
  rw [fib, fib]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨ω0, -, rfl⟩ := mem_image.1 hk
  change ∑ ω ∈ keyClass key ω0, _ = ∑ ω ∈ keyClass key ω0, _
  have d (ω : Ω) (hω : ω ∈ keyClass key ω0) : D ω = D ω0 := hD ω0 ω (mem_keyClass.1 hω)
  have f (ω : Ω) (hω : ω ∈ keyClass key ω0) := h.fixed ω0 ω (mem_keyClass.1 hω)
  have l : ∑ ω ∈ keyClass key ω0, ((relDensity A (y ω) (w ω) : ℂ) - 1) * D ω =
      ∑ ω ∈ keyClass key ω0, ((relDensity A (y ω) (w ω) : ℂ) - 1) * D ω0 :=
    sum_congr rfl fun ω hω => by rw [d ω hω]
  have r : ∑ ω ∈ keyClass key ω0, waveOn A (univ.erase 0) (Y ω) (W ω) (A.app (c ω) - c' ω) * D ω =
      ∑ ω ∈ keyClass key ω0, waveOn A (univ.erase 0) (Y ω0) (W ω0) (A.app (c ω0) - c' ω0) * D ω0 :=
    sum_congr rfl fun ω hω => by rw [d ω hω, (f ω hω).1, (f ω hω).2.1, (f ω hω).2.2.1, (f ω hω).2.2.2]
  rw [l, r, ← sum_mul, sum_sub_distrib, class_density h A hY hW ω0, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    waveOn_univ A _ _ _ (hY ω0) (hW ω0)]
  ring

end
end Nunatak.Band
