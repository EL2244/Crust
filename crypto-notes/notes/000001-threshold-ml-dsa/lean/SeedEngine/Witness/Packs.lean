import SeedEngine.Witness.Rings
import SeedEngine.Statement.Program

/-! # Ways into bundles exist

Bits travel on a basis of the field of their points, and values modulo `2ⁿ` on a basis of the Galois ring modulo `2ⁿ`. In both
cases an element that joins one value for each basis element gives back all these values. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Module

variable {H σ : Type}

/-- A map of rings that keeps points and slots and drops what a message does not read, times an element. -/
def packOfHom {k : Kind H σ} {c : Carrier H σ} (ρ : k.P →+* c.T) (point : ∀ j, ρ (k.pts.x j) = c.pts.x j)
    (slot : ∀ s, ρ (k.slot s) = c.slots.a s) (zero : ∀ w ∈ k.W, k.pr w = 0 → ρ w = 0) (θ : c.T) : k.Pack c where
  map := (AddMonoidHom.mulLeft θ).comp ρ.toAddMonoidHom
  point j y := by show θ * ρ _ = _ * (θ * ρ y); rw [map_mul, point, mul_left_comm]
  slot s y := by show θ * ρ _ = _ * (θ * ρ y); rw [map_mul, slot, mul_left_comm]
  zero w hw h := by show θ * ρ w = 0; rw [zero w hw h, mul_zero]

/-- **Bits on a basis.** In the field with `2 ^ m` elements, `m` bits share a slot and read back. -/
theorem bits_pack {m : ℕ} [NeZero m] (s : Spots H σ (GaloisField 2 m)) :
    ∃ (a : Fin m → (bits s).Pack ⟨GaloisField 2 m, s.points, s.slots⟩) (back : Fin m → GaloisField 2 m → ZMod 2),
      ∀ (τ : Fin m → ZMod 2) b, back b (∑ c, (a c).map ((bits s).up (τ c))) = τ b := by
  let θ := finBasisOfFinrankEq (ZMod 2) (GaloisField 2 m) (GaloisField.finrank 2 (NeZero.ne m))
  refine ⟨fun c => packOfHom (.id _) (fun _ => rfl) (fun _ => rfl) ?_ (θ c), fun b y => θ.repr y b, fun τ b => ?_⟩
  · rintro _ ⟨v, rfl⟩ h
    rw [show v = 0 from ((bits s).pr_up v).symm.trans h, map_zero]
    rfl
  · have : ∀ c, θ c * algebraMap (ZMod 2) (GaloisField 2 m) (τ c) = τ c • θ c := fun c => by rw [mul_comm, Algebra.smul_def]
    show θ.repr (∑ c, θ c * algebraMap (ZMod 2) (GaloisField 2 m) (τ c)) b = τ b
    simp only [this]
    exact congrFun (θ.repr_sum_self τ) b

variable {d n : ℕ} [NeZero d] (G : Galois d)

/-- The Galois ring modulo `2ⁿ`. -/
abbrev Reduced (n : ℕ) := G.R ⧸ Ideal.span {(2 : G.R) ^ n}

instance : Fintype (Reduced G n) := have := Module.finite_of_finite (ZMod 16) (M := G.R); Fintype.ofFinite _

/-- **Values modulo `2ⁿ` on a basis.** In a Galois ring of degree `d`, reduced modulo `2ⁿ`, `d` values share a slot and read back. -/
theorem words_pack (hn : n ≤ 4) (t : Spots H σ G.R) :
    ∃ (a : Fin d → (words G hn t).Pack ⟨Reduced G n, (t.map (Ideal.Quotient.mk _)).points, (t.map (Ideal.Quotient.mk _)).slots⟩)
      (back : Fin d → Reduced G n → ZMod (2 ^ n)),
      ∀ (τ : Fin d → ZMod (2 ^ n)) b, back b (∑ c, (a c).map ((words G hn t).up (τ c))) = τ b := by
  let π := ZMod.castHom (pow_dvd_sixteen hn) (ZMod (2 ^ n))
  have kill : ∀ y ∈ Ideal.span {(2 : G.R) ^ n}, ∀ b, π (G.basis.repr y b) = 0 := fun y hy b => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hy
    rw [show (2 : G.R) ^ n * z = ((2 : ZMod 16) ^ n) • z by rw [Algebra.smul_def, map_pow, map_ofNat], map_smul,
      Finsupp.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
    exact mul_eq_zero_of_left (by exact_mod_cast ZMod.natCast_self (2 ^ n)) _
  let ρ : G.R →+* Reduced G n := Ideal.Quotient.mk _
  refine ⟨fun c => packOfHom ρ (fun _ => rfl) (fun _ => rfl) ?_ (ρ (G.basis c)),
    fun b y => π (G.basis.repr y.out b), fun τ b => ?_⟩
  · rintro _ ⟨c, rfl⟩ h
    rw [words_pr, repr_algebraMap _ G.first] at h
    obtain ⟨e, he⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h
    have : algebraMap (ZMod 16) G.R c = 2 ^ n * e := by
      rw [← ZMod.natCast_zmod_val c, he, map_natCast]
      push_cast; rfl
    exact (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(2 : G.R) ^ n})).2 (Ideal.mem_span_singleton.2 ⟨e, this⟩)
  · let y : G.R := ∑ c, (((τ c).val : ℕ) : ZMod 16) • G.basis c
    have e : ∑ c, ρ (G.basis c) * ρ ((τ c).val : G.R) = ρ y := by
      simp only [y, map_sum, Algebra.smul_def, map_natCast, map_mul, mul_comm]
    have k := kill ((ρ y).out - y) ((Ideal.Quotient.eq (I := Ideal.span {(2 : G.R) ^ n})).1 (Ideal.Quotient.mk_out (ρ y))) b
    rw [map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero,
      show G.basis.repr y b = _ from congrFun (G.basis.repr_sum_self _) b, map_natCast, ZMod.natCast_zmod_val] at k
    exact (congrArg (fun z : Reduced G n => π (G.basis.repr z.out b)) e).trans k

end SeedEngine.Witness
