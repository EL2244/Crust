import Rime.Mldsa87.Masked.Proof.Bound.SmallIdleKey
import Rime.Witness.Live.KeyWorld
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Keygen
namespace Idle
theorem hardMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld f c) : HardMasked C' ld c (fun _ => .ret f) 0 0 :=
  ⟨hardKey C' ld f c, fun r _ => hardBox _ _ fun i => run_quiet (P := Any) (Core.Many.toIdeal C') Any i
    ((only_sample _).bind fun _ _ => trivial) (fun j => run_quiet (Share.toSums C') Any j ((only_sample _).map fun _ _ => trivial)
      (dealt_only (T := Masked.signer ρ W) C' ld r f) fun _ _ _ _ => trivial) fun _ _ _ _ => trivial⟩
def world : World 3 := ⟨{1}, 0, Rime.Live.toyScheme, Rime.Live.toyKem, fun _ _ _ _ => 0, 1, 2 ^ 24, 2 ^ 92, 2 ^ 68, 2 ^ 64⟩
theorem sound : ∀ x c m rnd s, world.identity.sign (world.identity.gen x).2 c m rnd = some s → world.identity.verify (world.identity.gen x).1 c m s :=
  fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl
def junk (G : Setting) (s : G.W.identity.Sig) : Forgery G := ⟨⟨0, ⟨0, 0, fun _ => (0, [], none), fun _ => 0⟩, fun _ => (([], 0), s)⟩, [], [], [], []⟩
theorem unit_mass : Quantum.mass (S := { X := Unit, V := Unit, W := Unit, K := 1 }) (fun _ => 1) = 1 := by
  simp only [Quantum.mass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast (by decide)
def still {G : Setting} {T : Signer G} (f : Forgery G) : Foe T := ⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1, fun _ => .ret f⟩
theorem keeps {G : Setting} {T : Signer G} (f : Forgery G) : Keeps (still (T := T) f) (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) :=
  ⟨by norm_num [Within], ⟨unit_mass,
    fun _ => trivial⟩, fun _ => trivial⟩
end Idle
open Rime.Mldsa87.MaskedForm.Bound.Idle in
theorem idle : Idle := by
  have h : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by simp
  refine ⟨rows[1], List.getElem_mem _, rfl, rfl, world, ⟨({1} : Finset (Fin 3)), rfl⟩, (0 : Fin 3), still (junk _ (0, [], [])), rfl,
      ⟨h, subset_rfl, by decide, by show 2 ^ 24 ≤ _; norm_num, sound⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Bound.Idle.keeps _, if_pos (.inl (by decide)), hardMasked _ _ _⟩
end Rime.Mldsa87.MaskedForm.Bound
