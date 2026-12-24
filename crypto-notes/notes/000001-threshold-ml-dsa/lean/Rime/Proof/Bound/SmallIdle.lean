import Rime.Proof.Bound.SmallIdleKey
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.KeyWorld
noncomputable section
namespace Rime.Bound
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen
namespace Idle
section
variable {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) {B : Sess.Player ℓ W} {P} (b : ∀ i, Only None P (B i))
include b
theorem tries_only (i) : Only None Any ((Sess.toTries C').run B i) :=
  run_quiet (Sess.toTries C') Any i ((only_sample _).map fun _ _ => trivial) b fun _ _ _ _ => trivial
theorem forge_only (u) : Only None (· = none) ((Sess.toForge C').run B u) := by
  refine run_quiet (Sess.toForge C') (fun s : Sess.State ℓ W => s.group = none) u ?_ b fun a s _ k => ?_
  · refine Only.map (P := fun y : Sess.Input ℓ W × Sess.State ℓ W => y.2.group = none) ?_ fun _ e => e
    unfold Sess.first Sess.starts
    exact (only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => (only_sample _).map fun _ _ => rfl
  · simp only [Sess.toForge, k]; exact rfl
theorem session_zero (j) : euf W.identity ((toSigner W.identity j).run ((Sess.toForge C').run B)) = 0 :=
  euf_zero fun vk => run_quiet (P := (· = none)) (toSigner W.identity j) Any vk ((only_sample _).map fun _ _ => trivial) (forge_only C' b)
    fun a s e _ => by subst e; exact rfl
end
theorem stream_zero {ℓ : Line} {W : World ℓ.n} (weak) {D : Core.Single.Caller ℓ} (d : ∀ i, Only None Any (D i)) :
    streams W.prf ((Sess.toStreams ℓ W weak).run D ()) = 0 := by
  refine streams_zero (run_quiet (Sess.toStreams ℓ W weak) (fun s : Tries.State ℓ × Bool => s.2 = false ∧ s.1.key = none) ()
    ((only_sample _).map fun _ _ => ⟨rfl, rfl⟩) d fun a s _ k => ?_)
  show Only _ _ (Sess.boxLast _ _ a s)
  unfold Sess.boxLast; rw [k.1, k.2]; exact rfl
theorem ideal_only {ℓ : Line} {W : World ℓ.n} {D : Core.Single.Caller ℓ} (d : ∀ i, Only None Any (D i)) (i) :
    Only None Any ((Core.Single.toIdeal ℓ W mark).run D i) :=
  run_quiet (Core.Single.toIdeal ℓ W mark) Any i ((only_sample _).bind fun _ _ => trivial) d fun _ _ _ _ => trivial
theorem hardOpen {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) (ld f c) : HardOpen C' ld c (fun _ => .ret f) 0 0 :=
  ⟨hardKey C' ld f c, fun r _ => have b := dealt_only (T := Open.signer ℓ W) C' ld r f
    ⟨hardBox _ _ (ideal_only (tries_only C' b)), (stream_zero _ (tries_only C' b)).le, fun j => (session_zero C' b j).le⟩⟩
theorem hardMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld f c) : HardMasked C' ld c (fun _ => .ret f) 0 0 :=
  ⟨hardKey C' ld f c, fun r _ => hardBox _ _ fun i => run_quiet (P := Any) (Core.Many.toIdeal C') Any i
    ((only_sample _).bind fun _ _ => trivial) (fun j => run_quiet (Share.toSums C') Any j ((only_sample _).map fun _ _ => trivial)
      (dealt_only (T := Masked.signer ρ W) C' ld r f) fun _ _ _ _ => trivial) fun _ _ _ _ => trivial⟩
def world : World 3 := { Live.toyWorld 3 {1} 0 (fun _ _ _ _ => 0) with qG := 1, qRun := 2 ^ 24, qOff := 2 ^ 92, qC := 2 ^ 68, qS := 2 ^ 64 }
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
open Rime.Bound.Idle in
theorem idle : Idle := by
  have h : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by simp
  refine ⟨⟨lines[1], by simp, rfl, rfl, world, ⟨({1} : Finset (Fin 3)), rfl⟩, (0 : Fin 3), still (junk _ (0, [], [])), rfl,
      ⟨h, subset_rfl, by decide, by show 2 ^ 24 ≤ _; norm_num, sound⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Bound.Idle.keeps _, if_pos (by decide), hardOpen _ _ _⟩,
    rows[1], by simp, rfl, rfl, world, ⟨({1} : Finset (Fin 3)), rfl⟩, (0 : Fin 3), still (junk _ (0, [], [])), rfl,
      ⟨h, subset_rfl, by decide, by show 2 ^ 24 ≤ _; norm_num, sound⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Bound.Idle.keeps _, if_pos (by decide), hardMasked _ _ _⟩
end Rime.Bound
