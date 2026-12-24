import Aggregate.Circuit.Proof.Hint
import Aggregate.Circuit.Proof.Verifier.Ntt

namespace Aggregate.Circuit.Ring

open Aggregate.Circuit Polynomial

theorem ring_zeta256 : (1753 : F) ^ 256 = -1 := by
  have h : ((1753 ^ 256 + 1 : ℕ) : F) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; decide +kernel
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h
  exact eq_neg_of_add_eq_zero_left h

theorem zetaAt_pow256 (i : ℕ) : zetaAt i ^ 256 = -1 := by
  unfold zetaAt
  rw [← pow_mul, mul_comm, pow_mul, ring_zeta256, pow_succ, pow_mul]
  simp

theorem red_rep (w : V) : red (rep w) = w := by
  funext n; simp [red, rep]

theorem red_eq_iff (f g : Poly) : red f = red g ↔ ∀ k, q ∣ f k - g k := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  unfold red
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rfl

noncomputable def evAt (i : ℕ) : Hint.Rq →+* F :=
  AdjoinRoot.lift (RingHom.id F) (zetaAt i) (by simp [zetaAt_pow256])

noncomputable def evHom : Hint.Rq →+* (Fin 256 → F) := RingHom.pi fun i : Fin 256 => evAt i

theorem evHom_apply (x : Hint.Rq) (i : Fin 256) : evHom x i = evAt i x := by
  unfold evHom; exact RingHom.pi_apply _ x i

theorem evAt_ρ (i : ℕ) : evAt i Hint.ρ = zetaAt i := by
  unfold evAt Hint.ρ; exact AdjoinRoot.lift_root _

theorem evHom_emb (f : Poly) : evHom (Hint.emb f) = evalNtt (red f) := by
  funext i
  rw [evHom_apply]
  unfold Hint.emb evalNtt red
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_intCast, evAt_ρ]

section
variable (h71 : ∀ w, ntt w = evalNtt w) (hinv : ∀ w, ntt (intt w) = w)
include h71 hinv

theorem evHom_bijective_of : Function.Bijective evHom := by
  have hs : Function.Surjective ntt := fun w => ⟨intt w, hinv w⟩
  have hi : Function.Injective ntt := Finite.injective_iff_surjective.2 hs
  constructor
  · intro x y h
    obtain ⟨f, rfl⟩ := Hint.emb_surjective x
    obtain ⟨g, rfl⟩ := Hint.emb_surjective y
    rw [evHom_emb, evHom_emb, ← h71, ← h71] at h
    exact Hint.emb_congr ((red_eq_iff f g).1 (hi h))
  · intro w
    exact ⟨Hint.emb (rep (intt w)), by rw [evHom_emb, red_rep, ← h71, hinv]⟩

theorem line9_isWApprox_of (A : Fin 6 → Fin 5 → V) (z : Fin 5 → Poly) (c : Poly) (t1 : Fin 6 → Poly) :
    Hint.IsWApprox (fun k m => Hint.emb (rep (intt (A k m)))) t1 c z (line9 A z c t1) := by
  intro k
  apply (evHom_bijective_of h71 hinv).1
  have e : ∀ f : Poly, evHom (Hint.emb f) = ntt (red f) := fun f => by rw [evHom_emb, h71]
  have e2 : Hint.emb (t1 k) * 2 ^ d = Hint.emb fun n => t1 k n * 2 ^ d := by
    have := Hint.emb_smul (2 ^ d) (t1 k)
    rw [show (fun n => t1 k n * 2 ^ d) = fun n => 2 ^ d * t1 k n from funext fun n => mul_comm _ _, this]
    push_cast; ring
  rw [e2, map_sub, map_sum, map_mul]
  simp only [map_mul, e, red_rep, hinv]
  unfold line9
  rw [red_rep, hinv]
  funext s
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply]

end

theorem line9_isWApprox (A : Fin 6 → Fin 5 → V) (z : Fin 5 → Poly) (c : Poly) (t1 : Fin 6 → Poly) :
    Hint.IsWApprox (fun k m => Hint.emb (rep (intt (A k m)))) t1 c z (line9 A z c t1) :=
  line9_isWApprox_of ntt_eq_eval ntt_intt A z c t1

theorem line9_coeff (A : Fin 6 → Fin 5 → V) (z : Fin 5 → Poly) (c : Poly) (t1 : Fin 6 → Poly)
    (k : Fin 6) (n : Fin 256) :
    q ∣ line9 A z c t1 k n -
      ((∑ m, Hint.nmul (rep (intt (A k m))) (z m) n) - Hint.nmul c (fun j => 2 ^ d * t1 k j) n) := by
  have hs : ∀ (s : Finset (Fin 5)) (f : Fin 5 → Poly), Hint.emb (∑ m ∈ s, f m) = ∑ m ∈ s, Hint.emb (f m) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [Hint.emb]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Hint.emb_add, ih]
  have h : Hint.emb (line9 A z c t1 k) =
      Hint.emb ((∑ m, Hint.nmul (rep (intt (A k m))) (z m)) - Hint.nmul c (fun j => 2 ^ d * t1 k j)) := by
    rw [line9_isWApprox A z c t1 k, Hint.emb_sub, hs, Hint.emb_nmul, Hint.emb_smul]
    simp only [Hint.emb_nmul]
    push_cast; ring
  have := (Hint.emb_eq_iff _ _).1 h n
  simpa only [Pi.sub_apply, Finset.sum_apply] using this

end Aggregate.Circuit.Ring
