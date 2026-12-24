import NistP.Cert.Inv.Bridge
import NistP.Cert.Shell.P384.Defs
import NistP.Cert.Shell.P521.Defs
/-!
# `Inverts` in the terms of the specifications on lists of words
-/
namespace NistP.Cert.Inv
open Isa NistP.Shell

theorem num_shift (b : Nat) (v : Nat → Int) (s n : Nat) : num b v s (n + 1) = v s + 2 ^ b * num b v (s + 1) n := by
  induction n with
  | zero => simp [num]
  | succ n ih => rw [num, ih, num, show s + 1 + n = s + (n + 1) by omega]; ring

theorem wv_sub (x : List W) (s n : Nat) : (wv (sub x s n) : Int) = num 64 (uAt x) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [num_shift, ← ih]
    simp only [sub, seg, wv, val, uAt]; push_cast; rfl

theorem Inverts.field {m w : Nat} [hp : Fact m.Prime] {f : List W → List W} (h : Inverts m w f) (x : List W)
    (hx : wv (sub x 0 w) < m) (h0 : ((wv (sub x 0 w) : Nat) : ZMod m) ≠ 0) :
    wv (sub (f x) 0 w) < m ∧ ((wv (sub (f x) 0 w) : Nat) : ZMod m) = ((wv (sub x 0 w) : Nat) : ZMod m)⁻¹ := by
  obtain ⟨a, b, -⟩ := h x (by rw [← wv_sub]; exact_mod_cast hx)
  rw [← wv_sub] at a b
  rw [← wv_sub] at b
  refine ⟨by exact_mod_cast a, eq_inv_of_mul_eq_one_left ?_⟩
  have := b (by
    rw [Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun d => h0 ((ZMod.natCast_eq_zero_iff _ _).2 d))
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 this
  push_cast at this
  exact sub_eq_zero.1 this

theorem Inverts.fe384 {f : List W → List W} (h : Inverts params384.p 6 f) : P384.FeInv f :=
  fun x => Inverts.field (m := NistP.P384.p) h x
theorem Inverts.sc384 {f : List W → List W} (h : Inverts params384.n 6 f) : P384.ScInv f :=
  fun x => Inverts.field (m := NistP.P384.n) h x
theorem Inverts.fe521 {f : List W → List W} (h : Inverts params521.p 9 f) : P521.FeInv f :=
  fun x => Inverts.field (m := NistP.P521.p) h x
theorem Inverts.sc521 {f : List W → List W} (h : Inverts params521.n 9 f) : P521.ScInv f :=
  fun x => Inverts.field (m := NistP.P521.n) h x

end NistP.Cert.Inv
