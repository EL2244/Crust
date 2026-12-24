import Refine.RimeEarned.Proof.Session.Shared
import Refine.RimeEarned.Proof.View
/-! # Padded values -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

namespace Early
theorem bytesToBits_drop (n : ℕ) (b : Bytes) : bytesToBits (b.drop n) = (bytesToBits b).drop (8 * n) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    cases b with
    | nil => simp [bytesToBits]
    | cons z b =>
      rw [List.drop_succ_cons, ih, bytesToBits, bytesToBits, List.flatMap_cons, show 8 * (n + 1) = (integerToBits z 8).length + 8 * n by
        simp [integerToBits]; omega, List.drop_length_add_append]
theorem unpacked_drop (b : Bytes) (m p : ℕ) : unpacked 4 (b.drop m) p = unpacked 4 b (2 * m + p) := by
  rw [unpacked, unpacked, bytesToBits_drop, part, part, List.drop_drop]; congr 4; omega
theorem nats_ext {ty : UScalarTy} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (hl : l.length = n) (h : ∀ j < n, (l[j]!).val = f j) :
    nats l = (List.range n).map f := by
  refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
  have hj : j < l.length := by simpa using h1
  have := h j (by omega)
  rw [getElem!_pos l j hj] at this
  simp [nats, this]
theorem nats_get {ty : UScalarTy} (l : List (UScalar ty)) {j : ℕ} (h : j < l.length) : (nats l)[j]! = l[j].val := by
  rw [getElem!_pos _ j (by simpa using h)]; simp [nats]
theorem set_keeps {T : Type} [Inhabited T] {l : List T} {i : ℕ} (hi : i < l.length) {z : T} {P : ℕ → T → Prop} (h : ∀ j < i, P j l[j]!)
    (hz : P i z) : ∀ j < i + 1, P j (l.set i z)[j]! := fun j hj => by
  by_cases e : j = i
  · subst e; rwa [getElem!_pos _ j (by simpa using hi), List.getElem_set_self]
  · have := h j (by omega)
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)] using this
theorem empty_bytes : bytes (Array.to_slice (Std.Array.empty U8)).val = [] := rfl

theorem put_padded_spec (h : IsRow x ρ) {v b} (hv : IsNonce ρ v b) (low top : Slice U8) (out : alloc.vec.Vec U8) {P T : ℕ → ℤ}
    (hl : low.length = ρ.nP ∧ ∀ p (hp : p < low.val.length), (low.val[p].val : ℤ) = P p ∧ P p < ρ.steps p)
    (ht : ρ.nP / 2 ≤ top.length ∧ ∀ p < ρ.nP, unpacked 4 (bytes top.val) p = T p) (ho : out.length ≤ 2 ^ 31) :
    session.put_padded x v low top out ⦃ r => bytes r.val = bytes out.val ++
      ρ.encA ((List.range ρ.nP).map fun p => ((b.k p + P p + ρ.steps p * T p) % (16 * ρ.steps p)).toNat) ⦄ := by
  have z := h.sizes
  have eL := h.l
  have e0 := h.l0
  have zL := z.L
  have z0 := z.L0
  have zP := z.nP
  unfold session.put_padded
  step as ⟨t0, c0⟩
  obtain ⟨wide, hw0⟩ := inverse_returns t0 (by omega)
  rw [hw0, bind_tc_ok]
  step as ⟨t1, c1⟩
  obtain ⟨other, hw1⟩ := inverse_returns t1 (by omega)
  rw [hw1, bind_tc_ok]
  refine spec_bind (row_places_spec h) fun i e2 => ?_
  step as ⟨w, w1, w2⟩
  have e3 : w.len.val = ρ.nP := by simpa [e2] using w2
  refine spec_bind (Pₘ := fun r => r.length = ρ.nP ∧
    ∀ p < ρ.nP, (r.val[p]!).val = ((b.k p + P p + ρ.steps p * T p) % (16 * ρ.steps p)).toNat) ?_ ?_
  · unfold session.put_padded_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U16) => r.length = ρ.nP ∧
      ∀ p < k, (r.val[p]!).val = ((b.k p + P p + ρ.steps p * T p) % (16 * ρ.steps p)).toNat) _ _ _ _ (by simp) ⟨by omega, by simp⟩ ?_ ?_
    · rintro p it it' s hp e ⟨a1, a2⟩
      unfold nextOf at e
      unfold session.put_padded_loop.body
      simp only [e, bind_tc_ok, lift]
      have l1 := hl.1
      have l2 := ht.1
      have l3 := hv.2.2.1.1
      obtain ⟨s1, s2, -, zh⟩ := z.grid p.val
      refine spec_bind (steps_spec h p) fun l el => ?_
      refine spec_bind (Pₘ := fun inv => ∀ t : U32, t.val = 16 * l.val → session.inverse t = ok inv) ?_ fun inv hi => ?_
      · rw [el, Row.steps_eq]
        split
        · next c => exact (spec_ok _).2 fun t ht => by rw [← hw0]; congr 1; rw [if_pos (by scalar_tac)] at ht; scalar_tac
        · next c => exact (spec_ok _).2 fun t ht => by rw [← hw1]; congr 1; rw [if_neg (by scalar_tac)] at ht; scalar_tac
      step as ⟨turn, e1⟩
      replace hi := hi turn e1
      step as ⟨i1, f1⟩
      step as ⟨i3, f3, f4⟩
      step as ⟨i6, f6⟩
      step as ⟨ar, fa⟩
      step as ⟨i7, f7⟩
      step as ⟨i8, f8⟩
      have hp' : p.val < ρ.nP := by omega
      have k1 : i8.val = b.k p.val := by
        have := hv.2.2.1.2 p.val (by omega)
        rw [← f6, ← f7, getElem!_pos v.k.val _ (by omega), ← fa, getElem!_pos ar.val _ (by simp; omega)] at this
        rw [f8, this]
      have k2 := hv.2.2.2.k p.val hp'
      have p1 := hl.2 p.val (by scalar_tac)
      rw [← f1] at p1
      rw [ht.2 _ hp'] at f3
      have m1 : l.val * i3.val ≤ 32 * 15 := Nat.mul_le_mul (by omega) (by omega)
      generalize hw : core.num.U32.wrapping_add (core.num.U32.wrapping_add _ turn) _ = t
      have et : (t.val : ℤ) = b.k p.val + 16 * ρ.steps p.val + (P p.val + ρ.steps p.val * T p.val) := by
        rw [← hw, ← f3, ← p1.1, ← k1, ← el]
        simp only [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, IScalar.hcast_val_eq,
          core.convert.num.FromI32I16.from_val_eq, core.convert.num.FromU32U8.from_val_eq, Scalar.size_eq, UScalarTy.numBits]
        rw [← Nat.cast_mul]
        generalize l.val * i3.val = u at *
        omega
      have m2 : (ρ.steps p.val : ℤ) * T p.val ≤ 32 * 15 := by rw [← f3, ← el]; exact_mod_cast m1
      step with residue_spec t turn hi (by omega) (by omega) as ⟨i12, f12⟩
      step as ⟨_, back, _, fb⟩
      refine ⟨_, rfl, by rw [fb]; simpa using a1, ?_⟩
      rw [fb, alloc.vec.Vec.set_val_eq]
      refine set_keeps (P := fun p (e : U16) => e.val = ((b.k p + P p + ρ.steps p * T p) % (16 * ρ.steps p)).toNat) (by scalar_tac) a2 ?_
      have : ((t.val % turn.val : ℕ) : ℤ) = (b.k p.val + P p.val + ρ.steps p.val * T p.val) % (16 * ρ.steps p.val) := by
        push_cast; rw [et, e1, el]; push_cast
        generalize (ρ.steps p.val : ℤ) = L
        rw [show b.k p.val + 16 * L + (P p.val + L * T p.val) = b.k p.val + P p.val + L * T p.val + 16 * L by ring, Int.add_emod_right]
      rw [f12, ← this, Int.toNat_natCast]
    · rintro it it' s e ⟨a1, a2⟩
      unfold nextOf at e
      unfold session.put_padded_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a1, e3 ▸ a2⟩
  rintro r ⟨r1, r2⟩
  have er := nats_ext r1 r2
  step
  refine spec_mono (put_coarse_spec h out _ ⟨by simpa using r1, fun p hp => ?_⟩ ho) fun o e => by rw [e, deref_val, er]
  have := (z.grid p).1
  have := Int.emod_lt_of_pos (b.k p + P p + ρ.steps p * T p) (show (0 : ℤ) < 16 * ρ.steps p by omega)
  rw [deref_val, er, Nat.mod_eq_of_lt hp, getElem!_pos _ p (by simpa using hp), List.getElem_map, List.getElem_range]
  omega
end Early
end Refine.RimeEarned
