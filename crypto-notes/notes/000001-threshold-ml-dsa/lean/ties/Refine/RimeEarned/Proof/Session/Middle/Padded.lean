import Refine.RimeEarned.Proof.States
import Refine.RimeEarned.Proof.Pack
/-! # Residues and padded refinements -/
noncomputable section
namespace Refine.RimeEarned.Middle
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}

theorem pad_inverse_spec (m : U32) (hm : 0 < m.val) : session.inverse m ⦃ r => r.val = 2 ^ 32 / m.val + 1 ⦄ := by
  unfold session.inverse
  step as ⟨i, hi⟩
  replace hi : i.val = 2 ^ 32 := by rw [hi]; simp [U64.size, U64.numBits]
  rw [lift, bind_tc_ok]
  have ej : (core.convert.num.FromU64U32.from m).val = m.val := by simp
  step as ⟨k, hk⟩
  have : k.val ≤ 2 ^ 32 := by rw [hk, hi]; exact (Nat.div_le_self _ _).trans (by norm_num)
  step as ⟨l, hl⟩
  rw [hl, hk, hi, ej]
theorem reciprocal (v m : ℕ) (hm : 0 < m) (h : v * m < 2 ^ 32) : v * (2 ^ 32 / m + 1) / 2 ^ 32 = v / m := by
  have e1 := Nat.div_add_mod (2 ^ 32) m
  have e2 := Nat.mod_lt (2 ^ 32) hm
  have e3 := Nat.div_add_mod v m
  have e4 := Nat.mod_lt v hm
  generalize 2 ^ 32 / m = d at *
  generalize 2 ^ 32 % m = r at *
  generalize v / m = k at *
  generalize v % m = s at *
  generalize (2 : ℕ) ^ 32 = N at *
  have hN : 0 < N := by omega
  refine Nat.div_eq_of_lt_le ?_ ?_
  · subst e1 e3; nlinarith [Nat.zero_le (k * (m - r)), Nat.mul_le_mul_left k e2.le]
  · refine Nat.lt_of_mul_lt_mul_left (a := m) ?_
    have : m * (v * (d + 1)) = v * (N - r) + v * m := by rw [← e1, Nat.add_sub_cancel]; ring
    rw [this]
    have h1 : v * (N - r) ≤ v * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : (v + 1) * N ≤ m * (k + 1) * N := Nat.mul_le_mul_right _ (by rw [← e3]; nlinarith)
    nlinarith
theorem residue_spec (v m : U32) {inv} (hi : session.inverse m = ok inv) (hm : 0 < m.val ∧ m.val < 2 ^ 16) (hv : v.val < 2 ^ 16) :
    session.residue v m inv ⦃ r => r.val = v.val % m.val ⦄ := by
  have ei : inv.val = 2 ^ 32 / m.val + 1 := by have := pad_inverse_spec m hm.1; rwa [hi, spec_ok] at this
  have hb : inv.val ≤ 2 ^ 32 + 1 := by rw [ei]; exact Nat.succ_le_succ (Nat.div_le_self _ _)
  have hr := reciprocal v.val m.val hm.1 (by nlinarith [hm.2])
  have hd := Nat.div_add_mod v.val m.val
  have hmod := Nat.mod_lt v.val hm.1
  unfold session.residue
  rw [lift, bind_tc_ok]
  have e0 : (core.convert.num.FromU64U32.from v).val = v.val := by simp
  step as ⟨j, hj⟩
  have e1 : j.val = v.val * inv.val := by
    rw [hj, core.num.U64.wrapping_mul_val_eq, e0, Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; nlinarith)
  step as ⟨k, hk⟩
  have e2 : k.val = v.val / m.val := by rw [hk, e1, ei, Nat.shiftRight_eq_div_pow, hr]
  have hk' : v.val / m.val ≤ v.val := Nat.div_le_self _ _
  step as ⟨w, hw⟩
  have e3 : w.val = v.val / m.val := by rw [hw, UScalar.cast_val_eq, e2]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  step as ⟨s, hs⟩
  have e4 : s.val = m.val * (v.val / m.val) := by
    rw [hs, core.num.U32.wrapping_mul_val_eq, e3, Scalar.size_eq, Nat.mul_comm]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  step as ⟨t, ht⟩
  have e5 : t.val = v.val % m.val := by
    rw [ht, core.num.U32.wrapping_sub_val_eq, e4, Scalar.size_eq]; show (_ + (2 ^ 32 - _)) % 2 ^ 32 = _; omega
  rw [UScalar.cast_val_eq, e5]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)
theorem inverse_returns (m : U32) (hm : 0 < m.val) : ∃ inv, session.inverse m = ok inv :=
  let ⟨r, e, _⟩ := spec_imp_exists (pad_inverse_spec m hm); ⟨r, e⟩
theorem nats_ext {ty : UScalarTy} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (hl : l.length = n) (h : ∀ j < n, (l[j]!).val = f j) :
    nats l = (List.range n).map f := by
  refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
  have hj : j < l.length := by simpa using h1
  have := h j (by omega)
  rw [getElem!_pos l j hj] at this
  simp [nats, this]
theorem set_keeps {T : Type} [Inhabited T] {l : List T} {i : ℕ} (hi : i < l.length) {z : T} {P : ℕ → T → Prop} (h : ∀ j < i, P j l[j]!)
    (hz : P i z) : ∀ j < i + 1, P j (l.set i z)[j]! := fun j hj => by
  by_cases e : j = i
  · subst e; rwa [getElem!_pos _ j (by simpa using hi), List.getElem_set_self]
  · have := h j (by omega)
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)] using this
theorem put_refined_spec (h : IsRow x ρ) (r : Slice I32) (pads : Slice U8) (out : alloc.vec.Vec U8) {Z P : ℕ → ℤ}
    (hr : IntsAre' (ρ.nR) r.val Z ∧ Within (ρ.nR) (2 * ρ.L'') Z)
    (hl : pads.length = ρ.nR ∧ ∀ p (hp : p < pads.val.length), (pads.val[p].val : ℤ) = P p) (ho : out.length ≤ 2 ^ 31) :
    session.put_refined x r pads out ⦃ o => bytes o.val = bytes out.val ++
      ρ.encB ((List.range (ρ.nR)).map fun p => ((Z p + P p) % ρ.L'').toNat) ⦄ := by
  have z := h.sizes
  have eL := h.fine
  have zL := z.L''
  have lr : r.val.length = ρ.nR := by simpa using congrArg List.length hr.1
  unfold session.put_refined
  obtain ⟨inv, hi⟩ := inverse_returns x.fine (by omega)
  rw [hi, bind_tc_ok]
  step as ⟨w, w1, w2⟩
  refine spec_bind (Pₘ := fun r => r.length = ρ.nR ∧ ∀ p < ρ.nR, (r.val[p]!).val = ((Z p + P p) % ρ.L'').toNat) ?_ ?_
  · unfold session.put_refined_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U16) => r.length = ρ.nR ∧
      ∀ p < k, (r.val[p]!).val = ((Z p + P p) % ρ.L'').toNat) _ _ _ _ (by simp) ⟨by simpa [lr] using w2, by simp⟩ ?_ ?_
    · rintro p it it' s hp e ⟨a1, a2⟩
      unfold nextOf at e
      unfold session.put_refined_loop.body
      simp only [e, bind_tc_ok, lift]
      have hp' : p.val < ρ.nR := by simpa [lr] using hp
      have l1 := hl.1
      step as ⟨i2, f2⟩
      step as ⟨i4, f4⟩
      step as ⟨i6, f6⟩
      have k1 : i2.val = Z p.val := by
        have := congrArg (·[p.val]?) hr.1
        simpa [ints, List.getElem?_eq_getElem (show p.val < r.val.length by omega), hp', ← f2] using this
      have k2 := abs_le.1 (hr.2 p.val hp')
      have p1 := hl.2 p.val (by scalar_tac)
      rw [← f6] at p1
      have b6 : i6.val < 256 := by scalar_tac
      generalize hw : core.num.U32.wrapping_add (core.num.U32.wrapping_add _ i4) _ = t
      have et : (t.val : ℤ) = Z p.val + 2 * ρ.L'' + P p.val := by
        rw [← hw, ← p1, ← k1]
        simp only [core.num.U32.wrapping_add_val_eq, IScalar.hcast_val_eq, core.convert.num.FromU32U8.from_val_eq, Scalar.size_eq,
          UScalarTy.numBits]
        omega
      step with residue_spec t x.fine hi (by omega) (by omega) as ⟨i12, f12⟩
      step as ⟨_, back, _, fb⟩
      refine ⟨_, rfl, by rw [fb]; simpa using a1, ?_⟩
      rw [fb, alloc.vec.Vec.set_val_eq]
      refine set_keeps (P := fun p (e : U16) => e.val = ((Z p + P p) % ρ.L'').toNat) (by scalar_tac) a2 ?_
      have : ((t.val % x.fine.val : ℕ) : ℤ) = (Z p.val + P p.val) % ρ.L'' := by
        push_cast; rw [et, eL, show Z p.val + 2 * (ρ.L'' : ℤ) + P p.val = Z p.val + P p.val + ρ.L'' * 2 by ring, Int.add_mul_emod_self_left]
      rw [f12, ← this, Int.toNat_natCast]
    · rintro it it' s e ⟨a1, a2⟩
      unfold nextOf at e
      unfold session.put_refined_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a1, by simpa [lr] using a2⟩
  rintro v ⟨r1, r2⟩
  have er := nats_ext r1 r2
  step
  refine spec_mono (put_fine_spec h out _ ⟨by simpa using r1, ?_⟩ ho) fun o e => by rw [e, deref_val, er]
  rw [deref_val, er]
  intro e he
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
  have := Int.emod_lt_of_pos (Z p + P p) (show (0 : ℤ) < ρ.L'' by omega)
  omega
end Refine.RimeEarned.Middle
