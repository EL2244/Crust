import Refine.MoulinUnaided.Statement.Online
import Refine.MoulinUnaided.Proof.CoreFips
import Refine.MoulinCore.Proof.Ntt.All
import Refine.MoulinUnaided.Proof.CoreLift
import Moulin.Proof.Lift
/-! # The transform modulo P, the lift and the table of offsets of moulin-core, in the readings of the statement -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_core Finset

theorem elt_one (w : Fin 256 → Fq) (j : Fin 1) : Shared.Games.Rust.Ntt.elt (n := 1) w j = w :=
  funext fun k => congrArg w (Fin.ext (by
    obtain rfl : j = 0 := Subsingleton.elim ..
    show k.val + 256 * 0 = k.val; omega))
theorem fps_of {n} {l : List U64} {x : Fin n → Fp} (h : Below P l x) : Refine.Moulin.Fps l n (Moulin.Engine.nth x) :=
  ⟨h.upto.1, fun i hi => by rw [Moulin.Engine.nth, dif_pos hi]; exact (h.upto.2 ⟨i, hi⟩ hi).okp⟩
theorem of_fps {n} {l : List U64} {f : ℕ → Fp} (h : Refine.Moulin.Fps l n f) {x : Fin n → Fp} (e : ∀ i : Fin n, f i = x i) :
    Below P l x := Upto.below ⟨h.1, fun j hj => e j ▸ Word.ofp (h.2 j hj)⟩
theorem nth_block {n} (v : Vec n Fp) (c : Fin (n * 256)) (i : Fin 256) :
    Moulin.Engine.nth v (256 * (c.val / 256) + i.val) = v (finProdFinEquiv (c.divNat, i)) := by
  have e : (finProdFinEquiv (c.divNat, i)).val = 256 * (c.val / 256) + i.val := Nat.add_comm ..
  rw [Moulin.Engine.nth, dif_pos (e ▸ (finProdFinEquiv (c.divNat, i)).2)]
  exact congrArg v (Fin.ext e.symm)
theorem of_mod {n} (c : Fin (n * 256)) : Fin.ofNat 256 (c.val % 256) = c.modNat := Fin.ext (Nat.mod_mod ..)

variable [X : moulin_unaided.Ext]
theorem forward_spec {s : Slice U64} {a : Fin 256 → Fp} (h : Below P s.val a) :
    ntt.forward s ⦃ r => Below P r.val (slot a) ⦄ := Refine.Moulin.Fips.forward_p h
theorem inverse_spec {s : Slice U64} {a : Fin 256 → Fp} (h : Below P s.val (slot a)) :
    ntt.inverse s ⦃ r => Below P r.val a ⦄ := by
  refine spec_mono (Refine.Moulin.Circ.inverse_spec s _ (fps_of h)) fun r hr => of_fps hr fun i => ?_
  have : (fun k : Fin 256 => Moulin.Engine.nth (slot a) k) = Moulin.Proof.ntt a := funext fun k => dif_pos k.2
  rw [this, Fin.ofNat_val_eq_self]
  exact congrFun (coefficients_slot a) i
theorem forward_each_spec {n} {s : Slice U64} {v : Vec n Fp} (h : Below P s.val v) :
    ntt.forward_each s ⦃ r => Below P r.val (slots v) ⦄ := by
  refine spec_mono (Refine.Moulin.Circ.forward_each_spec s _ _ (fps_of h)) fun r hr => of_fps hr fun c => ?_
  rw [Refine.Moulin.Mapping.apply, if_pos (by simp [Refine.Moulin.Mapping.size])]
  show Moulin.Proof.ntt (fun i : Fin 256 => Moulin.Engine.nth v (256 * (c.val / 256) + (256 * 0 + i.val))) (.ofNat 256 (c.val % 256)) = _
  simp only [Nat.mul_zero, Nat.zero_add, nth_block, of_mod]; rfl
theorem inverse_each_spec {n} {s : Slice U64} {v : Vec n Fp} (h : Below P s.val (slots v)) :
    ntt.inverse_each s ⦃ r => Below P r.val v ⦄ := by
  refine spec_mono (Refine.Moulin.Circ.inverse_each_spec s _ _ (fps_of h)) fun r hr => of_fps hr fun c => ?_
  rw [Refine.Moulin.Mapping.apply, if_pos (by simp [Refine.Moulin.Mapping.size])]
  show Moulin.Proof.intt (fun k : Fin 256 => Moulin.Engine.nth (slots v) (256 * (c.val / 256) + k.val)) (.ofNat 256 (c.val % 256)) = _
  have : (fun k : Fin 256 => Moulin.Engine.nth (slots v) (256 * (c.val / 256) + k.val)) =
      Moulin.Proof.ntt fun i => v (finProdFinEquiv (c.divNat, i)) := funext fun k => by
    rw [nth_block, slots, div_pair, mod_pair]; rfl
  rw [this, of_mod]
  exact (congrFun (coefficients_slot _) _).trans (congrArg v (finProdFinEquiv.apply_symm_apply c))
theorem inverse_ntt_spec {s : Slice U32} {a : Fin 256 → Fq}
    (h : Below q s.val fun i : Fin 256 => ∑ u, a u * root i ^ u.val) : fips.inverse_ntt s ⦃ r => Below q r.val a ⦄ := by
  have e : (fun i : Fin 256 => ∑ u, a u * root i ^ u.val) = Shared.Games.Rust.Ntt.ntt a :=
    funext fun c => by simp only [Shared.Games.Rust.Ntt.ntt_form, root_eq]
  rw [e] at h
  refine spec_mono (Refine.Moulin.Fips.inverse_ntt_spec (n := 1) h) fun r hr => ?_
  have : Refine.Moulin.Fips.inttVec (n := 1) (Shared.Games.Rust.Ntt.ntt a) = a := funext fun c => by
    rw [Refine.Moulin.Fips.inttVec, elt_one, Shared.Games.Rust.Ntt.intt_ntt]
    exact congrArg a (Fin.ext (Nat.mod_eq_of_lt c.2))
  exact this ▸ hr
theorem round_to_q_spec {x : U64} {y : Fp} (h : Word x y) {e : I128} (he : |e.val| ≤ 2 ^ 62) :
    lift.round_to_q x e ⦃ r => Word r ((roundDiv (q * y.val + e.val) : ℤ) : Fq) ⦄ := by
  refine spec_mono (Refine.Moulin.spread_le x e h.okp.1 he) fun r hr => .ofq ⟨hr.1, hr.2.trans ?_⟩
  have := Correct.liftForm 1 y e.val
  rw [Moulin.lift, residue, Nat.cast_one, one_mul, mul_one] at this
  rw [this, h.okp.2, neg_mul]
theorem table_returns {m rho A} (h : MatrixIs m rho A) : pick.OffsetTable.new m ⦃ _ => True ⦄ :=
  spec_mono (Refine.Moulin.Steer.new_spec (matrix_iff.1 h)) fun _ _ => trivial
end Refine.MoulinUnaided
