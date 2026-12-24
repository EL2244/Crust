import Refine.MoulinMajorityFull.Proof.CheckRound
import Refine.MoulinMajorityFull.Proof.FieldRead
import Refine.MoulinMajorityFull.Proof.PortTab
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Types.EngineCheck
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open Common Moulin MoulinMajority MoulinMajority.Check
open moulin_majority_full.ring.integer
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof
open Moulin.Engine (nth)
abbrev E4 := Kp

def IsP (x : U64) (v : Fp) : Prop := FpOk x ∧ fpOf x = v
def IsQ (x : U32) (v : Fq) : Prop := FqOk x ∧ fqOf x = v
def Is4 (x : Array U64 8#usize) (v : E4) : Prop := KpOk x ∧ kpOf x = v
def Is8 (x : Array U32 16#usize) (v : Kq) : Prop := KqOk x ∧ kqOf x = v
def part (v : E4) (c : ℕ) : Fp := nth (Check.coords v) c
theorem part_fin (v : E4) (c : Fin 8) : part v c = Check.coords v c := by simp [part, nth]
theorem is4_iff {x : Array U64 8#usize} {v : E4} : Is4 x v ↔ Tab IsP x.val 8 (part v) := by
  have hl : x.val.length = 8 := by simp
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨hl, fun i hi => ⟨h ⟨i, hl ▸ hi⟩, ?_⟩⟩
    exact ((part_fin _ ⟨i, hl ▸ hi⟩).trans (coords_kpOf x _)).symm
  · intro h
    refine ⟨fun i => (h.2 i (by omega)).1, Check.coords.injective (funext fun i => ?_)⟩
    rw [coords_kpOf, ← part_fin]; exact (h.2 i (by omega)).2
def IsPoint (a : Array U64 2#usize) (v : Fp × Fp) : Prop := Tab IsP a.val 2 fun i => if i = 0 then v.1 else v.2
def Pts (l : List (Array U64 2#usize)) (n : ℕ) (x : ℕ → Fp) : Prop := Tab IsPoint l n fun a => (x a, apart n x a)
def Near (k : ℕ) (h : ring.integer.Held) (v : Fp) : Prop := |h.v| ≤ k * 2 ^ 43 ∧ (h.v : Fp) = v
def RowIs {L : Usize} (k : ℕ) (r : check.Row L) (f : ℕ → Fp) : Prop := Tab (Near k) r.held.val L.val f
def LongIs (k : ℕ) (s : check.Long) (v : E4) : Prop :=
  Tab (fun (x : U128) (u : Fp) => x.val ≤ k * 2 ^ 91 ∧ (x.val : Fp) = u) s.sums.val 8 (part v)
def root (k : ℕ) : Fp := 7 ^ ((Moulin.P - 1) / (2 * k))
def Sized (P : Plan) : Prop := 0 < P.products ∧ P.products ≤ 2 ^ 24
theorem Sized.bounds {P : Plan} (h : Sized P) : 0 < P.k1 ∧ P.k1 ≤ 2 ^ 16 ∧ 0 < P.k2 ∧ P.k2 ≤ 2 ^ 24 ∧ P.k1 * P.k2 ≤ 2 ^ 25 := by
  have h1 := P.k1_pos; have h2 : P.k1 ≤ 2 ^ 16 := (best_le P.products 16).2
  have h3 : P.k1 * P.k2 ≤ P.products + P.k1 - 1 := Nat.mul_div_le _ _
  have := h.2
  refine ⟨h1, h2, P.k2_pos h.1, ?_, by omega⟩
  exact Nat.div_le_of_le_mul (by have := h.1; nlinarith [Nat.sub_add_cancel (show 1 ≤ P.products + P.k1 by omega)])
theorem Near.mono {k m : ℕ} {h : ring.integer.Held} {v : Fp} (a : Near k h v) (e : k ≤ m) : Near m h v :=
  ⟨a.1.trans (by have : (k : ℤ) ≤ m := by exact_mod_cast e
                 nlinarith), a.2⟩

section
variable {T : Type}
@[step] theorem secret_new (w : secret.Wipe T) (x : T) : secret.Secret.new w x ⦃ r => r = x ⦄ := by
  simp [secret.Secret.new]
@[step] theorem secret_deref (w : secret.Wipe T) (x : secret.Secret T) :
    secret.Secret.Insts.CoreOpsDerefDeref.deref w x ⦃ r => r = x ⦄ := by simp [secret.Secret.Insts.CoreOpsDerefDeref.deref]
@[step] theorem secret_deref_mut (w : secret.Wipe T) (x : secret.Secret T) :
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut w x ⦃ r back => r = x ∧ back = fun t => t ⦄ := by
  simp [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
@[step] theorem secret_push (z : _root_.zeroize.DefaultIsZeroes T) (v : secret.Secret (alloc.vec.Vec T)) (x : T)
    (h : v.val.length < Usize.max) : secret.SecretVec.push z v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]; step as ⟨r, e⟩; exact e
theorem extend_spec (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) : alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun _ _ => hc _)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
@[step] theorem secret_extend (v : secret.Secret (alloc.vec.Vec field.Fp)) (s : Slice field.Fp)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_mono (spec_bind (extend_spec _ (fun _ => rfl) v s h) fun _ e => by simpa using e) fun _ e => e
@[step] theorem div_ceil_spec (x y : Usize) (hy : 0 < y.val) :
    core.num.Usize.div_ceil x y ⦃ r => r.val = ceilDiv x.val y.val ⦄ := by
  exact Rust.roundUp_spec x y hy
end
end Refine.MoulinMajorityFull.Check
