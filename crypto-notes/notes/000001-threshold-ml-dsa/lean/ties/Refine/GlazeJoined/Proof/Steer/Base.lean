import Refine.GlazeJoined.Statement.Steer
import Refine.Glaze.Proof.Steer
/-! # The table of steering, and shared facts -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

/-- All parts of the table but t0. -/
structure Frame (T : steer.Table) (S : Key) (Φ : File) (n : ℕ) : Prop where
  format : S.P = par (setOf T.format) ∧ S.spread = spreadOf T.format
  signers : T.signers.val = n ∧ n < 2 ^ 16
  cell : T.cell.val = 4092 ∧ S.cell = 4092
  counts : T.centrings.val = 32 ∧ T.moves.val = 10
  file : FileIs T.file Φ ∧ ∀ i < 256, |Φ.v0 i| ≤ 2 ^ 23
  first : FirstIs T.first.val S.P.k (S.col 0)
  second : T.second.val.length = S.P.k ∧ ∀ r < S.P.k, ∀ j < 512, u32 (T.second.val[r]!).val[j]! = lay (S.col 1 r) j % q
  moved : T.moved.val.length = S.P.k ∧ ∀ r < S.P.k, ∀ j < 768, u32 (T.moved.val[r]!).val[j]! = lay (product (S.col 0 r) Φ.v0) j % q
  coarse : T.coarse.val.length = S.P.k ∧ ∀ r < S.P.k, ∀ j < 768, (((T.coarse.val[r]!).val[j]!).val : ℤ) =
    256 * Glaze.Steering.coarse (lay (fun i => Glaze.Steering.phase (product (S.col 0 r) Φ.v0 i)) j)
  reach : (T.reach.1.val : ℤ) = Glaze.Steering.reach S ∧ Glaze.Steering.reach S < 64 ∧ T.reach.2.val = S.dev * 24 / 10 / 64 ∧ 0 ≤ T.reach.2.val ∧ T.reach.2.val < 2 ^ 11
/-- t0 less six bits. -/
def cutLow (t : R) : R := t.map fun x => (x + 32) / 64
/-- The rows v hold t0 less six bits, laid out, with entries of at most 64. -/
def LowIs (v : List (Std.Array I16 768#usize)) (t0 : List R) (k : ℕ) : Prop := v.length = k ∧ ∀ r < k,
  (∀ j < 768, ((v[r]!).val[j]!).val = lay (fun i => (cutLow t0[r]!)[i]!) j) ∧ ∀ i < 256, |(cutLow t0[r]!)[i]!| ≤ 64
def TableIs (T : steer.Table) (S : Key) (Φ : File) (n : ℕ) : Prop := Frame T S Φ n ∧ LowIs T.t0.val S.t0 S.P.k
theorem Frame.k {T S Φ n} (h : Frame T S Φ n) : 6 ≤ S.P.k ∧ S.P.k ≤ 8 := h.format.1 ▸ k_le _

theorem start_spec (e : Usize) (h : e.val < 512) : steer.start e ⦃ r => r.val = (768 - e.val) % 512 ⦄ := by
  unfold steer.start
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  rw [ej, ei]
theorem lay_start (f : ℕ → ℤ) (e i : ℕ) (he : e < 512) (hi : i < 256) : lay f ((768 - e) % 512 + i) = sign e * turn f (e % 256) i := by
  unfold lay sign turn
  by_cases c : e < 256
  · rw [if_pos c, Nat.mod_eq_of_lt c, show (768 - e) % 512 = 256 - e by omega, one_mul]
    by_cases d : e ≤ i
    · rw [if_neg (by omega), if_pos (by omega), if_pos d, show 256 - e + i - 256 = i - e by omega]
    · rw [if_pos (by omega), if_neg d, show 256 - e + i = i + 256 - e by omega]
  · rw [if_neg c, show e % 256 = e - 256 by omega]
    by_cases d : e - 256 ≤ i
    · rw [if_pos d]
      by_cases z : e = 256
      · subst z; rw [if_pos (by omega)]; simp
      · rw [if_neg (by omega), if_neg (by omega), neg_one_mul, show (768 - e) % 512 + i - 512 = i - (e - 256) by omega]
    · rw [if_neg d, if_neg (by omega), if_pos (by omega), neg_one_mul, neg_neg,
        show (768 - e) % 512 + i - 256 = i + 256 - (e - 256) by omega]
theorem lay_mod (f : ℕ → ℤ) (j : ℕ) (h : j < 768) : lay f j = if j / 256 = 1 then f (j % 256) else -f (j % 256) := by
  unfold lay
  by_cases c : j < 256
  · rw [if_pos c, if_neg (by omega), Nat.mod_eq_of_lt c]
  · by_cases d : j < 512
    · rw [if_neg c, if_pos d, if_pos (by omega), show j - 256 = j % 256 by omega]
    · rw [if_neg c, if_neg d, if_neg (by omega), show j - 512 = j % 256 by omega]

/-! ## Rows that a nested loop writes, entry by entry -/
section
variable {ty : Type} [Inhabited ty] {N : Usize}
/-- The entries before (k, i) meet new, and the others meet old. -/
def Stage (old new : ℕ → ℕ → ty → Prop) (n k i : ℕ) (v : List (Std.Array ty N)) : Prop := v.length = n ∧
  ∀ k' < n, ∀ i' < N.val, if k' < k ∨ k' = k ∧ i' < i then new k' i' (v[k']!).val[i']! else old k' i' (v[k']!).val[i']!
variable {old new : ℕ → ℕ → ty → Prop} {n k : ℕ} {v : List (Std.Array ty N)}
theorem Stage.start (h : v.length = n) (h' : ∀ k' < n, ∀ i' < N.val, old k' i' (v[k']!).val[i']!) : Stage old new n 0 0 v :=
  ⟨h, fun k' hk i' hi => by rw [if_neg (by omega)]; exact h' k' hk i' hi⟩
theorem Stage.here {i : ℕ} (h : Stage old new n k i v) (hk : k < n) (hi : i < N.val) : old k i (v[k]!).val[i]! := by
  have := h.2 k hk i hi
  rwa [if_neg (by omega)] at this
theorem Stage.set {i : Usize} (h : Stage old new n k i.val v) (hk : k < v.length) (hi : i.val < N.val) {x : ty} (hx : new k i.val x) :
    Stage old new n k (i.val + 1) (v.set k (v[k].set i x)) := by
  refine ⟨by rw [List.length_set, h.1], fun k' hk' i' hi' => ?_⟩
  have a := h.2 k' hk' i' hi'
  rw [get_set _ _ _ _ hk]
  by_cases c : k' = k
  · subst c
    rw [if_pos rfl, set_get _ _ _ _ hi, ← getElem!_pos v k' hk]
    by_cases d : i' = i.val
    · subst d; rw [if_pos rfl, if_pos (by omega)]; exact hx
    · rw [if_neg d]
      by_cases e : i' < i.val
      · rw [if_pos (by omega)] at a ⊢; exact a
      · rw [if_neg (by omega)] at a ⊢; exact a
  · rw [if_neg c]
    by_cases e : k' < k
    · rw [if_pos (by omega)] at a ⊢; exact a
    · rw [if_neg (by omega)] at a ⊢; exact a
theorem Stage.next (h : Stage old new n k N.val v) : Stage old new n (k + 1) 0 v := ⟨h.1, fun k' hk i' hi => by
  have a := h.2 k' hk i' hi
  by_cases e : k' ≤ k
  · rw [if_pos (by omega)] at a ⊢; exact a
  · rw [if_neg (by omega)] at a ⊢; exact a⟩
theorem Stage.done (h : Stage old new n n 0 v) : v.length = n ∧ ∀ k' < n, ∀ i' < N.val, new k' i' (v[k']!).val[i']! :=
  ⟨h.1, fun k' hk i' hi => by have := h.2 k' hk i' hi; rwa [if_pos (.inl hk)] at this⟩
theorem fresh_rows (inst : core.clone.Clone ty) (h : ∀ x, inst.clone x = ok x) (x : ty) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray N inst) (Array.repeat N x) n ⦃ v =>
      v.val.length = n.val ∧ ∀ k < n.val, ∀ i < N.val, (v.val[k]!).val[i]! = x ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec _ _ n (clone_array inst h _)) fun u ⟨eu, lu⟩ => ⟨lu, fun k hk i hi => ?_⟩
  rw [eu, getElem!_pos (List.replicate _ _) k (by simpa using hk), List.getElem_replicate, Mldsa.Sample.repeat_get _ hi]
end

/-! ## Words -/
theorem residue {x : U32} {v : ℤ} (h : x.val < q) (e : (x.val : Fq) = (v : Fq)) : u32 x = v % q := by
  have := (ZMod.intCast_eq_intCast_iff' (x.val : ℤ) v q).1 (by rw [← e, Int.cast_natCast])
  rw [← this]; exact (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h)).symm
theorem of_residue {x : U32} {v : ℤ} (e : u32 x = v % q) : x.val < q ∧ (x.val : Fq) = (v : Fq) := by
  have := Int.emod_lt_of_pos v (show (0 : ℤ) < q by decide)
  refine ⟨by dsimp only [u32] at e; omega, ?_⟩
  rw [← Int.cast_natCast, show ((x.val : ℕ) : ℤ) = v % q from e, ZMod.intCast_mod]
theorem phase_spec (x : U32) (h : x.val < q) : steer.phase x ⦃ r => (r.val : ℤ) = Glaze.Steering.phase x.val ⦄ := by
  have hQ : (IScalar.hcast .U64 glaze.params.Q).val = 8380417 := by rw [IScalar.hcast_val_eq, Q_val]; rfl
  have h' : x.val < 8380417 := h
  unfold steer.phase
  simp only [lift, bind_tc_ok]
  generalize IScalar.hcast .U64 glaze.params.Q = Q at hQ
  step as ⟨i1, e1⟩
  step as ⟨i3, e3⟩
  have c : (UScalar.cast .U64 x).val = x.val := by scalar_tac
  have e1' : i1.val = x.val * 65536 := by rw [e1, c, Nat.shiftLeft_eq]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
  have e4 : (core.num.U64.wrapping_add i1 i3).val = x.val * 65536 + 4190208 := by
    rw [core.num.U64.wrapping_add_val_eq, e1', e3, hQ]; simp only [UScalar.size, UScalarTy.numBits]; omega
  step as ⟨i6, e6⟩
  rw [UScalar.cast_val_eq, e6, e4, hQ, Glaze.Steering.phase, q_eq]
  simp only [UScalarTy.numBits]
  push_cast
  rfl
theorem coarse_spec (v : U16) : steer.coarse v ⦃ r => (r.val : ℤ) = 256 * Glaze.Steering.coarse v.val ⦄ := by
  have := v.hBounds
  unfold steer.coarse
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [e2, e1, core.num.U16.wrapping_add_val_eq, Glaze.Steering.coarse, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp only [UScalar.size, U16.size, U16.numBits, UScalarTy.numBits, show (8#u16 : U16).val = 8 from rfl] at *
  omega

end Refine.GlazeJoined.Steers
