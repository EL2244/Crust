import Refine.Rime87.Statement.Picks
import Refine.Rime87.Proof.Turns
import Refine.Rime87.Proof.SteerModel
/-! # steer.rs: what the tables and a pick hold -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime
namespace Steer

/-- Row l of a list of rows, at place i. -/
def at2 {T : Type} [Inhabited T] {N : Usize} (x : List (Array T N)) (l i : ℕ) : T := (x[l]!).val[i]!
/-- Each row is (-a, a, -a) for the phases a of that row. -/
def Laid (x : List (Array U16 768#usize)) (P : Phase) : Prop := x.length = 8 ∧ ∀ p : Fin (8 * 256), ∀ k < 3,
  (((at2 x p.divNat (256 * k + p.modNat)).val : ℕ) : ZMod (2 ^ 16)) = if k = 1 then P p else -P p
/-- The rows hold the phases P. -/
def Phased (x : List (Array U16 256#usize)) (P : Phase) : Prop :=
  x.length = 8 ∧ ∀ p : Fin (8 * 256), (((at2 x p.divNat p.modNat).val : ℕ) : ZMod (2 ^ 16)) = P p
def off6 (x : List (Array I16 256#usize)) : Vec 8 ℤ := fun p => (at2 x p.divNat p.modNat).val
theorem pair_div (l : Fin 8) (k : Fin 256) : (finProdFinEquiv (l, k)).divNat = l ∧ (finProdFinEquiv (l, k)).modNat = k := by
  simpa only [finProdFinEquiv_symm_apply, Prod.mk.injEq] using finProdFinEquiv.symm_apply_apply (l, k)
theorem pair_self (p : Fin (8 * 256)) : finProdFinEquiv (p.divNat, p.modNat) = p := finProdFinEquiv.apply_symm_apply p
/-- A slice of a row's layout is the row times X^e. -/
theorem Laid.turn {x : List (Array U16 768#usize)} {P : Phase} (h : Laid x P) {e : ℕ} (he : e < 512) (p : Fin (8 * 256)) :
    (((at2 x p.divNat (startAt e + p.modNat)).val : ℕ) : ZMod (2 ^ 16)) = turn P e p :=
  laid_turn (x := fun i => (((at2 x p.divNat i).val : ℕ) : ZMod (2 ^ 16))) (f := fun k => P (finProdFinEquiv (p.divNat, k)))
    (fun k j hj => by have := h.2 (finProdFinEquiv (p.divNat, k)) j hj; rwa [(pair_div _ _).1, (pair_div _ _).2] at this) he p.modNat
theorem array_set {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) (x : T) (j : ℕ) :
    (a.set i x).val[j]! = if j = i.val then x else a.val[j]! := by
  rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using h)]
theorem repeat_get {T : Type} [Inhabited T] (N : Usize) (x : T) {k : ℕ} (h : k < N.val) : (Array.repeat N x).val[k]! = x := by
  rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos h]; rfl
theorem slice_get {T : Type} [Inhabited T] (l : List T) (a b k : ℕ) (h : a + k < b) (hb : b ≤ l.length) :
    (l.slice a b)[k]! = l[a + k]! := List.getElem!_slice _ _ _ _ ⟨hb, h⟩
theorem rows_spec {T : Type} {N : Usize} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (a : Array T N) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray N inst) a n ⦃ v => v.val.length = n.val ⦄ := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => hc x)
  exact spec_mono (alloc.vec.from_elem_spec _ a n e) fun v h => h.2
theorem copy_spec {T : Type} {N : Usize} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (s : Slice (Array T N)) :
    alloc.slice.Slice.to_vec (core.clone.CloneArray N inst) s ⦃ v => v.val = s.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec _ s fun a _ => by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => hc x)
    exact e) fun v h => by rw [h]; rfl
theorem vec_put {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x back => x = v.val[i.val] ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, h1, h2⟩
  exact ⟨h1, fun y => by rw [h2]; simp⟩
theorem vec_put' {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x back => x = v.val[i.val] ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, h1, h2⟩
  exact ⟨h1, fun y => by rw [h2]; simp⟩
theorem sat_sub8 (x y : U8) : (core.num.U8.saturating_sub x y).val = x.val - y.val := by
  have : x.val < 256 := by scalar_tac
  show (BitVec.ofNat 8 _).toNat = _
  rw [BitVec.toNat_ofNat]; omega
theorem sat_add8 (x y : U8) : (core.num.U8.saturating_add x y).val ≤ x.val + y.val := by
  show (BitVec.ofNat 8 _).toNat ≤ _
  rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans (min_le_right _ _)
theorem sat_sub16 (x y : U16) : (core.num.U16.saturating_sub x y).val = x.val - y.val := by
  have : x.val < 65536 := by scalar_tac
  show (BitVec.ofNat 16 _).toNat = _
  rw [BitVec.toNat_ofNat]; omega
theorem add8 (x y : U8) : (core.num.U8.wrapping_add x y).val = (x.val + y.val) % 256 := by
  rw [core.num.U8.wrapping_add_val_eq]; simp [U8.size, U8.numBits]
theorem add16 (x y : U16) : (core.num.U16.wrapping_add x y).val = (x.val + y.val) % 65536 := by
  rw [core.num.U16.wrapping_add_val_eq]; simp [U16.size, U16.numBits]
theorem none_yet {P : ℕ → Prop} : ∀ j < (0#usize).val, P j := fun _ h => absurd h (Nat.not_lt_zero _)
theorem steer_q : rime.steer.Q.val = 8380417 := by unfold rime.steer.Q; rfl
end Steer
open Steer

/-- The tables of steering for the matrix A and the key t. -/
structure IsTable (t : rime.steer.Table) (A : Mat) (key : Vec 8 Fq) : Prop where
  first : Laid t.first.val (phase fun p => A p.divNat 0 p.modNat)
  second : Laid t.second.val (phase fun p => A p.divNat 1 p.modNat)
  rows : t.coarse.val.length = 8 ∧ t.low.val.length = 8
  coarse : ∀ l < 8, ∀ i < 768, (at2 t.coarse.val l i).val = co ((at2 t.first.val l i).val : ℕ)
  low : ∀ p : Fin (8 * 256), ∀ k < 3, (at2 t.low.val p.divNat (256 * k + p.modNat)).val = if k = 1 then fine key p else -fine key p
/-- The code's entries of the first two columns are those of A. -/
def Columns (a : mldsa.ring.Matrix) (A : Mat) : Prop := a.k.val = 8 ∧ ∀ (r s : Usize) (hr : r.val < 8) (hs : s.val < 2),
  fips.entry a r s ⦃ x => In1 0 q x ∧ ∀ k : Fin 256, (co1 x k : Fq) = A ⟨r.val, hr⟩ ⟨s.val, by omega⟩ k ⦄
/-- FIPS 204's hash at the streams O. -/
def hashAt {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) (y : Bytes) : Out := (O.shake256 y).cut 0 256
end Rime.Mldsa87.MaskedForm.Tie
