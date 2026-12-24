import Refine.AllLive.Proof.Base
import Refine.AllLive.Proof.Steer.Model
/-! # steer.rs: lists, rows laid out for products with a power of X, and what the tables hold -/
noncomputable section
namespace AllLive.Tie.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust all_live AllLive.Tie.SteerModel
open Rime (Phase phase turn co phases cells nearest times conj least shiftOf)
open Refine.Mldsa (Poly SignedPoly Red rq ri si centre1 norm1 intProduct AllUnder AllRed vq vi IsMatrix)

theorem array_index {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]

/-- The place at which the slice for X^e starts. -/
def startAt (e : ℕ) : ℕ := if e < 256 then 256 - e else 768 - e
theorem startAt_le {e : ℕ} (h : e < 512) : startAt e ≤ 512 := by unfold startAt; split_ifs <;> omega
theorem start_spec (e : Usize) (h : e.val < 512) : all_live.steer.start e ⦃ r => r.val = startAt e.val ⦄ := by
  unfold all_live.steer.start startAt
  split
  · step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac)]; scalar_tac
  · step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac)]; scalar_tac
theorem sum_below_succ (f : Fin 256 → ℤ) (i : ℕ) (hi : i < 256) :
    ∑ e : Fin 256 with e.val < i + 1, f e = ∑ e : Fin 256 with e.val < i, f e + f ⟨i, hi⟩ := by
  rw [add_comm _ (f _), ← sum_insert (by simp)]
  refine sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
theorem sum_below_zero (f : Fin 256 → ℤ) : ∑ e : Fin 256 with e.val < 0, f e = 0 :=
  sum_eq_zero fun _ he => absurd (mem_filter.1 he).2 (Nat.not_lt_zero _)
theorem sum_below_all (f : Fin 256 → ℤ) : ∑ e : Fin 256 with e.val < 256, f e = ∑ e, f e := by
  rw [filter_true_of_mem fun e _ => e.isLt]
/-- A slice of a laid row is the row times X^e. -/
theorem laid_turn {S : Type} [Neg S] {x : ℕ → S} {f : Fin 256 → S}
    (h : ∀ k : Fin 256, ∀ j < 3, x (256 * j + k.val) = if j = 1 then f k else -f k) {e : ℕ} (he : e < 512) (k : Fin 256) :
    x (startAt e + k.val) = if (k.val < e % 256) != (256 ≤ e) then -f (k - .ofNat 256 e) else f (k - .ofNat 256 e) := by
  have hm := k.isLt
  have hv : (k - Fin.ofNat 256 e).val = (256 - e % 256 + k.val) % 256 := by rw [Fin.sub_def]; rfl
  have := h (k - .ofNat 256 e) ((startAt e + k.val) / 256) (by unfold startAt; split_ifs <;> omega)
  rw [hv, show 256 * ((startAt e + k.val) / 256) + (256 - e % 256 + k.val) % 256 = startAt e + k.val by
    unfold startAt; split_ifs <;> omega] at this
  rw [this]
  unfold startAt
  by_cases c1 : k.val < e % 256 <;> by_cases c2 : 256 ≤ e <;> simp only [c1, c2, decide_true, decide_false] <;>
    split_ifs <;> first | rfl | omega | contradiction
theorem times_comm (a b : Fin 256 → ℤ) (k : Fin 256) : times a b k = times b a k := by
  unfold times
  refine Fintype.sum_equiv (Equiv.subLeft k) _ _ fun e => ?_
  have hk := k.isLt
  have he := e.isLt
  have hv : (k - e).val = (256 - e.val + k.val) % 256 := rfl
  simp only [Equiv.subLeft_apply, sub_sub_cancel, Fin.le_def, hv]
  split_ifs <;> first | omega | ring
/-- Row l of a list of rows, at place i. -/
def at2 {T : Type} [Inhabited T] {N : Usize} (x : List (Array T N)) (l i : ℕ) : T := (x[l]!).val[i]!
/-- Each row is (-a, a, -a) for the phases a of that row. -/
def Laid (x : List (Array U16 768#usize)) (P : Phase) : Prop := x.length = 6 ∧ ∀ p : Fin (6 * 256), ∀ k < 3,
  (((at2 x p.divNat (256 * k + p.modNat)).val : ℕ) : ZMod (2 ^ 16)) = if k = 1 then P p else -P p
/-- The rows hold the phases P. -/
def Phased (x : List (Array U16 256#usize)) (P : Phase) : Prop :=
  x.length = 6 ∧ ∀ p : Fin (6 * 256), (((at2 x p.divNat p.modNat).val : ℕ) : ZMod (2 ^ 16)) = P p
def off6 (x : List (Array I16 256#usize)) : Vec 6 ℤ := fun p => (at2 x p.divNat p.modNat).val
theorem pair_div (l : Fin 6) (k : Fin 256) : (finProdFinEquiv (l, k)).divNat = l ∧ (finProdFinEquiv (l, k)).modNat = k := by
  simpa only [finProdFinEquiv_symm_apply, Prod.mk.injEq] using finProdFinEquiv.symm_apply_apply (l, k)
theorem pair_self (p : Fin (6 * 256)) : finProdFinEquiv (p.divNat, p.modNat) = p := finProdFinEquiv.apply_symm_apply p
/-- A slice of a row's layout is the row times X^e. -/
theorem Laid.turn {x : List (Array U16 768#usize)} {P : Phase} (h : Laid x P) {e : ℕ} (he : e < 512) (p : Fin (6 * 256)) :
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
theorem add8 (x y : U8) : (core.num.U8.wrapping_add x y).val = (x.val + y.val) % 256 := by
  rw [core.num.U8.wrapping_add_val_eq]; simp [U8.size, U8.numBits]
theorem add16 (x y : U16) : (core.num.U16.wrapping_add x y).val = (x.val + y.val) % 65536 := by
  rw [core.num.U16.wrapping_add_val_eq]; simp [U16.size, U16.numBits]
theorem none_yet {P : ℕ → Prop} : ∀ j < (0#usize).val, P j := fun _ h => absurd h (Nat.not_lt_zero _)
theorem steer_q : all_live.steer.Q ⦃ x => x.val = 8380417 ⦄ := by
  unfold all_live.steer.Q mldsa.ring.Q; exact (spec_ok _).2 rfl
theorem add64 (x y : I64) (h : -2 ^ 63 ≤ x.val + y.val ∧ x.val + y.val < 2 ^ 63) : x + y ⦃ r => r.val = x.val + y.val ⦄ :=
  I64.add_spec (by scalar_tac) (by scalar_tac)
theorem times64 (x y : I64) (h : -2 ^ 63 ≤ x.val * y.val ∧ x.val * y.val < 2 ^ 63) : x * y ⦃ r => r.val = x.val * y.val ⦄ :=
  I64.mul_spec (by scalar_tac) (by scalar_tac)

/-- The n polynomials v hold the residues x. -/
def Holds {m : ℕ} (n : ℕ) (v : List Poly) (x : Vec n (ZMod m)) : Prop :=
  v.length = n ∧ ∀ p : Fin (n * 256), (at2 v p.divNat p.modNat).val = (x p).val
/-- The tables of steering for the matrix A and the key t. -/
structure IsTable (t : all_live.steer.Table) (A : Mat) (key : Vec 6 Fq) : Prop where
  first : Laid t.first.val (phase fun p => A p.divNat 0 p.modNat)
  second : Laid t.second.val (phase fun p => A p.divNat 1 p.modNat)
  rows : t.coarse.val.length = 6 ∧ t.low.val.length = 6
  coarse : ∀ l < 6, ∀ i < 768, (at2 t.coarse.val l i).val = co ((at2 t.first.val l i).val : ℕ)
  low : ∀ p : Fin (6 * 256), ∀ k < 2, (at2 t.low.val p.divNat (256 * k + p.modNat)).val = if k = 1 then fine key p else -fine key p
end AllLive.Tie.Steer
