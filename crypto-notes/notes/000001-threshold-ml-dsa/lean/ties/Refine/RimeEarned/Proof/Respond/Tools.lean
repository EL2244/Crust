import Refine.RimeEarned.Proof.States
import Refine.RimeEarned.Proof.Frame
import Refine.RimeEarned.Proof.Signed
import Refine.RimeEarned.Proof.Bits
import Refine.Mldsa.Proof.EncodeBase
import Refine.Mldsa.Proof.Ring
/-! # Reads, refusals and words of polynomials -/
noncomputable section
namespace Refine.RimeEarned.Resp
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
theorem try_ok (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Res T) = ok (.Continue v) := rfl
theorem try_err (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res T) = ok (.Break (.Err e)) := rfl
theorem passed_on (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
theorem slice_mut [Inhabited T] (a : Slice T) (i : Usize) (h : i.val < a.val.length) :
    a.index_mut_usize i ⦃ y back => y = a.val[i.val]! ∧ ∀ z, (back z).val = a.val.set i.val z ⦄ := by
  step as ⟨y, back, hy, hb⟩
  exact ⟨by rw [hy, getElem!_pos], fun z => by rw [hb]; simp⟩
theorem slice_part (s : Slice T) (a b : Usize) (n : ℕ) (h : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ y => y.val = part s.val a.val n ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ s (by show a.val ≤ b.val; omega) hb) fun _ e => by
    rw [e.1, List.slice, part]; congr 1; show b.val - a.val = n; omega
theorem part_length (l : List T) (a n : ℕ) (h : a + n ≤ l.length) : (part l a n).length = n := by simp [part]; omega
theorem nats_at {ty} (l : List (UScalar ty)) (p : ℕ) : (nats l)[p]! = (l[p]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[p]?
  · exact (by simp : (default : UScalar ty).val = 0).symm
  · rfl
theorem owned_length (v : List (alloc.vec.Vec U8)) : (owned v).length = v.length := by simp [owned]
theorem owned_get (v : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < v.length) : (owned v)[j]! = bytes (v[j]!).val := by
  rw [getElem!_pos (owned v) j (by rwa [owned_length]), getElem!_pos v j h]; simp [owned]
theorem get_concat [Inhabited T] (l : List T) (j : ℕ) (z : T) : (l ++ [z])[j]! = if j = l.length then z else l[j]! := by
  split
  · subst j; simp [List.getElem!_eq_getElem?_getD]
  · rename_i c
    by_cases h : j < l.length
    · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
    · rw [getElem!_neg (l ++ [z]) j (by simp; omega), getElem!_neg l j h]
theorem gives_must {α β : Type} {P : α → β → Prop} {r : Res α} {o : Option β} {w} (h : Gives P r (must w o)) :
    (∃ a b, r = .Ok a ∧ o = some b ∧ P a b) ∨ (∃ e, r = .Err e ∧ o = none) := by
  cases r <;> cases o
  · exact h.elim
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, rfl, rfl⟩
  · exact h.elim
theorem map_take {α β : Type} [Inhabited α] (v : List α) (f : α → β) {k : ℕ} (h : k < v.length) :
    (v.take (k + 1)).map f = (v.take k).map f ++ [f v[k]!] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, getElem!_pos v k h]; rfl
theorem take_flat {α β : Type} [Inhabited α] (l : List α) (f : α → List β) (k : ℕ) (h : k < l.length) :
    (l.take (k + 1)).flatMap f = (l.take k).flatMap f ++ f l[k]! := by
  rw [List.take_succ_eq_append_getElem h, List.flatMap_append, List.flatMap_singleton, getElem!_pos l k h]
theorem take_mapM {α β : Type} [Inhabited α] (l : List α) (f : α → Option β) (k : ℕ) (h : k < l.length) :
    (l.take (k + 1)).mapM f = ((l.take k).mapM f).bind fun u => (f l[k]!).map fun v => u ++ [v] := by
  rw [take_succ_get _ _ h, List.mapM_append]
  generalize l[k]! = y
  cases (l.take k).mapM f <;> cases e : f y <;> simp [e]
theorem poly_clone (a : Poly) : core.array.CloneArray.clone core.clone.CloneU32 a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl)
  exact e
theorem rq_at (a : Poly) {i : ℕ} (hi : i < 256) : (rq a)[i] = ((a.val[i]!).val : Fq) := by simp only [rq, Vector.getElem_ofFn]
theorem full_index {N : Usize} (z : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) z () = ok z.to_slice := rfl
theorem kind_fixed (h : IsRow x ρ) :
    params.Kind.Insts.CoreCmpPartialEqKind.eq x.kind .Fixed = ok (decide (ρ.kind = .fixed)) := by rw [kind_eq, h.kind]; rfl
theorem kind_groups (h : IsRow x ρ) :
    params.Kind.Insts.CoreCmpPartialEqKind.eq x.kind .Groups = ok (decide (ρ.kind = .groups)) := by rw [kind_eq, h.kind]; rfl

/-! ## Words -/
/-- Word p of a list of polynomials. -/
def wordAt (v : List Poly) (p : ℕ) : ℕ := ((v[p / 256]!).val[p % 256]!).val
/-- The words of n polynomials are the numbers f. -/
def Words (n : ℕ) (v : List Poly) (f : ℕ → ℤ) : Prop := v.length = n ∧ ∀ p < 256 * n, (wordAt v p : ℤ) = f p
theorem wordAt_at (v : List Poly) (l : ℕ) {i : ℕ} (hi : i < 256) : wordAt v (256 * l + i) = ((v[l]!).val[i]!).val := by
  rw [wordAt, show (256 * l + i) / 256 = l by omega, show (256 * l + i) % 256 = i by omega]
theorem wordAt_set (v : List Poly) (l : ℕ) (i : Usize) (u : U32) (hl : l < v.length) (hi : i.val < 256) (p : ℕ) :
    wordAt (v.set l ((v[l]!).set i u)) p = if p = 256 * l + i.val then u.val else wordAt v p := by
  unfold wordAt
  rw [get_set _ _ _ _ hl]
  by_cases c : p / 256 = l
  · rw [if_pos c, Refine.Mldsa.set_get _ _ _ _ (by simpa using hi), c]
    split_ifs <;> first | rfl | omega
  · rw [if_neg c, if_neg (by omega)]
variable {n : ℕ} {v : List Poly} {f F G : ℕ → ℤ}
theorem Words.congr (h : Words n v f) (e : ∀ p < 256 * n, f p = F p) : Words n v F := ⟨h.1, fun p hp => (h.2 p hp).trans (e p hp)⟩
theorem Words.start (h : Words n v G) (F : ℕ → ℤ) : Words n v fun p => if p < 0 then F p else G p := h
theorem Words.stop {k} (h : Words n v fun p => if p < k then F p else G p) (hk : k = 256 * n) : Words n v F :=
  h.congr fun _ hp => if_pos (by omega)
theorem Words.read {k} (h : Words n v fun p => if p < k then F p else G p) (hk : k < 256 * n) {i j : Usize} (hi : i.val = k / 256)
    (hj : j.val = k % 256) {a : Poly} (ha : a = v[i.val]!) {u : U32} (hu : u = a.val[j.val]!) : (u.val : ℤ) = G k := by
  have := h.2 k hk
  dsimp only at this
  rwa [if_neg (lt_irrefl _), wordAt, ← hi, ← hj, ← ha, ← hu] at this
theorem Words.write {k} (h : Words n v fun p => if p < k then F p else G p) (hk : k < 256 * n) {i j : Usize} (hi : i.val = k / 256)
    (hj : j.val = k % 256) {a a' : Poly} (ha : a = v[i.val]!) {u : U32} (ha' : a' = a.set j u) (hu : (u.val : ℤ) = F k) :
    Words n (v.set i.val a') fun p => if p < k + 1 then F p else G p := by
  have l := h.1
  refine ⟨by rw [List.length_set, l], fun p hp => ?_⟩
  rw [ha', ha, wordAt_set _ _ _ _ (by omega) (by omega)]
  dsimp only
  split
  · rw [if_pos (by omega), hu, show p = k by omega]
  · rw [h.2 p hp]; exact if_congr (by omega) rfl rfl
/-- The two indices of place p. -/
theorem div_spec (p : Usize) : p / 256#usize ⦃ r => r.val = p.val / 256 ⦄ := spec_mono (Usize.div_spec p (y := 256#usize) (by simp)) fun _ h => h
theorem rem_spec (p : Usize) : p % 256#usize ⦃ r => r.val = p.val % 256 ⦄ := spec_mono (Usize.rem_spec p (y := 256#usize) (by simp)) fun _ h => h
theorem places_spec (m : Usize) (h : m.val ≤ 8) : 256#usize * m ⦃ r => r.val = 256 * m.val ⦄ :=
  spec_mono (Usize.mul_spec (x := 256#usize) (y := m) (by have := usize_big; simp; omega)) fun _ h => h
theorem zero_rows (m : Usize) : alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) (Array.repeat 256#usize 0#u32) m
    ⦃ z => Words m.val z.val fun _ => 0 ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec _ _ _ (poly_clone _)) fun z ⟨z1, _⟩ => ⟨by simp [z1], fun p hp => ?_⟩
  rw [wordAt, z1, getElem!_pos (List.replicate _ _) (p / 256) (by rw [List.length_replicate]; omega), List.getElem_replicate,
    Mldsa.repeat_get _ _ (p % 256) (Nat.mod_lt _ (by norm_num))]; rfl
/-- Words below q that agree with f mod q. -/
theorem Words.mod_q (h : Words n v F) (e : ∀ p < 256 * n, F p < q ∧ (F p : Fq) = f p) :
    v.length = n ∧ AllRed v n ∧ vq v n = modq (polys n f) := by
  refine ⟨h.1, ⟨h.1.ge, fun l hl i hi => ?_⟩, Mldsa.vq_ext fun l hl => Vector.ext fun i hi => ?_⟩
  · have := h.2 (256 * l + i) (by omega)
    have := (e (256 * l + i) (by omega)).1
    rw [← wordAt_at v l hi]; omega
  · simp only [rq, modq, toRq, polys, Vector.getElem_map, Vector.getElem_ofFn]
    rw [← (e (256 * l + i) (by omega)).2, ← h.2 _ (by omega), wordAt_at v l hi, Int.cast_natCast]

theorem least_succ (P : ℕ → Prop) (k : ℕ) : least P (k + 1) = if least P k = 0 ∧ ¬ P (k + 1) then k + 1 else least P k := by
  unfold least
  rw [List.range'_concat, List.find?_append]
  cases h : (List.range' 1 k).find? (¬ P ·) with
  | none => by_cases c : P (k + 1) <;> simp [c, Nat.add_comm]
  | some j =>
    have := List.mem_range'_1.1 (List.mem_of_find?_eq_some h)
    simp; omega
theorem least_keep {P : ℕ → Prop} {l : ℕ} {f : Usize} (hf : f.val = least P l) (c : ¬ f = 0#usize ∨ P (l + 1)) : f.val = least P (l + 1) := by
  rw [least_succ, if_neg, hf]
  rintro ⟨a, b⟩
  rcases c with c | c
  · exact c (by rw [← hf] at a; scalar_tac)
  · exact b c
theorem least_all {P : ℕ → Prop} (h : ∀ l, P l) (k : ℕ) : least P k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [least_succ, if_neg fun c => c.2 (h _), ih]
end Refine.RimeEarned.Resp
