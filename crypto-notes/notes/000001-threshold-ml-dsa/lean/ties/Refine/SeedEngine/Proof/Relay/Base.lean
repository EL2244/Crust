import Refine.SeedEngine.Statement.Relay
import Refine.SeedEngine.Proof.Plan
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Relay.Codes
/-! # The coordinator: shared lemmas -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)

abbrev Messages := Slice (alloc.vec.Vec U8)
theorem owned_at {m : List (alloc.vec.Vec U8)} {j : ℕ} (h : j < m.length) : (owned m)[j]! = bytes m[j].val := by
  rw [getElem!_pos _ _ (by simpa [owned] using h)]; simp [owned]
@[simp] theorem owned_length (m : List (alloc.vec.Vec U8)) : (owned m).length = m.length := by simp [owned]
theorem piece_length {b : Bytes} {a len : ℕ} (h : a + len ≤ b.length) : (piece b a len).length = len := by
  simp only [piece, List.length_take, List.length_drop]; omega
/-- A run of bytes of a message. -/
theorem range_spec (v : alloc.vec.Vec U8) (a b : Usize) {len : ℕ} (e : b.val = a.val + len) (h : a.val + len ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := b }
      ⦃ s => bytes s.val = piece (bytes v.val) a.val len ∧ s.val.length = len ⦄ := by
  simp only [alloc.vec.Vec.index]
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ _ (by simp; omega)
    (by show b.val ≤ v.val.length; omega)) fun s ⟨hs, ls⟩ => ?_
  have hs : s.val = List.slice a.val b.val v.val := hs
  have ls : s.val.length = b.val - a.val := ls
  exact ⟨by rw [hs, List.slice, bytes_take, bytes_drop, e, Nat.add_sub_cancel_left, piece], by omega⟩
/-- The parts of len bytes lie in the messages. -/
def Lie (m : Messages) (parts : List (Usize × Usize)) (len : ℕ) : Prop :=
  ∀ x ∈ parts, x.1.val < m.val.length ∧ x.2.val + len ≤ (owned m.val)[x.1.val]!.length
/-- These parts, with the ranks of their senders. -/
def lifted (m : Messages) (parts : List (Usize × Usize)) (len : ℕ) : List (ℕ × Bytes) :=
  parts.map fun x => (x.1.val, piece (owned m.val)[x.1.val]! x.2.val len)
/-- A write into a list that is read through φ. -/
theorem map_set {α β : Type} (φ : α → β) {l : List α} {n : ℕ} {G : ℕ → β} (e : l.map φ = (List.range n).map G) (i : ℕ) (a : α) :
    (l.set i a).map φ = (List.range n).map (Function.update G i (φ a)) := by
  rw [List.map_set, e]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  by_cases c : i = j
  · subst c; simp
  · simp [List.getElem_set_ne c, Function.update_of_ne (Ne.symm c)]
theorem map_at {α β : Type} (φ : α → β) {l : List α} {n : ℕ} {G : ℕ → β} (e : l.map φ = (List.range n).map G) (i : ℕ)
    (h : i < l.length) : φ l[i] = G i := by
  have hn : l.length = n := by simpa using congrArg List.length e
  have := congrArg (·[i]?) e
  simpa [h, hn ▸ h] using this
/-- Appends bytes to the reply with rank v. -/
theorem append_spec (W : Words64) (out : Messages) (v : Usize) (s : Slice U8) {t : ℕ} {R : ℕ → Bytes} (e : owned out.val = (List.range t).map R)
    (hv : v.val < t) (hR : (R v.val).length < 2 ^ 62) (hs : s.val.length < 2 ^ 62) {β : Type} {f : Messages → Result β} {post : β → Prop}
    (hf : ∀ out' : Messages, owned out'.val = (List.range t).map (Function.update R v.val (R v.val ++ bytes s.val)) → f out' ⦃ post ⦄) :
    (do let (a, back) ← Slice.index_mut_usize out v
        let b ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 a s
        f (back b)) ⦃ post ⦄ := by
  have M := umax W
  have lo : out.val.length = t := by simpa using congrArg List.length e
  step as ⟨a, back, h1, h2⟩
  have ea : bytes a.val = R v.val := h1 ▸ map_at _ e _ _
  have la : a.val.length = (R v.val).length := by rw [← ea, bytes_length]
  step with extend_spec a s (by omega) as ⟨b, hb⟩
  refine hf _ ?_
  have := map_set (fun s : alloc.vec.Vec U8 => bytes s.val) e v.val b
  rw [hb, bytes_append, ea] at this
  simpa only [h2, owned, Slice.set_val_eq] using this
theorem keep_spec {P : Plan} (publics : Slice store.Data) (p : Option Public) (d : store.Data) {x : ℕ → Vec} {v : Vec} (h : Shows P publics.val x)
    (hp : ∀ u ∈ p, (u.val < P.publics.val.length ∧ ¬ IsPicks (shown P u.val)) ∧ IsVec (deg P) 1 (shown P u.val).ring (shown P u.val).count.val d v) :
    relay.keep publics p d ⦃ r => Shows P r.val (put p v x) ⦄ := by
  unfold relay.keep
  cases p with
  | none => exact (spec_ok _).2 h
  | some u =>
    obtain ⟨⟨h1, h0⟩, h2⟩ := hp u rfl
    have l : u.val < publics.val.length := h.1 ▸ h1
    dsimp only
    step as ⟨a, back, e1, e2⟩
    have l' : u.val < (back a).val.length := by simpa [e2] using l
    step as ⟨r, hr⟩
    have := h.set (h2.isPublic h0)
    simpa [put, hr, e2, e1] using this
/-- The two ends of the operator for early returns. -/
@[simp] theorem branch_ok {T : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T Abort) = ok (.Continue x) := rfl
@[simp] theorem branch_err {T : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T Abort) = ok (.Break (.Err e)) := rfl
@[simp] theorem passed_on (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := Take.passed_on T e
theorem mapM_take_succ {α β : Type} [Inhabited α] {f : α → Option β} {l : List α} {i : ℕ} (hi : i < l.length) {r : List β} {b : β}
    (h : (l.take i).mapM f = some r) (e : f l[i] = some b) : (l.take (i + 1)).mapM f = some (r ++ [b]) := by
  rw [mapM_some] at h ⊢
  rw [List.take_add_one, List.map_append, h, List.getElem?_eq_getElem hi]; simp [e]

end Refine.SeedEngine.Batch.Proof.Relay
