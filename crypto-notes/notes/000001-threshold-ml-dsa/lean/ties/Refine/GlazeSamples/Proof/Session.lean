import Refine.GlazeSamples.Statement.Steps
import Refine.GlazeLasting.Proof.Session
import Refine.GlazeSamples.Proof.Load
import Refine.GlazeSamples.Proof.Bytes
import Refine.GlazeJoined.Proof.Pool.List
import Refine.GlazeSamples.Proof.Check
/-! # Lemmas on samples, tables and marks for the steps of a session -/
noncomputable section
namespace Refine.GlazeSamples.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend)
open MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeLasting hiding Loaded Store IsLoaded IsStore IsWrite
open GlazeLasting.Session hiding deref_val
open GlazeLasting.Draws (chain near)
open moulin_mpc.ring.int192 (I192)

theorem tossed_val : params.TOSSED.val = 2 := by simp [params.TOSSED]
theorem columns_20 : params.COLUMNS.val = 20 := by simp [params.COLUMNS]
theorem error_spec : params.ERROR ⦃ r => IsChain r 6 70400 ⦄ := by
  unfold params.ERROR params.times
  simp only [LawfulMonad.bind_assoc]
  refine spec_bind (MoulinUnaided.Ring.pow2_spec _ (by simp)) fun a ha => spec_bind (MoulinUnaided.Ring.mul_u64_spec a _) fun b hb => (spec_ok _).2 ⟨rfl, ?_, by norm_num, by norm_num⟩
  rw [hb, ha]; decide +kernel
theorem value_lt (V rank x p) : |Inner.value V rank x p| < 2 ^ 188 := by
  have q : (0 : ℤ) < Q2 ∧ (Q2 : ℤ) < 2 ^ 188 := by norm_num [Q2, Q]
  unfold Inner.value
  rw [abs_of_nonneg (Int.emod_nonneg _ q.1.ne')]; exact (Int.emod_lt_of_pos _ q.1).trans q.2
/-! ## Steps -/
theorem go_inv {α β : Type} {t : Except error.Abort α} {g : α → Go β} {y} (h : (liftM t >>= g).run = some (.ok y)) : ∃ a, t = .ok a ∧ (g a).run = some (.ok y) := by
  cases t with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem go_bind {α β : Type} (x : Go α) (g : α → Go β) : (x >>= g).run = x.run >>= ExceptT.bindCont g := rfl
/-! ## Samples, counters and tables -/
theorem holds_map {α β : Type} [Inhabited α] [Inhabited β] {f : α → β} {x : List α} {y : List β} (h : x.map f = y) : Tags.Holds (f · = ·) x y.length (y[·]!) :=
  ⟨by rw [← h, List.length_map], fun _ hi => get_of_map h hi⟩
theorem short_of {x : List I32} {y : List ℤ} (h : x.map (·.val) = y) {m} (l : y.length = 256 * 39 * m) (hm : m ≤ 2 ^ 10) (r : ∀ a ∈ y, -2 ^ 23 ≤ a ∧ a < 2 ^ 23) :
    Inner.Short x 39 m (y[·]!) := ⟨l ▸ holds_map h, hm, fun i hi => by
  have := r y[i]! (by rw [getElem!_pos y i (by omega)]; exact List.getElem_mem _); rw [abs_le]; dsimp only; omega⟩
theorem serves_of {held : List (ℕ × ℕ)} {p} (hp : p ∈ held) {v} (h : p.1 ≤ v ∧ v < p.1 + p.2) : Inner.Serves held (v / 256) := ⟨p, hp, by omega⟩
theorem within_self {parts} (h : Inner.Small parts) : Inner.Within parts parts := ⟨h, fun v hv => by
  obtain ⟨p, hp, m⟩ := List.mem_flatMap.1 hv
  exact serves_of hp (List.mem_range'_1.1 m)⟩
theorem own_rank : params.Form.impl.own params.Form.SAMPLES ⦃ r => r.val = 39 ⦄ := by simp [params.Form.impl.own, Load.form_eq]
/-- The samples and counters of a prover, as the code holds them. -/
def Opened (n : ℕ) (a : alloc.vec.Vec I192 × samples.Counters) (x : List ℕ × List ℕ) : Prop :=
  Packed.Hold a.1.val x.1 ∧ nats a.2.val = x.2 ∧ x.1.length = n ∧ (∀ y ∈ x.1, y < 2 ^ 148) ∧ x.2.length = 20 * ((n + 27) / 28)
def cleared (m : Macs) : Macs := { m with columns := none }
theorem tables_ok : ∀ {l : List Macs}, (∀ m ∈ l, m.columns.isSome) → l.mapM (fun m => due m.columns) = .ok (l.map (·.columns.getD default))
  | [], _ => rfl
  | m :: l, h => by
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 (h m (by simp))
    rw [List.mapM_cons, tables_ok fun x q => h x (by simp [q]), List.map_cons, e]; rfl
theorem holds_of {x v} (h : AreZ x v) : Tags.Holds IsZ x v.length (v[·]!) := ⟨h.length, fun _ hi => h.get hi⟩
theorem are_of {x n} {f : ℕ → ZQ} (h : Tags.Holds IsZ x n f) : AreZ x ((List.range n).map f) :=
  AreZ.of_fun h.1 fun i hi => by rw [getElem!_pos x i (h.1 ▸ hi)]; exact h.2 i _
theorem dot_take {u v : List ZQ} {n} (h : u.length ≤ n) : dot u (v.take n) = dot u v :=
  Finset.sum_congr rfl fun i hi => by simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt ((Finset.mem_range.1 hi).trans_le h)]
set_option maxRecDepth 8000 in
theorem smalls_of {o p} (ho : IsOn o p) (hd : p.digits.length = 20 ∧ ∀ x ∈ p.digits, -1024 ≤ x ∧ x < 1024) :
    Tags.Smalls o.digits.deref.val (fun c => p.digits[c]!) (2 ^ 31) := by
  have lg : o.digits.val.length = 20 := by rw [← hd.1, ← ho.1, List.length_map]
  refine ⟨⟨by rw [deref_val]; exact lg, fun i hi => ?_⟩, fun c hc => ?_⟩
  · simp only [deref_val] at hi ⊢; rw [← ho.1]; simp [hi]
  · have := hd.2 p.digits[c]! (by rw [getElem!_pos p.digits c (by omega)]; exact List.getElem_mem _)
    rw [abs_le]; dsimp only; omega
/-! ## The erasure -/
theorem blank_length (a b v) : (blank a b v).length = v.length := List.length_mapIdx
theorem rel_set {α β : Type} {Q : α → β → Prop} {f : β → β} {x : List α} {y : List β} {k} {a} (h : List.Forall₂ Q x ((y.take k).map f ++ y.drop k)) (hk : k < y.length)
    (ha : Q a (f y[k])) : List.Forall₂ Q (x.set k a) ((y.take (k + 1)).map f ++ y.drop (k + 1)) := by
  have l := h.length_eq
  simp only [List.length_append, List.length_map, List.length_take, List.length_drop] at l
  refine List.forall₂_of_length_eq_of_get (by simp; omega) fun i h1 h2 => ?_
  have := h.get (i := i) (by simpa using h1) (by simp at h1 ⊢; omega)
  simp only [List.get_eq_getElem, List.getElem_set, List.getElem_append, List.length_map, List.length_take, List.getElem_map, List.getElem_take, List.getElem_drop] at this ⊢
  by_cases c : k = i
  · subst c; rw [if_pos rfl, dif_pos (by omega)]; exact ha
  · rw [if_neg c]
    split_ifs at this ⊢ with p q q <;> first | exact this | omega | (convert this using 2; omega)
theorem rel_at {α β : Type} {Q : α → β → Prop} {f : β → β} {x : List α} {y : List β} {k} (h : List.Forall₂ Q x ((y.take k).map f ++ y.drop k)) (hk : k < y.length)
    (hx : k < x.length) : Q x[k] y[k] := by
  have := h.get (i := k) hx (by simp; omega)
  simpa [List.getElem_append, Nat.min_eq_left hk.le] using this
variable [Arith.Laws]
/-- Zeros from a to b. -/
theorem zeros_spec (v : alloc.vec.Vec zq.Zq) {V} (hv : AreZ v.val V) (a b : Usize) (h : a.val ≤ b.val) (h' : b.val ≤ V.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq) v ⟨a, b⟩ ⦃ r =>
      core.slice.Slice.fill zq.Zq.Insts.CoreCloneClone r.1 zq.Zq.ZERO ⦃ s' => AreZ (r.2 s').val (blank a.val b.val V) ⦄ ⦄ := by
  have lv := hv.length
  refine spec_mono (alloc.vec.Vec.index_mut_Range_spec v ⟨a, b⟩ h (by simp; omega)) fun ⟨s, back⟩ ⟨_, ls, hb⟩ => ?_
  refine spec_mono (core.slice.Slice.fill.spec _ s _ (zq_clone _)) fun s' ⟨_, e⟩ => ?_
  dsimp only at ls hb ⊢
  rw [hb]
  refine AreZ.of_get (by simp [blank_length, lv]) fun i hi => ?_
  have hi : i < v.val.length := by simpa using hi
  rw [blank, getElem!_pos (List.mapIdx _ V) i (by simp; omega), List.getElem_mapIdx, show (v.setSlice! a.val s'.val).val = v.val.setSlice! a.val s'.val by simp [alloc.vec.Vec.setSlice!]; rfl, e, ls]
  split
  · next c => rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; exact isZ_zero
  · next c => rw [List.getElem!_setSlice!_same _ _ _ _ (by simp; omega), ← getElem!_pos V i (by omega)]; exact hv.get! hi
theorem dot_is (a b : Slice zq.Zq) {u v} (ha : AreZ a.val u) (hb : AreZ b.val v) (h : u.length ≤ v.length) (few : u.length ≤ 2 ^ 22) :
    glaze_lasting.zq.dot a b ⦃ r => IsZ r (dot u v) ⦄ := by
  have := ha.length; have := hb.length
  exact spec_mono (Arith.Laws.dot a b ha hb (by simp; omega) (by simp; omega)) fun r hr => hr.congr (by simp [dot, ha.length])
end Refine.GlazeSamples.Session
