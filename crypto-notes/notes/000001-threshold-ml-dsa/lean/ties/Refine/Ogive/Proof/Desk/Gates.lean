import Refine.Ogive.Proof.Desk.Pools
import Refine.Ogive.Proof.Sets
/-! # The seeds of a block, less their gates -/
noncomputable section
namespace Refine.Ogive.Desk
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)

/-- v holds the n strings f 0 to f (n - 1) of 48 bytes. -/
def Laid (v : List U8) (n : ℕ) (f : ℕ → Bytes) : Prop := v.length = 48 * n ∧ ∀ p < n, bytes (part v (48 * p) 48) = f p
theorem Laid.flatten {v : List U8} {n : ℕ} {f : ℕ → Bytes} (h : Laid v n f) : bytes v = (upTo n f).flatten := by
  induction n generalizing v with
  | zero => rw [List.length_eq_zero_iff.1 h.1]; rfl
  | succ n ih =>
    have l := h.1
    have a : Laid (v.take (48 * n)) n f := ⟨by rw [List.length_take]; omega, fun p hp => by
      rw [← h.2 p (by omega), part, part, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]⟩
    rw [upTo_succ, List.flatten_append, ← ih a, ← h.2 n (by omega), part, List.take_of_length_le (l := v.drop _) (by simp; omega)]
    simp [← bytes_append]
theorem Laid.set {v : List U8} {n : ℕ} {f : ℕ → Bytes} (h : Laid v n f) {l : ℕ} (hl : l < n) {s : List U8} (hs : s.length = 48) :
    Laid (v.setSlice! (48 * l) s) n (Function.update f l (bytes s)) := by
  have lv := h.1
  have e : v.setSlice! (48 * l) s = v.take (48 * l) ++ s ++ v.drop (48 * l + 48) := by
    simp only [List.setSlice!]
    rw [Nat.min_eq_left (by omega), List.take_length, hs]
  have get (k : ℕ) : (v.setSlice! (48 * l) s)[k]? = if 48 * l ≤ k ∧ k < 48 * l + 48 then s[k - 48 * l]? else v[k]? := by
    have l1 : (v.take (48 * l)).length = 48 * l := by rw [List.length_take]; omega
    rw [e, List.getElem?_append, List.getElem?_append, List.length_append, l1, hs, List.getElem?_take, List.getElem?_drop]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  refine ⟨by rw [e]; simp; omega, fun p hp => ?_⟩
  by_cases k : p = l
  · subst k
    rw [Function.update_self]
    congr 1
    refine List.ext_getElem? fun i => ?_
    rw [part, List.getElem?_take, List.getElem?_drop, get]
    split_ifs <;> first | omega | (congr 1; omega) | (rw [List.getElem?_eq_none (by omega)])
  · rw [Function.update_of_ne k, ← h.2 p hp]
    congr 1
    refine List.ext_getElem? fun i => ?_
    rw [part, part, List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop, get]
    split_ifs <;> first | rfl | omega
theorem slot_mut (v : alloc.vec.Vec U8) {n l : ℕ} {f : ℕ → Bytes} (h : Laid v.val n f) (hl : l < n) (a b : Usize) (ha : a.val = 48 * l)
    (hb : b.val = 48 * (l + 1)) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v ⟨a, b⟩ ⦃ s back =>
      bytes s.val = f l ∧ s.length = 48 ∧ ∀ z : Slice U8, z.length = 48 → Laid (back z).val n (Function.update f l (bytes z.val)) ⦄ := by
  have := h.1
  step as ⟨s, back, h1, h2, h3⟩
  refine ⟨by rw [h1, Ogive.slice_part, ← h.2 l hl, ha, hb]; congr 2; omega, by omega, fun z hz => ?_⟩
  rw [h3, show (v.setSlice! a.val z.val).val = v.val.setSlice! a.val z.val by simp [alloc.vec.Vec.setSlice!]; rfl, ha]
  exact h.set hl hz

/-- The strings after the first m gates of the reply r have left the places of the list L. -/
def gates (r : Bytes) (L : List ℕ) (f : ℕ → Bytes) : ℕ → ℕ → Bytes
  | 0 => f
  | m + 1 => Function.update (gates r L f m) L[m]! (xor (gates r L f m L[m]!) (part r (48 * (m + 1)) 48))
/-- The strings after the replies of the first a places. -/
def seeds (replies : List Bytes) (fm : Form) : ℕ → ℕ → Bytes
  | 0 => fun _ => zeros 48
  | a + 1 => gates replies[a]! (partners fm a)
    (Function.update (seeds replies fm a) a (xor (seeds replies fm a a) (replies[a]!.take 48))) (partners fm a).length
instance : Std.Commutative xor := ⟨xor_comm⟩
instance : Std.Associative xor := ⟨xor_assoc⟩
theorem seeds_eq (replies : List Bytes) (fm : Form) :
    ∀ p < (if fm = .three then 3 else 4), seeds replies fm (if fm = .three then 3 else 4) p = Stocking.ungated replies fm p := by
  have z1 (r : Bytes) : xor (zeros 48) (r.take 48) = r.take 48 := zeros_xor _ (by simp)
  have z2 (r : Bytes) (a : ℕ) : xor (zeros 48) (part r a 48) = part r a 48 := zeros_xor _ (by simp [part])
  intro p hp
  cases fm <;> simp only [reduceCtorEq, if_true, if_false] at hp ⊢ <;> interval_cases p <;>
    simp [seeds, gates, partners, Stocking.ungated, Function.update, z1, z2, List.idxOf_cons, -List.getElem!_eq_getElem?_getD] <;> ac_rfl

variable [X : ogive.Ext] (replies : Slice (alloc.vec.Vec U8)) {n w : ℕ} (hn : replies.val.length = n) (h4 : n ≤ 4)
  (hl : ∀ p < n, (owned replies.val)[p]!.length = 48 * (1 + w))
include hn h4 hl
theorem gates_spec (sds : alloc.vec.Vec U8) {f : ℕ → Bytes} (h : Laid sds.val n f) (a : Usize) (ha : a.val < n)
    (L : alloc.vec.Vec Usize) (hw : L.val.length = w) (h2 : w ≤ 2) (hL : ∀ l ∈ nats L.val, l < n) :
    coordinator.Stocking.opened_loop0_loop0 ⟨0#usize, L.len⟩ replies sds a L ⦃ r =>
      Laid r.val n (gates (owned replies.val)[a.val]! (nats L.val) f w) ⦄ := by
  have := usize_big
  have s48 := sizes.1
  unfold coordinator.Stocking.opened_loop0_loop0
  refine index_loop _ (fun m (v : alloc.vec.Vec U8) => Laid v.val n (gates (owned replies.val)[a.val]! (nats L.val) f m)) _ _ _ _
    (by simp) h ?_ ?_
  · intro m it it' v hm e g
    have hm : m.val < L.val.length := by simpa using hm
    unfold coordinator.Stocking.opened_loop0_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index _ _ hm) fun l el => ?_
    have el' : (nats L.val)[m.val]! = l.val := by rw [nats_get _ hm, el]
    have ll : l.val < n := hL _ (by rw [← el', getElem!_pos (nats L.val) _ (by simpa using hm)]; exact List.getElem_mem _)
    refine spec_bind (Usize.mul_spec (by rw [s48]; omega)) fun i hi => spec_bind (Usize.add_spec (by simp; omega)) fun i1 hi1 =>
      spec_bind (Usize.mul_spec (by rw [s48, hi1]; simp; omega)) fun i2 hi2 =>
      spec_bind (slot_mut v g ll i i2 (by rw [hi, s48]) (by rw [hi2, hi1, s48]; rfl)) ?_
    rintro ⟨s, back⟩ ⟨s1, s2, s3⟩
    have la := hl _ ha
    rw [owned_get _ (by omega), bytes_length] at la
    refine spec_bind (slice_index _ _ (by omega)) fun r er => spec_bind (Usize.add_spec (by simp; omega)) fun i3 hi3 =>
      spec_bind (Usize.mul_spec (by rw [s48, hi3]; simp; omega)) fun i4 hi4 => spec_bind (Usize.add_spec (by simp; omega)) fun i5 hi5 =>
      spec_bind (Usize.mul_spec (by rw [s48, hi5]; simp; omega)) fun i6 hi6 => ?_
    have e4 : i4.val = 48 * (m.val + 1) := by rw [hi4, hi3, s48]; rfl
    have e6 : i6.val = 48 * (m.val + 2) := by rw [hi6, hi5, s48]; rfl
    refine spec_bind (vec_part r i4 i6 48 (by omega) (by rw [er]; omega)) fun t et => ?_
    have lt : t.length = 48 := by rw [Slice.length, et]; exact part_length _ (by rw [er]; omega)
    refine spec_bind (xor_spec s t (by omega)) fun z ⟨z1, z2⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := s3 z (by omega)
    rw [z2, s1, et, bytes_part, er, ← owned_get _ (by omega), e4] at this
    rw [gates, el']
    exact this
  · intro it it' v e g
    unfold coordinator.Stocking.opened_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hw] using g⟩
theorem seeds_spec (fm : params.Form) (hf : n = if form fm = .three then 3 else 4) (hw : w = (partners (form fm) 0).length)
    (sds : alloc.vec.Vec U8) (h : sds.val = List.replicate (48 * n) 0#u8) :
    coordinator.Stocking.opened_loop0 ⟨0#usize, replies.len⟩ replies fm sds ⦃ r => r.val.length = 48 * n ∧
      bytes r.val = (upTo n (Stocking.ungated (owned replies.val) (form fm))).flatten ⦄ := by
  have := usize_big
  have s48 := sizes.1
  have hp : ∀ a < n, (partners (form fm) a).length = w ∧ w ≤ 2 ∧ ∀ l ∈ partners (form fm) a, l < n := by
    subst hf hw; generalize form fm = g; cases g <;> decide
  unfold coordinator.Stocking.opened_loop0
  refine index_loop _ (fun a (v : alloc.vec.Vec U8) => Laid v.val n (seeds (owned replies.val) (form fm) a)) _ _ _ _ (by simp)
    ⟨by simp [h], fun p hp => ?_⟩ ?_ ?_
  · show _ = zeros 48
    rw [h, part, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega), bytes_zeros]
  · intro a it it' v ha e g
    have ha : a.val < n := by simpa [hn] using ha
    obtain ⟨p1, p2, p3⟩ := hp _ ha
    unfold coordinator.Stocking.opened_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (partners_spec fm a (by omega)) fun L hL => spec_bind (Usize.mul_spec (by rw [s48]; omega)) fun i hi =>
      spec_bind (Usize.add_spec (by simp; omega)) fun i1 hi1 => spec_bind (Usize.mul_spec (by rw [s48, hi1]; simp; omega)) fun i2 hi2 =>
      spec_bind (slot_mut v g ha i i2 (by rw [hi, s48]) (by rw [hi2, hi1, s48]; rfl)) ?_
    rintro ⟨s, back⟩ ⟨s1, s2, s3⟩
    have la := hl _ ha
    rw [owned_get _ (by omega), bytes_length] at la
    refine spec_bind (slice_index _ _ (by omega)) fun r er => spec_bind (vec_to r _ (by rw [er, s48]; omega)) fun t et => ?_
    have lt : t.length = 48 := by rw [Slice.length, et, List.length_take, er, s48]; omega
    refine spec_bind (xor_spec s t (by omega)) fun z ⟨z1, z2⟩ => ?_
    have := s3 z (by omega)
    rw [z2, s1, et, bytes_take, er, ← owned_get _ (by omega), s48] at this
    refine spec_bind (gates_spec replies hn h4 hl _ this a ha L (by rw [← nats_length, hL, p1]) p2 (hL ▸ p3)) fun v' hv =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [seeds, p1, ← hL]
    exact hv
  · intro it it' v e g
    unfold coordinator.Stocking.opened_loop0.body
    simp only [e, bind_tc_ok]
    have en : replies.len.val = n := by simpa using hn
    rw [en] at g
    refine (spec_ok _).2 ⟨_, rfl, g.1, Laid.flatten ⟨g.1, fun p hp => ?_⟩⟩
    rw [g.2 p hp, hf]
    exact seeds_eq _ _ p (hf ▸ hp)
end Refine.Ogive.Desk
