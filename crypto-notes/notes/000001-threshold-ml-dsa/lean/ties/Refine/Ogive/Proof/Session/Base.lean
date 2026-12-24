import Refine.Ogive.Abs.Session
import Refine.Ogive.Proof.Bytes.Bits
import Refine.Ogive.Proof.Bytes.Link
import Refine.Ogive.Proof.Bytes.Std
import Refine.Ogive.Proof.Bytes.Wipe
import Refine.Ogive.Proof.Desk.Pools
import Refine.Ogive.Proof.Desk.Tools
import Refine.Ogive.Proof.Halves.Response
import Refine.Ogive.Proof.Halves.Shapes
import Refine.Ogive.Proof.Halves.Words
import Refine.Ogive.Proof.Lists.Hashes
import Refine.Ogive.Proof.Sets.Parts
import Refine.Ogive.Proof.Sets.Sets
/-! # Common facts on a list at the coordinator -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

alias vec_index := Desk.vec_index
alias slice_index := Desk.slice_index
alias vec_index_mut := Desk.vec_index_mut
alias vec_mut := Desk.vec_mut
alias vec_at := Desk.vec_at
alias vec_at_mut := Desk.vec_at_mut
alias vec_part := Desk.vec_part
alias vec_to := Desk.vec_to
alias vec_from := Desk.vec_from
alias slice_part := Desk.slice_part
alias rel_get := Desk.rel_get
alias rel_set := Desk.rel_set
alias rel_concat := Desk.rel_concat
alias owned_get := Desk.owned_get
alias owned_length := Desk.owned_length
alias nats_get := Desk.nats_get
alias get_set := Desk.get_set
alias part_get := Desk.part_get
/-- The result of a step on the coordinator c stands for st. -/
abbrev Goes (c : Coordinator) (st : Step (Coordinator × Next)) (r : Res session.Next × coordinator.Coordinator) : Prop :=
  Moved IsDesk (IsNext (IsSession c.g.τ)) c st r.1 r.2
theorem three_is (h : IsDesk y c) : params.Form.Insts.CoreCmpPartialEqForm.eq y.g.terms.form .Three =
    ok (decide (c.g.τ.form = .three)) := by rw [form_eq, h.g.terms.form]; rfl
omit X in
theorem min_spec (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr]; simp
omit X in
theorem mut_at {T : Type} (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    a.index_mut_usize i ⦃ y back => a.val[i.val]? = some y ∧ ∀ z, (back z).val = a.val.set i.val z ⦄ := by
  simpa using vec_at_mut a i h
omit X in
theorem umul (a b : Usize) (v : ℕ) (h : a.val * b.val = v) (hv : v < 2 ^ 32) : a * b ⦃ r => r.val = v ⦄ := by
  have := usize_big
  refine spec_mono (Usize.mul_spec (x := a) (y := b) (by omega)) fun r hr => ?_
  omega
theorem name_spec (x : session.Session) : session.Session.name x ⦃ r => bytes r.val = nameOf (bytes x.d1.val) ⦄ := name_of_spec _
theorem id_spec {τ} (h : IsSession τ x s) : session.Session.name x ⦃ r => bytes r.val = s.id ⦄ :=
  spec_mono (name_spec x) fun _ e => by rw [e, h.names.2.2.2]; rfl
omit X in
theorem id_length {τ} [ogive.Ext] (h : IsSession τ x s) : s.id.length = 16 := by
  rw [Session.id, ← h.names.2.2.2, nameOf, List.length_take, bytes_length, x.d1.property]; rfl
theorem width_eq (h : IsDesk y c) : c.places.length = c.g.τ.width ∧ y.places.val.length = c.g.τ.width := by
  have := h.set.2.length
  exact ⟨this, by rw [← nats_length, h.places]; exact this⟩
/-- The party at place p. -/
theorem place_spec (h : IsDesk y c) (p : Usize) (hp : p.val < c.g.τ.width) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U16) y.places p ⦃ i => i.val = c.places[p.val]! ∧ 1 ≤ i.val ∧ i.val ≤ 16 ⦄ := by
  have w := width_eq h
  refine spec_mono (vec_index _ p (by omega)) fun i hi => ?_
  have e : i.val = c.places[p.val]! := by rw [hi, ← h.places, nats_get _ (by omega)]
  have := (h.set.2.place hp).2
  exact ⟨e, e ▸ ⟨this.1, this.2.1⟩⟩
/-- The replies have the number w and the length n. -/
def Shaped (v : Slice (alloc.vec.Vec U8)) (w n : ℕ) : Prop := v.val.length = w ∧ ∀ p < w, (v.val[p]!).val.length = n
theorem shaped_of (h : IsDesk y c) {v : Slice (alloc.vec.Vec U8)} {n : ℕ} (e : c.lengths (owned v.val) n = .ok ()) :
    Shaped v c.g.τ.width n := by
  obtain ⟨h1, h2⟩ := lengths_ok e
  rw [owned_length] at h1 h2
  have w := (width_eq h).1
  exact ⟨by omega, fun p hp => by have := h2 p (by omega); rwa [owned_get _ (by omega), bytes_length] at this⟩
/-- Reply p, with its bytes. -/
theorem reply_spec {v : Slice (alloc.vec.Vec U8)} {w n : ℕ} (h : Shaped v w n) (p : Usize) (hp : p.val < w) :
    v.index_usize p ⦃ r => r.val.length = n ∧ bytes r.val = (owned v.val)[p.val]! ⦄ :=
  spec_mono (slice_index v p (by rw [h.1]; exact hp)) fun r hr => ⟨hr ▸ h.2 _ hp, by rw [hr, owned_get _ (by rw [h.1]; exact hp)]⟩
/-- The test of lengths at the head of a step. -/
theorem lengths_bind (h : IsDesk y c) (v : Slice (alloc.vec.Vec U8)) (n : Usize) {m : ℕ} (hn : n.val = m) {β γ : Type}
    {k : Res Unit → Result β} {post : Step γ → β → Prop} {rest : Unit → Step γ}
    (hb : ∀ e, k (.Err e) ⦃ post (.error (why e)) ⦄) (hk : Shaped v c.g.τ.width m → k (.Ok ()) ⦃ post (rest ()) ⦄) :
    (coordinator.Coordinator.lengths y v n >>= k) ⦃ post (c.lengths (owned v.val) m >>= rest) ⦄ := by
  subst hn
  refine spec_bind (desk_lengths_spec h v n) fun r hr => ?_
  rcases hr.cases with ⟨a, b, rfl, e, -⟩ | ⟨a, rfl, e⟩
  · rw [e]; exact hk (shaped_of h e)
  · rw [e]; exact hb a
theorem read_part_spec (b : Slice U8) (hb : 1600 ≤ b.length) :
    session.read_part b ⦃ r => Gave (fun v l => nats v.val = l) r (must .malformed (unpack20 (bytes b.val))) ⦄ := by
  unfold session.read_part
  refine spec_bind (unpack20_spec b hb) fun o ho => ?_
  rw [← ho]
  cases o with
  | none => exact (spec_ok _).2 rfl
  | some v => exact (spec_ok _).2 (by simp [must])
/-- The digest at place p. -/
theorem digest_at {τ} (h : IsSession τ x s) (p : Usize) (hp : p.val < 3) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 64#usize)) x.digests p ⦃ a => bytes a.val = s.digests[p.val]! ⦄ := by
  have l : x.digests.val.length = 3 := by rw [← h.digests.2, ← h.digests.1, List.length_map]
  refine spec_mono (vec_index _ p (by omega)) fun a ha => ?_
  rw [ha, ← h.digests.1, getElem!_pos x.digests.val p.val (by omega), getElem!_pos _ p.val (by simp; omega)]; simp
/-- The parts that finish takes: one for each place, with 640 values below p'. -/
def Parts (v : List (alloc.vec.Vec U32)) (l : List (List ℕ)) (w : ℕ) : Prop :=
  v.map (nats ·.val) = l ∧ l.length = w ∧ ∀ a ∈ l, a.length = 640 ∧ ∀ z ∈ a, z < P
end Refine.Ogive.Sess
