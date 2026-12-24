import Refine.Ogive.Proof.Making.Run
import Refine.Ogive.Proof.Sets.Signer
/-! # Places, neighbours and the ends of a step -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {φ : Fns} {x : making.Making} {m : Making} {ρ : Row} {J s : ℕ} {u : making.Run} {r : Run}

theorem _root_.Refine.Ogive.IsHead.serves (h : IsHead x m) : m.τ.Serves m.order.set := h.order.2.2.1.1
theorem _root_.Refine.Ogive.IsHead.length (h : IsHead x m) : m.places.length = m.τ.width := h.places.2.1 ▸ h.serves.length
theorem _root_.Refine.Ogive.IsHead.p_lt (h : IsHead x m) : m.p < m.τ.width := by
  rw [← h.length]; exact (List.getElem?_eq_some_iff.1 h.places.2.2.2).1
theorem _root_.Refine.Ogive.IsHead.own (h : IsHead x m) : m.places[m.p]! = m.i := by simp [h.places.2.2.2]
theorem _root_.Refine.Ogive.IsHead.member (h : IsHead x m) {a : ℕ} (ha : a < m.τ.width) : m.places[a]! ∈ m.τ.parties ∧ has m.order.set m.places[a]! :=
  h.places.2.1 ▸ h.serves.place ha
theorem _root_.Refine.Ogive.IsHead.at (h : IsHead x m) (a : Usize) (ha : a.val < m.τ.width) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U16) x.places a ⦃ j => j.val = m.places[a.val]! ⦄ := by
  have l : x.places.val.length = m.τ.width := by rw [← h.length, ← h.places.1, nats_length]
  step as ⟨j, e⟩
  rw [e, ← h.places.1]; simp [nats, show a.val < x.places.val.length by omega]
theorem _root_.Refine.Ogive.IsHead.three (h : IsHead x m) (f : m.τ.form = .three) : m.τ.width = 3 := by rw [Terms.width, if_pos f]
theorem _root_.Refine.Ogive.IsHead.other (h : IsHead x m) (f : m.τ.form = .three) {side : ℕ} (h2 : side < 2) : m.party side ≠ m.i := by
  have w := h.three f; have p := h.p_lt; have l := h.length
  have n : m.places.Nodup := h.places.2.1 ▸ Terms.places_nodup _
  have b : m.beside side < m.places.length := by rw [Making.beside]; omega
  rw [← h.own, Making.party, getElem!_pos m.places _ b, getElem!_pos m.places m.p (by omega), ne_eq, n.getElem_inj_iff, Making.beside]
  omega
theorem beside_spec (h : IsHead x m) (side : Usize) (h2 : side.val < 2) :
    making.Making.beside x side ⦃ a => a.val = m.beside side.val ⦄ := by
  have := usize_big; have := h.p_lt; have := h.places.2.2.1
  have : m.τ.width ≤ 4 := by rcases m.τ.width_cases with k | k <;> omega
  unfold making.Making.beside Making.beside
  step*
theorem party_spec (h : IsHead x m) (side : Usize) (h2 : side.val < 2) :
    making.Making.party x side ⦃ j => j.val = m.party side.val ⦄ := by
  have : 3 ≤ m.τ.width := by rcases m.τ.width_cases with k | k <;> omega
  unfold making.Making.party
  exact spec_bind (beside_spec h side h2) fun a ea => spec_mono (h.at a (by rw [ea, Making.beside]; omega)) fun j e => by
    rw [e, ea]; rfl
theorem _root_.Refine.Ogive.IsHead.party (h : IsHead x m) (side : ℕ) : m.party side ∈ m.τ.parties ∧ has m.order.set (m.party side) :=
  h.member (by rcases m.τ.width_cases with k | k <;> rw [Making.beside] <;> omega)
/-- The next state, when the round after this one stands under the relation. -/
theorem next_spec (h : IsHead x m) (hr : m.round ≤ 4095) (hd : m.digests.length = 384) (run run') (v : alloc.vec.Vec U8) {b : Bytes}
    (hb : Same v b) (k : ∀ y, y.run = run → IsHead y { m with round := m.round + 1, run := run' } →
      IsMaking y { m with round := m.round + 1, run := run' }) :
    making.Making.next x run v ⦃ y => Gave (IsMade IsMaking m.τ) y (.ok (m.next run' b)) ⦄ := by
  have := usize_big; have := h.round.1
  unfold making.Making.next
  step as ⟨i, e⟩
  exact ⟨k _ rfl { h with round := ⟨by show i.val = m.round + 1; omega, by show m.round + 1 ≤ 4096; omega⟩, digests := ⟨h.digests.1, fun _ => hd⟩ },
    rfl, hb⟩
theorem making_fold_spec (hX : Computes φ) (h : IsHead x m) (k : IsRun ρ J s u r) (a b : Slice U8) :
    making.Making.fold x u a b ⦃ y => IsRun ρ J s y (m.fold φ r (bytes a.val) (bytes b.val)) ⦄ := by
  have hr : x.round.val ≤ 8192 := by have := h.round; omega
  obtain ⟨s0, s1, es⟩ := two_cases (l := r.seen) (by rw [← k.seen]; simp)
  obtain ⟨l0, l1, el⟩ := two_cases (l := r.last) (by rw [← k.last]; simp [owned])
  unfold making.Making.fold
  refine spec_bind (beside_spec h _ (by decide)) fun i ei => spec_bind (run_fold_spec hX k _ _ (by decide) hr _ a) fun y k' =>
    spec_bind (beside_spec h _ (by decide)) fun j ej => spec_mono (run_fold_spec hX k' _ _ (by decide) hr _ b) fun z k'' => ?_
  have e0 : (decide (x.at < i) = true) = (m.p < m.beside 0) := by rw [← h.places.2.2.1, ← show i.val = m.beside 0 from ei]; simp
  have e1 : (decide (x.at < j) = true) = (m.p < m.beside 1) := by rw [← h.places.2.2.1, ← show j.val = m.beside 1 from ej]; simp
  rw [e0, e1, h.round.1] at k''
  simpa [Making.fold, Run.seenAfter, es, el] using k''
/-- The test of an opening and the refusal that follows it. -/
theorem opens_spec (hX : Computes φ) (h : IsHead x m) (f : m.τ.form = .three) (hd : m.digests.length = 384) (toss : U8) (ht : toss.val ≤ 1)
    (b : Slice U8) (hb : b.length = 144) {go : Result (Res making.Made)} {rest : Step Made}
    (k : go ⦃ y => Gave (IsMade IsMaking m.τ) y rest ⦄) :
    (do let fine ← making.Order.opens x.order x.places.deref toss x.digests.deref b
        if fine then go else ok (core.result.Result.Err Abort.Coordinator))
      ⦃ y => Gave (IsMade IsMaking m.τ) y (m.opens φ toss.val (bytes b.val) >>= fun _ => rest) ⦄ := by
  have w := h.three f
  refine spec_bind (order_opens_spec hX h.order.1 _ toss _ b (by rw [Slice.length, deref_val, ← nats_length, h.places.1, h.length, w]) ht
    (by rw [Slice.length, deref_val, ← bytes_length, h.digests.1, hd]) hb) fun a ea => ?_
  rw [deref_val, deref_val, h.places.1, show bytes x.digests.val = m.digests from h.digests.1] at ea
  unfold Making.opens
  split
  · rename_i g; rw [need_pos (ea.1 g)]; exact k
  · rename_i g; rw [need_neg (mt ea.2 g)]; exact (spec_ok _).2 rfl
/-- The pool that a run ends with. -/
theorem pool_spec (h : IsHead x m) (pid toss : Array U8 64#usize) (links : alloc.vec.Vec link.Link) :
    making.Making.pool x pid toss links ⦃ y => y.shares.val = [] ∧ bytes y.common.val = zeros 32 ∧ y.kits.val = [] ∧
      ∀ sh c ks L S C K, List.Forall₂ IsLink links.val L → L.length = (if m.τ.form = .three then 2 else 1) → (∀ G ∈ L, G.form = m.τ.form) →
        List.Forall₂ (IsVec 512) sh.val S → S.length = L.length → (m.τ.form = .three → ∀ Y ∈ S, m.τ.row.Passes Y) → bytes c.val = C →
        List.Forall₂ IsKit ks.val K → K.length ≤ 4096 →
        IsPool m.τ { y with shares := sh, common := c, kits := ks } (m.pool (bytes pid.val) (bytes toss.val) L S C K) ⦄ := by
  unfold making.Making.pool
  simp only [vec_clone' core.clone.CloneU16 fun _ => rfl, wiped_new, bind_tc_ok, spec_ok]
  have z : bytes (Array.repeat 32#usize 0#u8).val = zeros 32 := by rw [← bytes_zeros]; rfl
  refine ⟨rfl, z, rfl, fun sh c ks L S C K a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_⟩
  exact ⟨h.fit, ⟨h.order.1.gid, rfl, rfl, a7, z⟩, ⟨h.i, h.order.1.set, h.serves⟩, h.places, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩,
    ⟨h.order.1.J, rfl, Nat.zero_le _, h.order.2.2.1.2.2.1⟩, ⟨a8, rfl, Nat.zero_le _, a9⟩, ⟨rfl, fun _ => rfl⟩⟩
end Refine.Ogive.Pooling
