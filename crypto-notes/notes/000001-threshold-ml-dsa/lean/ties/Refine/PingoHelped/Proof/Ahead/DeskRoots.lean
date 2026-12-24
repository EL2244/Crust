import Refine.PingoHelped.Proof.Ahead.DeskPool
/-! # Helpers ahead: Roots, Toss and Commit at the coordinator -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open glaze_helped.ahead.coordinator (Coordinator Committed Session)
variable {Γ : Family} {H : Holder Γ} {B : fold.Basis → Prop} {co : Coordinator} {D : Desk H.τ}

variable (hw : Words64) (h : IsDesk B co H D) (x : Slice (alloc.vec.Vec U8))
include hw h

omit hw h x in
theorem rooted_run (m : List Bytes) (c1 : D.coins.length = H.Z.count) (c : Counted m Γ.row.active (H.Z.rootsLength Γ)) {r l}
    (e : (walk (H.Z.readRoots Γ) (fun y (D : Desk H.τ) => { D with roots := D.roots ++ [y] }) m).run.run { D with roots := [] } = (r, { D with roots := l })) :
    (H.rooted m).run.run D = match r with
      | .ok _ => let dg := digest cshake "pingo/list" (D.pid :: m)
        (.ok (others [] m ++ .replicate (Γ.row.T - Γ.row.active) dg), { D with roots := l, lst := listName D.pid dg })
      | .error a => (.error a, { D with roots := l }) := by
  unfold Holder.rooted
  rw [Q.get_bind, Q.must_bind, if_pos c1, Q.must_bind, if_pos c, Q.modify_bind, Q.run_bind]
  unfold walk at e
  rw [e]
  cases r <;> rfl
theorem rooted_did : Coordinator.rooted co x ⦃ Did AllSame (Goes B co H) (H.rooted (owned x.val)) D ⦄ := by
  have f := h.facts; have big := hw.max
  obtain ⟨-, -, -, -, -, s1, s2, -⟩ := sizes_spec hw h.row h.sizes.1
  obtain ⟨-, -, -, -, z5, z6, fine⟩ := h.sizes.1
  have lc : co.coins.masked.len.val = D.coins.length := by rw [← h.engines.1]; simp
  unfold Coordinator.rooted Did
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with s1 as ⟨ℓ, l1, l2⟩
  step with Rl.count_spec (ℓ := ℓ) (n := H.Z.count) ⟨fine.2.2.2.2.1, fine.2.2.2.2.2⟩ (by rw [l1, l2]; rfl) as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 (Did.err (by rw [Holder.rooted, Q.get_bind, Q.must_bind, if_neg (by scalar_tac)]) ⟨h, rfl⟩)
  have c1 : D.coins.length = H.Z.count := by scalar_tac
  step with s2 as ⟨i, hi, i30⟩
  step with lengths_spec as ⟨r, hr⟩
  rw [z6, hi] at hr
  subst hr
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Holder.rooted, Q.get_bind, Q.must_bind, if_pos c1, Q.must_bind, if_neg ‹_›]) ⟨h, rfl⟩
  rename_i c
  have c' := (counted_iff ..).1 c
  simp only [branch_ok, bind_tc_ok, alloc.vec.Vec.clear]
  refine spec_bind (read_roots_walk hw h.row h.sizes.1 x (by simp; omega) (fun l => { D with roots := l }) (fun y D => { D with roots := D.roots ++ [y] })
    fun _ _ => rfl) ?_
  rintro ⟨r, v⟩ ⟨l, g1, g2, g3, g4⟩
  have nx (a : Digest) (L) (e : bytes a.val = L) : IsDesk B { co with roots := v, lst := a } H { D with roots := l, lst := L } :=
    ⟨h.group, h.sizes, ⟨h.names.1, e, h.names.2.2⟩, h.engines, ⟨g1, h.sums.2⟩, h.kept.1, by simp at g2 ⊢; omega,
      fun _ k => fine.2.2.2.2.1.ne (by rw [show D.coins = [] from k] at c1; exact c1), h.kept.2.2.2⟩
  rw [rooted_run _ c1 c g3]
  rcases r with _ | e
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨rfl, nx _ _ h.names.2.1, rfl⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  step with Pingo.list_spec co.pid x (fun v m => by have := c'.2 v m; simp at this ⊢; omega) as ⟨dg, hd⟩
  refine spec_bind (others_spec hw _ x c (by omega) (by omega) (by simp)) fun o ho => ?_
  step with list_spec hw co.pid dg as ⟨a, ha⟩
  step as ⟨u, hu⟩
  have lo : o.val.length = Γ.row.active := by simpa [others, c'.1] using congrArg List.length ho
  step with alloc.vec.Vec.resize_spec (core.clone.CloneallocvecVec core.clone.CloneU8) o co.z.holders u (vec_clone u) as ⟨o', ho'⟩
  rw [h.names.1] at hd ha
  rw [hd] at ha
  refine ⟨?_, nx a _ ha, rfl⟩
  show owned o'.val = _
  rw [ho', z5, List.resize, if_pos (by omega), owned, List.map_append, ← owned, List.take_of_length_le (by omega), ho, lo]
  simp [hu, hd]
  rfl
theorem tossed_did : Coordinator.tossed co x ⦃ Did Same (Goes B co H) (H.tossed (owned x.val)) D ⦄ := by
  have f := h.facts; have big := hw.max
  obtain ⟨-, -, -, -, z5, z6, fine⟩ := h.sizes.1
  unfold Coordinator.tossed Did Holder.tossed
  step with lengths_spec as ⟨r, hr⟩
  rw [z5] at hr
  subst hr
  rw [Q.must_bind]
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨rfl, h, rfl⟩
  rename_i c
  have c' := (counted_iff ..).1 c
  simp only [branch_ok, bind_tc_ok]
  step as ⟨s, hs, _⟩
  have es : owned s.val = (owned x.val).take Γ.row.active := by rw [hs, z6]; simp [owned, List.slice]
  have cs : Counted (owned s.val) Γ.row.active 32 := es ▸ ⟨by simp; omega, fun v m => c.2 v (List.mem_of_mem_take m)⟩
  step with joined_spec s (by rw [counted_flat cs]; omega) as ⟨v, hv⟩
  refine spec_bind (read_spec hw v.deref _ (by omega)) fun r hr => ?_
  rw [deref_val, hv, z6, get_flat cs, es] at hr
  rw [Q.orFail_bind]
  rcases e : ((owned x.val).take Γ.row.active).mapM getF with _ | y <;> rw [e] at hr <;> rcases r with a | a <;> try exact hr.elim
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨hr, h, rfl⟩
  obtain ⟨hr, ly⟩ := hr
  have la : a.deref.length = Γ.row.active := by simpa [ly] using hr.length
  simp only [branch_ok, bind_tc_ok]
  step with coefficients_spec a.deref (y[·]!) (by omega) ⟨rfl, fun i hi => by simpa using hr.get i (by simpa using hi)⟩ as ⟨all, hall⟩
  rw [la] at hall
  set c := Lagrange.interpolate (Finset.range Γ.row.active) (fun i => (i + 1 : F)) (y[·]!)
  have ha : Holds all.deref.val ((range Γ.row.active).map c.coeff) := by
    rw [deref_val]
    refine ⟨fun w m => ?_, List.ext_getElem (by simp [hall.1]) fun i h1 h2 => by simpa using (hall.2 i (by simpa using h1)).2⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact (hall.2 i hi).1
  step with write_spec hw _ ha (by simp; omega) as ⟨o, ho⟩
  have lo : o.val.length = 32 * Γ.row.active := by rw [← bytes_length, ho, putF_all_length]; simp
  rw [List.flatMap_map] at ho
  have lk : co.coins.masked.val.length ≤ 2 ^ 16 := by
    rw [← nats_length, h.engines.1]; rcases h.kept.1 with e | e <;> rw [e]
    exacts [Nat.zero_le _, fine.2.2.2.2.2]
  step with (hashes (laws hw) hw co.lst co.lst o.deref o.deref co.z.signers co.z.signers (by simp; omega) (by simp; omega)).2.2.1 co.coins
    (by simp; omega) as ⟨w, hw'⟩
  refine ⟨ho, ⟨h.group, h.sizes, ⟨h.names.1, h.names.2.1, ?_, h.names.2.2.2⟩, h.engines, h.sums, h.kept⟩, rfl⟩
  rw [hw', deref_val, ho, h.names.2.1, h.names.2.2.2, h.engines.1]; rfl
omit h x in
theorem commit_spec (b : Usize) : Coordinator.commit co b ⦃ r => bytes r.val = two b.val ⦄ := by
  unfold Coordinator.commit
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  simpa [hr] using ha
theorem committed_spec (b : Usize) : Coordinator.committed co b x ⦃ r => Res (IsSummed H) r (H.committed (owned x.val) D b.val) ⦄ := by
  have := h.facts; have big := hw.max
  obtain ⟨-, -, -, l2, -, z6, fine⟩ := h.sizes.1
  have l4 := fine.2.2.1
  unfold Coordinator.committed Holder.committed
  step with (sizes_spec hw h.row h.sizes.1).2.2.2.2.2.1 as ⟨ℓ, l1, _⟩
  split
  · rw [if_pos fun q => by have : b.val < H.Z.series * H.Z.blocks := q.1; scalar_tac]; exact (spec_ok _).2 rfl
  have lb : b.val < H.key.blocks := by show b.val < H.Z.series * H.Z.blocks; scalar_tac
  step as ⟨e, he⟩
  have pe : e = true ↔ D.prime = [] := by rw [he, ← h.sums.2.2.2.1.2]; simp
  split
  · rw [if_pos fun q => q.2 (pe.1 ‹_›)]; exact (spec_ok _).2 rfl
  rw [if_neg (not_not.2 ⟨lb, mt pe.2 ‹_›⟩)]
  step with Nm.cells_val as ⟨c, hc⟩
  step as ⟨k, hk⟩
  step with Nm.cell_bytes_val as ⟨c', hc'⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step with lengths_spec as ⟨r, hr⟩
  rw [z6, h5, h4, hc', l2] at hr
  subst hr
  split
  · rename_i q
    have q' := (counted_iff ..).1 q
    simp only [branch_ok, bind_tc_ok]
    step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 k rfl as ⟨z, hz, _⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with add_cells_spec hw x H.Z.attempts l4 (by simp; omega) q'.2 z.slice
      (by rw [show z.slice.val = z.val from rfl, hz, hk, hc, l2]; simp [nats]) as ⟨r, cms, s, e, h1, h2, h3⟩
    subst e
    simp only [branch_ok, bind_tc_ok]
    have ls : s.val.length = H.Z.attempts * 1536 := by simpa using congrArg List.length h3
    step with pack_spec hw 10#u32 (by simp) (alloc.vec.Vec.deref ⟨s⟩) (alloc.vec.Vec.new U8) (fun v m => by
      have : v.val ∈ nats s.val := List.mem_map_of_mem (by simpa using m)
      rw [h3] at this
      obtain ⟨i, -, e⟩ := List.mem_map.1 this
      simp; omega) (by simp [ls]; omega) as ⟨p, hp⟩
    have ep : bytes p.val = putBits (.replicate (H.Z.attempts * 1536) 10) (nats s.val) := by simpa [ls] using hp
    refine ⟨h.names.1, rfl, h1, by rw [ep, h3]; rfl, lb, ?_, ?_⟩
    · dsimp only; rw [← h1]; simp [h2, q'.1]
    · simp; omega
  · simp only [branch_err, residual_err, spec_ok, bind_tc_ok]
    rfl

end Refine.PingoHelped.Ahead
