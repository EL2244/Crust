import Refine.NunatakCores.Proof.Batch.Terms.Coarse
/-! # The terms of the exact form -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin Layout Slot Fresh Piece)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open Terms
namespace Terms
theorem work_bind {α β : Type} {m : Work α} {f : α → Work β} {c : Except Abort β} :
    (m >>= f) = .ok c ↔ (∃ a, m = .ok (.ok a) ∧ f a = .ok c) ∨ ∃ e, m = .ok (.error e) ∧ c = .error e := by
  rcases m with e | (e | a)
  · exact ⟨nofun, by rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> cases h⟩
  · exact ⟨fun h => .inr ⟨e, rfl, (Except.ok.inj h).symm⟩, by rintro (⟨_, h, _⟩ | ⟨_, h, rfl⟩) <;> cases h; rfl⟩
  · exact ⟨fun h => .inl ⟨a, rfl, h⟩, by rintro (⟨_, h, h'⟩ | ⟨_, h, _⟩) <;> cases h; exact h'⟩
theorem work_lift {α : Type} {m : Halts α} {c : Except Abort α} : (liftM m : Work α) = .ok c ↔ ∃ a, m = .ok a ∧ c = .ok a := by
  rcases m with e | a
  · exact ⟨nofun, by rintro ⟨_, h, _⟩; cases h⟩
  · exact ⟨fun h => ⟨a, rfl, (Except.ok.inj h).symm⟩, by rintro ⟨_, h, rfl⟩; cases h; rfl⟩
theorem work_pure {α : Type} {a : α} {c : Except Abort α} : (pure a : Work α) = .ok c ↔ c = .ok a :=
  ⟨fun h => (Except.ok.inj h).symm, by rintro rfl; rfl⟩
theorem mapM_length {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, c, e, rfl⟩ := h
    simp [ih e]
theorem digits_length {a opened : List ℕ} {n : ℕ} {l : List Fq} (h : bits a opened n = .ok l) : l.length = n := by
  unfold bits digitPoints at h
  split at h
  · cases h
  split at h
  · cases h
  cases e : (List.range n).mapM (pick opened n) with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h
    cases h
    simpa using mapM_length e
theorem holdsQ_of {v : List U32} {l : List Fq} (h : nats v = l.map ZMod.val) : HoldsQ v l := by
  refine ⟨fun a ha => ?_, ?_⟩
  · have : a.val ∈ l.map ZMod.val := h ▸ (List.mem_map_of_mem ha : a.val ∈ nats v)
    obtain ⟨y, -, e⟩ := List.mem_map.1 this
    rw [← e]; exact ZMod.val_lt y
  · have := congrArg (List.map fun a : ℕ => (a : Fq)) h
    simp only [nats, List.map_map, Function.comp_def, ZMod.natCast_val, ZMod.cast_id', id, List.map_id'] at this
    exact this
theorem nats_eq {v : List U32} {l : List Fq} (h : HoldsQ v l) : l.map ZMod.val = nats v := by
  rw [← h.2, List.map_map, nats]
  exact List.map_congr_left fun x hx => by simp only [Function.comp, res, ZMod.val_natCast, Nat.mod_eq_of_lt (h.1 x hx)]
theorem HoldsQ.part {v : List U32} {l : List Fq} (h : HoldsQ v l) (a n : ℕ) : HoldsQ ((v.drop a).take n) ((l.drop a).take n) :=
  ⟨fun x hx => h.1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), by rw [← h.2, List.map_take, List.map_drop]⟩
@[simp] theorem weighedQ_length (c n : ℕ) (l : List Fq) : (weighedQ c n l).length = n := by simp [weighedQ]

variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}
theorem joint_part_spec (W : Words64) (h : Prepares sh b y) (he : sh.group.profile.form = .Exact) {s : ℕ} (hs : s < sh.group.profile.slots.val)
    (count : Usize) (hc : count.val = attempts y.order) (u v : Slice U32) {a : List Fq × List Fq} (hu : HoldsQ u.val a.1) (hv : HoldsQ v.val a.2)
    (lu : a.1 = [] ∨ a.1.length = y.nonce.length) (lv : a.2.length = y.core.length) {c : Except Abort (List Fq × List Fq)}
    (e : jointPart sh.group.profile y s a = .ok c) :
    batch.joint_part b.run sh.group.profile (slot y.layout s) count u v ⦃ o u' v' =>
      Matches (fun _ d => HoldsQ u'.val d.1 ∧ HoldsQ v'.val d.2 ∧ d.1.length = a.1.length ∧ d.2.length = a.2.length) o c ⦄ := by
  have L := h.layout.2
  have hp := L.row
  have hf := L.from_length
  have hb := hp.block_eq
  have Lo := L.lower hs
  have ln := h.nonce.2
  have lc := h.core.2
  unfold batch.joint_part
  unfold jointPart at e
  split
  · rename_i d
    simp only [d, Option.bind_none, work_pure] at e
    exact (spec_ok _).2 (e ▸ ⟨hu, hv, rfl, rfl⟩)
  rename_i M d
  split
  · rename_i d'
    simp only [d, d', Option.bind_some, work_pure] at e
    exact (spec_ok _).2 (e ▸ ⟨hu, hv, rfl, rfl⟩)
  rename_i t d'
  obtain ⟨w, squares⟩ := t
  simp only [d, d', Option.bind_some, work_bind, work_lift, work_pure, Except.ok.injEq, reduceCtorEq, and_false, exists_false, false_and, or_false,
    exists_eq_right'] at e
  obtain ⟨ξ, eξ, sq, es, e⟩ := e
  obtain ⟨-, w0, w1, w2, w3⟩ := hp.exact he
  have all : ∀ x ∈ [1, 2, 4], x = 2 ^ Nat.log 2 x ∧ Nat.log 2 x ≤ 2 := by decide +kernel
  have b1 := all _ w1
  have b3 := all (width sh.group.profile 3) (by simp at w3 ⊢; omega)
  have n0 := lanes_le hp hf.2.2.1 0 s
  have n1 := lanes_le hp hf.2.2.1 1 s
  have p0 := placesIn_le hp 0 s
  have p1 := placesIn_le hp 1 s
  have e0 : lanes sh.group.profile y.order 0 s = attempts y.order * placesIn sh.group.profile 0 s := by simp [lanes]
  have e1 : lanes sh.group.profile y.order 1 s = attempts y.order * sh.group.profile.stages.val * placesIn sh.group.profile 1 s := by simp [lanes]
  have m1 : attempts y.order * sh.group.profile.stages.val ≤ 64 * 6 := Nat.mul_le_mul hf.2.2.1 hb.2.2.2.2.2
  generalize hn : lanes sh.group.profile y.order 0 s = n at *
  generalize hn' : lanes sh.group.profile y.order 1 s = n' at *
  have ej : jointBits sh.group.profile n n' = Nat.log 2 (width sh.group.profile 1) * n + Nat.log 2 (width sh.group.profile 3) * n' := by
    simp [jointBits, he]
  generalize Nat.log 2 (width sh.group.profile 1) = k at *
  generalize Nat.log 2 (width sh.group.profile 3) = k' at *
  have q1 : k * n ≤ 2 * (64 * 6 * 1536) := Nat.mul_le_mul b1.2 n0
  have q2 : k' * n' ≤ 2 * (64 * 6 * 1536) := Nat.mul_le_mul b3.2 n1
  have := @usize_big
  have := nonce_val
  refine spec_bind (counts_at Lo 0#usize (by simp)) fun i hi => ?_
  replace hi : i.val = placesIn sh.group.profile 0 s := hi
  have : count.val * i.val ≤ Usize.max := by rw [hc, hi, ← e0]; omega
  step as ⟨first, h1⟩
  have : count.val * sh.group.profile.stages.val ≤ Usize.max := by rw [hc]; omega
  step as ⟨i1, h2⟩
  refine spec_bind (counts_at Lo 1#usize (by simp)) fun i2 hi2 => ?_
  replace hi2 : i2.val = placesIn sh.group.profile 1 s := hi2
  have : i1.val * i2.val ≤ Usize.max := by rw [h2, hc, hi2, ← e1]; omega
  step as ⟨second, h3⟩
  replace h1 : first.val = n := by rw [h1, hc, hi, e0]
  replace h3 : second.val = n' := by rw [h3, h2, hc, hi2, e1]
  refine spec_bind (joint_bits_spec W first second hp (by omega) (by omega)) fun all ha => ?_
  rw [h1, h3] at ha
  refine spec_bind (mask_at _ 1#usize (by simp)) fun i3 hi3 => spec_bind (zeros_pow W i3 k (by omega) (Eq.trans hi3 b1.1)) fun i4 hi4 => ?_
  have hd : (UScalar.cast .Usize i4).val = k := (wide_cast W i4).trans hi4
  simp only [lift, bind_tc_ok]
  refine spec_bind (points_spec (h.live W) w eξ) fun s1 ⟨a1, a2⟩ => spec_bind (shown_q_spec (h.live W) squares es) fun s2 ⟨c1, c2⟩ => ?_
  refine spec_bind (roots s1 s2 s2 all (by omega) (by omega) (by omega) a1.1).1 fun o ho => ?_
  rw [← nats_eq a1, ← nats_eq c1, ha] at ho
  rcases e with ⟨digits, ed, rfl⟩ | ⟨err, ed, rfl⟩
  · have ed : bits (ξ.map ZMod.val) (sq.map ZMod.val) (jointBits sh.group.profile n n') = .ok digits := Except.ok.inj ed
    have ld := digits_length ed
    rw [ed] at ho
    rcases o with z | _
    swap; · cases ho
    have hz : HoldsQ z.val.val digits := holdsQ_of ho
    have lz := hz.length
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut]
    refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl _) fun m hm => spec_bind (Batch.Proof.fromElem_spec _ _ rfl _) fun m2 hm2 => ?_
    have : (UScalar.cast .Usize i4).val * first.val ≤ Usize.max := by rw [hd, h1]; omega
    step as ⟨i5, h5⟩
    rw [hd, h1] at h5
    step as ⟨s3, e3, l3⟩
    refine spec_bind (mask_at _ 0#usize (by simp)) fun i6 hi6 => ?_
    replace hi6 : i6.val = width sh.group.profile 0 := hi6
    have g6 : (UScalar.cast .U32 i6).val = width sh.group.profile 0 := by rw [UScalar.cast_val_eq, hi6]; simp at w0; simp; omega
    have a3 : HoldsQ s3.val (digits.take (k * n)) := by
      have := HoldsQ.part hz 0 (k * n)
      rwa [List.drop_zero, List.drop_zero, ← h5, ← List.slice_zero_j, ← e3, h5] at this
    have lm : m.slice.val.length = n := by rw [← h1]; exact (congrArg List.length hm).trans List.length_replicate
    refine spec_bind (weigh_spec m.slice s3 _ k (fun x hx => by rw [List.eq_of_mem_replicate (show x ∈ List.replicate first.val 0#u32 by rw [← hm]; exact hx)]; rfl) (by omega)
      (by rw [a3.length, lm, List.length_take]; omega) b1.2 a3.1 (by simp at w0; omega)) fun s4 a4 => ?_
    rw [g6, lm, a3.2] at a4
    step as ⟨i8, h8⟩
    rw [hd, h1] at h8
    step as ⟨s6, e6, l6⟩
    refine spec_bind (mask_at _ 2#usize (by simp)) fun i9 hi9 => ?_
    replace hi9 : i9.val = width sh.group.profile 2 := hi9
    have g9 : (UScalar.cast .U32 i9).val = width sh.group.profile 2 := by rw [UScalar.cast_val_eq, hi9]; simp at w2; simp; omega
    have a6 : HoldsQ s6.val (digits.drop (k * n)) := by
      have := HoldsQ.part hz (k * n) (all.val - k * n)
      rwa [List.take_of_length_le (l := digits.drop _) (by rw [List.length_drop]; omega), ← h8, ← List.slice, ← e6, h8] at this
    have lm2 : m2.slice.val.length = n' := by rw [← h3]; exact (congrArg List.length hm2).trans List.length_replicate
    refine spec_bind (weigh_spec m2.slice s6 _ k' (fun x hx => by rw [List.eq_of_mem_replicate (show x ∈ List.replicate second.val 0#u32 by rw [← hm2]; exact hx)]; rfl) (by omega)
      (by rw [a6.length, lm2, List.length_drop]; omega) b3.2 a6.1 (by simp at w2; omega)) fun s7 a7 => ?_
    rw [g9, lm2, a6.2] at a7
    refine spec_bind (runs_at_in Lo 0#usize (by simp)) fun r0 hr0 => ?_
    refine spec_bind (scatter_slot_in W core.marker.CopyU32 (fun _ => rfl) hp (s := s) (c := if a.1 = [] then 0 else attempts y.order) u _ _ r0
      (.inl nonce_val) hs (by rw [hr0, nonce_val]; rfl) ?_ (by split <;> omega) ?_) fun u' hu' => ?_
    · rw [hu.length, nonce_val]
      split
      · rename_i c; rw [c]; rfl
      · rw [lu.resolve_left ‹_›, ln]
    · rw [deref_val, vec_mk_val, a4.length, weighedQ_length, nonce_val, e0]
      exact Nat.mul_le_mul (by split <;> omega) (by simp [placesIn, size])
    refine spec_bind (block_spec hp) fun bl hbl => spec_bind (runs_at_in Lo 1#usize (by simp)) fun r1 hr1 => ?_
    refine spec_bind (scatter_slot_in W core.marker.CopyU32 (fun _ => rfl) hp (s := s) (c := attempts y.order * sh.group.profile.stages.val) v _ bl r1
      (.inr hbl) hs (by rw [hr1, hbl]; rfl) (by rw [hv.length, lv, lc, hbl, Nat.mul_assoc, hb.1]) (by omega)
      (by rw [deref_val, vec_mk_val, a7.length, weighedQ_length, hbl, e1]; simp [placesIn, size])) fun v' hv' => (spec_ok _).2 ?_
    rw [deref_val, vec_mk_val, nonce_val] at hu'
    rw [deref_val, vec_mk_val, hbl] at hv'
    exact ⟨hu' ▸ Terms.HoldsQ.fromSlot a4 hu, hv' ▸ Terms.HoldsQ.fromSlot a7 hv, by simp, by simp⟩
  · have ed : bits (ξ.map ZMod.val) (sq.map ZMod.val) (jointBits sh.group.profile n n') = .error err := Except.ok.inj ed
    rw [ed] at ho
    rcases o with _ | z
    · cases ho
    obtain rfl : z = err := ho
    simp [core.result.Result.Insts.CoreOpsTry.branch, Matches,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Terms

end Refine.NunatakCores.Prep
