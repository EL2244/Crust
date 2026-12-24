import Refine.NunatakCores.Proof.Batch.Safe.Turns
/-! # The terms of the difference find what they read -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
variable {sh : key.Share} {y y' : State}

theorem Mid.moved (h : Mid sh y) (n : Next y.x y'.x) (o : y'.order = y.order) (l : y'.layout = y.layout) (r : y'.rank = y.rank)
    (e : y'.nonce = y.nonce ∧ y'.core = y.core ∧ y'.g.length = y.g.length ∧ y'.own = y.own) : Then sh y y' := by
  refine ⟨⟨⟨h.1.share, ?_, ?_, n.2.1.2.1.trans h.1.me, ?_, ?_⟩, n.1⟩, ⟨o, l, n.2.1⟩, r, n.2.2⟩
  · rw [o, l, n.2.1.1]; exact h.1.lays
  · rw [l, n.2.1.1]; exact h.1.flow
  · rw [r, l]; exact h.1.rank
  · rw [o, e.1, e.2.1, e.2.2.1, e.2.2.2]; exact h.1.lengths
theorem slot_held {p o A l P} (h : Lays p o A l P) {s : ℕ} (hs : s < p.slots.val) : slot l s ∈ l.slots.val :=
  bang_mem (h.slots.1 ▸ hs)
theorem nats_cell {l : List Usize} {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by simp [nats, h]
theorem scatter_length {T : Type} [Inhabited T] (p : Profile) (n s : ℕ) (part all : List T) : (fromSlot p n s part all).length = all.length := by
  simp [fromSlot, scattered]
theorem gather_length {T : Type} [Inhabited T] (p : Profile) (n s : ℕ) (all : List T) :
    (toSlot p n s all).length = all.length / n * (inSlot p n s).length := by
  simp [toSlot, gathered, List.length_flatMap]
/-- The cores of all attempts fill the lanes of a slot. -/
theorem core_lanes {T : Type} [Inhabited T] {p : Profile} (h : Row p) (o : items.Order) (s : ℕ) {all : List T} (e : all.length = attempts o * 1536) :
    (toSlot p (block p) s all).length = lanes p o 1 s := by
  obtain ⟨a, -, b, -⟩ := h.block_eq
  rw [gather_length, e, ← a, ← mul_assoc, Nat.mul_div_cancel _ (by omega)]
  simp [lanes, placesIn, size]
theorem nonce_lanes {T : Type} [Inhabited T] (p : Profile) (o : items.Order) (s : ℕ) {all : List T} (e : all.length = attempts o * 1280) :
    (toSlot p 1280 s all).length = lanes p o 0 s := by
  rw [gather_length, e, Nat.mul_div_cancel _ (by omega)]
  simp [lanes, placesIn, size]

/-- g is read once its digits are open. -/
theorem round_sure (h : Mid sh y) (d : openedAt y.x.plan y.layout ≤ y.x.done) :
    Fine (round sh.group.profile y) fun y' => Then sh y y' ∧ y' = { y with g := y'.g } := by
  have L := h.1.lays
  unfold round rounded
  refine Fine.bind (Q := fun g => g.length = y.g.length) (Fine.bind (each_fine (fun _ _ => True) trivial fun s hs all _ => ?_) fun _ _ =>
    .pure (by simp [placed])) fun g e => .pure ⟨h.moved (.refl h.2) rfl rfl rfl ⟨rfl, rfl, e, rfl⟩, rfl⟩
  split
  · exact .pure trivial
  · rename_i F e
    refine (mapM_fine (fun _ => True) fun u m => ?_).bind fun _ _ => .pure trivial
    obtain ⟨v, mv, rfl⟩ := List.mem_map.1 m
    refine .need (disclosed_there h.2 (((L.lower hs).nonces.2 F e).g.2 v mv) (le_trans (le_foldr_max ?_) d)) (.pure trivial)
    exact List.mem_map.2 ⟨v, List.mem_flatMap.2 ⟨_, slot_held L hs, List.mem_flatMap.2 ⟨F, by simp [e], mv⟩⟩, rfl⟩

theorem terms_sure (h : Mid sh y) {j : ℕ} (hj : y.rank = some j) (m : Masked y) (l : Lowered y) (hs : y.shared.length = y.core.length) (A : Mat) :
    Fine (terms sh sh.group.profile A y j) fun v => v.length = attempts y.order * 1536 := by
  have L := h.1.lays
  obtain ⟨l1, l2, l3, l4⟩ := h.1.lengths
  have m := m (by simp [hj])
  have l := l (by simp [hj])
  obtain ⟨r1, r2⟩ := h.1.rank j hj
  unfold terms
  refine .need ⟨by omega, by omega⟩ (Fine.bind (each_fine (fun _ all => all.length = y.core.length) (by simp) fun s t all e => ?_) fun u e => .pure ?_)
  · refine (mapM_fine (fun _ => True) fun i mi => ?_).bind fun _ _ => .pure (by rw [scatter_length, e])
    have D := (L.lower t).dithers
    have i4 := List.mem_range.1 mi
    have lt : 4 * j + i < (slot y.layout s).dithers.val.length := by omega
    have S := D.2 _ lt
    rw [show (4 * j + i) / 4 = j by omega, r2, ← h.1.me] at S
    rw [nats_cell lt]
    exact known_fine h.2 S
  · simp only [plus_length, scaled_length, asQ_length, times_length, minus_length, e, hs, l, l2, l4, m, min_self]
    omega
theorem hand_sure (h : Mid sh y) (d : y.x.done + 1 = sumsAt y.x.plan y.layout) {v : List Fq} (e : v.length = attempts y.order * 1536) :
    Fine (handTerms y v) fun y' => Then sh y y' ∧ y' = { y with x := y'.x, low := [] } := by
  obtain ⟨⟨a, k, r, c, -⟩, -⟩ := h.1.lays.difference
  unfold handTerms
  refine (hand_fine h.2 ⟨a, r, c.trans e.symm, h.2.until (by unfold sumsAt at d; omega), ?_⟩).bind fun x n =>
    .pure ⟨h.moved n rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [k]; split_ifs <;> trivial
theorem share_length (h : Mid sh y) (A : Mat) (hs : y.shared.length = y.core.length) (j : y.joint = [] ∨ y.joint.length = y.nonce.length) :
    (sharePart A y).shared.length = y.core.length := by
  obtain ⟨l1, l2, -⟩ := h.1.lengths
  simp only [sharePart, plus_length, minus_length, scaled_length, times_length, hs, min_self]
  split_ifs with c
  · simp only [scaled_length]; omega
  · simp only [minus_length, scaled_length, j.resolve_left c, min_self]; omega

theorem coarse_sure (h : Mid sh y) (d : y.x.done + 1 = sumsAt y.x.plan y.layout) (j : y.joint = []) (m : Masked y) (l : Lowered y) (A : Mat) :
    Fine (coarseTerms sh sh.group.profile A y) fun y' => Then sh y y' ∧ y'.mask = y.mask ∧ y'.difference = y.difference ∧ y'.joint = [] := by
  unfold coarseTerms
  split
  · exact .pure ⟨.refl h, rfl, rfl, j⟩
  rename_i i e
  have h1 := (h.moved (y' := { y with shared := List.replicate y.core.length 0 }) (.refl h.2) rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩).1
  have s := share_length h1 A (by simp) (.inl j)
  have h2 := (h.moved (y' := sharePart A { y with shared := List.replicate y.core.length 0 }) (.refl h.2) rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩).1
  have h3 := (h.moved (y' := { sharePart A { y with shared := List.replicate y.core.length 0 } with shared := [] }) (.refl h.2) rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩)
  refine .need j ((terms_sure h2 e m l s A).bind fun v hv => (hand_sure h3.1 d ?_).mono fun y' t => ⟨h3.trans t.1, ?_⟩)
  · have := h.1.lengths.2.2.1
    split_ifs
    · simp only [List.length_map, plus_length, rounding_length, hv]
      show min (attempts y.order * 1536) (y.g.length / 1280 * 1536) = attempts y.order * 1536
      omega
    · exact hv
  · rw [t.2]; exact ⟨rfl, rfl, j⟩

theorem shownQ_fine {P : Plan} {v : ℕ → Vec} {u c : ℕ} (h : IsShown P u .Residue c ∧ (v u).There) : Fine (shownQ P v u c) (· = (v u).qs) :=
  .need h (.pure rfl)
theorem joint_sure (h : Mid sh y) (d : y.x.done + 1 = sumsAt y.x.plan y.layout) (e : sh.group.profile.form = .Exact) {s : ℕ}
    (hs : s < sh.group.profile.slots.val) (a : List Fq × List Fq) :
    Sure (jointPart sh.group.profile y s a) fun c => c.1.length = a.1.length ∧ c.2.length = a.2.length := by
  have L := h.1.lays
  unfold jointPart
  split
  · exact .pure ⟨rfl, rfl⟩
  rename_i z ez
  obtain ⟨M, eM, ej⟩ := Option.bind_eq_some_iff.1 ez
  obtain ⟨-, -, some', J⟩ := (L.lower hs).masks.2 M eM
  obtain ⟨S, D, r⟩ := J z ej
  have t := L.difference.1.2.2.2.2.2
  rw [if_pos e, sumRound, if_pos (some'.1 (by simp [ej]))] at t
  have u := disclosed_there h.2 D (by unfold sumsAt at d; omega)
  refine Sure.bind (Sure.lift (points_fine h.2 S)) fun _ _ => Sure.bind (Sure.lift (shownQ_fine u)) fun _ _ =>
    Sure.bind (Sure.answer (Q := fun _ => True) fun _ _ => trivial) fun _ _ => Sure.pure ⟨scatter_length .., scatter_length ..⟩
theorem fold_sure {σ : Type} {n : ℕ} {a : σ} {f : σ → ℕ → Work σ} (I : σ → Prop) (h0 : I a) (hs : ∀ i < n, ∀ b, I b → Sure (f b i) I) :
    Sure ((List.range n).foldlM f a) I := by
  induction n with
  | zero => exact .pure h0
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append]
    refine (ih fun i hi => hs i (by omega)).bind fun b hb => ?_
    simpa only [List.foldlM_cons, List.foldlM_nil, bind_pure] using hs n (by omega) b hb
theorem exact_sure (h : Mid sh y) (d : y.x.done + 1 = sumsAt y.x.plan y.layout) (e : sh.group.profile.form = .Exact) (j : y.joint = [])
    (m : Masked y) (l : Lowered y) (A : Mat) : Sure (exactTerms sh sh.group.profile A y) fun y' => Then sh y y' ∧ y'.mask = y.mask ∧
      y'.difference = y.difference ∧ Jointed sh.group.profile y' ∧ y'.shared.length = y'.core.length := by
  unfold exactTerms
  refine (Sure.lift (Q := fun _ => True) (by simpa using Fine.need (f := pure) (.inr j) (.pure trivial))).bind fun _ _ =>
    (fold_sure (fun a => a.1.length = (if 1 < width sh.group.profile 1 then y.nonce.length else 0) ∧ a.2.length = y.core.length)
      ⟨by split_ifs <;> simp, by simp⟩ fun s hs a t => (joint_sure h d e hs a).mono fun c u => ⟨u.1.trans t.1, u.2.trans t.2⟩).bind fun a t => ?_
  have h1 := (h.moved (y' := { y with joint := a.1, shared := a.2 }) (.refl h.2) rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩).1
  have s := share_length h1 A t.2 (by
    have := t.1
    split_ifs at this
    exacts [.inr this, .inl (List.length_eq_zero_iff.1 this)])
  have h2 := h.moved (y' := sharePart A { y with joint := a.1, shared := a.2 }) (.refl h.2) rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  have jt : Jointed sh.group.profile (sharePart A { y with joint := a.1, shared := a.2 }) := by
    have := t.1
    rwa [h.1.lengths.1] at this
  dsimp only
  split
  · exact .pure ⟨h2, rfl, rfl, jt, s⟩
  · rename_i i r
    refine (Sure.lift (terms_sure h2.1 r m l s A)).bind fun v hv => Sure.lift ((hand_sure h2.1 d hv).mono fun y' u => ⟨h2.trans u.1, ?_⟩)
    rw [u.2]; exact ⟨rfl, rfl, jt, s⟩

end Refine.NunatakCores.Prep.Sound
