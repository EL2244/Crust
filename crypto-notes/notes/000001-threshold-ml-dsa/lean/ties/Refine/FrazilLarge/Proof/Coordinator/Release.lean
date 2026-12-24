import Refine.FrazilLarge.Proof.Coordinator.Macs
/-! # Release -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
variable [W : Fact Words64] {c : Coordinator}

/-- The key of signer j, and what its wrap covers. -/
def keyNo (k : Bytes) (j : ℕ) : Bytes := cutAt k (32 * j) 32
def tailNo (p : Profile) (d : Bytes) (S : List ℕ) (m : List Bytes) (k : Bytes) (j : ℕ) : Bytes := wrapped d S[j]! (keyNo k j) (m[j]!.drop (32 * p.t.val))
omit W in
/-- The calls that read the signer, its key and its wrapped bytes. -/
theorem unwrap {γ : Type} (t : Usize) (S : Slice Usize) (m : Messages) (k : alloc.vec.Vec U8) (j : Usize) (hj : j.val < t.val)
    (hS : S.val.length = t.val) (hm : m.val.length = t.val) (hk : k.val.length = 32 * t.val) (hx : ∀ x ∈ m.val, 32 * t.val ≤ x.val.length)
    (f : Usize → Slice U8 → Slice U8 → Result γ) (post : γ → Prop)
    (h : ∀ i a b, i.val = (nats S.val)[j.val]! → bytes a.val = keyNo (bytes k.val) j.val → bytes b.val = (owned m.val)[j.val]!.drop (32 * t.val) →
      f i a b ⦃ post ⦄) : (do
      let i ← Slice.index_usize S j
      let a ← 32#usize * j
      let b ← j + 1#usize
      let d ← 32#usize * b
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) k ⟨a, d⟩
      let v ← Slice.index_usize m j
      let e ← 32#usize * t
      let u ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v ⟨e⟩
      f i s u) ⦃ post ⦄ := by
  have := k.property
  rw [slice_at S j (by omega), bind_tc_ok]
  refine key_at k j (by omega) _ _ fun s hs _ => ?_
  rw [slice_at m j (by omega), bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun e he => ?_
  have he : e.val = 32 * t.val := he
  refine spec_bind (cut_from _ e (he ▸ hx _ (List.getElem_mem _))) fun u hu => h _ _ _ (nats_at (by omega)).symm hs ?_
  rw [hu, bytes_drop, he, owned_at (by omega)]
omit W in
theorem live_chains {r r' : coordinator.Run} (h : r' = { r with chains := r'.chains }) (d : Digest) (n : Usize) :
    live { r' with d := d, asked := n } = { live r with asked := n.val, chains := digests r'.chains, d := bytes d.val } := by rw [h]; rfl
omit W in
theorem released_fit {k : Profile} {f : Live} (fit : FitLive k f) (h0 : f.asked = 0) (h1 : f.picks ≠ []) {s : ℕ} (hs : 1 ≤ s) (g : ℕ → Bytes) (d : Bytes) :
    FitLive k { f with asked := min s f.positions.length, chains := f.chains ++ (List.range k.t.val).map g, d := d } := by
  have := fit.positions
  have steps := fit.steps
  rw [if_pos h0] at steps
  exact ⟨this, fit.picks, by rw [if_neg (by dsimp only; omega)]; exact ⟨h1, by dsimp only; omega, by simp [steps.2]⟩⟩
/-- Release in the reading of a step. -/
def Released (k : Profile) (r : coordinator.Run) (x : Except Abort (List Bytes × Live))
    (y : core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) Abort) (r' : coordinator.Run) : Prop := match x with
  | .ok z => ∃ out, y = .Ok out ∧ owned out.val = z.1 ∧ live r' = z.2 ∧ FitLive k z.2
  | .error e => y = .Err e ∧ r' = r
theorem release_on_spec (h : FitDesk c) (absent : c.group.profile.absent = true) (r : coordinator.Run) (fit : FitLive c.group.profile (live r))
    (h0 : r.asked.val = 0) (h1 : (live r).picks ≠ []) (S : Slice Usize) (hS : Rising c.group.profile.terms.n.val (nats S.val))
    (lS : S.val.length = c.group.profile.t.val) (m : Messages) : Coordinator.release_on c r S m ⦃ y r' =>
      Released c.group.profile r ((board c).release c.group (nats S.val) (live r) (owned m.val)) y r' ⦄ := by
  have big := usize_big
  have hp := h.listed.seated
  have sz := hp.sizes
  have l16 : r.positions.val.length ≤ 16 := live_length r ▸ fit.positions.2.1
  have steps := fit.steps
  rw [if_pos (by exact h0)] at steps
  have lc : r.chains.val.length = 0 := by simpa [live, digests] using steps.2
  have point : view.POINT.val = 64 := by simp [view.POINT]
  unfold Coordinator.release_on
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨len, hlen⟩
  have hlen : len.val = 32 * c.group.profile.t.val + 64 * r.positions.val.length := by rw [hlen, ha, hb, point]; simp
  refine spec_bind (sized_spec c m _ _ (by simp)) ?_
  rintro _ rfl
  simp only [Board.release, absent, if_true, test, live_length, hlen, UScalar.ofNatCore_val_eq]
  split <;> rename_i sized
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  have all := sized.all
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (LargeEngine.Calls.vec_clone _ clone_point _)) fun x ⟨hx, lx⟩ => ?_
  step as ⟨a', ha'⟩
  refine spec_bind (Sums.xor_spec m _ a' fun y hy => by have := all y hy; simp; omega) fun k ⟨hk, lk⟩ => ?_
  have hk : bytes k.val = xorAt (owned m.val) 0 (32 * c.group.profile.t.val) := ha' ▸ hk
  rw [← hk]
  unfold Coordinator.release_on_loop0
  refine spec_bind (state_loop _ (fun j (s : coordinator.Run × alloc.vec.Vec (alloc.vec.Vec Element)) => s.1 = { r with chains := s.1.chains } ∧
      digests s.1.chains = (List.range j).map (fun j => chainStart (bytes r.d.val) (nats S.val)[j]! (keyNo (bytes k.val) j)) ∧
      s.2.val.length = r.positions.val.length ∧ ∀ i < r.positions.val.length, (s.2.val[i]!).val.map pointIn =
        (List.range (min j (c.group.profile.terms.f.val + 1))).map fun j =>
          pointNo (tailNo c.group.profile (bytes r.d.val) (nats S.val) (owned m.val) (bytes k.val) j) i)
    _ _ ⟨rfl, by simp [digests, List.length_eq_zero_iff.1 lc], by simpa using lx, fun i hi => by
      rw [hx, bang_replicate _ (by simpa using hi)]; simp⟩ ?_ fun it it' s e => by
      simp only [Coordinator.release_on_loop0.body, e, bind_tc_ok, uncurry_apply_pair]) ?_
  · rintro j it it' ⟨s, y⟩ hj e ⟨k1, k2, k3, k4⟩
    dsimp only at k1 k2 k3 k4
    simp only [Coordinator.release_on_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine unwrap _ S m k j hj lS sized.at.1 (by omega) (fun y hy => by have := all y hy; omega) _ _ fun i u v hi hu hv => ?_
    have lv : v.val.length = 64 * r.positions.val.length := by
      have := sized.at.2 j.val (by have := sized.at.1; omega)
      rw [← bytes_length, hv, owned_at (by have := sized.at.1; omega), List.length_drop, bytes_length, this]; simp
    have ls := congrArg List.length k2
    refine spec_bind (read_points_spec s i _ u v y.slice (show 64 * y.val.length ≤ _ by omega) (fun z hz => ?_) (by simp [digests] at ls; omega)) ?_
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (show z ∈ y.val from hz)
      have := congrArg List.length (k4 n (by omega))
      rw [bang hn] at this
      simp at this; omega
    rintro ⟨s', y'⟩ ⟨p1, p2, p3, p4⟩
    have ed : s.d = r.d := by rw [k1]
    refine (spec_ok _).2 ⟨_, rfl, by rw [p1, k1], by rw [p2, k2, List.range_succ, List.map_append, ed, hi, hu]; rfl, p3.trans k3, fun n hn => ?_⟩
    refine (p4 n (by show n < y.val.length; omega)).trans ?_
    rw [show (y.slice.val[n]!).val.map pointIn = _ from k4 n hn, ed, hi, hu, hv]
    by_cases u : j.val ≤ c.group.profile.terms.f.val
    · rw [if_pos (by simpa using u), min_eq_left (by omega), min_eq_left (by omega), List.range_succ, List.map_append]; rfl
    · rw [if_neg (by simpa using u), min_eq_right (by omega), min_eq_right (by omega), List.append_nil]
  rintro ⟨r', y⟩ ⟨k1, k2, k3, k4⟩
  dsimp only at k1 k2 k3 k4
  rw [min_eq_right (by omega)] at k4
  simp only [unpair]
  refine spec_bind (polynomials_spec _ hp S (Sums.below_n hS) (by omega) y.deref (by simp; omega) (fun i => (List.range (c.group.profile.terms.f.val + 1)).map
    fun j => pointNo (tailNo c.group.profile (bytes r.d.val) (nats S.val) (owned m.val) (bytes k.val) j) i) fun i hi =>
    ⟨by rw [deref_val]; exact k4 i (by simpa [k3] using hi), by simp⟩) fun v ⟨hv, lv⟩ => spec_bind (min_spec _ _) fun n hn => ?_
  rw [deref_val, k3] at hv
  unfold Coordinator.release_on_loop1
  refine spec_bind (push_loop sent (fun j => entry 2 (ident r.coin) (if c.group.profile.chain then le 1 n.val else []) ++ (keyNo (bytes k.val) j ++ bytes v.val))
    _ _ _ ?_ fun it it' o e => by simp [Coordinator.release_on_loop1.body, e]) fun out ho => spec_bind (View.release_spec _ _ _) fun d hd => (spec_ok _).2 ?_
  · intro j it it' o hj e lo _
    simp only [Coordinator.release_on_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine key_at k j (by omega) _ _ fun s hs ls => spec_bind (released_spec W.out c.group.profile { r' with asked := n } s _ (by simp; omega)) fun u hu => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp at lo; omega)) fun o' ho => (spec_ok _).2 ⟨_, _, rfl, ho, ?_⟩
    rw [sent, hu.1, hs, deref_val, k1]; rfl
  have hn : n.val = min (board c).schedule.2 r.positions.val.length := hn.trans (by rw [vec_len_val]; rfl)
  rw [deref_val, show r'.d = r.d by rw [k1]] at hd
  refine ⟨out, rfl, ?_, ?_, by simpa only [live_length] using released_fit fit h0 h1 h.fit.schedule.2.2 _ _⟩
  · rw [hv, hn] at ho
    exact ho
  · rw [live_chains k1, k2, hd, hv, hn, steps.2]; rfl
theorem release_spec (h : FitDesk c) (r : coordinator.Run) (fit : FitLive c.group.profile (live r))
    (h0 : r.asked.val = 0) (h1 : (live r).picks ≠ []) (S : Slice Usize) (hS : Rising c.group.profile.terms.n.val (nats S.val))
    (lS : S.val.length = c.group.profile.t.val) (m : Messages) : Coordinator.release c r S m ⦃ y r' =>
      Released c.group.profile r ((board c).release c.group (nats S.val) (live r) (owned m.val)) y r' ⦄ := by
  have big := usize_big
  have hp := h.listed.seated
  have sz := hp.sizes
  have l16 : r.positions.val.length ≤ 16 := live_length r ▸ fit.positions.2.1
  have steps := fit.steps
  rw [if_pos (by exact h0)] at steps
  have lc : r.chains.val.length = 0 := by simpa [live, digests] using steps.2
  have point : view.POINT.val = 64 := by simp [view.POINT]
  unfold Coordinator.release
  step as ⟨each, he⟩
  have he : each.val = 64 * r.positions.val.length := by rw [he, point]; simp
  split <;> rename_i absent
  · exact release_on_spec h absent r fit h0 h1 S hS lS m
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨b', hb'⟩
  step as ⟨len, hlen⟩
  have hlen : len.val = 32 * (c.group.profile.t.val + c.group.profile.terms.f.val + 1) + 64 * r.positions.val.length := by omega
  refine spec_bind (sized_spec c m _ _ (by simp; omega)) ?_
  rintro _ rfl
  simp only [Board.release, absent, Bool.false_eq_true, if_false, test, live_length, hlen, UScalar.ofNatCore_val_eq]
  split <;> rename_i sized
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  have all := sized.all
  have lm := sized.at.1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨a', ha'⟩
  refine spec_bind (Sums.xor_spec m _ a' fun y hy => by have := all y hy; simp; omega) fun k ⟨hk, lk⟩ => ?_
  have hk : bytes k.val = xorAt (owned m.val) 0 (32 * c.group.profile.t.val) := ha' ▸ hk
  rw [← hk]
  step as ⟨f, hf⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ f (array_clone _)) fun x ⟨hx, lx⟩ => ?_
  generalize hT : tailNo c.group.profile (bytes r.d.val) (nats S.val) (owned m.val) (bytes k.val) = T
  unfold Coordinator.release_loop0
  refine spec_bind (state_loop _ (fun j (s : coordinator.Run × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (Array U8 32#usize)) =>
      s.1 = { r with chains := s.1.chains } ∧
      digests s.1.chains = (List.range j).map (fun j => chainStart (bytes r.d.val) (nats S.val)[j]! (keyNo (bytes k.val) j)) ∧
      owned s.2.1.val = (List.range j).map T ∧ (∀ y ∈ s.2.1.val, each.val ≤ y.val.length) ∧ s.2.2.val.length = c.group.profile.terms.f.val + 1 ∧
      ∀ i < c.group.profile.terms.f.val + 1, bytes (s.2.2.val[i]!).val =
        xorAll (((List.range j).filter (· ≠ i)).map fun j => cutAt (T j) (64 * r.positions.val.length + 32 * slotOf j i) 32))
    _ _ ⟨rfl, by simp [digests, List.length_eq_zero_iff.1 lc], rfl, by simp, lx.trans hf, fun i hi => by
      rw [hx, bang_replicate _ (by omega)]; simp [xorAll, zeros, bytes]; rfl⟩ ?_ fun it it' s e => by
      simp only [Coordinator.release_loop0.body, e, bind_tc_ok, uncurry_apply_pair]) ?_
  · rintro j it it' ⟨s, y, z⟩ hj e ⟨k1, k2, k3, k4, k5, k6⟩
    dsimp only at k1 k2 k3 k4 k5 k6
    simp only [Coordinator.release_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine unwrap _ S m k j hj lS lm (by omega) (fun y hy => by have := all y hy; omega) _ _ fun i u v hi hu hv => ?_
    have lv : v.val.length = each.val + 32 * if j.val < c.group.profile.terms.f.val + 1 then c.group.profile.terms.f.val else c.group.profile.terms.f.val + 1 := by
      have := sized.at.2 j.val (by omega)
      rw [← bytes_length, hv, owned_at (by omega), List.length_drop, bytes_length, this]
      split <;> split <;> omega
    have ls := congrArg List.length k2
    have ly := congrArg List.length k3
    refine spec_bind (bare_spec c s i u v (by rw [k1]; exact l16) (by simp [digests] at ls; omega)) ?_
    rintro ⟨w, s'⟩ ⟨p1, p2, p3, p4⟩
    have ed : s.d = r.d := by rw [k1]
    have ew : bytes w.val = T j.val := by rw [p3, ed, hi, hu, hv, ← hT]; rfl
    refine spec_bind (cut_from w each (by omega)) fun q hq => ?_
    refine spec_bind (add_macs_spec z.slice j q (by rw [hq, List.length_drop, p4, lv, show z.slice.val.length = _ from k5]; simp)) fun z' ⟨z1, z2⟩ => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp at ly; omega)) fun y' hy => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [p1, k1], by rw [p2, k2, List.range_succ, List.map_append, ed, hi, hu]; rfl,
      by rw [hy, List.range_succ, List.map_append, ← k3, List.map_singleton, ← ew]; simp [owned], fun g hg => ?_, z1.trans k5, fun n hn => ?_⟩
    · rcases List.mem_append.1 (hy ▸ hg) with hg | hg
      · exact k4 g hg
      · rw [List.mem_singleton.1 hg]; omega
    · refine (z2 n (by show n < z.val.length; omega)).trans ?_
      rw [show bytes (z.slice.val[n]!).val = _ from k6 n hn, hq, bytes_drop, ew, he, List.range_succ, List.filter_append, List.filter_singleton]
      by_cases u : n = j.val
      · simp [u]
      · simp [u, Ne.symm u, xorAll, cutAt, Nat.add_comm]
  rintro ⟨r', y, z⟩ ⟨k1, k2, k3, k4, k5, k6⟩
  dsimp only at k1 k2 k3 k4 k5 k6
  have ly : y.val.length = c.group.profile.t.val := by simpa using congrArg List.length k3
  have tails (j : ℕ) (hj : j ≤ c.group.profile.terms.f.val) : (owned y.val)[j]! = T j := by rw [k3, bang (by simp; omega)]; simp
  simp only [unpair]
  refine spec_bind (numbers_spec _ hp S (Sums.below_n hS) (by omega) y.deref _ (by simpa using l16) (by simp; omega)
    (by simpa [he] using k4)) fun v ⟨lv, hv⟩ => spec_bind (min_spec _ _) fun n hn => ?_
  rw [deref_val, vec_len_val, List.flatMap_congr fun i _ => by rw [List.map_congr_left fun j hj => by rw [tails j (by simp at hj; omega)]]] at hv
  unfold Coordinator.release_loop1
  refine spec_bind (push_loop sent (fun j => entry 2 (ident r.coin) (if c.group.profile.chain then le 1 n.val else []) ++ (bytes v.val ++
      if j ≤ c.group.profile.terms.f.val then (givenTo c.group.profile j).flatMap (fun l => (T l).take (64 * r.positions.val.length)) ++ bytes (z.val[j]!).val
      else [])) _ _ _ ?_ fun it it' o e => by simp [Coordinator.release_loop1.body, e]) fun out ho =>
      spec_bind (View.release_spec _ _ _) fun d hd => (spec_ok _).2 ?_
  · intro j it it' o hj e lo _
    simp only [Coordinator.release_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (released_spec W.out c.group.profile { r' with asked := n } _ _ (by simp at lv ⊢; omega)) fun u ⟨hu, lu⟩ => ?_
    rw [no_parts, deref_val, show ({ r' with asked := n } : coordinator.Run).coin = r.coin by rw [k1]] at hu
    obtain ⟨w, ew, hw⟩ := push_eq o u (by simp at lo; omega)
    rw [ew, bind_tc_ok]
    split <;> rename_i keeper
    · have keeper : j.val ≤ c.group.profile.terms.f.val := keeper
      have lo : o.val.length = j.val := by simpa using lo
      simp only [vget z j (by omega), (last_at hw lo).1, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (give_spec c hp j keeper y.deref each (by omega) (by simp; omega) (by simpa using k4) _ u
        (by simp at lv lu; omega)) fun g hg => (spec_ok _).2 ⟨_, _, rfl, (last_at hw lo).2 _, ?_⟩
      rw [sent, hg, hu, if_pos keeper, deref_val, he, List.flatMap_congr fun l hl => by
        rw [tails l (by have := List.mem_range.1 (List.mem_of_mem_filter hl); omega)]]
      simp
    · exact (spec_ok _).2 ⟨_, _, rfl, hw, by rw [sent, hu, if_neg (show ¬ j.val ≤ _ from keeper)]; rfl⟩
  have hn : n.val = min (board c).schedule.2 r.positions.val.length := hn.trans (by rw [vec_len_val]; rfl)
  rw [deref_val, show r'.d = r.d by rw [k1]] at hd
  subst hT
  refine ⟨out, rfl, ?_, ?_, by simpa only [live_length] using released_fit fit h0 h1 h.fit.schedule.2.2 _ _⟩
  · rw [hv, hn] at ho
    refine ho.trans (List.map_congr_left fun j _ => ?_)
    by_cases u : j ≤ c.group.profile.terms.f.val
    · rw [if_pos u, if_pos u, k6 j (by omega)]; rfl
    · rw [if_neg u, if_neg u]; rfl
  · rw [live_chains k1, k2, hd, hv, hn, steps.2]; rfl

end Refine.FrazilLarge.Desk
