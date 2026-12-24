import Refine.FrazilLarge.Proof.Sums.Entries
import Refine.SeedEngine.Proof.Wire
import Refine.Mldsa.Proof.Scalar
/-! # The response, and the test of the degree -/
noncomputable section
namespace Refine.FrazilLarge.Sums
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)
open large_engine.base (Planes)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Gauss Finset View

theorem mapM_eq {α β : Type} (f : α → Option β) (d : β) (l : List α) :
    l.mapM f = if ∀ x ∈ l, (f x).isSome then some (l.map fun x => (f x).getD d) else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.mapM_cons, ih]
    simp only [List.forall_mem_cons, List.map_cons]
    by_cases c : ∀ x ∈ l, (f x).isSome
    · rw [if_pos c]
      cases f a
      · simp
      · rw [if_pos ⟨rfl, c⟩]; rfl
    · rw [if_neg c, if_neg fun h => c h.2]; cases f a <;> rfl
/-- The residues of the first k strings, with no values for a string that is malformed. -/
def readAll (n : ℕ) (points : List Bytes) (k : ℕ) : List (List ℕ) := (points.take k).map fun x => (unpackQ n x).getD []
def gridAll (n : ℕ) (points : List Bytes) (planes k : ℕ) : Grid := ⟨planes, n, fun c i => (((readAll n points k).getD c []).getD i 0 : ℕ)⟩
theorem readAll_lt (n : ℕ) (points : List Bytes) (k c i : ℕ) : ((readAll n points k).getD c []).getD i 0 < q := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : ((readAll n points k).getD c [])[i]? with _ | x
  · decide
  · have hx := List.mem_of_getElem? e
    rw [List.getD_eq_getElem?_getD] at hx
    rcases e' : (readAll n points k)[c]? with _ | z <;> rw [e'] at hx
    · cases hx
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e')
      rcases e'' : unpackQ n y with _ | v <;> rw [e''] at hx
      · cases hx
      · exact of_decide_eq_true (Option.filter_eq_some_iff.1 e'').2 x hx
theorem readAll_succ {n : ℕ} {points : List Bytes} {k : ℕ} (h : k < points.length) (c : ℕ) : (readAll n points (k + 1)).getD c [] =
    if c = k then (unpackQ n points[k]).getD [] else (readAll n points k).getD c [] := by
  have l : (readAll n points k).length = k := by simp [readAll]; omega
  rw [readAll, List.take_succ_eq_append_getElem h, List.map_append, ← readAll]
  split
  · rw [List.getD_append_right _ _ _ _ (by omega)]; simp [*]
  · rcases Nat.lt_or_ge c k with u | u
    · rw [List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
/-- The product with the matrix of weights interpolates. -/
theorem times_through (N T y : List (Pt .Q)) (g : Grid) {r i : ℕ} (hr : r < T.length) (h : ∀ k < N.length, y.getD k 0 = (g.val k i : Pt .Q)) :
    (((expand .Q (weightTable N T) N.length).times g).val r i : ZMod q) = coord .Q (through N y (T.getD r 0)) 0 := by
  have e : through N y (T.getD r 0) = ((expand .Q (weightTable N T) N.length).times g).point .Q r i := by
    rw [expand_times, through]
    refine sum_congr rfl fun k hk => ?_
    rw [weightTable_at _ _ hr (mem_range.1 hk), h k (mem_range.1 hk), Grid.point, elem_Q, coords_Q, Nat.mul_one, Nat.add_zero]
  rw [e, Grid.point, elem_Q, coord_Q, coords_Q, Nat.mul_one, Nat.add_zero, ZMod.intCast_mod]
theorem column {n : ℕ} {points : List Bytes} {planes m k b c : ℕ} (hc : c < k) :
    (((readAll n points m).take k).map fun z => ((z.getD b 0 : ℕ) : Pt .Q)).getD c 0 = ((gridAll n points planes m).val c b : ℤ) := by
  simp only [gridAll, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hc, Int.cast_natCast]
  cases (readAll n points m)[c]? <;> simp
theorem valMinAbs_modpm {x : ℕ} (h : x < q) : (x : Fq).valMinAbs = Common.modpm x q := by
  have e9 : (q : ℕ) = 8380417 := rfl
  rw [ZMod.valMinAbs_def_pos, ZMod.val_natCast, Nat.mod_eq_of_lt h]
  unfold Common.modpm
  rw [show (x : ℤ) % (q : ℤ) = x from Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)]
  split_ifs <;> push_cast at * <;> omega
theorem plane_at {n : ℕ} {l : List U32} {f : ℕ → ℤ} (h : Plane .Q n l f) {i : ℕ} (hi : i < n) :
    (l[i]!).val < q ∧ ((l[i]!).val : Fq) = f i := by
  have a := h.reduced i
  have b := h.inside i hi
  rw [see] at b
  rw [lane_of_ne (ρ := .Q) nofun, nats_getD!] at a b
  exact ⟨a, b⟩

variable [W : Fact Words64]
theorem residues_spec (p : Profile) (hp : Seated p) (points : Messages) (count : Usize) (hc : count.val ≤ points.val.length)
    (hc' : count.val ≤ 100) : coordinator.sums.residues p points count ⦃ all good =>
      Holds .Q all (gridAll (bundles p) (owned points.val) count.val count.val) ∧
      (good = true ↔ ∀ x ∈ (owned points.val).take count.val, (unpackQ (bundles p) x).isSome) ⦄ := by
  have hb := hp.bundles_le
  unfold coordinator.sums.residues
  refine spec_bind (Calls.Profile.bundles_spec p hp) fun n hn => ?_
  refine spec_bind (LargeEngine.Calls.Planes.new_spec (ρ := .Q) _ count n (by omega) (by omega)) fun z hz => ?_
  unfold coordinator.sums.residues_loop
  refine index_loop _ (fun k (s : Planes large_engine.base.Q U32 × Bool) => Holds .Q s.1 (gridAll (bundles p) (owned points.val) count.val k) ∧
    (s.2 = true ↔ ∀ x ∈ (owned points.val).take k, (unpackQ (bundles p) x).isSome)) _ _ _ _ (by simp)
    ⟨hz.congr_int rfl hn.symm fun _ _ _ _ => by simp [gridAll, readAll], by simp⟩ ?_ ?_
  · rintro j it it' ⟨a, g⟩ hj e ⟨h1, h2⟩
    dsimp only at h1 h2
    have lt : j.val < (owned points.val).length := by simp [owned]; omega
    simp only [coordinator.sums.residues_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have ev : (owned points.val)[j.val] = bytes v.val := by simp [owned, hv]
    refine spec_bind (Calls.Profile.bundles_spec p hp) fun m hm => spec_bind (take_residues_spec W.out _ m (by omega)) fun r hr => ?_
    rw [deref_val, hm, ← ev] at hr
    rw [List.take_succ_eq_append_getElem lt, List.forall_mem_append, List.forall_mem_singleton, ← h2]
    rcases Take.cases hr with ⟨rfl, e'⟩ | ⟨x, l, rfl, e', hx⟩
    · refine (spec_ok _).2 ⟨_, rfl, h1.congr_int rfl rfl fun c _ i _ => ?_, by simp [e']⟩
      simp only [gridAll, readAll_succ lt, e']
      split
      · rw [List.getD_eq_default (readAll ..) _ (by simp [readAll]; omega)]; rfl
      · rfl
    · have hx : nats x.val = l := hx
      have lx : x.val.length = bundles p := by rw [← Take.unpackQ_length e', ← hx, nats_length]
      have red : ∀ y ∈ x.val, y.val < q := fun y hy => of_decide_eq_true (Option.filter_eq_some_iff.1 e').2 _ (hx ▸ List.mem_map_of_mem hy)
      refine spec_bind (LargeEngine.Calls.Planes.plane_mut_spec _ a _ h1 j hj) ?_
      rintro ⟨s, back⟩ ⟨h3, h4⟩
      have ls : s.val.length = bundles p := h3.length.trans (wordsFor_of_ne (ρ := .Q) nofun _)
      simp only [uncurry_apply_pair]
      have same : s.length = x.deref.length := by simp [ls, lx]
      step as ⟨u, hu⟩
      have pl : Plane .Q (bundles p) u.val fun i => LargeEngine.lane .Q u.val i := by
        rw [hu, deref_val]
        exact plane_self (lx.trans (wordsFor_of_ne (ρ := .Q) nofun _).symm) (reduced_q.2 red) fun i hi => lane_past (by simp [per]; omega)
      refine ⟨_, rfl, (h4 u _ pl).congr_int rfl rfl fun c _ i _ => ?_, by simp [e']⟩
      simp only [setPlane_val, gridAll, readAll_succ lt, e']
      split
      · dsimp only; rw [hu, deref_val, lane_of_ne (ρ := .Q) nofun, hx]; rfl
      · rfl
  · rintro it it' ⟨a, g⟩ e h
    simp only [coordinator.sums.residues_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem slots_loop (t : Terms) (n : Usize) (hn : n.val ≤ 256) : coordinator.sums.response_loop0 ⟨0#usize, n⟩ t (alloc.vec.Vec.new _) ⦃ r =>
    AreElems .Q r.val ((List.range n.val).map (slotAt .Q)) ⦄ := by
  have := usize_big
  unfold coordinator.sums.response_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec Element) => o.val.length = k ∧ AreElems .Q o.val ((List.range k).map (slotAt .Q)))
    _ _ _ _ (by simp) ⟨rfl, .nil⟩ ?_ ?_
  · rintro s it it' o hs e ⟨h1, h2⟩
    simp only [coordinator.sums.response_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Terms.slot_spec (ρ := .Q) _ t s (by omega)) fun a ha => ?_
    refine spec_bind (alloc.vec.Vec.push_spec o a (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simp [ho', h1], ?_⟩
    rw [ho', List.range_succ, List.map_append]
    exact elems_push h2 ha
  · rintro it it' o e ⟨-, h2⟩
    simp only [coordinator.sums.response_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
theorem add_loop (p : Profile) (hp : Seated p) (z : alloc.vec.Vec U32) (hz : Sized 1280 q z.val) (x : Planes large_engine.base.Q U32) (g : Grid)
    (hx : Holds .Q x g) (h1 : g.planes = turnsOf p) (h2 : g.count = bundles p) (F : ℕ → Fq)
    (hF : ∀ i < 1280, F i = (z.val[i]!).val + g.val (i % turnsOf p) (i / turnsOf p)) :
    coordinator.sums.response_loop1 ⟨0#usize, z.len⟩ p.t p.terms p.panels p.digits p.chain p.groups p.absent p.few z 0#u32 x ⦃ r m =>
      r.val.length = 1280 ∧ (∀ i < 1280, (r.val[i]!).val = (F i).val) ∧ (m.val < 2 ^ 21 ↔ ∀ i < 1280, (F i).valMinAbs.natAbs < 2 ^ 21) ⦄ := by
  have ht := hp.turns_le
  have hb := hp.bundles_mul
  have lz := hz.1
  unfold coordinator.sums.response_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × U32) => s.1.val.length = 1280 ∧
    (∀ i < 1280, (s.1.val[i]!).val = if i < k then (F i).val else (z.val[i]!).val) ∧ (s.2.val < 2 ^ 21 ↔ ∀ i < k, (F i).valMinAbs.natAbs < 2 ^ 21))
    _ _ _ _ (by simp) ⟨lz, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, m⟩ hi e ⟨h3, h4, h5⟩
    dsimp only at h3 h4 h5
    have hi : i.val < 1280 := by simpa [lz] using hi
    obtain ⟨n, en, hn⟩ := spec_imp_exists (Calls.Profile.turns_spec p hp)
    simp only [coordinator.sums.response_loop1.body, e, bind_tc_ok, uncurry_apply_pair, en, vget o i (by omega), vput o i (by omega),
      vget (o.set i _) i (by simp; omega)]
    step as ⟨a, ha⟩
    refine spec_bind (LargeEngine.Calls.Planes.plane_spec _ x g hx a (by rw [h1, ha, hn]; exact Nat.mod_lt _ (by omega))) fun s hs => ?_
    step as ⟨b, hb'⟩
    rw [hn] at ha hb'
    have lb : b.val < g.count := by rw [hb', h2, Nat.div_lt_iff_lt_mul (by omega)]; omega
    obtain ⟨lt, ev⟩ := plane_at hs lb
    rw [sget s b (by rw [hs.length, wordsFor_of_ne (ρ := .Q) nofun]; exact lb), bind_tc_ok]
    have old := h4 _ hi
    rw [if_neg (lt_irrefl _)] at old
    have lt' : (o.val[i.val]!).val < q := by rw [old, bang (by omega)]; exact hz.2 _ (List.getElem_mem _)
    refine spec_bind (Refine.Mldsa.add_spec _ _ lt' lt) fun c ⟨c1, c2⟩ => ?_
    have ec : (c.val : Fq) = F i.val := by rw [hF _ hi, ← old, ← ha, ← hb', ← ev]; exact c2
    rw [alloc.vec.Vec.set_val_eq, bang_set _ (by omega), if_pos rfl]
    refine spec_bind (Refine.Mldsa.centre_spec c c1) fun d hd => ?_
    have ed : d.val = (F i.val).valMinAbs := by rw [← ec, valMinAbs_modpm c1]; exact hd
    have small : d.val.natAbs < 2 ^ 32 := by rw [ed]; exact (ZMod.natAbs_valMinAbs_le _).trans_lt (by decide)
    simp only [core.num.I32.unsigned_abs, bind_tc_ok]
    step as ⟨m', hm'⟩
    refine ⟨_, rfl, by simp [h3], fun j hj => ?_, ?_⟩
    · rw [alloc.vec.Vec.set_val_eq, bang_set _ (by omega)]
      split
      · subst j; rw [if_pos (by omega), ← ec, ZMod.val_natCast_of_lt c1]
      · rw [h4 j hj]; exact if_congr (by omega) rfl rfl
    · have := u32_mk_val _ small
      rw [Nat.forall_lt_succ_right, ← h5, ← ed, ← this, hm', core.cmp.impls.OrdU32.max]
      generalize (⟨BitVec.ofNat 32 d.val.natAbs⟩ : U32) = u
      split <;> rename_i c <;> rw [UScalar.lt_equiv] at c <;> dsimp only <;> omega
  · rintro it it' ⟨o, m⟩ e ⟨h3, h4, h5⟩
    simp only [coordinator.sums.response_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [vec_len_val, lz] at h4 h5
    exact (spec_ok _).2 ⟨_, rfl, h3, fun i hi => by rw [h4 i hi, if_pos hi], h5⟩
/-- The points of the first signers. -/
theorem first_nodes (p : Profile) (hp : Seated p) (S : Slice Usize) (hS : ∀ l ∈ S.val, l.val < p.terms.n.val) (s : Slice Usize) {a b : ℕ}
    (hs : s.val = S.val.slice a b) : view.nodes large_engine.base.Q.Insts.Large_engineBaseBaseU32 p s ⦃ r =>
      AreElems .Q r.val ((((nats S.val).drop a).take (b - a)).map (pointAt p.terms .Q)) ⦄ := by
  rw [← nats_drop, ← nats_take, ← List.slice, ← hs]
  exact nodes_spec _ p hp s fun l hl => hS l (List.mem_of_mem_drop (List.mem_of_mem_take (hs ▸ hl)))
@[step] theorem response_spec (p : Profile) (S : Slice Usize) (points : Messages) (e : Slice U32) (hp : Seated p)
    (hS : ∀ l ∈ S.val, l.val < p.terms.n.val) (hl : deg p.terms < S.val.length) (hc : deg p.terms < points.val.length) (he : Sized 1280 q e.val) :
    coordinator.sums.response p S points e ⦃ r =>
      Option.Rel (fun v z => Below q v.val z) r (response p (nats S.val) (owned points.val) (nats e.val)) ⦄ := by
  have := usize_big
  have sz := hp.sizes
  have dl := hp.deg_lt
  have ht := hp.turns_le
  unfold coordinator.sums.response
  refine spec_bind (Terms.degree_spec _ hp.valid) fun d hd => ?_
  step as ⟨n, hn⟩
  rw [hd] at hn
  rw [to_vec core.clone.CloneU32 fun _ => rfl, bind_tc_ok]
  refine spec_bind (residues_spec p hp points n (by omega) (by omega)) ?_
  rintro ⟨all, good⟩ ⟨h1, h2⟩
  rw [response, mapM_eq _ [], ← hn, ← readAll]
  simp only [uncurry_apply_pair]
  split <;> rename_i c
  swap
  · rw [if_neg (mt h2.2 c)]; exact (spec_ok _).2 .none
  rw [if_pos (h2.1 c)]
  refine spec_bind (Calls.Profile.turns_spec p hp) fun t ht' => spec_bind (slots_loop _ t (by omega)) fun v hv => ?_
  step as ⟨s, hs, _⟩
  refine spec_bind (first_nodes p hp S hS s hs) fun u hu => ?_
  rw [List.drop_zero, Nat.sub_zero] at hu
  generalize hN : ((nats S.val).take n.val).map (pointAt p.terms .Q) = N at hu
  have lN : N.length = n.val := by rw [← hN]; simp; omega
  refine spec_bind (LargeEngine.Calls.points.lagrange_spec (ρ := .Q) _ nofun _ _ N _ (by rwa [deref_val]) (by rw [deref_val]; exact hv) (by omega) (by simp; omega))
    fun w hw => ?_
  have lw := weightTable_length N ((List.range t.val).map (slotAt .Q))
  rw [List.length_map, List.length_range, lN] at lw
  have dv : (weightTable N ((List.range t.val).map (slotAt .Q))).length / n.val = t.val := by rw [lw, Nat.mul_div_cancel _ (by omega)]
  refine spec_bind (LargeEngine.Calls.points.expand_spec (ρ := .Q) _ nofun _ n _ (by rw [deref_val]; exact hw) (by omega) (by omega) (lw ▸ Nat.dvd_mul_left ..)
    (by omega)) fun m ⟨hm, _⟩ => spec_bind (Matrix.times_spec _ m _ hm all _ h1 (Nat.mul_one _).symm) fun x hx => ?_
  refine spec_bind (add_loop p hp ⟨e⟩ he x _ hx (by rw [times_planes, expand_rows, dv, coords_Q, Nat.mul_one, ht']) rfl
    (fun i => ((nats e.val).getD i 0 : ℕ) + valueAt p (nats S.val) (readAll (bundles p) (owned points.val) n.val) (i / turnsOf p) (slotAt .Q (i % turnsOf p)))
    fun i _ => ?_) ?_
  · have lt : i % turnsOf p < t.val := ht' ▸ Nat.mod_lt _ (by omega)
    rw [nats_getD!, valueAt, ← hn, hN, ← lN, times_through N _ _ _ (by simpa using lt) fun k hk => lN ▸ column hk,
      List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range, lN]
    rfl
  rintro ⟨z, most⟩ ⟨h3, h4, h5⟩
  simp only [uncurry_apply_pair]
  step as ⟨k, hk⟩
  have hk : k.val = 2 ^ 21 := by rw [hk]; simp [U32.size, U32.numBits]
  have size (y : Vec 5 Fq) : Common.size (Common.centred y) < 2 ^ 21 ↔ ∀ i, (y i).valMinAbs.natAbs < 2 ^ 21 := by
    unfold Common.size Common.centred; rw [Finset.sup_lt_iff (by norm_num)]; simp
  simp only [Option.bind_eq_bind, Option.bind_some, size]
  split <;> rename_i c'
  · have c' : most.val < 2 ^ 21 := hk ▸ c'
    rw [if_pos fun i : Fin (5 * 256) => h5.1 c' i i.2]
    exact (spec_ok _).2 (.some (Frazil.Proof.View.below_get.2 ⟨h3, fun i => h4 i i.2⟩))
  · rw [if_neg fun h => c' (show most.val < k.val from hk ▸ h5.2 fun i hi => h ⟨i, hi⟩)]
    exact (spec_ok _).2 .none
omit W in
theorem same_words (v : alloc.vec.Vec U32) (s : Slice U32) :
    alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.eq Global core.cmp.PartialEqU32 v s ⦃ r => (r = true ↔ v.val = s.val) ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.eq core.cmp.sameList
  split <;> rename_i c
  · rw [core.cmp.listEq_lawful _ fun x y => by simp [core.cmp.impls.PartialEqU32.eq]]; simp
  · simpa using fun e => c (congrArg _ e)
omit W in
/-- The words are the planes of y from a on exactly if the values agree. -/
theorem tail_iff {Self : Type} {x y : Planes Self U32} {g h : Grid} (hx : Holds .Q x g) (hy : Holds .Q y h) {a : ℕ} (hp : a + g.planes = h.planes)
    (hc : g.count = h.count) : x.data.val = y.data.val.drop (a * h.count) ↔ ∀ r < g.planes, ∀ i < h.count, (g.val r i : Fq) = h.val (a + r) i := by
  have w := wordsFor_of_ne (ρ := .Q) nofun
  have at1 (r) (hr : r < g.planes) (i) (hi : i < h.count) : see .Q x.data.val (r * h.count + i) = g.val r i := by
    simpa [per, w, hc, hi] using hx.see hr (i := i) (by simpa [per, w, hc] using hi)
  have at2 (r) (hr : r < g.planes) (i) (hi : i < h.count) : see .Q (y.data.val.drop (a * h.count)) (r * h.count + i) = h.val (a + r) i := by
    simpa [see_drop, per, w, hi, Nat.add_mul, Nat.add_assoc] using hy.see (c := a + r) (by omega) (i := i) (by simpa [per, w] using hi)
  refine ⟨fun e r hr i hi => (at1 r hr i hi).symm.trans (e ▸ at2 r hr i hi), fun e => ?_⟩
  have lx : x.data.val.length = g.planes * h.count := by rw [hx.length, w, hc]
  refine see_ext (ρ := .Q) rfl (by rw [lx, List.length_drop, hy.length, w, ← hp, Nat.add_mul]; omega) hx.reduced (hy.reduced.drop _) fun j hj => ?_
  obtain ⟨r, hr, i, hi, rfl⟩ := split_index (show j < g.planes * h.count by simpa [per, lx] using hj)
  rw [at1 r hr i hi, at2 r hr i hi]; exact e r hr i hi
@[step] theorem fit_spec (p : Profile) (S : Slice Usize) (points : Messages) (hp : Seated p) (hS : ∀ l ∈ S.val, l.val < p.terms.n.val)
    (hl : S.val.length = p.t.val) (hd' : deg p.terms < p.t.val) (hc : p.t.val ≤ points.val.length) :
    coordinator.sums.fit p S points ⦃ r => (r = true ↔ OnDegree p (nats S.val) (owned points.val)) ⦄ := by
  have := usize_big
  have sz := hp.sizes
  have hb := hp.bundles_le
  unfold coordinator.sums.fit
  refine spec_bind (Terms.degree_spec _ hp.valid) fun d hd => ?_
  step as ⟨n, hn⟩
  rw [hd] at hn
  refine spec_bind (residues_spec p hp points p.t hc (by omega)) ?_
  rintro ⟨all, good⟩ ⟨h1, h2⟩
  rw [OnDegree, mapM_eq _ [], ← readAll]
  simp only [uncurry_apply_pair]
  step as ⟨s, hs, _⟩
  refine spec_bind (first_nodes p hp S hS s hs) fun u hu => ?_
  rw [List.drop_zero, Nat.sub_zero] at hu
  generalize hN : ((nats S.val).take n.val).map (pointAt p.terms .Q) = N at hu
  have lN : N.length = n.val := by rw [← hN]; simp; omega
  step as ⟨s', hs', _⟩
  refine spec_bind (first_nodes p hp S hS s' (a := n.val) (b := p.t.val) (by rw [hs', List.slice, List.take_of_length_le (by simp; omega)]))
    fun v hv => ?_
  generalize hT : (((nats S.val).drop n.val).take (p.t.val - n.val)).map (pointAt p.terms .Q) = T at hv
  have lT : T.length = p.t.val - n.val := by rw [← hT]; simp; omega
  refine spec_bind (LargeEngine.Calls.points.lagrange_spec (ρ := .Q) _ nofun _ _ N T (by rwa [deref_val]) (by rwa [deref_val]) (by omega) (by omega)) fun w hw => ?_
  split <;> rename_i c
  swap
  · rw [if_neg (mt h2.2 c)]; simp
  rw [if_pos (h2.1 c)]
  have lw := weightTable_length N T
  rw [lN] at lw
  have dv : (weightTable N T).length / n.val = T.length := by rw [lw, Nat.mul_div_cancel _ (by omega)]
  refine spec_bind (LargeEngine.Calls.points.expand_spec (ρ := .Q) _ nofun _ n _ (by rw [deref_val]; exact hw) (by omega) (by omega) (lw ▸ Nat.dvd_mul_left ..)
    (by omega)) fun m ⟨hm, _⟩ => spec_bind (LargeEngine.Calls.Planes.rows_spec _ all _ h1 0#usize n (show 0 + n.val ≤ p.t.val by omega)) fun y hy => ?_
  refine spec_bind (Matrix.times_spec _ m _ hm y _ hy (Nat.mul_one _).symm) fun x hx => spec_bind (Calls.Profile.bundles_spec p hp) fun b hb' => ?_
  have room : n.val * b.val ≤ p.t.val * bundles p := Nat.mul_le_mul (by omega) hb'.le
  have cap : p.t.val * bundles p ≤ 100 * 1280 := Nat.mul_le_mul (by omega) (by omega)
  have la : all.data.val.length = p.t.val * bundles p := h1.length.trans (congrArg _ (wordsFor_of_ne (ρ := .Q) nofun _))
  step as ⟨k, hk⟩
  step as ⟨a, ha, _⟩
  refine spec_mono (same_words _ _) fun r hr => hr.trans ?_
  have pl : ((expand .Q (weightTable N T) n.val).times ((gridAll (bundles p) (owned points.val) p.t.val p.t.val).rows (0#usize).val n.val)).planes =
      p.t.val - n.val := by rw [times_planes, expand_rows, dv, coords_Q, Nat.mul_one, lT]
  rw [ha, hk, hb']
  refine (tail_iff hx h1 (by rw [pl]; show _ = p.t.val; omega) rfl).trans ?_
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left', pl]
  have value (r) (hr : r < p.t.val - n.val) (i) : (((expand .Q (weightTable N T) n.val).times
      ((gridAll (bundles p) (owned points.val) p.t.val p.t.val).rows (0#usize).val n.val)).val r i : Fq) =
        (gridAll (bundles p) (owned points.val) p.t.val p.t.val).val (n.val + r) i ↔ valueAt p (nats S.val) (readAll (bundles p) (owned points.val) p.t.val) i
          (pointAt p.terms .Q (nats S.val)[n.val + r]!) = ((readAll (bundles p) (owned points.val) p.t.val)[n.val + r]!.getD i 0 : ℕ) := by
    have target : T.getD r 0 = pointAt p.terms .Q (nats S.val)[n.val + r]! := by
      rw [List.getD_eq_getElem _ _ (by omega), bang (by simp; omega)]; simp [← hT]
    have e := times_through N T _ ((gridAll (bundles p) (owned points.val) p.t.val p.t.val).rows (0#usize).val n.val) (r := r) (i := i) (by omega)
      fun k hk => (column (n := bundles p) (points := owned points.val) (planes := p.t.val) (m := p.t.val) (k := n.val) (b := i) (lN ▸ hk)).trans
        (by rw [rows_val]; simp)
    rw [lN] at e
    rw [e, target, valueAt, ← hn, hN, ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt (b := (q : ℕ)) (coord_nonneg _ _) (coord_lt (ρ := .Q) _ _)]
    dsimp only [gridAll]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 (readAll_lt ..)), List.getElem!_eq_getElem?_getD (l := readAll ..),
      List.getD_eq_getElem?_getD (i := n.val + r)]
    rfl
  refine ⟨fun h j hj hj' i hi => ?_, fun h r hr i hi => (value r hr i).2 (h _ (by omega) (by omega) i hi)⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show n.val ≤ j by omega)
  exact (value r (by omega) i).1 (h r (by omega) i hi)

end Refine.FrazilLarge.Sums
