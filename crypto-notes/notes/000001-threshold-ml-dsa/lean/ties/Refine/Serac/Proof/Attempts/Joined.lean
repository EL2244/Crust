import Refine.Serac.Proof.Attempts.Deal
import Refine.Serac.Proof.Attempts.Summed
import Refine.Serac.Proof.Attempts.Terms
import Refine.Serac.Proof.Attempts.Tags
/-! # The turn after Join -/
noncomputable section
namespace Refine.Serac.Proof.Step
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.NunatakCores (Cores block chain lines runs pairs placesIn groupsIn inSlot size keeps deg lists slotF place byPlace)
open Refine.NunatakCores.Proof hiding bind_ok
open Refine.NunatakCores.Prep (Mat times plus minus scaled asQ sixteenth toSlot fromSlot placed weighed lineSums HoldsQ HoldsN HoldPlanes chunk
  rankOf polysAt At Left BitOf nats_get red_get map_res_get mulA)
open nunatak_cores.layout (Origin Fresh Slot)
open Turn Attempts
open Refine.NunatakCores.Prep (fromSlot_length fromSlot_all scattered_map placed_map place_run)
variable {r r' : run.Run} {sh : key.Share} {y : State} {c : nunatak_cores.profile.Profile}

/-- The new blocks of one slot. -/
def dealtIn (c : nunatak_cores.profile.Profile) (n : ℕ) (all : List Fq) (x : Slot × ℕ) : Turn (List Fq) := match x.1.blocks with
  | none => pure all
  | some F => do
    deal F
    let ξ ← F.xi.val.mapM fun w => do residues (← point w)
    need (∀ v ∈ ξ, v.length = n * groupsIn c 1 x.2)
    pure (fromSlot c (block c) x.2 (lineSums c (runs c (block c) x.2) n (groupsIn c 1 x.2) ξ) all)
theorem reads_xi (l : List Wire) : Reads (l.mapM fun w => do residues (← point w)) := Reads.mapM fun w _ => (reads_point w).then reads_residues
theorem mild_dealtIn (c n all x) : Mild (dealtIn c n all x) := by
  unfold dealtIn; split
  · exact mild_pure _
  · exact (mild_deal _).then fun _ => Reads.mild (reads_xi _) fun _ => Reads.mild (reads_need _) fun _ => mild_pure _
theorem dealt_spec (W : Words64) (hc : Cores c) {s n : ℕ} (hs : s < c.slots.val) (x : Slot) (sums : Slice U32) {all all'}
    (hr : pairs x.runs.val[1]! = runs c (block c) s) (hb : x.blocks.isSome → 0 < n) (hn : n ≤ 384) (hm : ∀ F ∈ x.blocks, Makes c s F)
    (ha : HoldsQ sums.val all) (la : all.length = n * block c) (h : dealtIn c n all (x, s) r = some (.ok all', r')) :
    attempts.dealt r c x sums ⦃ a z => a = r' ∧ HoldsQ z.val all' ∧ all'.length = all.length ⦄ := by
  unfold attempts.dealt
  unfold dealtIn at h
  cases e : x.blocks with
  | none => simp only [e] at h; cases pure_some h; exact (spec_ok _).2 ⟨rfl, ha, rfl⟩
  | some F =>
    simp only [e] at h ⊢
    obtain ⟨⟨m1, m2, m3, m4⟩, m5, m6, m7, m8, -⟩ := hm F e
    obtain ⟨_, r1, h1, h⟩ := bind_value h
    obtain ⟨ξ, h2, h⟩ := (reads_xi _).bind h
    obtain ⟨h3, h⟩ := need_bind h
    cases pure_some h
    have d := hc.digits
    have b := hc.block_eq
    refine spec_bind (deal_spec W F h1 ⟨m4, by omega⟩ m7 fun lt => ?_) fun a ea => ?_
    · rw [m8, m3, if_pos]
      by_contra t
      rw [m5, m6, NunatakCores.dealers, if_neg t] at lt
      omega
    subst ea
    refine spec_bind (block_spec' hc) fun k hk => spec_bind (runs_one x) fun v hv => spec_bind (runs_one x) fun v1 hv1 => ?_
    refine spec_bind (summed_spec W c F v1 (side := 1) hc ⟨by omega, hs⟩ ⟨hb (by simp [e]), hn⟩ (hv1 ▸ hr) ⟨m1, m2, m5⟩ (points_of h2 h3)) fun z ⟨z1, z2⟩ => ?_
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have ls := ha.length
    have : n * block c ≤ 384 * 1536 := Nat.mul_le_mul hn (by omega)
    refine spec_bind (scatter_slot W hc hs sums _ k v hk (hv ▸ hr) (by omega) (by rw [deref_val, z2, ls, la, Nat.mul_div_cancel _ (by omega)]))
      fun u hu => (spec_ok _).2 ⟨rfl, ⟨?_, ?_⟩, fromSlot_length ..⟩
    · rw [hu, deref_val]; exact fromSlot_all (P := fun a : U32 => a.val < q) (by decide) ha.1 z1.1
    · rw [hu, deref_val, fromSlot, scattered_map res rfl, ha.2, z1.2]; rfl

theorem planes_nil (m : ℕ) : Planes m m 0 [] [] := ⟨by simp, by simp, by simp⟩
theorem carry_spec {m : ℕ} (wires : Slice Wire) (bits : Slice (alloc.vec.Vec U64)) {v : List (List K)} {u} (hv : HoldPlanes m bits.val v)
    (lv : v.length = wires.val.length) (h : ((wires.val.zip v).forM fun y => giveBits m y.1 y.2) r = some (.ok u, r')) :
    attempts.carry r wires bits ⦃ a z => a = r' ∧ HoldPlanes m z.val (v.map fun _ => []) ⦄ := by
  have lb := hv.length_eq
  unfold attempts.carry attempts.carry_loop
  refine loop_all _ _ _ (fun k x a => x.1 = a ∧ x.2.val.length = bits.val.length ∧ ∀ i (hi : i < x.2.val.length),
    if i < k then x.2.val[i].val = [] else bits.val[i]? = some x.2.val[i]) _ _ _ (by simp; omega) h ⟨rfl, rfl, fun i hi => by simp⟩ ?_ ?_
  · rintro i hi it it' ⟨x, g⟩ _ a' nx ⟨rfl, g1, g2⟩ ea
    have hi' : i.val < wires.val.length := by simp at hi; omega
    dsimp only at g1 g2
    simp only [attempts.carry_loop.body, nx, bind_tc_ok, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    step as ⟨w, ew⟩
    step as ⟨z, back, ez, eb⟩
    have old := g2 i.val (by omega)
    rw [if_neg (by omega), ← ez] at old
    have pl := List.forall₂_iff_get.1 hv |>.2 i.val (by omega) (by omega)
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.1 old).2] at pl
    rw [List.getElem_zip, ← ew] at ea
    rw [give_bits_eq ea z pl.1 pl.2.2.symm, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [eb, g1], fun k hk => ?_⟩
    simp only [eb, Slice.set_val_eq, List.getElem_set] at hk ⊢
    by_cases t : i.val = k
    · simp [t]
    · rw [if_neg t]; exact (if_congr (by omega) rfl rfl).mp (g2 k (by simpa using hk))
  · rintro it it' ⟨x, g⟩ nx ⟨h1, g1, g2⟩
    simp only [attempts.carry_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, List.forall₂_iff_get.2 ⟨by simp; dsimp only at g1; omega, fun i a b => ?_⟩⟩
    have := g2 i a
    rw [if_pos (by simp; dsimp only at g1; omega)] at this
    simp only [List.get_eq_getElem, List.getElem_map, this]
    exact planes_nil m

/-- The step of newBlocks for one slot. -/
def slotIn (c : nunatak_cores.profile.Profile) (y : State) (all : List Fq) (x : Slot × ℕ) : Turn (List Fq) := do
  let all ← dealtIn c (y.carried.count false) all x
  ((lists x.1.carried.val)[1]!.zip y.bits[x.2]!).forM fun y => giveBits (deg c) y.1 y.2
  pure all
theorem mild_slotIn (c y all x) : Mild (slotIn c y all x) := (mild_dealtIn _ _ _ _).then fun _ => (Mild.forM fun _ => mild_giveBits _ _ _).then fun _ => mild_pure _
theorem mild_newBlocks (sh L y) : Mild (newBlocks sh L y) := (Mild.foldlM (fun _ _ => mild_slotIn _ y _ _) _).then fun _ => mild_pure _
theorem slots_loop (W : Words64) (b : attempts.Batch) (sums : zeroize.Zeroizing (alloc.vec.Vec U32)) {new} (hp : Row sh.group.profile) (P : Prepares sh b y)
    (h0 : sums.val.val = List.replicate (y.carried.count false * block sh.group.profile.cores) 0#u32)
    (h : b.layout.slots.val.zipIdx.foldlM (slotIn sh.group.profile.cores y) (List.replicate (y.carried.count false * block sh.group.profile.cores) 0)
      b.run = some (.ok new, r')) : let c := sh.group.profile.cores
    attempts.Batch.joined_loop ⟨0#usize, c.slots⟩ b.run b.layout.slots b.carried c.form c.n c.f c.stages c.nonce_digits c.block_digits c.middle
      c.cell_bits c.masks c.slots c.approvers c.sealed sums ⦃ a v z => a = r' ∧ HoldsQ z.val.val new ∧ new.length = y.carried.count false * block c ∧
      List.Forall₂ (fun a v => HoldPlanes (deg c) a.val.val v) v.val (y.bits.map (·.map fun _ => [])) ⦄ := by
  intro c
  have hL := P.layout.1
  have l1 := hL.slots.1
  have l2 := P.bits.1.length_eq
  have l3 : y.bits.length = b.layout.slots.val.length := by simpa using congrArg List.length P.bits.2
  have sm := Att.Shaped.short hp hL
  have := Att.counts_add y.carried
  unfold attempts.Batch.joined_loop
  refine loop_calm _ _ _ (fun k x t a => x.1 = a ∧ HoldsQ x.2.2.val.val t ∧ t.length = y.carried.count false * block c ∧
    x.2.1.val.length = y.bits.length ∧ ∀ i (hi : i < x.2.1.val.length), HoldPlanes (deg c) x.2.1.val[i].val.val
      (if i < k then y.bits[i]!.map fun _ => [] else y.bits[i]!)) _ _ _ _ (by simpa using l1.symm) h ⟨rfl, ⟨?_, ?_⟩, by simp [c], l2, fun i hi => ?_⟩ ?_ ?_
  · rw [h0]; intro a ha; rw [List.eq_of_mem_replicate ha]; decide
  · rw [h0]; simp [res]
  · rw [if_neg (by omega), getElem!_pos y.bits i (l2 ▸ hi)]
    exact List.forall₂_iff_get.1 P.bits.1 |>.2 i hi (l2 ▸ hi)
  · rintro i _ it it' ⟨a, v, z⟩ t _ x t₁ r₁ e1 e2 en ⟨rfl, g1, g2, g3, g4⟩ ea
    obtain rfl : i.val = _ := by simpa using e1
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e2
    rw [List.getElem_zipIdx, Nat.zero_add] at ea
    have hi : i.val < b.layout.slots.val.length := by simpa using hi
    dsimp only at g1 g3 g4
    obtain ⟨k1, -, k2, k3, -⟩ := hL.slots.2 i.val hi
    obtain ⟨all, r2, ea1, ea⟩ := bind_value ea
    obtain ⟨_, r3, ea2, ea⟩ := bind_value ea
    cases pure_some ea
    simp only [attempts.Batch.joined_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨l, el⟩
    subst el
    refine spec_bind (dealt_spec W hp.cores (hi.trans_eq l1) _ _ k1 k2.1 (by omega) k3 g1 g2 ea1) ?_
    rintro ⟨a, s⟩ ⟨rfl, s1, s2⟩
    step as ⟨l, el⟩
    subst el
    refine spec_bind (Mldsa.read_spec _ 1#usize (by simp)) fun w hw => ?_
    step as ⟨o, back, eo, eb⟩
    have old := g4 i.val (by omega)
    rw [if_neg (by omega), ← eo] at old
    have lw : y.bits[i.val]!.length = w.val.length := by
      have := congrArg (·[i.val]?) P.bits.2
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (l3 ▸ hi), Option.map_some, Option.some.injEq] at this
      rw [getElem!_pos y.bits _ (l3 ▸ hi), this, Att.lists_two, hw]; rfl
    dsimp only at ea2
    rw [Att.lists_two, show (b.layout.slots.val[i.val].carried.val[1]!) = w from hw.symm, ← deref_val w] at ea2
    refine spec_bind (carry_spec w.deref _ old (by rwa [deref_val]) ea2) ?_
    rintro ⟨a', s'⟩ ⟨rfl, s3⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, s1, s2.trans g2, by simp [eb, g3], fun k hk => ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set] at hk ⊢
    by_cases t : i.val = k
    · subst t; simp only [if_true, Nat.lt_succ_self]; exact s3
    · simp only [if_neg t, show k < i.val + 1 ↔ k < i.val by omega]; exact g4 k (by simpa using hk)
  · rintro it it' ⟨a, v, z⟩ en ⟨h1, g1, g2, g3, g4⟩
    simp only [attempts.Batch.joined_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, g1, g2, List.forall₂_iff_get.2 ⟨by simpa using g3, fun i a b => ?_⟩⟩
    have := g4 i a
    rw [if_pos (by simp; dsimp only at g3; omega), getElem!_pos y.bits i (by simpa using b)] at this
    simpa using this
theorem place_blocks (W : Words64) {L : attempts.Layout} {l : List Bool} {p : profile.Profile} (hp : Row p) (hL : Shaped p l L) (n : Usize) (new t : Slice U32)
    (hn : n.val = block p.cores) (ht : t.val.length = l.length * n.val) (hx : new.val.length = l.count false * n.val) :
    nunatak_cores.batch.place core.marker.CopyU32 L.from.deref 1#usize n new t ⦃ x => x.val = placed (origins l) n.val new.val t.val ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  obtain ⟨c1, c2, c3, c4, -⟩ := Att.Shaped.count hp hL
  have sm := Att.Shaped.short hp hL
  have b := hp.cores.block_eq
  have st := hp.stages
  have l0 := Att.Shaped.from_length hp hL _ (List.getElem_mem (show 0 < L.from.val.length by omega))
  have ev := deref_val L.from
  unfold nunatak_cores.batch.place
  rw [if_neg (by decide)]
  simp only [bind_assoc]
  step as ⟨v, hv⟩
  have lv : v.val.length = 1 + stages p := by rw [hv]; simpa only [ev] using l0
  step as ⟨k, hk⟩
  have ek : k.val = stages p := by simp only [hk, vec_len_val, lv]; omega
  have el : L.from.deref.len.val * k.val = l.length := by rw [Slice.len_val, Slice.length, ev, ek, c1, ← c4]
  step as ⟨i1, a1⟩
  refine place_run _ _ _ n k i1 new t _ (by omega) (by omega) (by rw [Att.origins_length]; omega) (by rwa [Att.origins_length]) (fun i hi => ?_) fun x m => ?_
  · obtain ⟨g, g1, g2⟩ := Att.Shaped.from_get hp hL (Att.origins_length l ▸ hi)
    simp only [ev, ek]
    exact ⟨g, g1, g2.symm⟩
  · rw [hx]; exact Nat.mul_le_mul_right _ (Att.new_lt (by omega) m)

end Refine.Serac.Proof.Step
