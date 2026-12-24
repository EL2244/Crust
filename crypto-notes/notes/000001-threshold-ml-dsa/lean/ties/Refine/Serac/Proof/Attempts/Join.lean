import Refine.Serac.Proof.Attempts.Carried
import Refine.Serac.Proof.Attempts.Layout
import Refine.Serac.Proof.Attempts.Pass
import Refine.Serac.Proof.Noise
import Refine.Serac.Proof.View.Limits
/-! # Join -/
noncomputable section
namespace Refine.Serac.Proof.Att
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data)
open seed_engine.program (Plan Program Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.SeedEngine.Batch.Build (word vec word_val word_eq word_of_val)
open Refine.NunatakCores (lists keeps runs placesIn groupsIn block deg pairs spread Cores)
open Refine.NunatakCores.Proof (mem_listed listed_length inSlot_length inSlot_nodup mem_inSlot)
open Refine.NunatakCores.Prep (toSlot fromSlot placed originsOf HoldsQ HoldsN HoldPlanes chunk rankOf Void)
open nunatak_cores.layout (Origin Fresh Slot)
open serac.attempts (Layout)
open Refine.Serac.Attempts
open Refine.SeedEngine.Batch (IsWire)
open Refine.NunatakCores.Proof (block_spec')
variable {p : profile.Profile} {l : List Bool} {L : Layout}

theorem rank_of_spec (S : U32) (j : Usize) (hj : j.val < 32) : attempts.rank_of S j ⦃ r => r.map (·.val) = rankOf S.val j.val ⦄ := by
  have pw : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hj
  have := Nat.two_pow_pos j.val
  unfold attempts.rank_of rankOf
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have t : (i &&& 1#u32 = 1#u32) ↔ S.val.testBit j.val = true := by
    rw [UScalar.eq_equiv, UScalar.val_and, hi, show (1#u32).val = 1 from rfl, NunatakCores.Prep.low_bit, Bool.toNat_eq_one]
  split
  · have b := t.1 ‹_›
    step as ⟨a, ha⟩
    have ea : a.val = 2 ^ j.val := by rw [ha, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using pw)
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    rw [if_pos b, Option.map_some, UScalar.cast_val_eq, hd, ← listed_length, UScalar.val_and, hc, ea]
    have e : List.range 32 = List.range j.val ++ j.val :: List.range' (j.val + 1) (31 - j.val) := by
      rw [← List.range'_succ, List.range_eq_range', List.range_eq_range']
      simpa [show j.val + (31 - j.val + 1) = 32 by omega] using (List.range'_append_1 (s := 0) (m := j.val) (n := 31 - j.val + 1)).symm
    have l1 : listed (S.val &&& 2 ^ j.val - 1) = (List.range j.val).filter S.val.testBit := by
      rw [listed, e, List.filter_append, (List.filter_eq_nil_iff (l := _ :: _)).2 fun x hx => by
        simp only [List.mem_cons, List.mem_range'_1] at hx; simp; omega, List.append_nil]
      exact List.filter_congr fun x hx => by simp [List.mem_range.1 hx]
    rw [l1, Nat.mod_eq_of_lt (((List.length_filter_le ..).trans_lt (by simpa using hj)).trans_le (by
      have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; rcases this with h | h <;> simp [h])), listed, e, List.filter_append,
      List.filter_cons, if_pos b, List.idxOf_append_of_notMem (by simp), List.idxOf_cons_self, Nat.add_zero]
  · rw [if_neg (mt t.2 ‹_›)]; exact .ret rfl
def isBlock : pool.Item → Bool
  | .Block _ => true
  | _ => false
/-- The places of the items of one kind. -/
theorem of_kind_spec {β : Type} (held : Slice pool.Held) (places : Slice Usize) (kind : Bool) (g : pool.Item → Option β)
    (hg : ∀ x, (g x).isSome ↔ isBlock x = kind) (hp : ∀ i ∈ places.val, i.val < held.val.length) (hl : places.val.length < 2 ^ 16) :
    attempts.of_kind held places kind ⦃ v => List.Forall₂ (fun i y => ∃ h, held.val[i.val]? = some h ∧ g h.item = some y) v.val
      ((places.val.filterMap fun i => held.val[i.val]?.map (·.item)).filterMap g) ⦄ := by
  unfold attempts.of_kind attempts.of_kind_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => v.val.length ≤ k ∧ List.Forall₂ (fun i y => ∃ h, held.val[i.val]? = some h ∧ g h.item = some y) v.val
    (((places.val.take k).filterMap fun i => held.val[i.val]?.map (·.item)).filterMap g)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' v hk en ⟨h1, h2⟩
    have hk' : k.val < places.val.length := by simpa using hk
    have lt := hp _ (List.getElem_mem hk')
    simp only [attempts.of_kind_loop.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    subst hi
    step as ⟨h, hh⟩
    have e : held.val[places.val[k.val].val]? = some h := by rw [hh]; exact List.getElem?_eq_getElem lt
    refine spec_bind (show _ ⦃ b => b = isBlock h.item ⦄ by cases h.item <;> exact .ret rfl) fun b hb => ?_
    rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.filterMap_append, List.filterMap_append]
    simp only [List.filterMap_cons, e, Option.map_some, List.filterMap_nil]
    split
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((hg h.item).2 (hb ▸ ‹_›))
      step as ⟨i, hi⟩
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, by simp [hv']; omega, by rw [hv', hi, hy]; exact List.rel_append h2 (.cons ⟨h, e, hy⟩ .nil)⟩
    · have : g h.item = none := Option.not_isSome_iff_eq_none.1 (mt (hg _).1 (hb ▸ ‹_›))
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simpa [this] using h2⟩
  · rintro it it' v en ⟨-, h⟩
    simp only [attempts.of_kind_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

/-! ## Carried blocks -/
/-- The lengths of a block. -/
structure Full (p : profile.Profile) (b : attempts.Block) : Prop where
  points : b.points.val.length = block p.cores ∧ Red b.points.val
  bits : b.bits.val.length = kept p + (kept p - 4) / 2 ∧ ∀ v ∈ b.bits.val, v.val.length = deg p.cores * (block p.cores / 64)
/-- The vectors of each slot hold the bits of the blocks G, with room for n blocks. -/
def Copied (p : profile.Profile) (n : ℕ) (G : List attempts.Block) (z : List (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U64)))) : Prop :=
  z.length = slots p ∧ ∀ s (h : s < z.length), z[s].val.val.length = (if 0 < n then keeps p.cores else 0) ∧ ∀ e (g : e < z[s].val.val.length),
    Gathered (deg p.cores) ((n * placesIn p.cores 1 s + 63) / 64) z[s].val.val[e].val fun c => laneBits G e c (block p.cores) (seats p.cores s)
theorem copied_spec (W : Words64) (hp : Row p) (S : Shaped p l L) (y : attempts.Block) (x m : Usize) {G} (hm : m.val = deg p.cores)
    (hx : x.val = G.length) (hn : x.val < l.count true) (hy : Full p y) (bits : Slice _) (hb : Copied p (l.count true) G bits.val) (into : Slice U32)
    (ht : into.val.length = block p.cores) :
    attempts.copied L.slots.deref (.Block y) x m bits into ⦃ z u => Copied p (l.count true) (G ++ [y]) z.val ∧ u.val = y.points.val ⦄ := by
  have bl := block_facts hp; have dg := deg_facts hp; have kp := keeps_facts hp; have := Shaped.short hp S; have := counts_add l
  have lb := hb.1
  unfold attempts.copied attempts.copied_loop
  dsimp only
  refine spec_bind (index_loop _ (fun i (z : Slice _) => z.val.length = slots p ∧ ∀ s (h : s < z.val.length),
    z.val[s].val.val.length = keeps p.cores ∧ ∀ e (g : e < z.val[s].val.val.length), Gathered (deg p.cores) ((l.count true * placesIn p.cores 1 s + 63) / 64)
      z.val[s].val.val[e].val fun c => laneBits (if s < i then G ++ [y] else G) e c (block p.cores) (seats p.cores s))
    (fun z => z.2 = y ∧ Copied p (l.count true) (G ++ [y]) z.1.val) _ _ _ (by simp) ⟨lb, fun s h => ?_⟩ ?_ ?_) ?_
  · simpa [show 0 < l.count true by omega] using hb.2 s h
  · rintro s it it' z hs en ⟨h1, h2⟩
    have hs' : s.val < slots p := by simpa [S.slots.1] using hs
    obtain ⟨ru, co, -⟩ := Shaped.slot S hs'
    obtain ⟨f1, f2⟩ := h2 s.val (by omega)
    have pl := placesIn_le p s.val
    have b1 : (x.val + 1) * placesIn p.cores 1 s.val ≤ l.count true * placesIn p.cores 1 s.val := Nat.mul_le_mul_right _ hn
    have b2 : l.count true * placesIn p.cores 1 s.val ≤ 384 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.succ_mul] at b1
    simp only [attempts.copied_loop.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut]
    step as ⟨u, back, hu, hback⟩
    have ls : s.val < L.slots.deref.val.length := by rw [deref_val, S.slots.1]; exact hs'
    step as ⟨sl, hsl⟩
    obtain rfl : sl = L.slots.val[s.val]! := by rw [hsl, getElem!_pos L.slots.val _ (by simpa using ls)]; simp
    subst hu
    have sp := ru ▸ spread_slot hp hs'
    simp only [lt_irrefl, if_false, ← hm, ← sp] at f2
    refine spec_bind (gathered_spec W _ x m y _ _ _ rfl rfl (G := G) (n := block p.cores) (a := (l.count true * placesIn p.cores 1 s.val + 63) / 64)
      (by omega) ⟨bl.2.1, bl.2.2.2⟩ (by omega) (ru ▸ hp.cores.within (sized_block _) hs') (f1.trans (kp.1.trans hy.bits.1.symm))
      (fun u hu => by rw [hy.bits.2 u hu, hm, Nat.mul_div_assoc _ bl.2.1]) (by rw [co, hx, sp]; rfl) (fun _ => by rw [co, sp, ← placesIn_eq]; omega) f2)
      fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨_, rfl, by simp [hback, h1], fun t ht => ?_⟩
    simp only [hback, Slice.set_val_eq, List.getElem_set]
    split
    · rename_i e
      subst e
      rw [if_pos (Nat.lt_add_one _), ← hm, ← sp]
      exact ⟨r1.trans f1, r2⟩
    · have := h2 t (by simpa [hback] using ht)
      rwa [if_congr (show t < s.val ↔ t < s.val + 1 by omega) rfl rfl] at this
  · rintro it it' z en ⟨h1, h2⟩
    simp only [attempts.copied_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, h1, fun s h => ?_⟩
    have := h2 s h
    dsimp only at h
    rw [if_pos (show s < L.slots.deref.len.val by simp [S.slots.1]; omega)] at this
    rwa [if_pos (show 0 < l.count true by omega)]
  · rintro ⟨z, y'⟩ ⟨e, hz⟩
    obtain rfl : y = y' := e.symm
    have : into.length = y.points.deref.length := by simp [ht, hy.points.1]
    simp only [Std.uncurry_apply_pair]
    step as ⟨u, hu⟩
    exact ⟨hz, by simp [hu]⟩
/-- The words of ξ' at Join, for one block. -/
def atStart (n : ℕ) (B : List attempts.Block) : Origin → List U32
  | .New _ => List.replicate n 0#u32
  | .Carried x _ => (B.map (·.points.val))[x.val]!
theorem taken_spec (W : Words64) (hp : Row p) (S : Shaped p l L) (P : Plan) (held : Slice pool.Held) (at' : Slice Usize) (m : Usize)
    (hm : m.val = deg p.cores) {B : List attempts.Block} (hB : List.Forall₂ (fun i y => ∃ h, held.val[i.val]? = some h ∧ h.item = .Block y) at'.val B)
    (hn : B.length = l.count true) (hf : ∀ y ∈ B, Full p y)
    (hw : ∀ x ∈ L.slots.val.zipIdx, ∀ w ∈ (lists x.1.carried.val)[1]!, IsWire P w.val .Bit (l.count true * placesIn p.cores 1 x.2)) :
    attempts.taken p.cores L P held at' m ⦃ core bits => core.val.val = (origins l).flatMap (atStart (block p.cores) B) ∧
      Copied p (l.count true) B bits.val ⦄ := by
  have bl := block_facts hp; have dg := deg_facts hp; have sm := Shaped.short hp S; have ca := counts_add l; have C := core_val; have z := hp.fields
  obtain ⟨lf, -, n128, ln, -⟩ := Shaped.count hp S
  have σ : stages p = p.cores.stages.val := rfl
  have lc : L.from.len.val = l.length / stages p := by simpa using lf
  have ls := S.slots.1
  unfold attempts.taken
  step with block_spec' hp.cores as ⟨n, hn'⟩
  step as ⟨i, hi⟩
  refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl i) fun v hv => ?_
  step as ⟨core, hcore⟩
  have e0 : core.val.val = List.replicate (l.length * n.val) 0#u32 := by
    rw [hcore, hv, hi, lc, C, hn', ← bl.1, ← Nat.mul_assoc, ← ln]
  refine spec_bind (show _ ⦃ z => Copied p (l.count true) [] z.val ⦄ from ?_) fun bits hbits => ?_
  · unfold attempts.taken_loop0
    refine index_loop _ (fun k (z : alloc.vec.Vec _) => z.val.length = k ∧ ∀ s (h : s < z.val.length), z.val[s].val.val.length =
      (if 0 < l.count true then keeps p.cores else 0) ∧ ∀ u ∈ z.val[s].val.val,
        u.val = List.replicate (m.val * ((l.count true * placesIn p.cores 1 s + 63) / 64)) 0#u64) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro s it it' z hs en ⟨h1, h2⟩
      have hs' : s.val < L.slots.val.length := by simpa using hs
      have b2 : l.count true * placesIn p.cores 1 s.val ≤ 384 * 1536 := Nat.mul_le_mul (by omega) ((placesIn_le p _).trans bl.2.2.2)
      simp only [attempts.taken_loop0.body, en, bind_tc_ok]
      refine spec_bind (read_vec _ _ hs') fun sl hsl => spec_bind (read_two _ _ (by simp)) fun u hu => ?_
      have lu := (Shaped.slot S (ls ▸ hs')).2.2.2.2.1
      have wu := hw (sl, s.val) (by rw [hsl, bang _ hs']; exact List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hs'))
      rw [lists_two] at wu
      rw [← hsl] at lu
      step with room_spec W P u.deref m (l.count true * placesIn p.cores 1 s.val) (by omega) (by omega) (by rw [deref_val, hu]; exact wu) as ⟨r, r1, r2⟩
      step as ⟨z', hz'⟩
      refine ⟨_, rfl, by simp [hz', h1], fun t ht => ?_⟩
      simp only [hz', List.getElem_append]
      split
      · exact h2 t _
      · obtain rfl : t = s.val := by simp [hz'] at ht; omega
        simp only [List.getElem_singleton]
        exact ⟨by rw [r1, ← lu, deref_val, hu]; rfl, r2⟩
    · rintro it it' z en ⟨h1, h2⟩
      simp only [attempts.taken_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [ls] using h1, fun s h => ⟨(h2 s h).1, fun e g => by
        rw [(h2 s h).2 _ (List.getElem_mem g), hm]; exact Gathered.zero _ _ _ fun _ => rfl⟩⟩
  have : L.from.len.val * p.cores.stages.val = l.length := by rw [lc, ← σ, ← ln]
  step as ⟨top, htop⟩
  have each : ∀ o ∈ origins l, (atStart n.val B o).length = n.val := fun o ho => by
    cases o with
    | New x => simp [atStart]
    | Carried x a =>
      have := carried_lt (by omega) ho
      rw [atStart, bang _ (by simp; omega), List.getElem_map, (hf _ (List.getElem_mem _)).points.1, hn']
  rw [← hn']
  unfold attempts.taken_loop1
  refine index_loop _ (fun i (s : alloc.vec.Vec _ × zeroize.Zeroizing (alloc.vec.Vec U32)) => Copied p (l.count true) (B.take ((l.take i).count true)) s.1.val ∧
    s.2.val.val = ((origins l).take i).flatMap (atStart n.val B) ++ List.replicate ((l.length - i) * n.val) 0#u32) _ _ _ _ (by simp)
    ⟨by simpa using hbits, by simpa using e0⟩ ?_ ?_
  · rintro i it it' ⟨bits, core⟩ hi en ⟨h1, h2⟩
    have hi' : i.val < l.length := by omega
    obtain ⟨g1, g2, g3⟩ := Shaped.from_get hp S hi'
    have ct := count_take_lt hi'
    have lo : i.val < (origins l).length := by rwa [origins_length]
    have lt : (((origins l).take i.val).flatMap (atStart n.val B)).length = i.val * n.val := by
      rw [blocks_length _ _ fun o ho => each o (List.mem_of_mem_take ho), List.length_take, min_eq_left lo.le]
    have rest : List.replicate ((l.length - i.val) * n.val) 0#u32 = List.replicate n.val 0#u32 ++ List.replicate ((l.length - (i.val + 1)) * n.val) 0#u32 := by
      rw [← List.replicate_add, show l.length - i.val = l.length - (i.val + 1) + 1 by omega, Nat.succ_mul, Nat.add_comm]
    rw [count_succ hi', List.take_add_one (l := origins l), List.getElem?_eq_getElem lo, ← bang _ lo, Option.toList_some, List.flatMap_append,
      List.flatMap_singleton]
    rw [rest] at h2
    dsimp only at h1 h2
    simp only [attempts.taken_loop1.body, en, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨a, ha⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    obtain rfl : a = L.from.val[i.val / stages p] := by simp only [ha, e1]
    refine spec_bind (read_vec _ _ (by rw [e3, e2]; exact g2)) fun o ho => ?_
    rw [e3, e2, ← σ, g3] at ho
    rw [← ho]
    rw [origins_get hi'] at ho
    subst ho
    cases c : l[i.val]
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simpa [atStart] using h2⟩
    · rw [c] at ct
      have wv : (word ((l.take i.val).count true)).val = _ := word_val (by omega)
      generalize word ((l.take i.val).count true) = x at wv
      rw [← wv] at ct h1 ⊢
      have lx : x.val < at'.val.length := by rw [hB.length_eq]; omega
      obtain ⟨h, e4, e5⟩ := List.forall₂_iff_get.1 hB |>.2 x.val lx (by omega)
      obtain ⟨lh, e4⟩ := List.getElem?_eq_some_iff.1 e4
      simp only [List.get_eq_getElem] at lh e4 e5
      simp only [if_true, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
      step as ⟨i5, e6⟩
      subst e6
      step as ⟨h', e7⟩
      rw [e7, e4, e5]
      have b1 : (i.val + 1) * n.val ≤ 384 * 1536 := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.succ_mul] at b1
      step as ⟨i6, e8⟩
      step as ⟨i7, e9⟩
      have : i7.val * n.val = i.val * n.val + n.val := by rw [e9, Nat.succ_mul]
      step as ⟨i8, e10⟩
      have : i8.val ≤ core.val.val.length := by rw [h2]; simp [lt]; omega
      step as ⟨s, back, s1, s2, s3⟩
      have fy := hf _ (List.getElem_mem (show x.val < B.length by omega))
      step with copied_spec W hp S B[x.val] x m hm (G := B.take x.val) (by simp; omega) ct fy bits.slice h1 s (by rw [← hn', ← Slice.length, s2]; omega)
        as ⟨z, u, hz, hu⟩
      refine ⟨_, rfl, by rwa [List.take_add_one, List.getElem?_eq_getElem (by omega)], ?_⟩
      have lp : B[x.val].points.val.length = n.val := fy.points.1.trans hn'.symm
      dsimp only
      rw [s3, hu, show (core.val.setSlice! i6.val B[x.val].points.val).val = core.val.val.setSlice! i6.val B[x.val].points.val by
        simp [alloc.vec.Vec.setSlice!]; rfl, h2, atStart, bang _ (by simp; omega), List.getElem_map, e8, ← lt]
      generalize ((origins l).take i.val).flatMap (atStart n.val B) = A
      rw [List.setSlice!, min_eq_left (by simp [lp]), List.take_length, List.take_left', lp, ← List.append_assoc A, List.drop_left' (by simp)]
      rfl
  · rintro it it' ⟨bits, core⟩ en ⟨h1, h2⟩
    simp only [attempts.taken_loop1.body, en, bind_tc_ok]
    rw [show top.val = l.length by omega] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le (origins_length l).le] using h2, by simpa [← hn] using h1⟩

/-! ## Noise -/
section
variable [X : serac.Ext]
theorem seed_spec (sh : key.Share) (limits) (fresh : Array U8 48#usize) (rid : Array U8 64#usize) (k : Usize) : attempts.seed sh limits fresh rid k ⦃ r =>
    bytes r.val = noiseSeed sh (bytes fresh.val) (bytes rid.val) k.val ⦄ := by
  unfold attempts.seed noiseSeed sealedKid
  simp only [lift, bind_tc_ok]
  split
  · refine spec_bind (show rule.NOISE ⦃ _ => True ⦄ by unfold rule.NOISE; step*) fun i _ => ?_
    step with holds_spec as ⟨b, hb⟩
    rw [if_pos hb]
    unfold sealed.Share.seed
    simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
    refine spec_bind (prf_spec sh.own "serac/seed" _ (by constructor <;> decide +kernel)) fun st G => ?_
    step with squeeze_array st _ G as ⟨_, y, hy, _⟩
    rw [hy, ← NunatakCores.Prep.byte_low k, ← NunatakCores.Prep.byte_low sh.me]
    simp [Refine.SeedEngine.joined, Rust.parts]
  refine spec_bind (show rule.NOISE ⦃ _ => True ⦄ by unfold rule.NOISE; step*) fun i _ => ?_
  step with holds_spec as ⟨b, hb⟩
  rw [if_pos hb]
  refine spec_bind (Pₘ := fun d : Slice U8 => d.val = sh.own.val) (by simp [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]) fun s hs => ?_
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, ← NunatakCores.Prep.byte_low k, ← NunatakCores.Prep.byte_low sh.me]
  simp [Refine.SeedEngine.joined, Rust.parts, hs]
theorem noises_spec (W : Words64) (hp : Row p) (sh : key.Share) (x : noise.Noise) (hx : IsNoise x p) (limits) (fresh : Array U8 48#usize)
    (rid : Array U8 64#usize) (held : Slice pool.Held) (at' : Slice Usize) (count : Usize) {all shares : List (List ℕ)}
    (ha : List.Forall₂ (fun i y => ∃ h, held.val[i.val]? = some h ∧ ∃ z g, h.item = .Nonce z g ∧ nats z.share.val = y) at'.val all)
    (hs : shares = all.take count.val) (hc : shares.length = count.val) (h128 : count.val ≤ 128) (hv : ∀ a ∈ shares, a.length = 1280 ∧ ∀ x ∈ a, x < 2 ^ 17) :
    attempts.noises sh x limits fresh rid held at' count ⦃ y low =>
      let seeds := shares.mapIdx fun a _ => noiseSeed sh (bytes fresh.val) (bytes rid.val) a
      HoldsN y.val.val (List.zipWith (noiseY (chains x)) seeds shares).flatten ∧ HoldsN low.val.val (seeds.flatMap (noiseLow (chains x))) ⦄ := by
  have C := core_val; have N := nonce_val
  generalize e : (shares.mapIdx fun a _ => noiseSeed sh (bytes fresh.val) (bytes rid.val) a) = seeds
  have ls : seeds.length = count.val := by simp [← e, hc]
  have la : count.val ≤ all.length := by rw [hs, List.length_take] at hc; omega
  unfold attempts.noises attempts.noises_loop
  step as ⟨i, hi⟩
  step as ⟨y, hy⟩
  step as ⟨i1, hi1⟩
  step as ⟨low, hlow⟩
  refine index_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec U32) × zeroize.Zeroizing (alloc.vec.Vec U32)) =>
    (s.1.val.val.length = k * 1280 ∧ s.2.val.val.length = k * 1536) ∧ HoldsN s.1.val.val ((List.zipWith (noiseY (chains x)) seeds shares).take k).flatten ∧
      HoldsN s.2.val.val ((seeds.take k).flatMap (noiseLow (chains x)))) _ _ _ _ (by simp) (by simp [hy, hlow, HoldsN, Red, nats]) ?_ ?_
  · rintro k it it' ⟨y, low⟩ hk en ⟨⟨l1, l2⟩, h1, h2⟩
    dsimp only at l1 l2 h1 h2
    have lk : k.val < at'.val.length := by rw [ha.length_eq]; omega
    obtain ⟨h, e4, z, g, e5, e6⟩ := List.forall₂_iff_get.1 ha |>.2 k.val lk (by omega)
    obtain ⟨lh, e4⟩ := List.getElem?_eq_some_iff.1 e4
    simp only [List.get_eq_getElem] at lh e4 e6
    have es : shares[k.val] = nats z.share.val := by simp only [hs, List.getElem_take, e6]
    obtain ⟨v1, v2⟩ := hv _ (List.getElem_mem (show k.val < shares.length by omega))
    rw [es] at v1 v2
    simp only [attempts.noises_loop.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with seed_spec sh limits fresh rid k as ⟨seed, hseed⟩
    step as ⟨j, hj⟩
    subst hj
    step as ⟨h', e7⟩
    rw [e7, e4, e5]
    simp only [attempts.noised]
    step with noise_draw_spec W x seed z.share.deref y.val low.val hp hx (by rw [deref_val, ← nats_length, v1]) (fun v m =>
      v2 _ (List.mem_map_of_mem (deref_val z.share ▸ m))) (by omega) (by omega) as ⟨y', low', g1, g2⟩
    step with NunatakCores.Prep.wipe_u8 seed
    have sk : seeds[k.val] = bytes seed.val := by simp only [← e, List.getElem_mapIdx, hseed]
    have red {a b : List U32} {d : List ℕ} {α : Type} {t : List α} {g : α → Fq} (u : HoldsN a d) (w : nats b = nats a ++ t.map fun c => (g c).val) :
        HoldsN b (d ++ t.map fun c => (g c).val) := ⟨fun c hc => by
      have m : c.val ∈ nats b := List.mem_map_of_mem hc
      rw [w] at m
      rcases List.mem_append.1 m with m | m <;> obtain ⟨c', m', e⟩ := List.mem_map.1 m <;> rw [← e]
      exacts [u.1 c' m', ZMod.val_lt _], by rw [w, u.2]⟩
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [← nats_length, g1, List.length_append, nats_length, l1, noiseY, List.length_map, List.length_range]; omega
    · rw [← nats_length, g2, List.length_append, nats_length, l2, noiseLow, List.length_map, List.length_range]; omega
    · rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_zipWith, sk, es, List.flatten_append]
      rw [Option.toList_some, List.flatten_singleton]
      exact red h1 (deref_val z.share ▸ g1)
    · rw [List.take_add_one, List.getElem?_eq_getElem (by omega), sk, List.flatMap_append]
      rw [Option.toList_some, List.flatMap_singleton]
      exact red h2 g2
  · rintro it it' ⟨y, low⟩ en ⟨-, h1, h2⟩
    simp only [attempts.noises_loop.body, en, bind_tc_ok]
    rw [List.take_of_length_le (by simp; omega)] at h1
    rw [List.take_of_length_le ls.le] at h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩

/-! ## The claim -/
omit X in
theorem full_of {x : attempts.Block} {y : Block} (hp : Row p) (h : IsBlock (deg p.cores) x y) (w : Whole p y) : Full p x ∧
      ∀ e < keeps p.cores, y.bits[e]! = lanesOf (deg p.cores) (deg p.cores) (block p.cores) (x.bits.val[e]!).val := by
  obtain ⟨-, -, ⟨q1, q2⟩, q3⟩ := h
  have bl := block_facts hp
  have lb := q3.length_eq
  have one (e) (a : e < x.bits.val.length) := List.forall₂_iff_get.1 q3 |>.2 e a (lb ▸ a)
  simp only [List.get_eq_getElem] at one
  refine ⟨⟨⟨by rw [← w.1, ← q2, List.length_map], q1⟩, lb.trans (w.2.1.trans (keeps_facts hp).1), fun v hv => ?_⟩, fun e he => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hv
    rw [(one e he).1, w.2.2 _ (List.getElem_mem _)]; congr 1; omega
  · have a : e < x.bits.val.length := by rw [lb, w.2.1]; exact he
    have := (one e a).2.2
    rw [w.2.2 _ (List.getElem_mem _)] at this
    rw [bang _ a, bang _ (lb ▸ a)]; exact this
omit X in
theorem flat_congr {α β γ : Type} {R : α → β → Prop} {a : List α} {d : List β} (h : List.Forall₂ R a d) {f : α → List γ} {g : β → List γ}
    (e : ∀ x ∈ a, ∀ y ∈ d, R x y → f x = g y) : a.flatMap f = d.flatMap g := by
  induction h with
  | nil => rfl
  | cons r _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons, e _ (by simp) _ (by simp) r, ih fun x hx y hy => e x (by simp [hx]) y (by simp [hy])]
theorem starts : Attempts.Starts := fun W sh k noise limits salt q S τ names held places fresh blocks l => by
  intro F hk hx hs hp hl hB hW hn hS hv e
  have row := F.group.row
  have z := row.sizes; have := F.me
  have lay := laysOut W _ _ S q.preparers τ names l row hk hs e
  dsimp only
  cases l with
  | Err x =>
    unfold attempts.Batch.start
    step with small_spec k.terms hk as ⟨sm, hsm⟩
    step with rank_of_spec S sh.me (by omega) as ⟨rank, hrank⟩
    step with lay as ⟨r, hr, _⟩
    simp [hr, core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok LP =>
  obtain ⟨L, P⟩ := LP
  intro hw a ea
  have serves : NunatakCores.Serves k.terms sh.group.profile.cores ∧ L.signers = S := by
    unfold program at e
    split at e
    · rename_i g
      obtain ⟨_, -, e⟩ := NunatakCores.Proof.bind_ok e
      obtain ⟨⟨L', _⟩, b, e⟩ := NunatakCores.Proof.bind_ok e
      obtain ⟨o, -, e⟩ := NunatakCores.Proof.bind_ok e
      cases o <;> cases Result.ok_injective e
      iterate 6 obtain ⟨_, _, -, b⟩ := NunatakCores.Proof.run_bind_ok b
      exact ⟨g.2.2.2.1, by rw [← (NunatakCores.Proof.Lay.pure_ok b).1]⟩
    · cases Result.ok_injective e
  unfold attempts.Batch.start
  step with small_spec k.terms hk as ⟨sm, hsm⟩
  have hm : sm.m.val = deg sh.group.profile.cores := by rw [hsm.2.1, degreeOf, serves.1.1, serves.1.2.2]; rfl
  step with rank_of_spec S sh.me (by omega) as ⟨rank, hrank⟩
  step with lay as ⟨r, hr, shape⟩
  replace shape := shape _ hr
  obtain ⟨ll, -⟩ := carries_at hs
  generalize carries (lists names.val) = l at *
  have k1 := of_kind_spec held places true (fun | .Block x => some x | _ => none) (fun x => by cases x <;> simp [isBlock]) hp hl
  have k2 := of_kind_spec held places false (fun | .Nonce x _ => some (nats x.share.val) | _ => none) (fun x => by cases x <;> simp [isBlock]) hp hl
  generalize (places.val.filterMap fun i => held.val[i.val]?.map (·.item)) = all at *
  simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
  step with k1 as ⟨v, hv'⟩
  have full := fun x y (h : IsBlock _ x y) (m : y ∈ blocks) => full_of row h (hW y m)
  have fB : ∀ x ∈ blocksIn all, Full sh.group.profile x := fun x m => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact (full _ _ (List.forall₂_iff_get.1 hB |>.2 i hi (hB.length_eq ▸ hi)) (List.getElem_mem _)).1
  step with taken_spec W row shape P held v.deref sm.m hm (B := blocksIn all) (by
    rw [deref_val]; exact hv'.imp fun _ _ ⟨h, a, b⟩ => ⟨h, a, by cases c : h.item <;> simp_all⟩) (hB.length_eq.trans hn) fB (hn ▸ hw) as ⟨pts, bits, h1, h2⟩
  simp only [lift, bind_tc_ok]
  rw [show (Std.Array.empty U8).to_slice = nothing from Slice.ext _ _ rfl, ea, bind_tc_ok]
  cases a with
  | Err x => simp [core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok a =>
  obtain ⟨run, out⟩ := a
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  have fl := flag_val rank.isSome
  have := hs.1
  have nl : names.len.val = names.val.length := by simp
  have : (UScalar.cast_fromBool .Usize rank.isSome).val * names.len.val ≤ 128 := by rw [fl]; split <;> omega
  step as ⟨each, heach⟩
  have he : each.val = if S.val.testBit sh.me.val then names.val.length else 0 := by
    rw [heach, fl, ← Option.isSome_map (f := (·.val)), hrank, rankOf]; split <;> simp
  step with k2 as ⟨u, hu⟩
  simp only [seed_engine.run.Run.impl.rid, bind_tc_ok]
  step with noises_spec W row sh noise hx limits fresh run.rid held u.deref each (all := sharesIn all) (by
    rw [deref_val]; exact hu.imp fun _ _ ⟨h, a, b⟩ => ⟨h, a, by cases c : h.item <;> simp_all⟩) (by
      rw [he]; split
      · rw [← hS ‹_›, if_pos ‹_›, List.take_length]
      · rfl) (by rw [he]; split <;> simp_all) (by rw [he]; split <;> omega) hv as ⟨y, low, g1, g2⟩
  have bl := block_facts row
  have pos := row.stages.1
  have each' : ∀ o ∈ origins l, (HoldsQ (atStart (block sh.group.profile.cores) (blocksIn all) o) (match o with
      | .New _ => List.replicate (block sh.group.profile.cores) 0
      | .Carried x _ => (blocks.map (·.points))[x.val]!)) ∧ (atStart (block sh.group.profile.cores) (blocksIn all) o).length = block sh.group.profile.cores := by
    rintro (x | ⟨x, a⟩) ho
    · exact ⟨⟨fun a ha => by rw [List.eq_of_mem_replicate ha]; decide, by simp [atStart, res]⟩, by simp [atStart]⟩
    · have lt := carried_lt (by have := Shaped.short row shape; omega) ho
      have lb := hB.length_eq
      simp only [atStart]
      rw [bang _ (by simp; omega), bang _ (by simp; omega), List.getElem_map, List.getElem_map]
      exact ⟨(List.forall₂_iff_get.1 hB |>.2 _ (by omega) (by omega)).2.2.1, (fB _ (List.getElem_mem _)).points.1⟩
  have hq : HoldsQ pts.val.val (atJoin sh (chains noise) (bytes fresh.val) (bytes run.rid.val) l blocks []).core := by
    rw [h1]
    refine ⟨fun x hx => ?_, by rw [List.map_flatMap]; exact List.flatMap_congr fun o ho => (each' o ho).1.2⟩
    obtain ⟨o, ho, hx⟩ := List.mem_flatMap.1 hx
    exact (each' o ho).1.1 x hx
  refine ⟨⟨shape, hrank.trans (by rw [serves.2])⟩, ⟨hq, ?_⟩, ⟨List.forall₂_of_length_eq_of_get (by simpa [atJoin] using h2.1) fun s a b => ?_, ?_⟩, g1, g2⟩
  · show (atJoin sh (chains noise) (bytes fresh.val) (bytes run.rid.val) l blocks []).core.length = l.length / _ * 1536
    rw [← hq.2, List.length_map, h1, blocks_length _ _ fun o ho => (each' o ho).2, origins_length, ← bl.1, ← Nat.mul_assoc, ← (Shaped.count row shape).2.2.2.1]
  · obtain ⟨f1, f2⟩ := h2.2 s a
    have hc : (if blocks = [] then 0 else keeps sh.group.profile.cores) = if 0 < l.count true then keeps sh.group.profile.cores else 0 := by
      rw [← hn]; cases blocks <;> simp
    simp only [List.get_eq_getElem, atJoin, List.getElem_map, List.getElem_range, hc]
    refine List.forall₂_of_length_eq_of_get (by simpa using f1) fun e a' b' => ?_
    have ke : e < keeps sh.group.profile.cores := by rw [f1] at a'; split at a' <;> omega
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    rw [← flat_congr hB (f := fun y => toSlot _ _ s (lanesOf _ _ _ (y.bits.val[e]!).val)) fun x _ y m r => by rw [(full x y r m).2 e ke]]
    exact (Gathered.planes ⟨bl.2.1, by omega⟩ (by rw [hB.length_eq, hn]; exact f2 e a')).2
  · refine List.ext_getElem (by simp [atJoin, shape.slots.1]) fun s a b => ?_
    have a' : s < L.slots.val.length := by simpa using b
    simp only [atJoin, List.getElem_map, List.length_map, List.length_range]
    rw [(shape.slots.2 s a').2.2.2.2.1, ← hn]; cases blocks <;> simp
end

end Refine.Serac.Proof.Att
