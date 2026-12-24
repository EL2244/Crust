import Refine.GlazeLevers.Proof.Desk.Hub
/-! # The coordinator closes a round and sends its replies -/
noncomputable section
namespace Refine.GlazeLevers.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec cshake fp text strs two)
open glaze_proof.field (Fp)
open glaze_lasting (error.Abort)
open _root_.Refine.MoulinUnaided (Word)
open MoulinUnaided.Wire hiding Abort Holds due le
open GlazeLasting (Alike ChanIs chan_absorb outcome need due)
open GlazeLasting.Desk (check_eq' owned_get text_length)
open GlazeLasting.Pool (alike_either alike_err alike_ok check_need engine_err ex_bind rel_some word_at)
open GlazeSamples (Beside.Laws frame spanned)
open GlazeSamples.Desk (rows Square)
open GlazeJoined.Coord (owned_length)
open GlazeLevers.Pool (Ask RequestIs Stage stageOf stage_eq twos_at two_at set_at' rel_set)
set_option linter.unusedSectionVars false

theorem ranks_short (v : List ℕ) (s bits : ℕ) (hv : v.length ≤ 2 ^ 20) (hb : bits ≤ 64) : (byRank v s bits).length = s ∧ ∀ y ∈ byRank v s bits, y.length ≤ 2 ^ 30 := by
  refine ⟨by simp [byRank], fun y hy => ?_⟩
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy
  have a : (ranked (v.length / 256) s r).length ≤ v.length / 256 := (List.length_filter_le ..).trans (by simp)
  have b := List.sum_le_card_nsmul ((ranked (v.length / 256) s r).map fun e => ((v.drop (256 * e)).take 256).length) 256 (List.forall_mem_map.2 fun _ _ => List.length_take_le ..)
  simp only [List.length_map, smul_eq_mul] at b
  have c := Nat.mul_le_mul (show ((ranked (v.length / 256) s r).map fun e => ((v.drop (256 * e)).take 256).length).sum ≤ 2 ^ 20 by omega) hb
  simp only [pack, List.length_ofFn, List.length_flatMap]; omega
theorem erased (row : List Bytes) (j : ℕ) : (row.eraseIdx j).flatMap frame = ((List.range row.length).erase j).flatMap fun l => frame row[l]! := by
  rw [show row.eraseIdx j = ((List.range row.length).erase j).map (row[·]!) from ?_, List.flatMap_map]
  rw [List.erase_range, List.eraseIdx_eq_take_drop_succ, List.map_append]
  congr 1 <;> refine List.ext_getElem (by simp [min_comm]) fun i a _ => ?_ <;> simp at a
  · simp [a.2]
  · simp [show j + 1 + i < row.length by omega]
theorem framed_short {n} {B : List (List Bytes)} (h : Square n B) (few : n ≤ 32) (j : ℕ) : (((List.range n).erase j).flatMap fun l => frame (B[j]!)[l]!).length ≤ 2 ^ 38 := by
  have each (l : ℕ) : (frame (B[j]!)[l]!).length ≤ 2 ^ 33 := by
    have : ((B[j]!)[l]!).length < 2 ^ 32 := by
      by_cases a : j < B.length
      · by_cases b : l < B[j]!.length
        · rw [getElem!_pos B[j]! l b]; exact (h.2 _ (by rw [getElem!_pos B j a]; exact List.getElem_mem _)).2 _ (List.getElem_mem _)
        · rw [getElem!_neg B[j]! l b]; simp [default]
      · rw [getElem!_neg B j a]; simp [default]
    simp only [frame, List.length_append, two, Rust.le, List.length_map, List.length_range]; omega
  have := List.sum_le_card_nsmul (((List.range n).erase j).map fun l => (frame (B[j]!)[l]!).length) (2 ^ 33) (List.forall_mem_map.2 fun l _ => each l)
  have a : ((List.range n).erase j).length ≤ n := (List.length_erase_le ..).trans (by simp)
  simp only [List.length_map, smul_eq_mul] at this
  rw [List.length_flatMap]; omega

variable [Ext] (w64 : Words64) [Pool.Requests] [Layout.Laws] [Chain.Laws] [Plan.Laws] [Program.Laws] [Beside.Laws] {a : Ask}
include w64
theorem empties (n : Usize) : alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) n ⦃ v => owned v.val = .replicate n.val [] ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ _ (vec_clone _)) fun v hv => by rw [hv.1]; simp [owned]
theorem carried_loop_spec {q} (hq : RequestIs q a) (u off : Vec U64) (sq : Vec Usize) {v o : List F} (hu : Holding u.val v) (ho : Holding off.val o)
    (lo : 256 * a.L.samples ≤ o.length) (hb : ∀ b ∈ nats sq.val, b < a.L.blocks) (hl : sq.val.length * (a.L.per * a.L.sources) ≤ v.length) :
    coordinator.Pool.carried_loop ⟨0#usize, sq.len⟩ q u off sq ⦃ r => r.1 = q ∧ let places := (nats sq.val).flatMap a.L.squarePlaces
      Holding r.2.val (v.mapIdx fun i x => if i < places.length then x - o[places[i]!]! else x) ⦄ := by
  have := u.property; have lu := hu.size_eq
  have len (l : List ℕ) : (l.flatMap a.L.squarePlaces).length = l.length * (a.L.per * a.L.sources) := by simp [List.length_flatMap, Pool.places_length]
  unfold coordinator.Pool.carried_loop
  refine index_loop _ (fun k (t : Vec U64) => let places := ((nats sq.val).take k).flatMap a.L.squarePlaces
    Holding t.val (v.mapIdx fun i x => if i < places.length then x - o[places[i]!]! else x)) _ _ _ _ (by simp) (by convert hu using 1; exact List.ext_getElem (by simp) fun _ _ _ => by simp) ?_ ?_
  · intro k it it' t hk e k1
    have lt : k.val < sq.val.length := by simpa using hk
    have ln : k.val < (nats sq.val).length := by simpa using lt
    have ea : (nats sq.val)[k.val] = sq.val[k.val]!.val := by simp [nats, lt]
    have lb := hb _ (List.getElem_mem ln)
    have room := le_trans (Nat.mul_le_mul_right (a.L.per * a.L.sources) (Nat.succ_le_of_lt lt)) hl
    rw [ea] at lb; rw [Nat.succ_mul] at room
    simp only [coordinator.Pool.carried_loop.body, e, plumb, vec_at sq lt]
    refine spec_bind (Program.Laws.places _ hq.layout lb) fun pl hpl => ?_
    have lp : pl.val.length = a.L.per * a.L.sources := by rw [← nats_length, hpl, Pool.places_length]
    refine spec_bind (Usize.mul_spec (by simp [lp]; omega)) fun i hi => ?_
    have hi : i.val = k.val * (a.L.per * a.L.sources) := by simpa [lp] using hi
    refine spec_bind (take_off_spec w64 t.slice i off.deref pl.deref k1 (deref_val off ▸ ho) (by simp [hi, lp]; omega) fun x hx => ?_) fun s hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · rw [deref_val, hpl] at hx
      simp only [Layout.squarePlaces, List.mem_map, List.mem_range] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      have := Nat.mod_lt x (show 0 < a.L.sources by have := hq.layout.good.sources_le; omega)
      exact (hq.layout.good.source_lt (Layout.coin_lt lb (Nat.div_lt_of_lt_mul (mul_comm a.L.per _ ▸ hx))) (by unfold Layout.squares; omega)).trans_le lo
    show Holding s.val _
    convert hs using 1
    have l0 : (((nats sq.val).take k.val).flatMap a.L.squarePlaces).length = i.val := by rw [len, hi, List.length_take, min_eq_left ln.le]
    refine List.ext_getElem (by simp) fun j _ _ => ?_
    simp only [List.take_succ_eq_append_getElem ln, List.flatMap_append, List.flatMap_singleton, ea, List.getElem_mapIdx, deref_val, hpl, List.length_append, l0, lp,
      Pool.places_length, List.getElem!_eq_getElem?_getD]
    by_cases c : j < i.val
    · rw [if_pos (by omega), if_neg (by omega), if_pos c, List.getElem?_append_left (l0 ▸ c)]
    · by_cases d : j < i.val + a.L.per * a.L.sources
      · rw [if_pos d, if_pos ⟨by omega, d⟩, if_neg c, List.getElem?_append_right (by omega)]; simp only [l0]
      · rw [if_neg d, if_neg fun z => d z.2, if_neg c]
  · intro it it' t e k1
    simp only [coordinator.Pool.carried_loop.body, e, plumb]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa only [List.take_of_length_le (show (nats sq.val).length ≤ sq.len.val by simp)] using k1⟩
variable {p : coordinator.Pool} {h : Hub} (H : HubIs p a h)
include H
theorem beside_spec {g} (eg : h.gather = some g) {c ch} (hc : ChanIs c ch ∧ ch.parties = ⟨false, a.indices, 0⟩ ∧ ¬ ch.party ∧ ch.task = none) :
    coordinator.Pool.beside { p with channel := c, gather := none } ⦃ r => let x := Hub.beside a { h with gather := none, ch }
      text r.1.1 = x.1 ∧ owned r.1.2.val = x.2.1 ∧ x.1.length ≤ 2 ^ 30 ∧ x.2.1.length = a.set.length ∧ (∀ y ∈ x.2.1, y.length ≤ 2 ^ 40) ∧ HubIs r.2 a x.2.2 ∧
        x.2.2.round = h.round ∧ x.2.2.chain = h.chain ∧ x.2.2.gather = none ∧ x.2.2.ch.task = none ⦄ := by
  have big := w64.max
  have q := H.request; have few := q.fits.size; have small := H.small; have good := q.layout.good
  obtain ⟨-, -, f3, f4⟩ := H.gather.2 g eg
  have hd : heard a h ≤ a.set.length := Nat.sub_le ..
  have s1 := H.sums.1; have c1 := H.carries.1
  have pf := q.fits.plan; have sz := Lay.values_le q.fits.layout
  have back {C S V Fr La ch v fr la} (e : ChanIs C ch ∧ ch.parties = ⟨false, a.indices, 0⟩ ∧ ¬ ch.party ∧ ch.task = none) (eS : S = none) (hv : Holding V.val v)
      (hf : rows Fr.val = fr ∧ Square a.set.length fr) (hl : Lasts La.val la ∧ la.length = a.L.coins) :
      HubIs { p with channel := C, gather := none, sums := S, carries := none, values := V, frames := Fr, last := La } a
        { h with ch, gather := none, sums := none, carries := none, values := v, frames := fr, last := la } :=
    ⟨q, ⟨e.1, e.2.1, e.2.2.1, fun _ => e.2.2.2⟩, H.round, H.chain, ⟨.none, nofun⟩, ⟨eS ▸ .none, nofun⟩, ⟨.none, by simp⟩, hv, hf, H.closed, fun _ => H.busy (.inl (by simp [eg])), hl⟩
  unfold coordinator.Pool.beside Hub.beside
  generalize eS : p.sums = S at s1; generalize es : h.sums = s at s1
  cases s1 with
  | @some S s hs =>
    have one := (H.sums.2 (by simp [es])).2
    have c0 : h.carries = none := by by_contra z; have := (H.carries.2.1 z).2; have := Ask.multiply_le (a := a); omega
    have C0 : p.carries = none := by rw [c0] at c1; cases e : p.carries <;> simp_all
    simp only [core.option.Option.take, plumb]
    refine spec_bind (Plan.Laws.closeSums hs hd) ?_
    rintro ⟨cm, af⟩ hx
    obtain ⟨x1, x2⟩ := Prod.mk.inj hx
    have ls : s.sums.length = 256 * a.L.samples := hs.2.2.1.2.2.1
    have qb' : qb a.set.length ≤ 5 := (Nat.clog_le_iff_le_pow (by norm_num)).2 few.2
    have sb' : a.plan.sb ≤ 132 := Nat.sub_le ..
    obtain ⟨r1, r2⟩ := ranks_short ((s.sums.take (256 * a.plan.last)).map (· / 2 ^ a.plan.sb)) a.set.length (qb a.set.length) (by simp; omega) (by omega)
    change (a.plan.closeSums a.set.length s.sums).2.length = _ at r1
    change ∀ y ∈ (a.plan.closeSums a.set.length s.sums).2, _ at r2
    have lc : (a.plan.closeSums a.set.length s.sums).1.length ≤ 2 ^ 30 := by
      have m1 := Nat.mul_le_mul (show min (256 * a.plan.last) s.sums.length ≤ 2 ^ 16 by omega) sb'
      have m2 := Nat.mul_le_mul (show s.sums.length - 256 * a.plan.last ≤ 2 ^ 16 by omega) (Nat.add_le_add sb' qb')
      simp only [Plan.closeSums, pack, List.length_append, List.length_ofFn, List.length_map, List.length_take, List.length_drop]; omega
    have x1 : text cm = (a.plan.closeSums a.set.length s.sums).1 := x1
    have x2 : owned af.val = (a.plan.closeSums a.set.length s.sums).2 := x2
    simp only [plumb]
    refine spec_bind (Chain.Laws.fold c.digest cm.deref (by rw [← x1, text_length] at lc; simp; omega)) fun d hdg => ?_
    rw [show bytes c.digest.val = ch.dg from hc.1.dg, deref_val, ← text, x1] at hdg
    have fr : rows p.frames.slice.val = h.frames := H.frames.1
    refine spec_bind (add_frames_spec w64 p.frames.slice af.slice (n := a.set.length) ⟨fr ▸ H.frames.2, few.2⟩ (by rw [← r1, ← owned_length]; exact congrArg _ x2)
      fun y hy => ((r2 y ((show owned af.slice.val = _ from x2) ▸ hy)).trans (by norm_num))) ?_
    rintro ⟨u, v⟩ ⟨e1, e2⟩
    rw [fr] at e1 e2; rw [show owned af.slice.val = _ from x2] at e2
    have rowl (j) (hj : j < a.set.length) : h.frames[j]!.length = a.set.length :=
      (H.frames.2.2 _ (by rw [getElem!_pos h.frames j (H.frames.2.1 ▸ hj)]; exact List.getElem_mem _)).1
    have same : ((a.plan.closeSums a.set.length s.sums).2.mapIdx fun j y => y ++ (h.frames[j]!.eraseIdx j).flatMap frame) = owned v.val := by
      rw [e2]
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.getElem_mapIdx, erased, rowl j (by rw [← r1]; simpa only [List.length_mapIdx] using hj)]
    refine (spec_ok _).2 ⟨x1, same.symm, lc, by simpa using r1, fun y hy => ?_, ?_, by simp [hc.2.2.2]⟩
    · rw [same, e2] at hy
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hy
      have := r2 _ (List.getElem_mem hj); have := framed_short H.frames.2 few.2 j
      rw [List.length_append]; omega
    · have := back (C := { c with digest := d }) (ch := { ch with dg := Chain.fold ch.dg (a.plan.closeSums a.set.length s.sums).1 }) (Fr := ⟨u⟩) ⟨{ hc.1 with dg := hdg }, hc.2⟩ rfl H.values ⟨e1, ?_⟩ H.last
      · simpa only [C0, c0] using this
      refine ⟨by simpa using H.frames.2.1, fun x hx => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hx
      have old := H.frames.2.2 _ (List.getElem_mem hj)
      refine ⟨by simpa using old.1, fun m hm => ?_⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_mapIdx.1 hm
      split; exacts [old.2 _ (List.getElem_mem hl), by simp]
  | none =>
    simp only [core.option.Option.take, plumb]
    refine spec_bind (stage_is w64 H) fun st hst => ?_
    simp only [stage_eq, hst, plumb, show stageOf .Chain = .chain from rfl]
    by_cases ch' : a.stage h.round = .chain
    swap
    · have c0 : h.carries = none := by by_contra z; exact ch' (Ask.stage_chain.2 (H.carries.2.1 z).2.ge)
      have C0 : p.carries = none := by rw [c0] at c1; cases e : p.carries <;> simp_all
      simp only [ch', decide_false, Bool.false_eq_true, if_false, ne_eq, not_false_eq_true, if_true]
      refine spec_bind (empties w64 _) fun v hv => (spec_ok _).2 ⟨rfl, H.size ▸ hv, by simp, by simp, by simp, ?_, by simp [hc.2.2.2]⟩
      have := back hc rfl H.values H.frames H.last
      simpa only [C0, c0] using this
    simp only [ch', decide_true, if_true, ne_eq, not_true, if_false]
    have lv := f4 ch'
    have n1 := Chain.squared_le (c := h.chain); have := good.per_le; have := good.sources_le
    refine spec_bind (Chain.Laws.lists H.chain.1).1 fun sq hsq => ?_
    have l1 : sq.val.length = h.chain.squared.length := by rw [← hsq, nats_length]
    have : h.chain.squared.length * a.L.per ≤ 2 ^ 14 * 65536 := Nat.mul_le_mul (by omega) (by omega)
    unfold Chain.values at lv small
    refine spec_bind (Usize.mul_spec (by simp [l1, q.layout.fields.1]; omega)) fun i hi => spec_bind (Layout.Laws.counts q.layout).2.1 fun n hn => ?_
    have hi : i.val = h.chain.squared.length * a.L.per := by simpa [l1, q.layout.fields.1] using hi
    refine spec_bind (Usize.mul_spec (by rw [hi, hn, mul_assoc]; omega)) fun first hf => spec_bind (Chain.Laws.lists H.chain.1).2 fun rs hrs => ?_
    rw [hi, hn] at hf
    refine spec_bind (keep_last_spec w64 q.layout p.last.slice p.values.deref rs.deref first H.last.1 H.last.2 (deref_val p.values ▸ H.values)
      (by rw [deref_val, hrs]; exact fun x m => (H.chain.2.1.running_lt m).1) (by rw [deref_val, hrs, hf, mul_assoc]; omega)) fun la hla => ?_
    rw [deref_val, hrs, hf] at hla
    have last : Lasts la.val (Hub.kept a { h with gather := none, ch, sums := none }) ∧ (Hub.kept a { h with gather := none, ch, sums := none }).length = a.L.coins := by
      refine ⟨hla, ?_⟩
      rw [← H.last.2, Hub.kept]
      dsimp only
      generalize h.last = v, h.chain.squared.length * a.L.per * a.L.sources = k
      induction h.chain.running generalizing v k with
      | nil => rfl
      | cons x l ih => rw [List.foldl_cons, ih]; split <;> simp
    have packed {u : Vec U64} {v : List F} (hu : Holding u.val v) (l : v.length = h.values.length) :
        moulin_core.pack.write_values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar u.deref ⦃ r => text r = packMod v ∧ (packMod v).length ≤ 2 ^ 30 ⦄ :=
      spec_mono (write_values_p (deref_val u ▸ hu) (by omega)) fun r hr => ⟨hr, by rw [packed_length, bitsOf_P]; omega⟩
    unfold coordinator.Pool.carried
    generalize eC : p.carries = C at c1; generalize ec : h.carries = x at c1
    cases c1 with
    | none =>
      simp only [core.option.Option.take, plumb, LawfulMonad.bind_assoc]
      exact spec_bind (empties w64 _) fun v hv => spec_bind (packed H.values rfl) fun m hm =>
        (spec_ok _).2 ⟨hm.1, H.size ▸ hv, hm.2, by simp, by simp, back hc rfl H.values H.frames last, by simp [hc.2.2.2]⟩
    | @some C x hx =>
      simp only [core.option.Option.take, plumb, LawfulMonad.bind_assoc]
      refine spec_bind (Plan.Laws.closeCarries hx hd) ?_
      rintro ⟨off, pr⟩ ⟨o1, o2⟩
      have lx : x.sums.length = 256 * a.L.products.length := hx.2.2.1.2.2.1
      have pl := Lay.products_length q.fits.layout
      have yb' : yb a.set.length ≤ 33 := by have := Nat.log2_le_self a.set.length; unfold yb; omega
      obtain ⟨r1, r2⟩ := ranks_short (x.sums.map fun y => (2 * y + a.set.length + 2 ^ cb a.set.length) / 2 ^ (cb a.set.length + 1)) a.set.length (yb a.set.length)
        (by simp; omega) (by omega)
      refine spec_bind (Chain.Laws.lists H.chain.1).1 fun sq' hsq' => ?_
      simp only [plumb, LawfulMonad.bind_assoc]
      refine spec_bind (carried_loop_spec w64 q p.values off sq' H.values o1 (by
        have := a.L.samples_le
        simp [closeCarries, Ring.carried, GlazeLasting.Ring.slotsOf, GlazeLasting.Ring.each, lx]; omega) (hsq' ▸ fun b m => H.chain.2.1.squared_lt m)
        (by rw [← nats_length, hsq']; omega)) ?_
      rintro ⟨_, v⟩ ⟨rfl, hv⟩
      rw [hsq'] at hv
      simp only [plumb]
      exact spec_bind (packed hv (by simp)) fun m hm => (spec_ok _).2 ⟨hm.1, o2, hm.2, r1, fun y hy => (r2 y hy).trans (by norm_num), back hc rfl hv H.frames last, by simp [hc.2.2.2]⟩
theorem close_spec' : p.close ⦃ r p' => outcome id r = (h.close calls a).1 ∧ HubIs p' a (h.close calls a).2 ⦄ := by
  have w : Wide := w64.max; have big := w64.max
  have g1 := H.gather.1
  obtain ⟨ch, ps, np, task⟩ := H.channel
  unfold coordinator.Pool.close Hub.close coordinator.complete
  generalize eG : p.gather = G at g1; generalize eg : h.gather = g at g1
  cases g1 with
  | none =>
    simp only [check_eq', bind_tc_ok, Bool.false_eq_true, if_false, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, H⟩
  | @some G g k =>
    obtain ⟨f1, f2, f3, f4⟩ := H.gather.2 g eg
    simp only [LawfulMonad.bind_assoc]
    step with gather_owing w k as ⟨ow, ho⟩
    step as ⟨b, hb⟩
    by_cases all : g.owing = []
    swap
    · have : b = false := by rw [hb, ← ho] at *; cases e : ow.val <;> simp_all [nats]
      simp only [this, check_eq', bind_tc_ok, Bool.false_eq_true, if_false, branch_err, residual_err, if_pos all]
      exact (spec_ok _).2 ⟨rfl, H⟩
    have : b = true := by rw [hb]; rw [all] at ho; simpa [nats] using ho
    simp only [this, check_eq', plumb, if_true, branch_ok, core.option.Option.ok_or, if_neg (not_not.2 all)]
    refine spec_bind (gather_close w k all (v := alloc.vec.Vec.new _) .nil (hands _ g f1)) ?_
    rintro ⟨L, pr⟩ ⟨l1, l2, l3⟩
    simp only [plumb]
    refine spec_bind (chan_absorb w ch l1 (fun z => absurd rfl z) fun t => ?_) fun c' hc => ?_
    · show g.fields ≠ []
      rw [f1, show h.round = 0 by by_contra z; exact t (task (.inr z)), Ask.fields_zero]; simp [nonces]
    obtain ⟨sid, dg, ea, -⟩ := absorb_eq calls h.ch (g.landed [])
    refine spec_bind (beside_spec w64 H eg ⟨hc, ea ▸ ps, ea ▸ np, ea ▸ rfl⟩) ?_
    rintro ⟨⟨cm, af⟩, p'⟩ ⟨b1, b2, b3, b4, b5, H', e1, e2, e3, e4⟩
    dsimp only at b1 b2 H' l1 l2 l3
    generalize Hub.beside a _ = x at b1 b2 b3 b4 b5 H' e1 e2 e3 e4 ⊢
    have pl : g.parties.places .all = List.range a.set.length := by rw [f2, ps]; simp [Parties.places]
    have lp : pr.val.length = a.set.length := by simpa [owned, pl] using congrArg List.length l2
    have hcm : bytes L.common.val = (g.landed []).common.flatten := by simpa [Gather.landed] using l1.common
    have short := l1.short
    simp only [plumb, moulin_mpc.channel.Landed.all_common]
    refine spec_bind (fronts_spec w64 L.common.deref pr.deref cm.deref _ (by simp [H.size, lp]) (by rw [deref_val, ← bytes_length, hcm]; exact short) (by simpa using l3)
      (by rw [← b1, text_length] at b3; simp; omega)) fun fr hfr => (spec_ok _).2 ⟨rfl, ?_⟩
    have reply (j) (hj : j < a.set.length) : g.reply [] calls j = bytes L.common.val ++ (owned pr.val)[j]! := by
      rw [Gather.reply, if_pos (c := ¬ g.parties.IsNew j) (by rw [f2, ps]; exact Ask.old hj), hcm, l2, pl, Glaze.range_get _ hj]
    have same : owned fr.val = (g.parties.places .all).map (g.reply [] calls · ++ x.1) := by
      rw [hfr, pl, H.size]
      exact List.map_congr_left fun j hj => by rw [reply j (List.mem_range.1 hj), deref_val, deref_val, deref_val, ← b1]; rfl
    refine { H' with closed := ⟨by simp only [Option.map_some, same, ← b2], ?_⟩, channel := ⟨H'.channel.1, H'.channel.2.1, H'.channel.2.2.1, fun _ => e4⟩, busy := fun _ => by rw [Hub.Over, e2]; exact H.busy (.inl (by simp [eg])), gather := ⟨H'.gather.1, ?_⟩ }
    · intro g' e'; rw [e3] at e'; cases e'
    · rintro _ ⟨⟩
      refine ⟨by simp [pl], b4, fun y hy => ?_, b5⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have hj := List.mem_range.1 (pl ▸ hj)
      rw [List.length_append, e1]
      split <;> rename_i c
      · simpa [Gather.reply, Gather.landed, f1, Ask.fields_chain (Ask.stage_chain.1 c), Landed.thinned, f2, ps, Ask.old hj] using b3
      · have := l3 _ (List.getElem_mem (lp ▸ hj)); rw [← hcm, bytes_length] at short
        rw [reply j hj, List.length_append, owned_get _ (lp ▸ hj), text_length, bytes_length]; omega
theorem word_spec : p.takes_word ⦃ b => b = true ↔ h.TakesWord a ⦄ := by
  have c : p.closed.isSome = h.closed.isSome := by rw [← H.closed.1, Option.isSome_map]
  unfold coordinator.Pool.takes_word Hub.TakesWord
  simp only [coordinator.Pool.waiting, plumb, show core.option.Option.is_some p.closed = h.closed.isSome from c]
  split <;> rename_i d
  · refine spec_bind (stage_is w64 H) fun s hs => ?_
    simp only [stage_eq, hs, plumb, show stageOf .Chain = .chain from rfl]
    split <;> rename_i e
    · exact spec_mono (Chain.Laws.tests H.chain.1).2.2.1 fun b hb => by simp [hb, d, of_decide_eq_true e]
    · exact (spec_ok _).2 ⟨nofun, fun z => absurd (decide_eq_true z.2.1) e⟩
  · exact (spec_ok _).2 ⟨nofun, fun z => absurd z.1 d⟩
omit w64 in
theorem idle_spec : p.idle ⦃ b => b = true ↔ h.Idle ⦄ := by
  unfold coordinator.Pool.idle Hub.Idle
  refine spec_bind (Chain.Laws.tests H.chain.1).2.2.2.1 fun b hb => ?_
  split <;> rename_i d
  · exact spec_mono (Chain.Laws.tests H.chain.1).2.2.1 fun c hc => by simp [hc, hb.1 d]
  · exact (spec_ok _).2 ⟨nofun, fun z => absurd (hb.2 z.1) d⟩
theorem replies_spec (word : Bool) : p.replies word ⦃ r p' => outcome (owned ·.val) r = (h.replies a word).1 ∧ HubIs p' a (h.replies a word).2 ⦄ := by
  have big := w64.max
  have q := H.request; have few := q.fits.size; have small := H.small; have mul := Ask.multiply_le (a := a)
  unfold coordinator.Pool.replies Hub.replies
  refine spec_bind (stage_is w64 H) fun s hs => ?_
  simp only [stage_eq, hs, plumb, show stageOf .Chain = .chain from rfl]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ if word then h.TakesWord a else ¬ h.Idle) ?_ fun b hb => ?_
  · unfold coordinator.Pool.may
    split
    · exact word_spec w64 H
    · exact spec_bind (idle_spec H) fun b hb => (spec_ok _).2 (by simp [← hb])
  rw [check_eq']
  cases b with
  | false => rw [if_pos (mt hb.2 nofun)]; simp only [plumb, Bool.false_eq_true, if_false, branch_err, residual_err]; exact (spec_ok _).2 ⟨rfl, H⟩
  | true =>
  have may := hb.1 rfl
  rw [if_neg (not_not.2 may)]
  have c1 := H.closed.1
  simp only [plumb, if_true, branch_ok]
  cases ec : h.closed with
  | none =>
    obtain e : p.closed = none := by simpa [ec] using c1
    simp only [e, core.option.Option.take, plumb]
    simp only [core.option.Option.ok_or, plumb, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, by rw [← e]; exact H⟩
  | some x =>
  obtain ⟨⟨u, v⟩, e, rfl⟩ := Option.map_eq_some_iff.1 (c1.trans ec)
  obtain ⟨l1, l2, l3, l4⟩ := H.closed.2 _ ec
  have busy := H.busy (.inr (by simp [ec]))
  have g0 : h.gather = none := by by_contra z; obtain ⟨g, z⟩ := Option.ne_none_iff_exists'.1 z; have := (H.gather.2 g z).2.2.1; simp [ec] at this
  have G0 : p.gather = none := by have := H.gather.1; rw [g0] at this; cases e : p.gather <;> simp_all
  dsimp only at l1 l2 l3 l4
  simp only [e, core.option.Option.take, plumb]
  simp only [core.option.Option.ok_or, plumb, branch_ok]
  generalize ef : (if a.stage h.round = .chain ∧ h.chain.Waits then (owned u.val).map (· ++ le 1 word.toNat) else owned u.val) = front
  have lf : front.length = a.set.length ∧ ∀ y ∈ front, y.length ≤ (if a.stage h.round = .chain then 2 ^ 30 else 2 ^ 62) + 1 := by
    rw [← ef]; split
    · exact ⟨by simpa using l1, List.forall_mem_map.2 fun y m => by have := l3 y m; simp [Rust.le]; omega⟩
    · exact ⟨l1, fun y m => (l3 y m).trans (Nat.le_succ _)⟩
  refine spec_bind (Pₘ := fun z : Option _ × Vec (Vec U8) => z.1 = none ∧ owned z.2.val = front) ?_ ?_
  · split <;> rename_i c
    · refine spec_bind (Chain.Laws.tests H.chain.1).2.2.1 fun b hb => spec_bind (Pₘ := fun z : Vec (Vec U8) => owned z.val = front) ?_ fun z hz => (spec_ok _).2 ⟨rfl, hz⟩
      split <;> rename_i d
      · exact spec_bind (add_word_spec w64 u.slice word fun y m => (l3 y m).trans (by split <;> norm_num)) fun z hz =>
          (spec_ok _).2 (by rw [← ef, if_pos ⟨of_decide_eq_true c, hb.1 d⟩]; exact hz)
      · exact (spec_ok _).2 (by rw [← ef, if_neg fun z => d (hb.2 z.2)])
    · exact (spec_ok _).2 ⟨rfl, by rw [← ef, if_neg fun z => c (decide_eq_true z.1)]⟩
  rintro ⟨_, z⟩ ⟨rfl, hz⟩
  dsimp only at hz
  have lz : z.val.length = a.set.length := by rw [← lf.1, ← hz, owned_length]
  simp only [plumb]
  generalize eh : (ite (a.stage h.round = .chain) _ h) = h1
  refine spec_bind (Pₘ := fun y : moulin_mpc.channel.Channel × chain.Chain => ∃ dg ch, h1 = { h with ch := { h.ch with dg }, chain := ch } ∧ ChanIs y.1 h1.ch ∧ ChainIs y.2 ch ∧
    ch.Fits a.L ∧ ch.round = h.round + 1 - a.multiply ∧ (ch.round = 0 → ch = .start a.L a.ahead)) ?_ ?_
  · split <;> rename_i c
    · have c := of_decide_eq_true c
      have late := Ask.stage_chain.1 c; have := H.chain.2.2.1
      have f0 : bytes z.val[0]!.val = front[0]! := by rw [← hz, owned_get _ (by omega), getElem!_pos z.val 0 (by omega)]; rfl
      have := lf.2 front[0]! (by rw [getElem!_pos front 0 (by omega)]; exact List.getElem_mem _)
      rw [if_pos c, ← f0, bytes_length] at this
      rw [vec_at z (show (0#usize).val < _ by simp; omega), bind_tc_ok]
      refine spec_bind (Chain.Laws.fold _ _ (by rw [Slice.length, deref_val]; exact this.trans_lt (by norm_num))) fun d hd => spec_bind (Chain.Laws.advance H.chain.1 (by omega) (by omega) word) fun c' hc' => (spec_ok _).2 ?_
      rw [show bytes p.channel.digest.val = h.ch.dg from H.channel.1.dg, deref_val, show bytes z.val[(0#usize).val]!.val = _ from f0] at hd
      rw [← eh, if_pos c]
      refine ⟨_, _, by rw [ec], { H.channel.1 with dg := hd }, hc', H.chain.2.1.advance (fun w => by rw [if_pos w] at may; exact may.2.2) ?_, by simp only [Chain.advance]; omega, nofun⟩
      cases word
      · exact .inl fun z => busy ⟨z, fun y => may ⟨z, y⟩⟩
      · exact .inr rfl
    · have c : a.stage h.round ≠ .chain := fun z => c (decide_eq_true z)
      have := mt Ask.stage_chain.2 c; have := H.chain.2.2.1
      rw [← eh, if_neg c]
      exact (spec_ok _).2 ⟨_, _, rfl, H.channel.1, H.chain.1, H.chain.2.1, by omega, H.chain.2.2.2⟩
  rintro ⟨c, c'⟩ ⟨dg, cn, rfl, hc, hc', f1, f2, f3⟩
  simp only [plumb]
  refine spec_bind (add_after_spec w64 z.slice v.deref (by rw [deref_val, ← owned_length v.val, l2]; exact lz) (fun y m => (lf.2 y (hz ▸ m)).trans (by split <;> norm_num)) (by simpa using l4)) fun o ho => ?_
  rw [deref_val, show owned z.slice.val = front from hz] at ho
  refine spec_bind (Usize.add_spec (by rw [H.round]; simp; omega)) fun i hi => spec_bind (Chain.Laws.tests hc').2.2.2.2 fun b hb => ?_
  have hi : i.val = h.round + 1 := by rw [← H.round]; simpa using hi
  have task := H.channel.2.2.2 (.inl (by simp [ec]))
  have s0 : h.sums = none := by by_contra z; exact (H.sums.2 z).1 g0
  have c0 : h.carries = none := by by_contra z; exact (H.carries.2.1 z).1 g0
  have H' : HubIs { p with channel := c, round := i, chain := c', closed := none } a { h with ch := { h.ch with dg }, chain := cn, closed := none, round := h.round + 1 } :=
    ⟨q, ⟨hc, H.channel.2.1, H.channel.2.2.1, fun _ => task⟩, hi, ⟨hc', f1, f2, f3⟩, ⟨H.gather.1, by simp [g0]⟩,
      ⟨by have := H.sums.1; rw [s0] at this ⊢; cases e : p.sums <;> simp_all, fun z => absurd s0 z⟩,
      ⟨by have := H.carries.1; rw [c0] at this ⊢; cases e : p.carries <;> simp_all, by simp [c0, g0]⟩, H.values, H.frames, ⟨rfl, nofun⟩, by simp [g0], H.last⟩
  split <;> rename_i d
  · exact (spec_ok _).2 ⟨congrArg _ ho, by split; exacts [H', absurd (hb.1 d) ‹_›]⟩
  · exact spec_bind (open_spec w64 H' g0 rfl (.inr task) (mt hb.2 d)) fun p' hp => (spec_ok _).2 ⟨congrArg _ ho, by split; exacts [absurd (hb.2 ‹_›) d, hp]⟩

end Refine.GlazeLevers.Desk
