import Refine.FrazilRobust.Proof.List.Hand
import Refine.FrazilRobust.Proof.List.Keeps
/-! # The values of the waiting kits, in one pass for each batch -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.list (Seeds Pass)
open Refine.Frazil.Proof.Lists (Spot spot kSpots pSpots flat_split flat_length kSpots_length pSpots_length nats_take_succ kitAt_lt seedAt_spec
  keeperKeyAt_spec keeperBlindAt_spec bit_spec slice_mid own_pair isSix_at elK_at)

/-- The kit of position i. -/
def keptAt (aes : Cipher) (k : seed_engine.keys.Keys) (y : Tale) (i : ℕ) : Kept :=
  ⟨ofBatch aes k (y.sources[y.seats[i]!.kit.1]?.elim [] (bytes ·.rid.val)), y.seats[i]!.kit.2, y.slot i⟩
/-- The sources have the kits of all positions. -/
def Stocked (g : Group) (y : Tale) : Prop := (∀ s ∈ y.sources, IsSource g s) ∧ y.sources.length ≤ 33 ∧ ∀ s ∈ y.seats, y.Has 1 s.kit
theorem kit_at {g y} (h : Stocked g y) {i : ℕ} (hi : i < y.seats.length) :
    ∃ s, y.sources[y.seats[i]!.kit.1]? = some s ∧ IsSource g s ∧ y.seats[i]!.kit.2 < 512 := by
  obtain ⟨s, e, l⟩ := h.2.2 _ (List.getElem_mem hi)
  have := h.1 s (List.mem_of_getElem? e)
  rw [getElem!_pos y.seats i hi]
  exact ⟨s, e, this, by have := this.body.1.2.1; simp at l; omega⟩
theorem onSource_kept {g y} (h : Stocked g y) {i : ℕ} (hi : i < y.seats.length) {R : Type} [Zero R] (aes k) (f : Streams → R) :
    onSource aes k y.sources y.seats[i]!.kit.1 f = f (keptAt aes k y i).σ := by
  obtain ⟨s, e, -⟩ := kit_at h hi
  rw [onSource_eq e, keptAt, e]; rfl
theorem seat_kit (s : story.Story) {i : ℕ} (hi : i < s.positions.val.length) : (tale s).seats[i]!.kit = pairIn s.positions.val[i].kit := by
  simp [tale, hi]

/-- The lengths and ranges of an open list inside a step. -/
structure Mid (g : Group) (j : ℕ) (l : list.List) : Prop where
  red : l.held = false ∧ Reduced l
  signers : Signing g.profile j l.story.signers.val
  stocked : Stocked g (tale l.story)
  seats : l.story.positions.val.length = l.positions.val.length ∧ l.positions.val.length ≤ 16
  points : l.points.val.length = 2 + 3 * g.profile.t.val
  picks : l.picks.val.length ≤ l.positions.val.length ∧ ∀ y ∈ l.picks.val, ∃ x : Chosen, IsPick y x ∧ MoulinTables.Fit x.pick.c
  numbers : l.numbers.val.length = l.picks.val.length ∧ Large.RedP l.numbers.val
  shown : l.story.shown.val.length = 64
  told : Large.RedP l.story.numbers.val

variable [X : Ext]
theorem slot_spec (W : Words64) {g : Group} (hg : Robust g.profile) {s} (hs : IsSource g s) (y : Usize) (hy : y.val < 512) :
    items.Source.slot s y ⦃ r => r.val = slotOf s y.val ∧ r.val < g.profile.slots.val ⦄ := by
  obtain ⟨-, a, b, -, c⟩ := ((sources_holds W).2.2.2 g hg).2.2 s hs
  exact spec_mono (c y (by omega)).1 fun r hr => ⟨hr, hr ▸ (Nat.mod_lt _ a).trans_le b⟩
theorem kept_slot (W : Words64) {g : Group} (hg : Robust g.profile) {y} (h : Stocked g y) {i : ℕ} (hi : i < y.seats.length) : y.slot i < g.profile.slots.val := by
  obtain ⟨s, e, hs, -⟩ := kit_at h hi
  obtain ⟨-, a, b, -⟩ := ((sources_holds W).2.2.2 g hg).2.2 s hs
  rw [Tale.slot, e]; exact (Nat.mod_lt _ a).trans_le b

theorem pass_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) (l : list.List) (b : Usize) (out : Slice Seeds)
    (m : Mid h.share.group h.keys.me.val l) (hb : b.val < l.story.sources.val.length) (hl : l.bodies.val.length + out.val.length ≤ l.positions.val.length) :
    list.List.pass l h b out ⦃ r => r.val.length = out.val.length ∧ ∀ i < out.val.length,
      if (tale l.story).seats[l.bodies.val.length + i]!.kit.1 = b.val then ∃ x ∈ r.val[i]?, IsSeeds h.share.group.profile h.keys.me.val
        l.story.signers.val (i = 0) x (keptAt aes h.keys (tale l.story) (l.bodies.val.length + i)) else r.val[i]? = out.val[i]? ⦄ := by
  have W := hX.words
  have hu := umax W
  have hp := hh.sizes
  have := hp.t; have := hp.f; have := hp.slots; have := m.seats
  have hS := m.signers
  set p := h.share.group.profile with ep
  set S := l.story.signers.val with eS
  set y := tale l.story with ey
  have ls : y.seats.length = l.story.positions.val.length := by simp [ey, tale]
  set src := l.story.sources.val[b.val] with es
  have es' : y.sources[b.val]? = some src := List.getElem?_eq_getElem hb
  let w (a : ℕ) : Kept := keptAt aes h.keys y (l.bodies.val.length + a)
  let T (c : ℕ) : List ℕ := (List.range c).filter fun i => y.seats[l.bodies.val.length + i]!.kit.1 = b.val
  let kS (a : ℕ) := kSpots (rising S) (w a).index (w a).slot
  let pS (a : ℕ) := pSpots ((rising S).take (p.f.val + 1)) (w a).index (a = 0)
  have lk (a) : (kS a).length = 2 * p.t.val := by rw [kSpots_length, hS.1]
  have lp (a) : (pS a).length ≤ 64 := by rw [pSpots_length, keepers_length hp hS]; split <;> omega
  have lP (T : List ℕ) : (T.flatMap pS).length ≤ 64 * T.length := by
    induction T with
    | nil => simp
    | cons a b ih => have := lp a; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  have lT (c) : (T c).length ≤ c := (List.length_filter_le ..).trans (by simp)
  let I (c : ℕ) (x : Pass) : Prop := nats x.these.val = T c ∧ x.over_k.val.map spot = (T c).flatMap kS ∧ x.over_p.val.map spot = (T c).flatMap pS
  have sized {c x} (q : I c x) (hc : c ≤ 16) : x.these.val.length ≤ 16 ∧ x.over_k.val.length ≤ 34 * 16 ∧ x.over_p.val.length ≤ 64 * 16 := by
    have n0 := congrArg List.length q.1
    have n1 := congrArg List.length q.2.1
    have n2 := congrArg List.length q.2.2
    have n3 := lP (T c); have := lT c
    rw [List.length_map, flat_length kS _ lk] at n1
    rw [List.length_map] at n2
    rw [nats_length] at n0
    have : 2 * p.t.val * (T c).length ≤ 34 * 16 := Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold list.List.pass
  simp only [group_eq, bind_tc_ok, index_eq _ b hb, ← es]
  refine spec_bind (Frazil.Proof.rising_spec _) fun all hall => ?_
  have la : all.val.length = p.t.val := by rw [← hS.1, ← hall, nats_length]
  unfold list.List.pass_loop
  refine spec_bind (index_loop _ I (fun z : Profile × Pass => z.1 = p ∧ I out.val.length z.2) _ _ _ (by simp) ⟨rfl, rfl, rfl⟩ ?_ ?_) ?_
  · rintro c it it' x hc e q
    have hc : c.val < out.val.length := by simpa using hc
    obtain ⟨n1, n2, n3⟩ := sized q (by omega)
    simp only [list.List.pass_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    have ha : a.val = l.bodies.val.length + c.val := by simpa using ha
    have ha' : a.val < l.story.positions.val.length := by omega
    have ek := seat_kit l.story ha'
    obtain ⟨at', index, e0⟩ : ∃ u v, l.story.positions.val[a.val].kit = (u, v) := ⟨_, _, rfl⟩
    rw [e0, ← ey, ha] at ek
    simp only [index_eq' _ a ha', bind_tc_ok, e0, uncurry_apply_pair]
    have next : T (c.val + 1) = T c.val ++ if at' = b then [c.val] else [] := by
      simp only [T, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, ek, pairIn, decide_eq_true_eq, UScalar.eq_equiv]
    split <;> rename_i c0
    · obtain ⟨s, e1, e2, e3⟩ := kit_at m.stocked (i := l.bodies.val.length + c.val) (by rw [← ey]; omega)
      rw [← ey, ek, pairIn, c0, es'] at e1
      cases e1
      rw [← ey, ek] at e3
      step as ⟨k, hk⟩
      refine spec_bind (slot_spec W hh.holds.share.group.row e2 index e3) fun slot ⟨s1, s2⟩ => ?_
      refine spec_bind (add_spec W x all.deref k c index slot
        (fun a ha => (mem_rising.1 (show a.val ∈ rising S from hall ▸ List.mem_map_of_mem (by simpa using ha))).1) (by simp; omega)
        (by rw [deref_val, hk, la, ← ep]; omega) (by have : index.val < 512 := e3; omega) (by omega) (by omega) (by omega)) fun x' ⟨a1, a2, a3⟩ => ?_
      have ew : (w c.val).index = index.val ∧ (w c.val).slot = slot.val := by simp only [w, keptAt, Tale.slot, ek, pairIn, c0, es', s1]; exact ⟨trivial, rfl⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩ <;> rw [next, if_pos c0]
      · rw [a3, nats_append, q.1]; rfl
      · rw [a1, q.2.1, List.flatMap_append, deref_val, hall]; simp [kS, ew, ← eS]
      · rw [a2, q.2.2, List.flatMap_append, deref_val, hall, hk]; simp [pS, ew, ← eS, ← ep]
    · exact (spec_ok _).2 ⟨_, rfl, by simpa only [I, next, if_neg c0, List.append_nil] using q⟩
  · rintro it it' x e q
    simp only [list.List.pass_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by simpa using q⟩
  rintro ⟨_, x⟩ ⟨rfl, q⟩
  dsimp only at q
  obtain ⟨n1, n2, n3⟩ := sized q (by omega)
  obtain ⟨h1, h4, h5⟩ := q
  have mem (i) : i ∈ T out.val.length ↔ i < out.val.length ∧ y.seats[l.bodies.val.length + i]!.kit.1 = b.val := by simp [T]
  simp only [uncurry_apply_pair, alloc.vec.Vec.is_empty, bind_tc_ok]
  split
  · rename_i c
    have c : T out.val.length = [] := by simpa [nats, ← h1] using c
    exact (spec_ok _).2 ⟨rfl, fun i hi => by rw [if_neg fun z => by simpa [c] using (mem i).2 ⟨hi, z⟩]⟩
  have facts (a) (ha : a ∈ T out.val.length) : (w a).σ = ofBatch aes h.keys (bytes src.rid.val) ∧ kitAt (w a).index < 2 ^ 34 ∧ (w a).slot < p.slots.val := by
    obtain ⟨a1, a2⟩ := (mem a).1 ha
    obtain ⟨s, -, -, e3⟩ := kit_at m.stocked (i := l.bodies.val.length + a) (by rw [← ey]; omega)
    exact ⟨by simp only [w, keptAt, a2, es']; rfl, kitAt_lt (e3.trans (by norm_num)), kept_slot W hh.holds.share.group.row m.stocked (by rw [← ey]; omega)⟩
  have wk : ∀ a ∈ x.over_k.val, a.block.val < 2 ^ 55 ∧ a.slot.val < p.slots.val := fun a ha => by
    obtain ⟨b, hb, q⟩ := List.mem_flatMap.1 (h4 ▸ List.mem_map_of_mem (f := spot) ha)
    obtain ⟨-, q1, q2⟩ := facts b hb
    obtain ⟨c, hc, q⟩ := List.mem_flatMap.1 q
    have := (mem_rising.1 hc).1
    simp only [spot, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, seedAt] at q
    omega
  have wp : ∀ a ∈ x.over_p.val, a.block.val < 2 ^ 55 := fun a ha => by
    obtain ⟨b, hb, q⟩ := List.mem_flatMap.1 (h5 ▸ List.mem_map_of_mem (f := spot) ha)
    obtain ⟨-, q1, q2⟩ := facts b hb
    rcases List.mem_append.1 q with q | q
    · obtain ⟨c, hc, q⟩ := List.mem_map.1 q
      have := (mem_rising.1 (List.mem_of_mem_take hc)).1
      simp only [spot, Prod.mk.injEq, keeperBlindAt] at q
      omega
    · split at q
      · obtain ⟨c, hc, q⟩ := List.mem_map.1 q
        have := (mem_rising.1 (List.mem_of_mem_take hc)).1
        simp only [spot, Prod.mk.injEq, keeperKeyAt] at q
        omega
      · cases q
  refine spec_bind (expand_spec hX hh src.rid _ _ ⟨by simp; omega, by simpa using fun a ha => (wk a ha).1⟩ ⟨by simp; omega, by simpa using wp⟩
    (by simpa using fun a ha => (wk a ha).2)) fun dr ⟨d1, d2, d3, d5⟩ => spec_bind (rank_spec h hh l hS.2.2) fun rank hrank => ?_
  have dd : Drawn p S (ofBatch aes h.keys (bytes src.rid.val)) w (nats x.these.val) dr := by
    rw [h1]
    exact ⟨by erw [d1, ← h4]; simp [spot], by erw [d2, ← h4]; simp [spot], ⟨d3.1, by erw [d3.2, ← h5]; simp [spot]⟩, d5.1, by erw [d5.2, ← h5]; simp [spot]⟩
  refine spec_mono (hand_spec W x p dr rank out hp hS hrank dd (fun a ha => ⟨((mem a).1 (h1 ▸ ha)).1, (facts a (h1 ▸ ha)).1⟩) n1)
    fun o ⟨o1, o2⟩ => ⟨o1, fun a ha => ?_⟩
  simpa only [h1, mem, ha, true_and] using o2 a

theorem attempt_eq (s : stock.Stock) (x) : stock.Stock.attempt s x = ok (Shelf.attempt s.val (ident x)) := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists ((stocks_holds.2.2.2.2.2 s).2.1 x).1; exact e
theorem kit_eq (s : stock.Stock) (x) : stock.Stock.kit s x = ok (Shelf.kit s.val (ident x)) := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists ((stocks_holds.2.2.2.2.2 s).2.1 x).2.1; exact e
theorem holds_spec (W : Words64) (l : list.List) (st : stock.Stock) (count : Usize) (hl : l.bodies.val.length + count.val ≤ l.positions.val.length) :
    list.List.holds l st count ⦃ r => (r = true ↔ Held st.val (raw l) count.val) ⦄ := by
  have := l.positions.property
  unfold list.List.holds list.List.holds_loop
  step as ⟨n, hn⟩
  have hn : n.val = l.bodies.val.length + count.val := by simpa using hn
  refine spec_mono (all_loop _ (fun i => ∀ x ∈ (raw l).positions[i]?, (Shelf.attempt st.val x.1).isSome ∧ (Shelf.kit st.val x.2).isSome) _ _ _
    (by simp; omega) ?_ ?_) fun r hr => ?_
  · intro i it it' x _ hi e
    have hi : i.val < l.positions.val.length := by omega
    obtain ⟨a, k, e0⟩ : ∃ u v, l.positions.val[i.val] = (u, v) := ⟨_, _, rfl⟩
    simp only [list.List.holds_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ i hi, e0, attempt_eq, kit_eq, core.option.Option.is_some]
    split <;> rename_i c <;> simp only [bind_tc_ok, spec_ok] <;> refine ⟨_, rfl, ?_⟩ <;> simp [raw, Desk.pairs, hi, e0, c]
  · intro it it' x e
    simp [list.List.holds_loop.body, e]
  · rw [hr, Held, show (raw l).bodies.length = l.bodies.val.length by simp [raw], hn]
    simp only [true_and, alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.mem_iff_getElem?, List.getElem?_take, List.getElem?_drop, Option.mem_def]
    refine ⟨fun q x ⟨i, hi⟩ => ?_, fun q j a b x e => q x ⟨j - l.bodies.val.length, by rw [if_pos (by omega), Nat.add_sub_cancel' a, e]⟩⟩
    split at hi
    exacts [q _ (by omega) (by omega) x hi, nomatch hi]

/-- v holds the values of the kits of the positions from a on. -/
def Seeded' (aes : Cipher) (h : Holder) (y : Tale) (a : ℕ) (v : List Seeds) : Prop :=
  ∀ i (hi : i < v.length), IsSeeds h.share.group.profile h.keys.me.val y.signers (i = 0) v[i] (keptAt aes h.keys y (a + i))
theorem seeds_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) (l : list.List) (st : stock.Stock) (count : Usize)
    (m : Mid h.share.group h.keys.me.val l) (hl : l.bodies.val.length + count.val ≤ l.positions.val.length) :
    list.List.seeds l h st count ⦃ r => if Held st.val (raw l) count.val then
      ∃ v, r = .Ok v ∧ v.val.length = count.val ∧ Seeded' aes h (tale l.story) l.bodies.val.length v.val else r = .Err .Used ⦄ := by
  have hu := umax hX.words
  have := m.seats
  unfold list.List.seeds list.List.seeds_loop0 list.List.seeds_loop1
  refine spec_bind (holds_spec hX.words l st count hl) fun b hb => ?_
  split <;> rename_i c
  swap
  · rw [spec_ok, if_neg (mt hb.2 c)]
  simp only [if_pos (hb.1 c)]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec Seeds => v.val.length = count.val) ?_ fun out hout => ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec Seeds) => v.val.length = k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' v hk e hv
      simp only [list.List.seeds_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, by simp [hv', hv]⟩
    · intro it it' v e hv
      simp only [list.List.seeds_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, hv⟩
  let I (k : ℕ) (v : alloc.vec.Vec Seeds) : Prop := v.val.length = count.val ∧ ∀ i < count.val, (tale l.story).seats[l.bodies.val.length + i]!.kit.1 < k →
    ∃ x ∈ v.val[i]?, IsSeeds h.share.group.profile h.keys.me.val l.story.signers.val (i = 0) x (keptAt aes h.keys (tale l.story) (l.bodies.val.length + i))
  refine spec_bind (index_loop _ I (I l.story.sources.val.length) _ _ _ (by simp) ⟨hout, by simp⟩ ?_ ?_) fun v ⟨v1, v2⟩ =>
    (spec_ok _).2 ⟨v, rfl, v1, fun i hi => ?_⟩
  · rintro k it it' v hk e ⟨h1, h2⟩
    simp only [list.List.seeds_loop1.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift]
    refine spec_bind (pass_spec hX hh l k v.slice m (by simpa using hk) (h1 ▸ hl)) fun o ⟨o1, o2⟩ => (spec_ok _).2 ⟨_, rfl, o1.trans h1, fun i hi q => ?_⟩
    have := o2 i (h1 ▸ hi)
    split at this
    · exact this
    · exact (show o.val[i]? = v.val[i]? from this) ▸ h2 i hi (by omega)
  · rintro it it' v e q
    simp only [list.List.seeds_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using q⟩
  · obtain ⟨s, e, -⟩ := kit_at m.stocked (i := l.bodies.val.length + i) (by simp [tale]; omega)
    obtain ⟨x, ex, q⟩ := v2 i (v1 ▸ hi) (List.getElem?_eq_some_iff.1 e).1
    rwa [← (List.getElem?_eq_some_iff.1 ex).2] at q

end Refine.FrazilRobust.Proof.Lists
