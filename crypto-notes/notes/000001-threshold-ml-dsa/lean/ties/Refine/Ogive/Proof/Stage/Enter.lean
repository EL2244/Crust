import Refine.Ogive.Proof.Stage.Claim
import Refine.Ogive.Proof.Stage.Coin
import Refine.Ogive.Proof.Lists.Pick
import Refine.Ogive.Proof.Score
import Refine.Ogive.Proof.Sets.Parts
/-! # The opening of a stage -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
variable {z : group.Group} {g : Group} {y : pool.Pool} {a : Pool} {x : list.List} {l : Listing}

/-- The places with a pick among the n from l.done on. -/
def found (φ : Fns) (g : Group) (l : Listing) (n : ℕ) : List (ℕ × Pick) :=
  (List.range' l.done n).filterMap fun k => (l.pick φ g k).map (k, ·)
omit X in
theorem found_le (n : ℕ) : (found φ g l n).length ≤ n := (List.length_filterMap_le ..).trans (by simp)
omit X in
theorem found_lt {n : ℕ} : ∀ p ∈ found φ g l n, p.1 < l.done + n := by
  intro p hp
  obtain ⟨k, hk, e⟩ := List.mem_filterMap.1 hp
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (List.mem_range'_1.1 hk).2
theorem enter_picks (hX : Computes φ) (hg : IsGroup z g) (hl : IsListing g.τ x l) (e : Usize) {n : ℕ} (he : e.val = l.done + n)
    (hn : l.done + n ≤ l.attempts.length) :
    stage.enter_loop0 ⟨x.done, e⟩ z x.name x.pool x.d1 x.mu x.slots x.attempts x.step x.coin x.opened x.done x.stage x.chain
      (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new group.Pick) (alloc.vec.Vec.new U8) ⦃ places picks hashes =>
      nats places.val = (found φ g l n).map (·.1) ∧ List.Forall₂ (IsPick g.τ) picks.val ((found φ g l n).map (·.2)) ∧
      bytes hashes.val = (found φ g l n).flatMap (·.2.ctilde) ⦄ := by
  have ed := hl.done.1
  have l64 := hl.attempts.2
  unfold stage.enter_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize × alloc.vec.Vec group.Pick × alloc.vec.Vec U8) => l.done ≤ k ∧
    nats s.1.val = (found φ g l (k - l.done)).map (·.1) ∧ List.Forall₂ (IsPick g.τ) s.2.1.val ((found φ g l (k - l.done)).map (·.2)) ∧
    bytes s.2.2.val = (found φ g l (k - l.done)).flatMap (·.2.ctilde) ∧ s.2.2.val.length ≤ 48 * k) _ _ _ _ (by omega)
    ⟨by omega, by simp [ed, found, nats], by simp [ed, found], by simp [ed, found], by simp⟩ ?_ ?_
  · rintro k it it' ⟨pl, pk, hs⟩ hk e' ⟨h0, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have step : found φ g l (k.val + 1 - l.done) = found φ g l (k.val - l.done) ++ ((l.pick φ g k.val).map (k.val, ·)).toList := by
      rw [show k.val + 1 - l.done = k.val - l.done + 1 by omega, found, List.range'_concat, List.filterMap_append,
        show l.done + 1 * (k.val - l.done) = k.val by omega]
      cases h : l.pick φ g k.val <;> simp [found, h]
    have f := found_le (φ := φ) (g := g) (l := l) (k.val - l.done)
    have l1 : pl.val.length ≤ 64 := by rw [← nats_length, h1, List.length_map]; omega
    have l2 : pk.val.length ≤ 64 := by rw [h2.length_eq, List.length_map]; omega
    have := usize_big
    simp only [stage.enter_loop0.body, e', bind_tc_ok]
    refine spec_bind (list_pick_spec hX hg hl k (by omega)) fun o ho => ?_
    rw [step]
    generalize l.pick φ g k.val = q at ho
    cases ho with
    | none => exact (spec_ok _).2 ⟨_, rfl, by omega, by simpa using h1, by simpa using h2, by simpa using h3, by dsimp only; omega⟩
    | @some p q hp =>
      simp only [lift, bind_tc_ok]
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun hs' e1 => ?_
      step as ⟨pl', e2⟩
      step as ⟨pk', e3⟩
      refine ⟨_, rfl, by omega, by simp only [e2, nats_append, h1]; simp [nats], ?_, by simp [e1, h3, hp.ctilde], by simp [e1]; omega⟩
      simp only [e3, Option.map_some, Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      exact List.rel_append h2 (.cons hp .nil)
  · rintro it it' ⟨pl, pk, hs⟩ e' ⟨-, h1, h2, h3, -⟩
    simp only [stage.enter_loop0.body, e', bind_tc_ok]
    rw [he, Nat.add_sub_cancel_left] at h1 h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3⟩
theorem enter_kits {τ} (ha : IsPool τ y a) (kit s : Usize) (hs : s.val ≤ 64) (hk : kit.val + s.val ≤ a.kits.length) (v : alloc.vec.Vec pool.Kit)
    (hv : v.val = []) : stage.enter_loop1 ⟨0#usize, s⟩ y kit v ⦃ p w =>
      p = y ∧ List.Forall₂ IsKit w.val (upTo s.val fun k => a.kits[kit.val + k]!) ⦄ := by
  have := ha.kits.2.2.2
  have := usize_big
  unfold stage.enter_loop1
  refine index_loop _ (fun k (w : alloc.vec.Vec pool.Kit) => List.Forall₂ IsKit w.val (upTo k fun k => a.kits[kit.val + k]!)) _ _ _ _ (by simp)
    (by simp [hv, upTo]) ?_ ?_
  · intro k it it' w hk' e h
    have lw : w.val.length = k.val := by rw [h.length_eq, upTo_length]
    simp only [stage.enter_loop1.body, e, bind_tc_ok]
    refine spec_bind (size_add _ _ (by omega)) fun i hi => spec_bind (vec_rel ha.kits.1 _ hi (by omega)) fun k1 h1 => ?_
    refine spec_bind (size_add _ _ (by omega)) fun j hj => spec_bind (vec_rel ha.kits.1 _ hj (by omega)) fun k2 h2 => ?_
    step as ⟨w', hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, upTo_succ]
    exact List.rel_append h (.cons ⟨h1.1, h2.2⟩ .nil)
  · intro it it' w e h
    simp only [stage.enter_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
theorem enter_erase (v : alloc.vec.Vec pool.Kit) {K : List Kit} (h : List.Forall₂ IsKit v.val K) (c e : Usize) (hc : c.val ≤ e.val)
    (he : e.val ≤ K.length) : stage.enter_loop2 ⟨c, e⟩ v ⦃ w =>
      List.Forall₂ IsKit w.val (K.mapIdx fun m k => if c.val ≤ m ∧ m < e.val then ⟨(0, 0), (0, 0)⟩ else k) ⦄ := by
  unfold stage.enter_loop2
  refine index_loop _ (fun i (w : alloc.vec.Vec pool.Kit) => c.val ≤ i ∧
    List.Forall₂ IsKit w.val (K.mapIdx fun m k => if c.val ≤ m ∧ m < i then ⟨(0, 0), (0, 0)⟩ else k)) _ _ _ _ hc ⟨le_rfl, ?_⟩ ?_ ?_
  · have : (K.mapIdx fun m k => if c.val ≤ m ∧ m < c.val then (⟨(0, 0), (0, 0)⟩ : Kit) else k) = K :=
      List.ext_getElem (by simp) fun i h1 h2 => by rw [List.getElem_mapIdx, if_neg (by omega)]
    rwa [this]
  · rintro m it it' w hm e' ⟨h0, h1⟩
    have lw : w.val.length = K.length := by rw [h1.length_eq, List.length_mapIdx]
    simp only [stage.enter_loop2.body, e', bind_tc_ok]
    step as ⟨k, back, hk, hb⟩
    refine spec_bind (kit_zeroize_spec _) fun k' hk' => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [hb]
    refine List.forall₂_iff_get.2 ⟨by simp [lw], fun i i1 i2 => ?_⟩
    have := (List.forall₂_iff_get.1 h1).2 i (by simpa using i1) (by simpa using i2)
    simp only [List.get_eq_getElem, List.getElem_mapIdx, alloc.vec.Vec.set_val_eq, List.getElem_set] at this ⊢
    by_cases d : m.val = i
    · rw [if_pos d, if_pos (by omega)]; exact hk'
    · rw [if_neg d]
      have e : (c.val ≤ i ∧ i < m.val + 1) = (c.val ≤ i ∧ i < m.val) := propext (by omega)
      simpa only [e] using this
  · rintro it it' w e' ⟨-, h⟩
    simp only [stage.enter_loop2.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The own value of group m at place k of the stage. -/
def valueAt (g : Group) (a : Pool) (l : Listing) (pl : List ℕ) (pk : List Pick) (ks : List Kit) (k m : ℕ) : ℕ :=
  (((if m = 0 then (ks[k]!).mask.1 else (ks[k]!).mask.2 : ℕ) + g.τ.row.count ((l.attempts[pl[k]!]!).drawn[m]!).y (pk[k]!).c a.shares[m]!
    ((l.attempts[pl[k]!]!).drawn[m]!).noise) % g.τ.row.G).toNat
section
variable (hf : g.τ.form = .three) (hg : IsGroup z g) (ha : IsPool g.τ y a) (hl : IsListing g.τ x l) {pl : List ℕ} {pk : List Pick} {ks : List Kit}
  {places : alloc.vec.Vec Usize} {picks : alloc.vec.Vec group.Pick} {kits : alloc.vec.Vec pool.Kit} (h1 : nats places.val = pl)
  (h2 : List.Forall₂ (IsPick g.τ) picks.val pk) (h3 : List.Forall₂ IsKit kits.val ks) (l2 : pk.length = pl.length)
  (l3 : ks.length = pl.length) (hp : ∀ p ∈ pl, p < l.attempts.length)
include hf hg ha hl h1 h2 h3 l2 l3 hp
theorem enter_place (o : alloc.vec.Vec (Array U8 2#usize)) (ho : o.val.length = pl.length) (k : Usize) (hk : k.val < pl.length) :
    stage.enter_loop3_loop0 ⟨0#usize, 2#usize⟩ z y.shares x.attempts places picks kits o k ⦃ z' kits' o' => z' = z ∧ kits' = kits ∧
      o'.val.length = pl.length ∧ (∀ j, j ≠ k.val → o'.val[j]! = o.val[j]!) ∧
      ∀ m < 2, ((o'.val[k.val]!).val[m]!).val = valueAt g a l pl pk ks k.val m ⦄ := by
  obtain ⟨-, -, -, s2, -⟩ := ha.three hf
  have pk' : pl[k.val]! < l.attempts.length := by rw [getElem!_pos pl k.val hk]; exact hp _ (List.getElem_mem hk)
  obtain ⟨hb, -⟩ := circle_of hg.terms.row.1 (three_row hg.terms.fit hf)
  unfold stage.enter_loop3_loop0
  refine index_loop _ (fun i (s : alloc.vec.Vec pool.Kit × alloc.vec.Vec (Array U8 2#usize)) => s.1 = kits ∧ s.2.val.length = pl.length ∧
    (∀ j, j ≠ k.val → s.2.val[j]! = o.val[j]!) ∧ ∀ m < i, ((s.2.val[k.val]!).val[m]!).val = valueAt g a l pl pk ks k.val m)
    _ _ _ _ (by simp) ⟨rfl, ho, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro m it it' ⟨_, v⟩ hm e ⟨rfl, e1, e2, e3⟩
    have hm : m.val < 2 := hm
    dsimp only at e1 e2 e3 h3
    simp only [stage.enter_loop3_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (vec_at _ _ (by rw [← nats_length, h1]; exact hk)) fun i hi => ?_
    refine spec_bind (vec_rel hl.attempts.1 _ (by rw [hi, ← nats_at, h1]) pk') fun t ht => ?_
    have d2 : (l.attempts[pl[k.val]!]!).drawn.length = 2 := by rw [ht.drawn.2, Terms.own, if_pos hf]
    refine spec_bind (vec_rel ht.drawn.1 _ rfl (by omega)) fun d hd => spec_bind (vec_rel h2 _ rfl (by omega)) fun p hp' => ?_
    refine spec_bind (vec_rel ha.shares.1 _ rfl (by omega)) fun s hs => spec_bind (times_spec _ _ hp'.c.2 hs (by decide)) fun w hw => ?_
    have ps : g.τ.row.Passes a.shares[m.val]! := ha.shares.2.2 hf _ (by rw [getElem!_pos a.shares m.val (by omega)]; exact List.getElem_mem _)
    rw [hp'.c.1] at hw
    refine spec_bind (count_spec hg hf hd.y hw ps (hp'.filter hf) (hp'.c.1 ▸ hp'.c.2.1) (hp'.c.1 ▸ hp'.c.2.2) hd.noise) fun c hc => ?_
    refine spec_bind (vec_rel h3 _ rfl (by omega)) fun q hq => spec_bind (array_at _ _ (by simpa using hm)) fun r hr => ?_
    refine spec_bind (circle_spec hg.terms.row) fun n hn => spec_bind (size_sub _ _ (by rw [hn]; exact (Row.G_le hg.terms.row.1).1)) fun n' hn' => ?_
    refine spec_bind (vec_put _ _ (by omega)) fun ⟨u, back⟩ ⟨hu, hb'⟩ => spec_bind (array_put _ _ _ (by simpa using hm)) fun u' hu' => ?_
    have er : r.val = if m.val = 0 then (ks[k.val]!).mask.1 else (ks[k.val]!).mask.2 := by
      rw [hr]
      split
      · rename_i c; rw [c]; exact (two_at hq.1).1
      · rw [show m.val = 1 by omega]; exact (two_at hq.1).2
    have ev : (core.num.U8.wrapping_add r (IScalar.hcast .U8 c) &&& UScalar.cast .U8 n').val = valueAt g a l pl pk ks k.val m.val := by
      have en : (UScalar.cast .U8 n').val = 2 ^ g.τ.row.bits - 1 := by
        rw [UScalar.cast_val_eq, hn', hn, Row.G]; rcases hb with b | b <;> rw [b] <;> rfl
      rw [and_low en, core.num.U8.wrapping_add_val_eq, size_eq, IScalar.hcast_val_eq, valueAt, ← er, ← hc, Row.G]
      simp only [UScalarTy.numBits]
      rcases hb with b | b <;> rw [b] <;> omega
    have l2' : u.val.length = 2 := u.property
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [hb', e1], fun j hj => ?_, fun j hj => ?_⟩
    · dsimp only
      rw [hb', set_at _ _ _ (by omega), if_neg hj]; exact e2 j hj
    · dsimp only
      rw [hb', set_at _ _ _ (by omega), if_pos rfl, hu', set_at _ _ _ (by omega)]
      split
      · rename_i c; rw [ev, c]
      · rw [hu]; exact e3 j (by omega)
  · rintro it it' ⟨_, v⟩ e ⟨rfl, e1, e2, e3⟩
    simp only [stage.enter_loop3_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, e1, e2, e3⟩
theorem enter_values (o : alloc.vec.Vec (Array U8 2#usize)) (ho : o.val.length = pl.length) (s : Usize) (hs : s.val = pl.length) :
    stage.enter_loop3 ⟨0#usize, s⟩ z y.shares x.attempts places picks kits o ⦃ kits' o' => kits' = kits ∧
      o'.val.map (nats ·.val) = upTo s.val fun k => [valueAt g a l pl pk ks k 0, valueAt g a l pl pk ks k 1] ⦄ := by
  unfold stage.enter_loop3
  refine index_loop _ (fun i (u : group.Group × alloc.vec.Vec pool.Kit × alloc.vec.Vec (Array U8 2#usize)) => u.1 = z ∧ u.2.1 = kits ∧
    u.2.2.val.length = pl.length ∧ ∀ k < i, ∀ m < 2, ((u.2.2.val[k]!).val[m]!).val = valueAt g a l pl pk ks k m)
    _ _ _ _ (by simp) ⟨rfl, rfl, ho, by simp⟩ ?_ ?_
  · rintro k it it' ⟨z', kits', v⟩ hk e ⟨e0, e1, e2, e3⟩
    dsimp only at e0 e1 e2 e3
    subst z' kits'
    simp only [stage.enter_loop3.body, e, bind_tc_ok]
    refine spec_bind (enter_place hf hg ha hl h1 h2 h3 l2 l3 hp v e2 k (by omega)) fun ⟨_, _, v'⟩ ⟨c0, c1, c2, c3, c4⟩ =>
      (spec_ok _).2 ⟨_, rfl, c0, c1, c2, fun j hj m hm => ?_⟩
    by_cases c : j = k.val
    · rw [c]; exact c4 m hm
    · dsimp only
      rw [c3 j c]; exact e3 j (by omega) m hm
  · rintro it it' ⟨z', kits', v⟩ e ⟨e0, e1, e2, e3⟩
    simp only [stage.enter_loop3.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, e1, List.ext_getElem (by simp [hs]; exact e2) fun k k1 k2 => ?_⟩
    have hk : k < s.val := by simpa using k2
    have k3 : k < v.val.length := by simpa using k1
    have := e3 k hk
    dsimp only at this
    rw [getElem!_pos v.val k k3] at this
    simp only [List.getElem_map, upTo, List.getElem_range]
    exact nats_upTo (n := 2) (v.val[k]).property this
end
theorem enter_spec (hX : Computes φ) (hf : g.τ.form = .three) (hg : IsGroup z g) (ha : IsPool g.τ y a)
    (hl : IsListing g.τ x l) (n kit : Usize) (hn : l.done + n.val ≤ l.attempts.length) (hc : a.counter ≤ kit.val)
    (hk : kit.val + n.val ≤ a.kits.length) (ho : l.last ≠ .released) : stage.enter z y x n kit ⦃ y' x' =>
      IsPool g.τ y' (enter φ g a l n.val kit.val).1 ∧ IsListing g.τ x' (enter φ g a l n.val kit.val).2 ⦄ := by
  have l64 := hl.attempts.2
  have k4 := ha.kits.2.2.2
  have ed := hl.done.1
  have fl := found_le (φ := φ) (g := g) (l := l) n.val
  unfold stage.enter
  refine spec_bind (size_add _ _ (by omega)) fun e he => ?_
  refine spec_bind (enter_picks hX hg hl e (by rw [he, ed]) hn) fun ⟨places, picks, hashes⟩ ⟨h1, h2, h3⟩ => ?_
  have es : (alloc.vec.Vec.len places).val = (found φ g l n.val).length := by rw [vec_len_val, ← nats_length, h1, List.length_map]
  simp only [wiped_new, bind_tc_ok, kept_eq, if_true, lift, full_at]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (array_clone _)) fun o ⟨_, lo⟩ => ?_
  refine spec_bind (enter_kits ha kit _ (by omega) (by omega) _ rfl) fun ⟨y', kits⟩ ⟨e0, h4⟩ => ?_
  subst y'
  have ec : (core.convert.num.FromUsizeU16.from y.counter).val = a.counter := by rw [← ha.kits.2.1]; simp
  refine spec_bind (size_add _ _ (by omega)) fun i2 e2 => spec_bind (enter_erase _ ha.kits.1 _ i2 (by omega) (by omega)) fun w hw => ?_
  refine spec_bind (size_add _ _ (by omega)) fun i3 e3 => ?_
  refine spec_bind (enter_values hf hg ha hl h1 h2 h4 (by simp) (by simp [es]) (fun p hp => ?_) o (by simpa [es] using lo) _ (by simp [es]))
    fun ⟨_, o'⟩ ⟨e1, h5⟩ => ?_
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (found_lt q hq).trans_le hn
  subst e1
  refine spec_bind (h_lit hX .Three "stage") fun f hf' => spec_bind (part_spec hX hf' _) fun f1 g1 => spec_bind (word_spec hX g1 _) fun f2 g2 =>
    spec_bind (word_spec hX g2 _) fun f3 g3 => spec_bind (part_spec hX g3 _) fun f4 g4 => spec_bind (secret_spec hX g4 _) fun d hd => ?_
  refine spec_bind (size_add _ _ (by omega)) fun i7 e7 => (spec_ok _).2 ?_
  rw [word_cast _ (by omega), word_cast _ (by omega), to_slice_val, deref_val, h3, hl.stage.1.names.1] at hd
  rw [es] at h4 h5 e2 e3
  rw [ec, e2] at hw
  have G0 : (0 : ℤ) < g.τ.row.G := by exact_mod_cast (Row.G_le hg.terms.row.1).1
  refine ⟨⟨ha.fit, ha.names, ha.set, ha.places, ha.links, ha.shares, ha.attempts, ⟨hw, by rw [word_cast _ (by omega), e3]; rfl, ?_, ?_⟩, ha.link⟩,
    ⟨hl.names, hl.slots, hl.attempts, ⟨by rw [e7, ed]; rfl, hn⟩, ⟨⟨⟨hd, hl.stage.1.names.2⟩, ⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h4, ?_⟩, ?_, ?_, ?_⟩, ?_,
      fun h => absurd h ho⟩, ⟨hl.chain.1, hl.chain.2.1.trans (Nat.le_add_right ..), fun b hb => (hl.chain.2.2 b hb).trans_le (Nat.le_add_right ..)⟩,
      hl.far⟩⟩
  · show kit.val + (found φ g l n.val).length ≤ (List.mapIdx _ a.kits).length
    rw [List.length_mapIdx]; omega
  · show (List.mapIdx _ a.kits).length ≤ 4096
    rwa [List.length_mapIdx]
  · show ((found φ g l n.val).map (·.1)).length ≤ 64
    rw [List.length_map]; omega
  · simp [enter]
  · simp [enter]
  · refine h5.trans ?_
    simp only [enter, upTo, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    have hk : k < (found φ g l n.val).length := List.mem_range.1 hk
    have a1 : ((found φ g l n.val).map (·.1))[k]! = ((found φ g l n.val)[k]!).1 := by simp [hk]
    have a2 : ((found φ g l n.val).map (·.2))[k]! = ((found φ g l n.val)[k]!).2 := by simp [hk]
    have a3 := upTo_get (fun k => a.kits[kit.val + k]!) hk
    simp only [upTo] at a3
    simp only [valueAt, a1, a2, a3, if_true, one_ne_zero, if_false, Function.comp]
    simp only [found]
  · simp [enter]
  · intro v hv
    simp only [enter, upTo, List.mem_map] at hv
    obtain ⟨k, -, rfl⟩ := hv
    simp only [enter]
    exact ⟨(Int.toNat_lt (Int.emod_nonneg _ G0.ne')).2 (Int.emod_lt_of_pos _ G0), (Int.toNat_lt (Int.emod_nonneg _ G0.ne')).2 (Int.emod_lt_of_pos _ G0)⟩
  · intro k hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hk
    exact found_lt q hq
end Refine.Ogive
