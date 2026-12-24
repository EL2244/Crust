import Refine.SeedEngineFirm.Proof.Dispute.Mine
import Refine.SeedEngineFirm.Proof.Dispute.Spots
import Refine.SeedEngineFirm.Proof.Dispute.Folds
/-! # The pads of a pair on its sum places -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {a : answer.Own T} {o : Own R}

open Proof.Vectors in
theorem mem_singles {P : Plan} (L : List ℕ) (init : List Load) : let all := L.foldl (init := init) fun out p =>
    out ++ [single P p (out.filter (·.word.isSome)).length]; (∀ l ∈ init, l ∈ all) ∧ ∀ p ∈ L, ∃ w, single P p w ∈ all := by
  induction L generalizing init with
  | nil => exact ⟨fun _ h => h, by simp⟩
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih (init ++ [single P a (init.filter (·.word.isSome)).length])
    refine ⟨fun l m => h1 l (by simp [m]), fun p m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨_, h1 _ (List.mem_append_right _ (List.mem_singleton_self _))⟩, h2 p m]
/-- A sum place has its own vector. -/
theorem sum_carrier {len} (h : Facts b len) {s} (hs : s ∈ summed b.P) : ∃ c, carrier b.P s.place.val = some c ∧ ¬ c.load.Packed ∧
    (step b.P s.place.val).ring = .Residue := by
  obtain ⟨-, hp, kind, bare, -⟩ := h.sums.2 s hs
  obtain ⟨r1, r2⟩ := round_facts h hp
  have ok := h.plan.1.steps _ hp
  have pk : (step b.P s.place.val).packed = none := by
    cases e : (step b.P s.place.val).packed with
    | none => rfl
    | some k => simpa [kind] using (ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k e).2.2.2.2.2
  have ring : (step b.P s.place.val).ring = .Residue := by
    have := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [kind] at this; exact this.1
  obtain ⟨w, hw⟩ := (mem_singles (P := b.P) ((places b.P (step b.P s.place.val).round.val).filter fun p => (step b.P p).packed = none)
    (bundles b.P _)).2 s.place.val (List.mem_filter.2 ⟨(h.plan.1.toFramed.mem_places r1 r2).2 ⟨hp, rfl⟩, by simpa using pk⟩)
  cases e : carrier b.P s.place.val with
  | some c => exact ⟨c, rfl, fun k => by simpa [pk] using (carrier_facts h hp e).2.2.2.2.2.1.1 k, ring⟩
  | none =>
    rw [carrier_eq, List.findSome?_eq_none_iff] at e
    obtain ⟨i, hi, ei⟩ := List.getElem_of_mem (show single b.P s.place.val w ∈ loads b.P _ from hw)
    have := e (single b.P s.place.val w, i) (List.mem_zipIdx_iff_getElem?.2 (by simp [← ei]))
    simp [firstIn, single, kind, bare, h.plan.2.1] at this
theorem label_spec (hu : Sees u b) (h : Facts b u.views.val.length) (setup) (p : Usize) (hp : p.val < b.P.steps.val.length) :
    answer.label u setup p ⦃ L => L.setup = setup ∧ L.«class» = classAt (step b.P p.val).ring ∧ L.round = (step b.P p.val).round ∧
      bytes L.view.val = b.views ((step b.P p.val).round.val - 1) ⦄ := by
  obtain ⟨r1, r2⟩ := round_facts h hp
  have := h.plan.2.2.2.2.1
  unfold answer.label
  rw [hu.1]
  refine spec_bind (step_at _ hp) fun s es => ?_
  subst es
  step as ⟨i, ei⟩
  step as ⟨g, eg⟩
  simp only [class_of_eq, bind_tc_ok, spec_ok, true_and]
  rw [← ei, ← hu.2.2.1 _ (by omega), Slots.view, eg, getElem!_pos _ _ (by simp; omega), List.getElem_map]
theorem pair_of {β : Type} (me l : Usize) (h1 : me.val < 32) (h2 : l.val < 32) (ne : l.val ≠ me.val) {f : U32 → Result β} {post}
    (h : ∀ p : U32, p.val = 2 ^ me.val + 2 ^ l.val → f p ⦃ post ⦄) :
    (do let i ← 1#u32 <<< me; let j ← 1#u32 <<< l; let p ← lift (i ||| j); f p) ⦃ post ⦄ := by
  have one : ∀ n : Usize, n.val < 32 → (1#u32 <<< n : Result U32) ⦃ x => x.val = 2 ^ n.val ⦄ := fun n hn => by
    step as ⟨x, ex⟩
    rw [ex, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hn)
  refine spec_bind (one me h1) fun i ei => spec_bind (one l h2) fun j ej => ?_
  simp only [lift, bind_tc_ok]
  refine h _ ?_
  rw [UScalar.val_or, ei, ej]
  rcases Nat.lt_or_gt_of_ne ne with c | c
  · rw [← Nat.mul_one (2 ^ me.val), Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) c)]
  · rw [Nat.or_comm, Nat.add_comm, ← Nat.mul_one (2 ^ l.val), Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) c)]
theorem Mine.number (h : Mine C I u v a o) : a.me.val = o.me ∧ o.me < v.P.terms.n.val ∧ o.me < 32 := by
  have m := h.own.names.2.1
  rw [mem_members] at m
  refine ⟨h.own.names.1, ?_, m.1⟩
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.framed.preparers_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at m
  exact absurd m.2 (by simp)
theorem pair_bit {me l : ℕ} (ne : l ≠ me) : (2 ^ me + 2 ^ l).testBit l := by
  rcases Nat.lt_or_gt_of_ne ne with c | c
  · rw [Nat.testBit_two_pow_add_gt c]; simp
  · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) c)]; rfl
theorem sender_lt {P : Plan} (h : Framed P) {p l} (hp : p < P.steps.val.length) (hl : (step P p).senders.val.testBit l) : l < P.terms.n.val := by
  have m := h.sender_prepares hp hl
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.preparers_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at m
  cases m
theorem key_at (h : Mine C I u v a o) (l : Usize) (hl : l.val < v.P.terms.n.val) :
    Batch.Proof.cell a.crew.pairs l ⦃ k => bytes k.val = o.pairs l.val ⦄ :=
  spec_mono (vec_get _ l (h.own.pairs.1 ▸ hl)) fun k e => by
    rw [← h.own.pairs.2 _ hl, e, getElem!_pos (keyList _) _ (by simpa [keyList, h.own.pairs.1] using hl)]; simp [keyList]
/-- The pad with holder l on a lane of a sum place, as a number. -/
def padNat (v : View R) (o : Own R) (l : ℕ) (a : ℕ × ℕ) : ℕ := let p := (summed v.P)[a.1]!.place.val
  (carrier v.P p).elim 0 fun c => number (spotValue o.setup (o.pairs l) (siteOf v.P v.rid v.views p c a.2 (2 ^ o.me + 2 ^ l)))
theorem pad_eq {P : Plan} (L : Laws C P I) (l x) : pad C v o l x = small C (padNat v o l x) := by
  unfold pad padNat
  dsimp only
  cases carrier v.P _
  exacts [L.zero.2.1.symm, rfl]
theorem pads_at_spec (h : Mine C I u v a o) (l p i n : Usize) (ne : l.val ≠ o.me) {k} (hk : k ∈ sharedPlaces v.P (2 ^ o.me + 2 ^ l.val))
    (hp : p = (summed v.P)[k]!.place) (h0 : 0 < n.val) (hn : i.val + n.val ≤ sumLanes v.P k) : answer.Own.pads_at I a u l p i n ⦃ r =>
      ∃ w, r = some w ∧ nats w.val = (List.range' i.val n.val).map (fun j => padNat v o l.val (k, j)) ∧ ∀ x ∈ w.val, x.val < SeedEngine.q ⦄ := by
  have W := h.words
  obtain ⟨m1, m2, m3⟩ := h.number
  have nle := h.framed.n_le
  rw [sharedPlaces_eq, List.mem_filter, List.mem_range, decide_eq_true_eq, ← hp] at hk
  rw [sumLanes, ← hp] at hn
  have mem := bang_mem hk.1
  obtain ⟨c, hc, np, ring⟩ := sum_carrier h.facts mem
  obtain ⟨-, lt, kind, -⟩ := h.facts.sums.2 _ mem
  rw [← hp] at hc ring lt kind
  have hl : l.val < v.P.terms.n.val := sender_lt h.framed lt (by
    have := pair_bit ne
    rw [← hk.2, Nat.testBit_and, Bool.and_eq_true] at this
    exact this.1)
  have er := (carrier_facts h.facts lt hc).2.2.1.trans ring
  have pd : ∀ j < (step v.P p.val).count.val, Padded v.P p.val j := fun j hj => ⟨lt, hj, .inr (.inr kind)⟩
  let s (j n : ℕ) : Site := ⟨v.rid, v.views ((step v.P p.val).round.val - 1), .Long, 2 ^ o.me + 2 ^ l.val, (step v.P p.val).round.val,
    padAt c.loads c.i (2 ^ o.me + 2 ^ l.val) + j, n, 1⟩
  have site : ∀ j, siteOf v.P v.rid v.views p.val c j (2 ^ o.me + 2 ^ l.val) = s j 1 := fun j => by
    simp [siteOf, offsets, er, np, classOf, classAt, s]
  unfold answer.Own.pads_at
  refine pair_of _ _ (by omega) (by omega) (by omega) fun B eB => ?_
  rw [m1] at eB
  rw [h.sees.1]
  refine spec_bind (carrier_spec W h.facts p lt) fun r er => ?_
  rw [hc] at er
  cases er
  rename_i y ey
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (spot_of W h.facts hc ey i B (pd _ (by omega))) fun t et => spec_bind (label_spec h.sees h.facts _ p lt) fun L eL => ?_
  obtain ⟨l1, l2, l3, l4⟩ := eL
  rw [eB, site] at et
  refine spec_bind (key_at h l hl) fun key ek => ?_
  simp only [lift, bind_tc_ok]
  have bd := (h.facts.sites p.val (i.val + n.val - 1) (2 ^ o.me + 2 ^ l.val) (pd _ (by omega)) c hc).2.2.2.2
  have := (h.framed.sized lt).count
  rw [cap_eq] at this
  rw [site] at bd
  simp only [s, reduceCtorEq, if_false] at bd
  refine spec_bind (values_inside W L _ _ _ [s i.val n.val] _ (.cons ⟨rfl, et.2.1, rfl, rfl⟩ .nil) rfl (by simp [nats, eB, s])
    (by simp [cap_eq]) (by simp [valueBytes, valueBits, s, classNo]; omega) (by rw [l2, ring]; simp [classAt, classOf]) ?_) fun z ez => ?_
  · simp only [List.mem_singleton, forall_eq, Inside, s, l2, l3, l4, ring]
    exact ⟨⟨h0, by omega, by omega⟩, rfl, trivial, trivial⟩
  let x := padValue (o.pairs l.val) (padInput o.setup (s 0 0).round (s 0 0).view .Long (s 0 0).set) .Long
  have lt' : ∀ e ∈ picked (s i.val n.val) x, e < SeedEngine.q := fun e m => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    simp only [s, reduceCtorEq, if_false]
    exact padValue_long ..
  have ez : bytes z.deref.val = pack 23 (picked (s i.val n.val) x) := by
    rw [deref_val, ez, l1, h.own.names.2.2]; simp [ek]; rfl
  refine spec_bind (take_residues_spec W _ n (by omega)) fun t et => ?_
  have := Codes.unpackQ_pack lt'
  rw [show (picked (s i.val n.val) x).length = n.val by simp [picked, s], ← ez] at this
  rw [this] at et
  rcases Take.cases et with ⟨-, k⟩ | ⟨w, _, rfl, k, ew⟩
  · cases k
  obtain rfl := Option.some.inj k
  replace ew : nats w.val = _ := ew
  refine (spec_ok _).2 ⟨w, rfl, ?_, fun e m => lt' _ (ew ▸ List.mem_map_of_mem m)⟩
  rw [ew, picked, List.range'_eq_map_range, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  have := padValue_long (o.pairs l.val) (padInput o.setup (s 0 0).round (s 0 0).view .Long (s 0 0).set) (padAt c.loads c.i (2 ^ o.me + 2 ^ l.val) + (i.val + j))
  simp only [Function.comp, padNat, ← hp, hc, Option.elim_some, site, spotValue, pack, number_le]
  simp only [s, valueBits, classNo, SeedEngine.q] at this ⊢
  simp [x, s, Nat.add_assoc]
  omega

theorem shared_step (P : Plan) (pair : ℕ) {k} (hk : k < (sharedPlaces P pair).length) (a z : ℕ) :
    let B := before (sharedPlaces P pair) (sumLanes P)
    range' (shared P pair) a (min z (B (k + 1))) = range' (shared P pair) a (min z (B k)) ++
      (List.range' (max a (B k) - B k) (min z (B (k + 1)) - max a (B k))).map ((sharedPlaces P pair)[k], ·) := by
  intro B
  have e : B (k + 1) = B k + sumLanes P (sharedPlaces P pair)[k] := before_succ _ _ hk
  have eB : before (sharedPlaces P pair) (sumLanes P) k = B k := rfl
  by_cases c : max a (B k) < min z (B (k + 1))
  · have : range' (shared P pair) (max a (B k)) (min z (B (k + 1))) =
        (List.range' (max a (B k) - B k) (min z (B (k + 1)) - max a (B k))).map ((sharedPlaces P pair)[k], ·) := by
      rw [shared_eq, range'_flat _ _ (size := sumLanes P) (by simp) hk (le_max_right ..) (by rw [← e]; exact min_le_right ..), eB,
        range'_range _ _ (by omega)]
      congr 2; omega
    rw [← this]
    rcases le_total a (B k) with d | d
    · rw [max_eq_right d, min_eq_right (by omega : B k ≤ z), ← range'_append _ d (by omega)]
    · rw [max_eq_left d, range'_nil _ (by omega : min z (B k) ≤ a), List.nil_append]
  · rw [show min z (B (k + 1)) - max a (B k) = 0 by omega, List.range'_zero, List.map_nil, List.append_nil]
    rcases le_total a (B k) with d | d
    · congr 1; omega
    · rw [range'_nil _ (by omega), range'_nil _ (by omega)]
theorem IsShared.at {P : Plan} {pair l} {x : Slice Usize} (h : IsShared P pair l x.val) (k : Usize) (hk : k.val ≤ l.length) :
    Slice.index_usize x k ⦃ r => r.val = before (sharedPlaces P pair) (sumLanes P) k.val ⦄ := by
  have : x.val.length = l.length + 1 := by simpa using congrArg List.length h.2
  step as ⟨r, e⟩
  rw [e, ← nats_get, h.2, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range]; rfl
theorem IsShared.cell {P : Plan} {pair l} {x : alloc.vec.Vec Usize} (h : IsShared P pair l x.val) (k : Usize) (hk : k.val ≤ l.length) :
    Batch.Proof.cell x k ⦃ r => r.val = before (sharedPlaces P pair) (sumLanes P) k.val ⦄ :=
  spec_mono (nats_at h.2 k (by simp; omega)) fun r e => by rw [e, List.getElem_map, List.getElem_range]; rfl
theorem Sees.eta (h : Sees u b) : (⟨b.P, u.store, u.rid, u.views, u.without⟩ : sums.View) = u := h.1 ▸ rfl
theorem within_spec {P : Plan} {pair l} {x : Slice Usize} (h : IsShared P pair l x.val) (k a z : Usize) (hk : k.val < l.length) :
    answer.within x k a z ⦃ f e => f.val = max a.val (before (sharedPlaces P pair) (sumLanes P) k.val) ∧
      e.val = min z.val (before (sharedPlaces P pair) (sumLanes P) (k.val + 1)) ⦄ := by
  have : x.val.length = l.length + 1 := by simpa using congrArg List.length h.2
  unfold answer.within
  refine spec_bind (h.at k hk.le) fun i ei => spec_bind (Pₘ := fun f => f.val = max a.val i.val) ?_ fun f ef => ?_
  · split
    · simp only [spec_ok]; scalar_tac
    · exact spec_mono (h.at k hk.le) fun r e => by scalar_tac
  step as ⟨j, ej⟩
  refine spec_bind (h.at j (by omega)) fun y ey => ?_
  rw [← ei, ← ej, ← ey]
  split
  · exact (spec_ok _).2 ⟨ef, by scalar_tac⟩
  · step as ⟨j', ej'⟩
    exact spec_bind (h.at j' (by omega)) fun y' ey' => (spec_ok _).2 ⟨ef, by rw [ej', ← ej, ← ey] at ey'; scalar_tac⟩

end Refine.SeedEngineFirm.Dispute
