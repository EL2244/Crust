import Refine.SeedEngineFirm.Proof.Dispute.PadsHear
import Refine.SeedEngineFirm.Proof.Crew
/-! # The sets under a lane, and all answers on pads -/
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

variable {a : walk.pads.Under} {p i e : ℕ} {c : Carrier} {sets : List ℕ} {base : field.Base} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))}
  {y : List Bytes}
theorem pair_members {j k : ℕ} (hj : j < 32) (hk : k < 32) : members (2 ^ j ||| 2 ^ k) = {j, k} := by
  ext l
  simp only [SeedEngine.members, mem_filter, mem_range, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, mem_insert, mem_singleton]
  omega
theorem pair_add {j k : ℕ} (h : j < k) : 2 ^ j ||| 2 ^ k = 2 ^ j + 2 ^ k := by
  rw [Nat.or_comm, Nat.add_comm]; simpa using (Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by omega) h) 1).symm
theorem pair_in {U j k : ℕ} (hj : U.testBit j) (hk : U.testBit k) : (2 ^ j ||| 2 ^ k) &&& U = 2 ^ j ||| 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun l => ?_
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases a : j = l <;> by_cases b : k = l <;> simp_all
theorem pairs_spec (W : Words64) {U n : ℕ} (hU : U < 2 ^ n) (hn : n ≤ 32) (s : Slice Usize) (hs : nats s.val = listed U) : walk.pads.pairs s ⦃ r =>
    (nats r.val).Nodup ∧ ∀ B, B ∈ nats r.val ↔ B ∈ (List.range (2 ^ n)).filter fun B => (members B).card = 2 ∧ B &&& U = B ⦄ := by
  have um := umax W
  have l32 := listed_le U
  have ls : s.val.length = (listed U).length := by simp [← hs]
  have sq := Nat.mul_le_mul l32 l32
  set m := (listed U).length
  let f (k : ℕ) := 2 ^ (listed U)[k / m]! ||| 2 ^ (listed U)[k % m]!
  have at' : ∀ k < m, (listed U)[k]! < 32 ∧ U.testBit (listed U)[k]! := fun k hk => mem_listed.1 (by rw [getElem!_pos (listed U) _ hk]; exact List.getElem_mem _)
  have mono : ∀ j k, j < k → k < m → (listed U)[j]! < (listed U)[k]! := fun j k h hk => by
    rw [getElem!_pos (listed U) k hk, getElem!_pos (listed U) j (by omega)]; exact List.pairwise_iff_getElem.1 (listed_sorted U) j k _ _ h
  have inj : ∀ j < m, ∀ k < m, (listed U)[j]! = (listed U)[k]! → j = k := fun j hj k hk e => by
    rcases lt_trichotomy j k with c | c | c
    exacts [absurd e (mono _ _ c hk).ne, c, absurd e (mono _ _ c hj).ne']
  unfold walk.pads.pairs walk.pads.pairs_loop
  refine spec_bind (Usize.mul_spec (by simp [ls]; omega)) fun t et => ?_
  have et : t.val = m * m := by simpa [ls] using et
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => nats o.val = ((List.range k).filter fun k => k / m < k % m).map f) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' o hk e ho
    have m0 : 0 < m := Nat.pos_of_ne_zero fun z => by simp [z] at et; omega
    have k1 : k.val / m < m := Nat.div_lt_of_lt_mul (by omega)
    have k2 := Nat.mod_lt k.val m0
    have lo : o.val.length ≤ k.val := by
      have := congrArg List.length ho
      simp only [nats_length, List.length_map] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp)
    simp only [walk.pads.pairs_loop.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step as ⟨i3, e3⟩
    simp only [Slice.len_val, ls] at e1 e3
    rw [List.range_succ, List.filter_append, List.map_append, List.filter_singleton, cond_eq_ite]
    split
    · next z =>
      step as ⟨i5, e5⟩
      simp only [Slice.len_val, ls] at e5
      step as ⟨j, ej⟩
      have ej : j.val = (listed U)[k.val / m]! := by rw [← hs, nats_get (by omega)]; simp [ej, e5]
      refine spec_bind (one_shift j (ej ▸ (at' _ k1).1)) fun w1 h1 => ?_
      step as ⟨i9, e9⟩
      simp only [Slice.len_val, ls] at e9
      step as ⟨j', ej'⟩
      have ej' : j'.val = (listed U)[k.val % m]! := by rw [← hs, nats_get (by omega)]; simp [ej', e9]
      refine spec_bind (one_shift j' (ej' ▸ (at' _ k2).1)) fun w2 h2 => ?_
      step as ⟨o', eo⟩
      refine ⟨_, rfl, ?_⟩
      rw [if_pos (by simpa [← e1, ← e3] using z), eo, ← ho]; simp [nats, f, h1, h2, ej, ej']
    · next z => exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by simpa [← e1, ← e3] using z)]; simpa using ho⟩
  intro it it' o e ho
  simp only [walk.pads.pairs_loop.body, e, bind_tc_ok]
  rw [et] at ho
  have parts : ∀ k ∈ (List.range (m * m)).filter fun k => k / m < k % m, k / m < k % m ∧ k % m < m := fun k hk => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hk
    exact ⟨by simpa using h2, Nat.mod_lt _ (Nat.pos_of_ne_zero fun z => by simp [z] at h1)⟩
  refine (spec_ok _).2 ⟨_, rfl, ho ▸ (List.nodup_range.filter _).map_on fun k hk k' hk' q => ?_, fun B => ho ▸ ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := parts k hk
    obtain ⟨b1, b2⟩ := parts k' hk'
    have q := congrArg SeedEngine.members q
    rw [pair_members (at' _ (by omega)).1 (at' _ a2).1, pair_members (at' _ (by omega)).1 (at' _ b2).1] at q
    have u1 := mono _ _ a1 a2
    have u2 := mono _ _ b1 b2
    have s1 : (listed U)[k / m]! ∈ ({(listed U)[k' / m]!, (listed U)[k' % m]!} : Finset ℕ) := q ▸ by simp
    have s2 : (listed U)[k % m]! ∈ ({(listed U)[k' / m]!, (listed U)[k' % m]!} : Finset ℕ) := q ▸ by simp
    simp only [mem_insert, mem_singleton] at s1 s2
    rw [← Nat.div_add_mod k m, ← Nat.div_add_mod k' m, inj (k / m) (by omega) (k' / m) (by omega) (by omega), inj _ a2 _ b2 (by omega)]
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    obtain ⟨a1, a2⟩ := parts k hk
    have i := pair_in (at' (k / m) (by omega)).2 (at' _ a2).2
    refine List.mem_filter.2 ⟨List.mem_range.2 ((i ▸ Nat.and_le_right).trans_lt hU), decide_eq_true ⟨?_, i⟩⟩
    rw [pair_members (at' _ (by omega)).1 (at' _ a2).1, card_pair (mono _ _ a1 a2).ne]
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    obtain ⟨h2, h3⟩ := of_decide_eq_true h2
    have key : ∀ j k, j < k → members B = {j, k} → B ∈ ((List.range (m * m)).filter fun k => k / m < k % m).map f := fun j k lt q => by
      have mem : ∀ l ∈ members B, l ∈ listed U := fun l ml => by
        simp only [SeedEngine.members, mem_filter, mem_range] at ml
        exact mem_listed.2 ⟨ml.1, by have := ml.2; rw [← h3, Nat.testBit_and] at this; exact (Bool.and_eq_true _ _ ▸ this).2⟩
      obtain ⟨j', hj, rfl⟩ := List.getElem_of_mem (mem j (q ▸ by simp))
      obtain ⟨k', hk, rfl⟩ := List.getElem_of_mem (mem k (q ▸ by simp))
      have lt' : j' < k' := by
        by_contra c
        rcases (not_lt.1 c).eq_or_lt with c | c
        · subst c; omega
        · have := mono _ _ c hj; rw [getElem!_pos (listed U) j' hj, getElem!_pos (listed U) k' hk] at this; omega
      have d1 : (j' * m + k') / m = j' := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
      have d2 : (j' * m + k') % m = k' := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      have := Nat.mul_le_mul_right m (show j' + 1 ≤ m from hj)
      refine List.mem_map.2 ⟨j' * m + k', List.mem_filter.2 ⟨List.mem_range.2 (by rw [Nat.succ_mul] at this; omega), by simp [d1, d2, lt']⟩, ?_⟩
      simp only [f, d1, d2]
      rw [getElem!_pos (listed U) j' hj, getElem!_pos (listed U) k' hk]
      refine Nat.eq_of_testBit_eq fun l => ?_
      by_cases c : l < 32
      · have := congrArg (l ∈ ·) q
        simp only [SeedEngine.members, mem_filter, mem_range, c, true_and, mem_insert, mem_singleton, eq_iff_iff] at this
        rw [Bool.eq_iff_iff, this, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact or_congr eq_comm eq_comm
      · have b1 := (mem_listed.1 (List.getElem_mem hj)).1
        have b2 := (mem_listed.1 (List.getElem_mem hk)).1
        rw [Nat.testBit_lt_two_pow ((List.mem_range.1 h1).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]
        rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    obtain ⟨j, k, ne, q⟩ := card_eq_two.1 h2
    rcases lt_or_gt_of_ne ne with c | c
    exacts [key j k c q, key k j c (q.trans (pair_comm ..))]
/-- The element and the sets under a lane. -/
def elementOf (c : Carrier) (i : ℕ) : ℕ := if c.load.Packed then (c.first + i) % c.load.count else i
def setsOf (P : Plan) (c : Carrier) (U : ℕ) : List ℕ := if c.load.Packed then crewSets P.terms (preparers P) else
  (List.range (2 ^ P.terms.n.val)).filter fun B => (members B).card = 2 ∧ B &&& U = B
theorem under_new (h : On C I u b) (p i : Usize) (hp : p.val < b.P.steps.val.length) (hi : i.val < (step b.P p.val).count.val)
    (hr : classOf (step b.P p.val).ring = C.cls) {U} (hU : U < 2 ^ b.P.terms.n.val) (s : Slice Usize) (hs : nats s.val = listed U) :
    walk.pads.Under.new b.P p i s ⦃ r => match carrier b.P p.val with
      | none => r = none
      | some c => ∃ a, r = some a ∧ Under C b a p.val i.val c (elementOf c i.val) (setsOf b.P c U) ⦄ := by
  have W := h.words
  have um := umax W
  have hc := cap_eq
  have n31 := h.valid.2.2.1
  unfold walk.pads.Under.new
  refine spec_bind (carrier_spec W h.facts p hp) fun o ho => ?_
  generalize ec : carrier b.P p.val = oc at ho
  cases ho with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | @some k c hk =>
  obtain ⟨-, -, rg, -, pos, -, -⟩ := carrier_facts h.facts hp ec
  have fl := first_lt h.facts hp ec
  have sz := (h.framed.sized hp).count
  obtain ⟨w, j, f⟩ := k
  obtain ⟨l, el, hl⟩ := spec_imp_exists hk.load
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, el, lift,
    alloc.vec.Vec.deref_mut]
  refine spec_bind (packed_spec hl) fun pk hpk => spec_bind (Pₘ := fun z : Usize => z.val = elementOf c i.val) ?_ fun z ez => ?_
  · unfold elementOf
    split
    · next t =>
      have ef : f.val = c.first := hk.2.2.1
      have := hl.fields.2.2.1
      step as ⟨z, ez⟩
      step as ⟨z', ez'⟩
      rw [if_pos (hpk.1 t), ez', ez, ef, this]
    · next t => exact (spec_ok _).2 (if_neg (mt hpk.2 t)).symm
  have el : c.load.Packed → elementOf c i.val < c.load.count := fun t => by rw [elementOf, if_pos t]; exact Nat.mod_lt _ pos
  refine spec_bind (entries_spec W h.facts hp ec hl z ((Classical.em _).imp (ez ▸ el) id)) fun all ⟨a1, a2, a3⟩ => ?_
  rw [ez] at a1 a3
  have sorted : (setsOf b.P c U).Pairwise (· < ·) := by
    unfold setsOf; split
    exacts [crewSets_sorted .., List.pairwise_lt_range.filter _]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U32 => (nats r.val).Nodup ∧ ∀ B, B ∈ nats r.val ↔ B ∈ setsOf b.P c U) ?_ fun r ⟨r1, r2⟩ => ?_
  · unfold setsOf
    split
    · next t =>
      rw [if_pos (hpk.1 t)]
      exact spec_mono (Proof.crews_holds W _ _).2 fun r e => by rw [e]; exact ⟨(crewSets_sorted ..).imp ne_of_lt, fun _ => Iff.rfl⟩
    · next t => rw [if_neg (mt hpk.2 t)]; exact pairs_spec W hU (by omega) s hs
  refine spec_bind (sort_to r.slice sorted r1 r2) fun t et => (spec_ok _).2 ⟨_, rfl, ⟨rfl, rfl, ez⟩, ⟨ec, hk⟩, ⟨hp, hi, hr⟩, ⟨a1, a2, fun q m => ?_⟩,
    ⟨et, sorted⟩, fun t => ?_, fun t => ⟨if_neg t, ?_⟩⟩
  · obtain ⟨b1, b2, b3, b4, -, -, b5⟩ := a3 q m
    refine ⟨b1, b2, b3, b4, b5.trans_le ?_⟩
    have := h.framed.deg_bounds
    split
    · next k => rw [if_pos (by unfold Dead.Wide; rw [← hr, ← rg]; rcases k with k | ⟨_, k⟩ <;> simp [k, classOf])]
    · split <;> omega
  · obtain ⟨s, most, _, B, -⟩ := (carrier_kinds h.facts hp ec).2.2.resolve_right fun k => by obtain ⟨_, e⟩ := t; rw [k.2.1] at e; cases e
    refine ⟨B.slots, ?_, el t⟩
    rw [← rg]; rcases B.ring with (k | k | k) | ⟨_, k, -⟩ <;> simp [k, IsWhole]
  · unfold entries; split
    · next s e => exact absurd ⟨s, e⟩ t
    · rfl
/-- All claims on keys by the first k members of U. -/
def claimsTo (said : ℕ → Option (List R × List (ℕ × Bytes × R))) (U k : ℕ) : List (ℕ × ℕ × Bytes) :=
  (List.range k).flatMap fun j => (said j).elim [] (·.2.map fun b => (b.1, (listed U)[j]!, b.2.1))
theorem hear_all_spec (h : On C I d.v v.toSeen) (hl : Full v.P ⟨d.log⟩) (ha : Under C v.toSeen a p i c e sets) (hx : Answered x y) (s : Slice Usize)
    (hs : nats s.val = listed (step v.P p).senders.val) (hy : y.length = s.val.length) {l : Slice (sums.Value T)} {terms}
    (ht : List.Forall₂ (IsValue C (IsWhole (step v.P p).ring)) l.val terms) (hr : ByRank v.P terms) {t : walk.pads.Heard}
    (h0 : t.first.val = .replicate sets.length none ∧ t.other = none) : walk.pads.hear_all I (d, a) s l x t ⦃ r t' =>
      let U := (step v.P p).senders.val; let said (j : ℕ) := saidAt C v p i c e sets (listed U)[j]! y[j]!
      let bad := names U fun j => ¬ Gives' C v (logOf ⟨d.log⟩) p i c e (terms.getD (rank v.P (listed U)[j]!) 0) (listed U)[j]! (said j)
      match r with
      | .Err n => bad ≠ 0 ∧ ∃ B, n = .End (.Named B) ∧ B.val = bad
      | .Ok all => bad = 0 ∧ all.val.length = y.length ∧ (∀ j (hj : j < all.val.length), ∃ z ∈ said j,
          List.Forall₂ C.IsPt all.val[j].val z.1 ∧ z.1.length = (entries v.P c.load e).length) ∧
          Safe y U sets.length 32 0 t' ∧ Hears y sets t' (claimsTo said U y.length) ⦄ := by
  have ls : s.val.length = (listed (step v.P p).senders.val).length := by simp [← hs]
  have l32 := listed_le (step v.P p).senders.val
  have um := umax h.words
  set U := (step v.P p).senders.val
  let said (j : ℕ) := saidAt C v p i c e sets (listed U)[j]! y[j]!
  let isBad (j : ℕ) := ¬ Gives' C v (logOf ⟨d.log⟩) p i c e (terms.getD (rank v.P (listed U)[j]!) 0) (listed U)[j]! (said j)
  unfold walk.pads.hear_all walk.pads.hear_all_loop
  simp only [uncurry_apply_pair]
  refine index_loop _ (fun k (z : walk.pads.Heard × alloc.vec.Vec (alloc.vec.Vec (Array U64 8#usize)) × U32) => z.2.1.val.length = k ∧
    z.2.2.val = namesTo U isBad k ∧ (∀ j (hj : j < z.2.1.val.length), ∃ w, List.Forall₂ C.IsPt z.2.1.val[j].val w ∧
      w.length = (entries v.P c.load e).length ∧ ∀ q ∈ said j, q.1 = w) ∧ (∀ g, (∀ j < k, (listed U)[j]! < g) → Safe y U sets.length g 0 z.1) ∧
    ((∀ j < k, (said j).isSome) → Hears y sets z.1 (claimsTo said U k))) _ _ _ _ (by simp) ⟨rfl, rfl, fun j hj => by simp at hj,
      fun g _ => ⟨by simp [h0.1], fun m hm q hq => by simp [h0.1] at hq, by simp [h0.2]⟩, fun _ => ⟨fun m hm => by simp [h0.1, claimsTo, firstClaim],
        by simp [h0.2, claimsTo, otherClaim], by simp [h0.2]⟩⟩ ?_ ?_
  · rintro k it it' ⟨t, parts, bad⟩ hk e' ⟨g1, g2, g3, g4, g5⟩
    have hk : k.val < (listed U).length := by simpa [ls] using hk
    dsimp only at g1 g2 g3 g4 g5
    simp only [walk.pads.hear_all_loop.body, e', bind_tc_ok, lift]
    step as ⟨me, em⟩
    have em' : me.val = (listed U)[k.val] := by simp [em, ← hs, nats]
    have em2 : (listed U)[k.val]! = me.val := by rw [getElem!_pos (listed U) _ hk, em']
    refine spec_bind (hear_spec (d := d) h hl ha hx me k (em' ▸ List.getElem_mem _) (by omega) ht hr (g4 _ fun j hj => by
      rw [getElem!_pos (listed U) j (by omega), em']; exact List.pairwise_iff_getElem.1 (listed_sorted U) j k _ _ hj)) ?_
    rintro ⟨_, t'⟩ ⟨own, good, rfl, k1, k2, k3, k4⟩
    simp only [uncurry_apply_pair]
    step as ⟨me', em3⟩
    obtain rfl : me = me' := em.trans em3.symm
    refine spec_bind (mark hk _ (by simp only [isBad, said, em2, decide_eq_true_eq]; exact not_congr k2) me em' bad g2) fun w hw => ?_
    step as ⟨parts', ep⟩
    refine ⟨_, rfl, by simp [ep, g1], hw, fun j hj => ?_, fun g hg => k3.mono (.inl (em2 ▸ hg _ (by omega))), fun all => ?_⟩
    · by_cases q : j < parts.val.length
      · simpa only [ep, List.getElem_append_left q] using g3 j q
      · obtain rfl : j = k.val := by simp [ep] at hj; omega
        simpa only [ep, List.getElem_append_right (show parts.val.length ≤ k.val by omega), g1, Nat.sub_self, List.getElem_cons_zero, said, em2] using k1
    · obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 (all k.val (by omega))
      have := k4 _ (g5 fun j hj => all j (by omega)) q (by simpa only [said, em2, Option.mem_def] using eq)
      rwa [claimsTo, List.range_succ, List.flatMap_append, List.flatMap_singleton, eq, em2]
  rintro it it' ⟨t, parts, bad⟩ e' ⟨g1, g2, g3, g4, g5⟩
  simp only [Slice.len_val, ← hy] at g1 g2 g4 g5
  rw [namesTo_all _ (by omega)] at g2
  simp only [walk.pads.hear_all_loop.body, e', bind_tc_ok]
  refine spec_bind (named_spec bad) ?_
  rintro _ rfl
  by_cases z : bad.val = 0
  · have all : ∀ j < y.length, (said j).isSome := fun j hj => by
      by_contra n
      exact names_pos (bad := isBad) (j := j) (by omega) (by rintro ⟨q, eq, -⟩; exact n (by rw [show said j = some q from eq]; rfl)) (g2 ▸ z)
    simp only [z, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g2 ▸ z, g1, fun j hj => ?_, g4 32 fun j hj => ?_, g5 all⟩
    · obtain ⟨w, w1, w2, w3⟩ := g3 j hj
      obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 (all j (g1 ▸ hj))
      exact ⟨q, eq, w3 q eq ▸ w1, w3 q eq ▸ w2⟩
    · rw [getElem!_pos (listed U) j (by omega)]; exact (mem_listed.1 (List.getElem_mem _)).1
  · simp only [z, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
    exact (spec_ok _).2 ⟨_, rfl, g2 ▸ z, bad, rfl, g2⟩

end Refine.SeedEngineFirm.Dispute
