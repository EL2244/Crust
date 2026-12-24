import Refine.SeedEngineFirm.Proof.Honest.Rows.Wears
/-! # The rows of one test -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Account (Each Adds Tri PartsIn linAdds)
open Track (Sited small_facts whole_facts entry_eq ring_small ring_whole lanes_small)
open Slots (TestOk LineOk)
open Refine.SeedEngine.Batch.Check.Proof (dot_getD dot_append error_eq dotPlain)
open Prove (Rows at')
open Refine.SeedEngine.Batch.Proof.Safe (step_mem bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {ring : Ring} {A : Lane ring R} {mk : Claims R → Spread}
  {aes : Cipher} {k : keys.Keys} {x : Member} {G H : Mem} {vs : Slice (Array U8 64#usize)} {d c i : ℕ} {mg : ℕ → Bytes} {t : Test}

/-- All that the rows of a test read is in the mirror. -/
def ReadyAt (P : Plan) (t : Test) (m : Mem) : Prop := Slots.RowsThere P t m ∧ (∀ l < t.levels.val.length, Slots.KeptThere P t m l ∧
    ∀ a ∈ (step P (nats t.levels.val)[l]!).mask, (m.points a.val).There) ∧
  (∀ a ∈ t.lasts.val, (m.points a.blind.val).There) ∧ ∀ a, some a ∈ t.rows.val → (m.points a.val).There
theorem me_lt {P : Plan} {j} (F : Framed P) (h : (preparers P).testBit j) : j < 32 := by
  by_contra c
  have := F.terms.2.2.1
  simp [Nat.testBit_lt_two_pow ((Nat.left_le_or.trans_lt F.parties.1).trans_le (Nat.pow_le_pow_right (by omega) (show _ ≤ j by omega)))] at h
section
variable (K : Ctx aes k x G H vs d) (Z : IsRing x.plan (c, i)) (et : testAt x.plan c i = t) (W : Wears x.plan t C A mk) (L : Sited C pt slot x.plan) (ht : TestOk C x.plan t)
include K W L
theorem whole_each {w n} (hw : IsWire x.plan w C.whole n) (a : (x.mem.points w).There) (b : (G.points w).There) :
    Each Adds fun l => C.values ((Tri.of G H x.mem l).points w) := by
  obtain ⟨t1, t2, t3⟩ := K.typed
  obtain ⟨h1, h2⟩ := K.three a b
  have has {Y} (T : Typed x.plan Y) (t : (Y w).There) : (Y w).Has ring n := W.is.2.1 ▸ T.has K.L.firm hw t fun n e => absurd e (L.whole.2 n)
  exact W.is.2.2.1 ▸ each_un A (c := n) (fun l => by cases l; exacts [has t2 b, has t3 h1, has t1 a]) h2
include Z et ht
theorem adding {σ} (tr : Trk x.plan x.mem x.views c i t.blocks.val.length σ) (g : ReadyAt x.plan t G) (h : ReadyAt x.plan t H) :
    Adding C x.plan t (Tri.of G H x.mem) ∧ ∀ i ∈ order t, ∀ a ∈ (line x.plan i).form.star, ∃ p, (C.lanes (x.mem.points a.2.val)).length = 256 * p := by
  subst et
  obtain ⟨-, lx, kx, -⟩ := tr
  have I := Z.test K.L.firm
  have lt {n} (hn : n ∈ order (testAt x.plan c i)) := (Safe.test_facts I).1 n hn
  have small {n} (hn : n ∈ order (testAt x.plan c i)) (r : (line x.plan n).ring ≠ C.whole) : C.narrow (line x.plan n).ring :=
    (List.mem_append.1 hn).elim (fun m => (ht.small n m).2.1) fun m => absurd (ht.whole n m).2.1 r
  have lanes {n} (hn : n ∈ order (testAt x.plan c i)) (r : (line x.plan n).ring ≠ C.whole) {w} (hw : w ∈ rowWires (line x.plan n)) :
      (Each Adds fun l => C.lanes ((Tri.of G H x.mem l).points w)) ∧ (C.lanes (x.mem.points w)).length = (node x.plan w).count.val := by
    obtain ⟨w1, w2⟩ := row_wire_is (ht.lines n hn) (line_wires K.L.firm K.L.run (lt hn)).1 hw
    have z := K.once.wide _ (line_mem (lt hn))
    obtain ⟨z', -, e⟩ := W.lanes _ (small hn r) z
    have a := (lx.2 n hn).1 w hw
    have b := ((lined_of g.1).2 n hn).1 w hw
    obtain ⟨h1, h2⟩ := K.three a b
    have has {Y} (T : Typed x.plan Y) (t : (Y w).There) := T.has K.L.firm ⟨w1, w2, rfl⟩ t fun m e => ⟨z m e, by
      have := Track.rules K.L.firm I
      dsimp only at this
      rw [W.is.1, z' m e] at this
      exact this.1.symm⟩
    obtain ⟨s, S⟩ := K.stands
    obtain ⟨⟨_, m1⟩, _, m2⟩ := K.split.typed
    exact e (fun l => (Tri.of G H x.mem l).points w) _ (fun l => by
      cases l
      exacts [⟨has K.typed.2.1 b, _, w2 ▸ Mirror.point_of m1 w1⟩, ⟨has K.typed.2.2 h1, _, w2 ▸ Mirror.point_of m2 w1⟩, ⟨has K.typed.1 a, _, w2 ▸ S.point w1⟩]) h2
  refine ⟨⟨fun n hn => ⟨(line_wires K.L.firm K.L.run (lt hn)).1, fun w hw => ?_, fun u hu m => ?_⟩, fun a ha => ?_, fun n hn m => ?_⟩, fun n hn a ha => ?_⟩
  · unfold lanesIn
    split
    · obtain ⟨w1, w2⟩ := row_wire_is (ht.lines n hn) (line_wires K.L.firm K.L.run (lt hn)).1 hw
      exact whole_each K W L ⟨w1, w2.trans ‹_›, rfl⟩ ((lx.2 n hn).1 w hw) (((lined_of g.1).2 n hn).1 w hw)
    · exact (lanes hn ‹_› hw).1
  · have ok := (ht.lines n hn).2.2.2
    obtain ⟨u1, u2, -⟩ : Slots.Replied x.plan u.val (line x.plan n).ring (line x.plan n).count.val := by
      split at ok
      exacts [ok.2.2.2.2 u hu, by simp [ok.2.2.2.2.1] at hu]
    obtain ⟨s1, -, s3⟩ := K.split.publics _ u1
    have e := s3 ((g.1.2 n hn).2.2.1 u hu).1
    rw [if_neg fun ⟨l, q⟩ => ((h.1.2 n hn).2.2.1 u hu).2 l (s1.trans q), u2] at e
    simp only [Adds, Tri.of, show G.publics _ = _ from e, show H.publics _ = _ from s1, lanesIn]
    split
    · rename_i q
      rw [q, W.is.2.1, A.zero, ← W.is.2.2.1, A.back, getD_zero, zero_add]
    · rw [(W.lanes _ (small hn ‹_›) (K.once.wide _ (line_mem (lt hn)))).2.1, zero_add]
  · exact (whole_each K W L (ht.lasts.2.2.2 a ha).2.1 (lx.1 a ha) (g.1.1 a ha)).getD linAdds.zero 0
  · obtain ⟨-, o, eo, ho⟩ := ht.levels.2 n (ht.levels.1 ▸ hn)
    have a := kx n (ht.levels.1 ▸ hn)
    have b := (g.2.1 n hn).1
    simp only [Slots.KeptThere, keptAt, Option.mem_def.1 eo, Option.elim_some] at a b ⊢
    exact (whole_each K W L ho a b).getD linAdds.zero m
  · have ok := (ht.lines n hn).2.2.2
    split at ok
    swap
    · simp [ok.2.2.1] at ha
    obtain ⟨m, e⟩ := ok.2.2.1 (by simp [show _ = some a from ha])
    obtain ⟨p, q, -⟩ := ok.2.1.1 a ha
    exact ⟨p, (lanes hn (e ▸ (L.whole.2 m).symm) (row_star ha).2).2.trans q.2.2⟩
omit L ht in
/-- The value that was handed in at a place of the test. -/
theorem handed_is {p v} (h : Handing x.plan x.mem x.views x.me p v) (hp : p ∈ wholeIn t) : ∃ l cs, afterOf C x.plan t x.mem false (coinsIn x.views c t) l = some cs ∧
    ((step x.plan p).round.val = t.weighed.val + 1 + l ∧ l < t.levels.val.length ∧ v = A.wrap (Slots.values C x.plan t (still cs) x.mem l x.me) ∨
      t.weighed.val + t.blocks.val.length < (step x.plan p).round.val ∧ l = t.blocks.val.length ∧
        v = A.wrap [Slots.left C (still cs) x.mem (step x.plan p).slot.val]) := by
  obtain ⟨c', i', l, σ, tr, h⟩ := h
  have m : p ∈ wholeIn (testAt x.plan c' i') := List.mem_append.2 (h.imp (fun ⟨a, b, _⟩ => b ▸ bang_mem (by simpa using a))
    fun ⟨a, ha, e, _⟩ => e ▸ List.mem_map_of_mem ha)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((single_of K.L.firm K.once).checks _ _ tr.1 Z p m (et ▸ hp))
  have I := Z.test K.L.firm
  have e := tr.2.2.2.2.2
  dsimp only at I
  rw [et] at h I e
  obtain ⟨cs, q, rfl⟩ := Option.map_eq_some_iff.1 (W.aft .. ▸ e)
  refine ⟨l, cs, q, h.imp (fun ⟨a, b, e⟩ => ⟨b ▸ (I.levels l ((Safe.test_facts I).2.1 ▸ a)).2, a, e.trans ((W.hands _ _).1 ..)⟩)
    fun ⟨a, ha, b, e1, e2⟩ => ⟨b ▸ (I.lasts a ha).2.1, e1, ?_⟩⟩
  rw [e2, b, (I.lasts a ha).1.2.2.2, (W.hands _ _).2.1]
omit Z et ht in
theorem rest_is {p a b} (F : (step x.plan p).ring = t.ring ∧ (step x.plan p).form = none ∧ (step x.plan p).senders = x.plan.parties.preparers ∧
    p < x.plan.steps.val.length) (h : Rest x p a b) : ∃ v, Handing x.plan x.mem x.views x.me p v ∧ (∀ u ∈ (step x.plan p).mask, (x.mem.points u.val).There) ∧
      ∀ n < cnt x.plan p, (C.values a).getD n 0 + (C.values b).getD n 0 = -(at' C x.plan x.me (step x.plan p).slot.val * ((C.values v).getD n 0 -
        ((step x.plan p).mask.elim [] fun u => C.values (x.mem.points u.val)).getD n 0)) := by
  obtain ⟨h1, h2, v, hv, m, e⟩ := h
  have r := F.1.trans W.is.1
  have v1 := r ▸ (hv.has K.L.firm).1
  refine ⟨v, hv, m, fun n hn => ?_⟩
  rw [r] at h1 h2
  have : A.At (cnt x.plan p) (masked x.mem.points (step x.plan p) v) fun n => A.get v n - ((step x.plan p).mask.elim [] fun u => A.un (x.mem.points u.val)).getD n 0 := by
    simp only [masked, F.2.1, Option.elim_none]
    cases q : (step x.plan p).mask with
    | none => simpa using Lane.at_has v1
    | some u => exact ((Lane.at_has v1).add (Lane.at_has (r ▸ K.typed.1.has K.L.firm ((place_wires K.L.firm.toFramed F.2.2.2).1 u q) (m u q) fun n z =>
        absurd (W.is.2.1.trans (r.symm.trans z)) (L.whole.2 n))).neg).congr fun _ _ => (sub_eq_add_neg ..).symm
  have := ((this.scale (weightsAt x.plan.terms (step x.plan p).senders.val x.me (step x.plan p).slot.val)).neg.get n).trans (if_pos hn)
  rwa [← e, Lane.get_add h1 h2, W.is.2.2.2, F.2.2.1, Lane.get, Lane.get, Lane.get, W.is.2.2.1] at this
theorem test_good (le : (tallies x.plan)[c]!.commit.val ≤ d) (g : ReadyAt x.plan t G) (h : ReadyAt x.plan t H) {ra rb o : List Vec}
    (rs : ∀ n (h : n < (wholeIn t).length), Rest x (wholeIn t)[n] ra[n]! rb[n]!)
    (ow : Slots.BlindsThere x.plan t x.mem ∧ ∃ σ y, Trk x.plan x.mem x.views c i t.blocks.val.length σ ∧
      ra[(wholeIn t).length]! = weighedWord x.plan.terms t.ring 1 (preparers x.plan) x.me y ∧
      rb[(wholeIn t).length]! = (σ.total x.plan t x.mem x.me .none (wholeOf (deg x.plan) t.ring 1 y)).neg)
    (op : ∀ n (h : n < t.lasts.val.length), o[n]! = shownAt x.plan x.mem t.lasts.val[n].place.val) {a b a' b' sp} (good : Good a b sp)
    (e1 : (hold aes k x G vs mg (some c)).toldIn C t c ra o a = some (true, a')) (e2 : (shade x H vs (some c)).toldIn C t c rb o b = some (true, b')) :
    Good a' b' sp := by
  obtain ⟨bx, σ, y, tr, ea, eb⟩ := ow
  obtain ⟨S, st⟩ := adding K Z et W L ht tr g h
  have I := Z.test K.L.firm
  dsimp only at I
  rw [et] at I
  have F := K.L.firm
  have len := ht.levels.1
  have co (n) (hn : n ≤ t.levels.val.length) : Slots.coins t vs c n = coinsIn x.views c t n := by
    have := I.weighed.1
    rw [Slots.coins, coinsIn, ← K.view (by omega), Slots.view]
    have lt : t.weighed.val + n < vs.val.length := by have := congrArg List.length K.views.1; have := K.views.2; simp at *; omega
    simp [lt]
  have sees {m} (l : Lined x.plan t m) : Sees x.plan x.plan t m m := et ▸ self_sees (z := (c, i)) K.L.toBase Z (et ▸ l)
  have run {s : Scene} {r u u'} (e : s.toldIn C t c r o u = some (true, u')) (p : s.P = x.plan) (v : s.views = vs) (l : Lined x.plan t s.x) :
      ∃ (σ : ℕ → Claims R) (cs : ℕ → List (Check.Parts R)), (∀ n ≤ t.levels.val.length, afterOf C x.plan t s.x true (coinsIn x.views c t) n = some (cs n) ∧ σ n = still (cs n)) ∧
        u' = Prove.tally C x.plan t s.x s.j (fun l => C.values r[l]!) (cs t.levels.val.length) (fun i => (C.values o[i]!).getD 0 0) s.word.isNone
          (Prove.levels C x.plan t s.x s.j σ (fun l => C.values r[l]!) t.levels.val.length u) := by
    obtain ⟨σ, stop, le, q1, q2, q3⟩ := Sheet.Run.toldIn_cases e
    dsimp only at q3
    split at q3
    · exact absurd (Prod.mk.inj q3.2).1 nofun
    obtain rfl : stop = t.levels.val.length := by omega
    rw [p, v] at *
    choose! cs q using fun n hn => after_still (sees l) (q1 n hn) fun j hj => q2 j (by omega)
    refine ⟨σ, cs, fun n hn => ⟨(after_seen (sees l) true n (fun j hj => (co j (by omega)).symm) fun _ _ => rfl).trans (q n hn).1, (q n hn).2⟩, ?_⟩
    rw [(Prod.mk.inj q3).2, (q _ le_rfl).2, still, List.map_map]
    exact congrArg (Prove.tally _ _ _ _ _ _ · _ _ _) (List.map_id _)
  obtain ⟨σ1, c1, p1, rfl⟩ := run e1 rfl rfl (lined_of g.1)
  obtain ⟨σ2, c2, p2, rfl⟩ := run e2 rfl rfl (lined_of h.1)
  have lx : Lined x.plan t x.mem := et ▸ tr.2.1
  obtain ⟨fx, q0, rfl⟩ := Option.map_eq_some_iff.1 (W.aft .. ▸ (et ▸ tr.2.2.2.2.2 : Aft x.plan t x.mem (coinsIn x.views c t) _ = _))
  have down {st n cs} (e : afterOf C x.plan t x.mem st (coinsIn x.views c t) n = some cs) {m} (hm : m ≤ n) :
      ∃ cs, afterOf C x.plan t x.mem st (coinsIn x.views c t) m = some cs := by
    induction n generalizing cs with
    | zero => exact ⟨_, Nat.le_zero.1 hm ▸ e⟩
    | succ n ih =>
      obtain ⟨u, q, -⟩ := Option.bind_eq_some_iff.1 e
      exact (Nat.le_succ_iff.1 hm).elim (ih q) fun z => ⟨_, by rw [z]; exact e⟩
  have ex (n) (hn : n ≤ t.levels.val.length) : ∃ cs, afterOf C x.plan t x.mem true (coinsIn x.views c t) n = some cs := by
    by_cases z : t.blocks.val = []
    · obtain rfl : n = 0 := by simpa [len, z] using hn
      obtain ⟨w, q, -⟩ := Option.map_eq_some_iff.1 (p1 0 hn).1
      exact ⟨_, by rw [afterOf, firstOf, q]; rfl⟩
    · rw [after_stars z]; exact down q0 (len ▸ hn)
  choose! c3 p3 using ex
  have adds (n) (hn : n ≤ t.levels.val.length) := after_adds L ht S hn (cs := Tri.of (c1 n) (c2 n) (c3 n)) fun l => by
    cases l; exacts [(p1 n hn).1, (p2 n hn).1, p3 n hn]
  have pl (n) (hn) := (S.lines n hn).1
  have same (z : t.blocks.val ≠ []) {n cs} (hn : n ≤ t.levels.val.length) (e : afterOf C x.plan t x.mem false (coinsIn x.views c t) n = some cs) : cs = c3 n :=
    Option.some.inj (e.symm.trans ((after_stars z _ _).symm.trans (p3 n hn)))
  have at' {p} (hp : p ∈ wholeIn t) := let ⟨a, b, c, d, _⟩ := whole_place F K.L.run Z (et ▸ hp); And.intro (et ▸ d) (And.intro b (And.intro c a))
  have xs := after_xs pl q0
  have wl : (wholeIn t).length = t.levels.val.length + t.lasts.val.length := by simp [wholeIn]
  have hd {a : Wire} (w : IsWire x.plan a.val C.whole 1) (a1 : (x.mem.points a.val).There) (a2 : (G.points a.val).There) :
    Adds fun l => head C (Tri.of G H x.mem l) a := (whole_each K W L w a1 a2).getD linAdds.zero 0
  refine tally_good (y := Tri.of G H x.mem) (rest := Tri.of (fun l => C.values ra[l]!) (fun l => C.values rb[l]!) fun _ => []) (adds _ le_rfl).1
    (E := Slots.rowsAt C x.plan t (still fx) x.mem) ⟨fun a ha => hd (ht.lasts.2.2.2 a ha).2.2.1 (bx.1 a ha).2 (g.2.2.1 a ha),
      fun a ha => hd ((ht.blinds _ (by simp)).2 a ha) (bx.2 a (List.mem_append_left _ ha)) (g.2.2.2 a ha)⟩ (fun s => ?_) (fun z s p hp ne => ?_) (fun a ha => ?_) ?_
    (levels_good (y := Tri.of G H x.mem) (σ := Tri.of σ1 σ2 fun n => still (c3 n)) (rest := Tri.of (fun l => C.values ra[l]!) (fun l => C.values rb[l]!) fun _ => [])
      (fun n hn a b => ?_) good)
  · have err {cs : List (Check.Parts R)} (h : ∀ u ∈ cs, u.xs = []) : (cs[s]?.elim 0 fun p => p.error C.toChecks) = cs[s]?.elim 0 fun p => dot p.xw p.yw - p.z :=
      elim_congr fun p hp => by rw [error_eq _ (by simp [h p (List.mem_of_getElem? hp)]), h p (List.mem_of_getElem? hp)]; simp [dot]
    simp only [Slots.rowsAt, Tri.of, (first_entry xs s).2, Slots.claimed, still_at]
    split <;> rename_i l
    · rw [← err (after_xs pl (p3 _ le_rfl))]
      by_cases z : t.blocks.val = []
      swap
      · rw [same z len.ge q0, len]
      have q3 := p3 _ le_rfl
      rw [len] at q3 ⊢
      rw [z] at q0 q3 ⊢
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.1 q0
      obtain ⟨w', e2, e3⟩ := Option.map_eq_some_iff.1 q3
      obtain rfl := Option.some.inj (e1.symm.trans e2)
      rw [← e3, List.getElem?_map, List.getElem?_map]
      cases (List.range _)[s]?
      exacts [rfl, claim_stars L ht z (fun n hn => ⟨pl n hn, st n hn⟩) ..]
    rw [same (fun z => l (ht.lasts.2.1 z)) len.ge q0, ← len, partIn, lastsIn]
    conv_lhs => rw [← List.zipIdx_map_fst 0 t.lasts.val, List.filter_map, List.map_map]
    refine congrArg (· - _) (congrArg _ (List.map_congr_left fun a ha => ?_))
    obtain ⟨lt, e⟩ := List.mem_zipIdx' (List.mem_of_mem_filter ha : (a.1, a.2) ∈ _)
    rw [op _ lt, ← e]; rfl
  · have lt : s < x.plan.terms.slots.val := (adds _ le_rfl).2 .sum ▸ (List.getElem?_eq_some_iff.1 hp).1
    obtain ⟨n, hn, e⟩ : ∃ n ∈ order t, (line x.plan n).slot.elim 0 (·.val) = s := by_contra fun n => ne (after_bare (p3 _ le_rfl) (fun w => by
      have a : (smalls C x.plan t w).filter (Check.inSlot s) = [] := List.filter_eq_nil_iff.2 fun l hl q => by
        obtain ⟨j, -, e, m, -⟩ := small_facts L ht hl
        exact n ⟨j, m, e ▸ by simpa [Check.inSlot] using q⟩
      have b : (wholes C x.plan t w).filter (Check.inSlot s) = [] := List.filter_eq_nil_iff.2 fun l hl q => by
        obtain ⟨j, -, e, m, -⟩ := whole_facts L ht hl
        exact n ⟨j, m, e ▸ by simpa [Check.inSlot] using q⟩
      simp [claim, a, b, lastsIn, z]) p hp).2
    obtain ⟨b1, b2⟩ := I.blinds.1
    have part := (⟨n, hn, .inl (.inl e)⟩ : ∃ i ∈ order t, PartIn x.plan (line x.plan i) s ∨ s = 0 ∧ t.blocks.val ≠ [])
    have ls := ((ht.blinds t.rows.val (by simp)).1.resolve_left fun q => b1.1 q s part) ▸ lt
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((b2 s ls).1.2 part)
    exact ⟨a, by rw [List.getElem?_eq_getElem ls, ha]⟩
  · obtain ⟨lt, e⟩ := List.mem_zipIdx' (ha : (a.1, a.2) ∈ _)
    have m := List.fst_mem_of_mem_zipIdx ha
    have ix : (wholeIn t)[t.levels.val.length + a.2]'(by omega) = a.1.place.val := by simp [wholeIn, List.getElem_append_right, ← e]
    have hp : a.1.place.val ∈ wholeIn t := ix ▸ List.getElem_mem _
    obtain ⟨⟨⟨a1, a2, -, a3⟩, -, -, a4⟩, a5, -⟩ := I.lasts _ m
    obtain ⟨v, hv, -, q⟩ := rest_is K W L (at' hp) (ix ▸ rs _ (by omega))
    have S := (F.steps _ a1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [a2] at S
    obtain ⟨l, cs, z, ⟨b1, b2, -⟩ | ⟨-, rfl, rfl⟩⟩ := handed_is K Z et W hv hp
    · omega
    obtain rfl := Option.some.inj (z.symm.trans q0)
    refine (q 0 (by rw [cnt, a3]; omega)).trans ?_
    rw [S.1.1, ← W.is.2.2.1, A.back, (first_entry xs _).1, a4, same (fun z => by simp [ht.lasts.2.1 z] at m) len.ge q0, ← len]
    simp [Tri.of, hold]
  · have o' := et ▸ told_test F Z
    have gap : t.gap.val = [] := I.blinds.2.1.1.2 fun s ⟨j, q, _⟩ => by simpa [(online_of F K.L.run).unlinked.2.1] using q.1
    have me := K.L.me.2.2
    have e1 : (C.values ra[t.levels.val.length + t.lasts.val.length]!).getD 0 0 = Prove.at' C x.plan x.me 0 * (C.values (wholeOf (deg x.plan) ring 1 y)).getD 0 0 := by
      rw [← wl, ea, o'.scale F.terms (Nat.left_le_or.trans_lt F.parties.1) me, W.is.1, ← W.narrow, ← W.is.2.2.1, Prove.at', ← W.is.2.2.2]
      exact (((Lane.at_has (W.is.1 ▸ o'.word y)).scale _).get 0).trans (if_pos Nat.one_pos)
    simp only [Tri.of]
    rw [e1, ← wl, eb, (W.hands _ _).2.2, A.neg, ← W.is.2.2.1, A.back, W.is.2.2.1, W.is.1]
    simp only [Spread.totalIn, Slots.terms, gap, if_true, List.append_nil, List.sum_append, List.map_cons, List.map_nil, List.getD_cons_zero, Prove.at']
    have r : (if t.rows.val = [] then [] else [Slots.blinded C x.plan x.mem x.me t.rows.val (Slots.rowsAt C x.plan t (still fx) x.mem)]).sum =
        Slots.blinded C x.plan x.mem x.me t.rows.val (Slots.rowsAt C x.plan t (still fx) x.mem) := by split <;> simp [Slots.blinded, *]
    rw [r, neg_add, add_neg_cancel_left]
    conv_lhs => rw [← List.zipIdx_map_fst 0 t.lasts.val, List.map_map]
    refine congrArg (-(· + _)) (congrArg _ (List.map_congr_left fun a ha => ?_))
    obtain ⟨lt, e⟩ := List.mem_zipIdx' (ha : (a.1, a.2) ∈ _)
    rw [op _ lt, ← e, Function.comp, (first_entry xs _).1, same (fun z => by simp [ht.lasts.2.1 z] at lt) len.ge q0, ← len]; rfl
  · have ix : (wholeIn t)[n]'(by omega) = (nats t.levels.val)[n]! := by simp [wholeIn, List.getElem_append_left, hn]
    have hp : (nats t.levels.val)[n]! ∈ wholeIn t := ix ▸ List.getElem_mem _
    obtain ⟨⟨⟨a1, -, a2, a3⟩, -, -, a4⟩, a5⟩ := I.levels n (len ▸ hn)
    obtain ⟨v, hv, m, q⟩ := rest_is K W L (at' hp) (ix ▸ rs _ (by omega))
    obtain ⟨l, cs, z, ⟨b1, -, rfl⟩ | ⟨b1, -⟩⟩ := handed_is K Z et W hv hp
    swap
    · omega
    obtain rfl : l = n := by omega
    refine level_good (adds l hn.le).1 (fun u => by cases u; exacts [(p1 l hn.le).2, (p2 l hn.le).2, rfl]) F.senders.2.2.2.1
      (Track.unit_first L ht (Finset.mem_filter.2 ⟨Finset.mem_range.2 (me_lt F.toFramed K.L.me.2.2), K.L.me.2.2⟩)) (fun u => ?_) fun u hu => ?_
    · cases e : (step x.plan (nats t.levels.val)[l]!).mask with
      | none => exact linAdds.zero
      | some w => exact (whole_each K W L (ht.ring ▸ a2 ▸ (place_wires F.toFramed a1).1 w e) (m w e) ((g.2.1 l hn).2 w e)).getD linAdds.zero u
    · refine (q u (by rwa [cnt, a3])).trans ?_
      rw [a4, ← W.is.2.2.1, A.back, W.is.2.2.1, same (List.length_pos_iff.1 (by omega)) hn.le z]
      rfl
end

end Refine.SeedEngineFirm.Honest.Rows
