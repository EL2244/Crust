import Refine.SeedEngineFirm.Proof.HonestSearch.Settled
import Refine.SeedEngineFirm.Proof.Claiming.Work
import Refine.SeedEngineFirm.Proof.Dispute
import Refine.SeedEngineFirm.Proof.Party
/-! # The state of a party that can be searched -/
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
open SeedEngineFirm.Proof.Bridge SeedEngineFirm.Proof.Safe
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {aes : Cipher} {d : Dying} {u : sums.View} {v : View R} {o : Own R}

theorem usize_of {n : ℕ} (h : n ≤ Usize.max) : ∃ z : Usize, z.val = n := ⟨.ofNatCore n (by scalar_tac), rfl⟩
/-- A shown wire is its mask plus the reply, once all masks have moved. -/
theorem point_shown {b : Seen} (h : FirmOk b.P) (M : ∀ p < b.P.steps.val.length, ∀ a ∈ moves (step b.P p), b.x.points a.1.val = .none)
    {a} (ha : a ∈ given b.P) (i : ℕ) : point C b a.2.1 i = point C b a.1 i + C.lane (node b.P a.1).ring (b.x.publics a.2.2) i := by
  have F := flows h
  obtain ⟨p, hp, c, hc, y, hy, rfl⟩ := mem_given.1 ha
  obtain ⟨w1, w2, sh, -⟩ := F.wires p hp c hc
  have out : maskOf b.P c.2.val = none := by
    rw [maskOf, Option.map_eq_none_iff, List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
    intro z hz e
    obtain ⟨q, hq, c', hc', _, -, rfl⟩ := mem_given.1 hz
    exact (F.mask_op hq hc').1 ((show c'.1.val = c.2.val from of_decide_eq_true e) ▸ sh)
  have mask : maskOf b.P c.1.val = some (c.2.val, y.val) := by
    cases e : maskOf b.P c.1.val with
    | none =>
      rw [maskOf, Option.map_eq_none_iff, List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at e
      exact absurd (by simp) (e _ ha)
    | some z =>
      obtain ⟨m, e'⟩ := List.mem_filter.1 (show (c.1.val, z) ∈ (given b.P).filter (·.1 = c.1.val) from
        List.mem_filter.2 ⟨maskOf_mem e, by simp⟩)
      obtain ⟨q, hq, c', hc', y', hy', e2⟩ := mem_given.1 m
      obtain ⟨e3, rfl⟩ := Prod.mk.inj e2
      obtain rfl := F.once p hp q hq c hc c' hc' e3
      obtain rfl : c = c' := List.inj_on_of_nodup_map (F.nodup p hp) hc hc' (UScalar.eq_of_val_eq e3)
      rw [Option.mem_unique hy hy']
  simp only [point, out, mask, M p hp c hc, Vec.There, ne_eq, not_true, if_false, w1.2.1, w2.2.1, sub_add_cancel]
theorem point_small (h : On C I u v.toSeen) (hs : Stored u.store v.toSeen) {cache} (hc : IsCache cache v.toSeen) {w i : ℕ}
    (n : Named C v.toSeen (.lane w i)) : IsWhole (node v.P w).ring ∨ ∃ l, C.Coords l (point C v.toSeen w i) := by
  obtain ⟨w, rfl⟩ := usize_of (n := w) (by have := n.1; have := v.P.nodes.property; omega)
  obtain ⟨i, rfl⟩ := usize_of (n := i) (by have := n.2.1; scalar_tac)
  obtain ⟨r, -, k⟩ := spec_imp_exists (point_spec h hs hc w i n.1 n.2.1 n.2.2)
  refine (Classical.em _).imp_right fun nw => ?_
  obtain ⟨l, e, -⟩ := (if_neg nw ▸ k.2 : C.IsPt _ _)
  exact ⟨l, e⟩
/-- A sum has numbers that fit a word. -/
theorem sum_words (F : Facts v.toSeen u.views.val.length) {k a b S} (e : sumOf C v k a b = some S) :
    ∃ n : Array Usize 3#usize, sumOf C v (nats n.val)[0]! (nats n.val)[1]! (nats n.val)[2]! = some S := by
  have key : ∀ a b : Usize, k ≤ 5 → sumOf C v k a.val b.val = some S → ∃ n : Array Usize 3#usize,
      sumOf C v (nats n.val)[0]! (nats n.val)[1]! (nats n.val)[2]! = some S := fun a b h e => by
    obtain ⟨k, rfl⟩ := usize_of (n := k) (by scalar_tac)
    exact ⟨Array.make 3#usize [k, a, b], by simpa [nats] using e⟩
  have under {x : ℕ} {y : Usize} (h : x < y.val) : ∃ z : Usize, z.val = x := usize_of (by scalar_tac)
  have e0 := e
  unfold sumOf at e
  split_ifs at e with k1 l k2 l k3 l k4 l k5
  · obtain ⟨z, m⟩ := List.exists_mem_of_ne_nil _ l
    obtain rfl : z.slot.val = a := by simpa using (List.mem_filter.1 m).2
    exact key z.slot 0#usize (by omega) (by rw [← e0]; simp only [sumOf, if_pos k1])
  · obtain ⟨z, rfl⟩ := under l
    exact key z 0#usize (by omega) (by rw [← e0]; simp only [sumOf, if_neg k1, if_pos k2])
  · obtain ⟨z, rfl⟩ := under (y := v.P.nodes.len) (by simpa using l.1)
    obtain ⟨y, rfl⟩ := under l.2.1
    exact key z y (by omega) e0
  · obtain ⟨z, rfl⟩ := under l.1
    obtain ⟨y, rfl⟩ := under l.2.1
    exact key z y (by omega) e0
  · have := F.sums.1
    have := cap_eq
    obtain ⟨z, rfl⟩ := usize_of (n := a) (by have := k5.2.1; scalar_tac)
    exact key z 0#usize (by omega) (by rw [← e0]; simp only [sumOf, if_neg k1, if_neg k2, if_neg k3, if_neg k4])
theorem gap_idle {P : Plan} (K : Known P C) {c t} (T : TestIn P c t) (er : t.ring = C.whole) (hl : t.gap.val = [] ∨ t.gap.val.length = P.terms.slots.val)
    (link : Option Linked) (m : Mem) {s} (hs : s < P.terms.slots.val) (e : t.gap.val.getD s none = none) : (C.values (if t.gap.val = [] then .none else
      link.elim .none fun y => linkGap P y m (if t.ring = .P26 then 1 else 0) P.terms.slots.val)).getD s 0 = 0 := by
  have none : (C.values .none).getD s 0 = 0 := by cases K <;> rfl
  split
  · exact none
  next g =>
  cases link with
  | none => exact none
  | some y =>
  have l := hl.resolve_left g
  obtain ⟨B1, B2⟩ := T.blinds.2.1
  have no : ¬ GapPart P t.ring s := fun p => by
    have := ((B2 s (l ▸ hs)).1.2 p)
    rw [List.getD_eq_getElem _ _ (l ▸ hs)] at e
    simp [e] at this
  obtain ⟨s', i, gi, -⟩ : ∃ s, GapPart P t.ring s := by by_contra c; exact g (B1.2 (not_exists.1 c))
  have s0 : s ≠ 0 := fun z => no ⟨i, gi, .inl z⟩
  have zero (R : Type) [CommRing R] (n : ℕ) (hn : gapRing n = t.ring) (k) : Batch.gapAt R P y m n s k = 0 := by
    rw [Batch.gapAt, if_neg s0, zero_sub, neg_eq_zero]
    refine sum_eq_zero fun j hj => sum_eq_zero fun a ha => absurd ⟨j, ⟨mem_range.1 (mem_filter.1 hj).1, (mem_filter.1 hj).2 ▸ hn⟩, .inr
      ⟨_, bang_mem (mem_range.1 (mem_filter.1 ha).1), (mem_filter.1 ha).2⟩⟩ no
  have r : t.ring = .F ∨ t.ring = .P26 := by rw [← gi.2, gapRing]; split <;> simp
  cases K
  · rcases r with r | r <;> exact nomatch r.symm.trans er
  · have r : t.ring = .F := er
    simp [r, linkGap, deadF, fieldF, checkF, Vec.fs, hs, gapOf, zero Fq 0 r.symm, inF]
  · have r : t.ring = .P26 := er
    simp [r, linkGap, deadP, fieldP, checkP, Vec.ts, hs, gapOfP, zero Fs 1 r.symm, inP]
  · rcases r with r | r <;> exact nomatch r.symm.trans er

theorem stands_on [X : Ext] (A : Aes X aes) (W : Words64) {D : ℕ → Dead R T} {O} {J : Outer O} {a r} (h : Acts r d.x) (ok : d.Ok) (s : d.Searched)
    (G : Good d.x) (S : Settled d.x) (H : Held d.x) (ho : IsOuter J a d.b)
    (p : Passes (D (deg d.b.P)) d) (L : ∀ i, Tested (D (deg d.b.P)) (viewIn (D (deg d.b.P)) d.b i) → Laws (D (deg d.b.P)) d.b.P I) :
    StandsOn D aes d := fun i hi e carried hc => by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := p i hi e
  replace L := L i p1
  generalize D (deg d.b.P) = C at *
  have F := s.sent.facts ok
  have T := Tested.facts L ok.rules.1 p1
  have fo := ok.rules.1.plan.1
  have run := ok.rules.1.plan.2.1
  obtain ⟨e1, e2, -, -, e5⟩ := ok.seen
  obtain ⟨ns, ph⟩ := now_eq s.2.1 nofun
  obtain ⟨s1, -, s3⟩ := S ⟨ns, e1 ▸ run, .inr (.inr (.inr ph))⟩
  have on : OnTest C I (seenBy r d) (viewIn C d.b i) := ⟨⟨W, L, sees h ok, F⟩, T⟩
  obtain ⟨cache, -, -, hcache⟩ := spec_imp_exists (cache_new W on.framed fun L m => line_names (fo.lines L m).1)
  replace hcache := hcache d.b rfl
  have small := fun w i => point_small (w := w) (i := i) on.toOn (stored h ok) hcache
  have co (n) (hn : n ≤ (testAt d.b.P 0 i).levels.val.length) : Slots.coins (testAt d.b.P 0 i) d.views 0 n =
      coinsOf (d.b.views ((testAt d.b.P 0 i).weighed.val + n)) 0 C.whole := by
    rw [Slots.coins, e5 ((testAt d.b.P 0 i).weighed.val + n) (lt_of_le_of_lt (Nat.add_le_add_left hn _) T.test.2.2), show (testAt d.b.P 0 i).ring = _ from p1.2.1]
  refine ⟨⟨?_, ?_⟩, ⟨fun l => (Slots.after C.toField d.b.P (testAt d.b.P 0 i) d.b.x d.views 0 false l).getD [],
    ?_, fun l hl => ?_, rfl⟩, ⟨p2, hc, fun w hw => ⟨_, (stands h ok).point hw⟩, fun _ m => point_shown fo (fun q hq => ?_) m⟩,
    ⟨fun k x y S eS t mt => ?_, fun k hk j hj y my => ?_⟩, ⟨p3, p5⟩, fun s hs e => ?_⟩
  · exact mem_members.2 (mem_listed.1 (e1 ▸ G.1.listed))
  · obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 s1
    have k := ok.keys.2 c ec
    have on : d.x.On d.k := s.2.2.1
    simp only [ownIn, show d.x.crew = some c from ec, Option.elim_some]
    rw [List.map_fst_zip (by rw [k.covers]; simp), k.sets, on.1, on.2.2.1, ← e1]; rfl
  · obtain ⟨j, ej⟩ := p1.2.2.1
    simp only [Slots.after, Slots.first, co 0 (Nat.zero_le _)]
    erw [ej]; rfl
  · obtain ⟨j, ej⟩ := p1.2.2.2 l hl
    obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 (p6 l hl.le)
    have n := p4 l hl _ ((co _ hl).symm ▸ ej)
    simp only [Slots.after, Slots.fold, co _ hl]
    erw [eσ, Option.bind_some, ej, Option.map_some]
    simp only [if_neg n]; rfl
  · have t := batch_tally fo run
    have R := (H.2 ns (e1 ▸ run)).2.2 (.inr (.inr ph)) s.2.2.2.1
    have : rounds d.b.P ≤ d.x.done + 1 := e1 ▸ h.logs.1 ▸ R.views.1
    rw [e2]; exact fun c hc' => s3 q (e1 ▸ hq) (by have := t.2.2.2 q hq; rw [← e1]; omega) c (e1 ▸ hc')
  · obtain ⟨n, en⟩ := sum_words (u := seenBy r d) F eS
    obtain ⟨k', ek⟩ : ∃ k' : Usize, k'.val = i := usize_of (T.test.1.le.trans (tallies d.b.P)[0]!.tests.property)
    obtain ⟨q, -, hq⟩ := spec_imp_exists (public_new on k' ek)
    obtain ⟨⟨_, _, _⟩, -, -, k2, -⟩ := spec_imp_exists (public_sum A on hq hcache ho n)
    have N := (k2 S en).2 t mt
    obtain ⟨z, f⟩ := t
    cases z with
    | lane w j => exact ⟨_, rfl, small w j N⟩
    | carried n => obtain ⟨y, e, l⟩ := hc n N.2; exact ⟨y, e, .inr l⟩
  · obtain ⟨c, mc, rfl⟩ := List.mem_map.1 my
    have lt := (test_facts (IsRing.test (z := (0, i)) ⟨by rw [tally_one ok]; omega, hi⟩ fo)).1 k hk
    obtain ⟨r1, r2, r3⟩ := reads_mem on.framed (F.lines k lt).1 hj c mc
    have cls : classOf (line d.b.P k).ring = C.cls := by
      rcases List.mem_append.1 hk with m | m
      · exact (L.narrow _ (T.test.2.1.small k m).2.1).2
      · exact congrArg classOf (T.test.2.1.whole k m).2.1
    exact r2 ▸ small c.1 c.2 ⟨r1, r3, r2 ▸ cls⟩
  · have := gap_idle L.known (IsRing.test (z := (0, i)) ⟨by rw [tally_one ok]; omega, hi⟩ fo) p1.2.1
      (T.test.2.1.blinds _ (.tail _ (.head _))).1 d.x.link d.x.mem hs e
    simpa only [ownIn, Member.gap, ← e1] using this
theorem _root_.Refine.SeedEngineFirm.Proof.stood_holds : Stood := fun W X aes A al d O J a r e s o ho => by
  obtain ⟨ok, pk, pf, pp, pl⟩ := opened W X aes A al d r e s o
  obtain ⟨-, ⟨c, h⟩, -⟩ := SeedEngineFirm.Proof.safeFirm_holds W X aes A al _ r
  have G := reached_good r
  have S := reached_settled r
  have H := reached_held r
  have V := ok.rules.1.valid
  have s' : (d.ask (some 0)).Searched := ⟨rfl, s.2⟩
  have k := ok.ask (some 0)
  have one {R T : Type} [CommRing R] {D : ℕ → Dead R T} {I : field.Whole T} (p : Passes (D (deg d.b.P)) d)
      (L : ∀ i, Tested (D (deg d.b.P)) (viewIn (D (deg d.b.P)) d.b i) → Laws (D (deg d.b.P)) d.b.P I) : StandsOn D aes d :=
    stands_on (d := d.ask (some 0)) A W h k s' G S H ho p L
  exact ⟨one pk fun _ _ => lawsK W V, one pf fun _ _ => lawsF W V, one pp fun _ _ => lawsP W V,
    one pl fun _ t => lawsL W V (Rules.test (v := viewIn _ d.b _) ok.rules.1 t)⟩

end Refine.SeedEngineFirm.Dispute
