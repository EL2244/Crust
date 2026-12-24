import Refine.SeedEngine.Proof.Check.ResiduesWhole
import Refine.SeedEngine.Proof.CheckShort
import Refine.SeedEngine.Proof.Dots
/-! # The laws hold modulo p -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}
variable {P : Plan} {f : Folds} {x : Mem} {w : List R} {B : check.Big T} {s : store.Store}

theorem ringsP : Rings checkP := ⟨nofun, fun _ => ⟨nofun, nofun⟩, nofun, nofun, ⟨nofun, fun _ => rfl⟩, nofun, nofun⟩
theorem lanesP : Lanes checkP := fun _ _ _ d v h => by
  have full : v.There → (v.ss.map inP).length = _ := fun t => by
    obtain ⟨a, -, rfl, l, -⟩ := IsVec.ten h t
    simpa [Vec.ss] using l
  refine ⟨?_, full⟩
  by_cases t : v.There
  · exact (full t).le
  · rw [not_not.1 t]; exact Nat.zero_le _
theorem lanesP_getD (v : Vec) (i : ℕ) : (checkP.lanes v).getD i 0 = inP (v.ss.getD i 0) := by
  show (v.ss.map inP).getD i 0 = _
  rw [← inP_zero, List.getD_map]
theorem has_short (hP : All.Base P) (hs : Stands P s x) {a : Wire} {c : ℕ} (h : IsWire P a.val .Short c) (t : (x.points a.val).There) :
    HasShort s a (x.points a.val).ss ∧ (x.points a.val).ss.length = c := by
  obtain ⟨l, e, v, n, r⟩ := IsVec.ten (h.2.1 ▸ h.2.2 ▸ hs.point h.1) t
  have lt : a.val < s.points.val.length := hs.points.1 ▸ h.1
  rw [getElem!_pos s.points.val _ lt] at e
  have len : (x.points a.val).ss.length = c := by rw [v]; simpa [Vec.ss] using n
  exact ⟨⟨by rw [len, ← h.2.2]; exact hP.nodes _ h.1, l, by rw [List.getElem?_eq_getElem lt, e], r, by rw [v]; rfl⟩, len⟩
/-- The public vector of a line. -/
def shownOf (x : Mem) (L : Line) : List Fs := L.public.elim [] fun p => (x.publics p.val).ss
theorem linearP (hP : All.Base P) (hs : Stands P s x) {L} (h : Small checkP P x L) :
    Linear (HasShort s) (ShowsShort s) L (fun a => (x.points a).ss) (shownOf x L) := by
  refine ⟨fun a ha => ?_, fun p hp => ?_⟩
  · rcases List.mem_append.1 ha with m | m
    · have m : a.val ∈ formWires L.form := List.mem_append_right _ (List.mem_map_of_mem m)
      exact has_short hP hs (h.form.1.2.2 _ m) (h.form.2 _ m)
    · exact has_short hP hs (h.wire a (by simpa using m)).1 (h.wire a (by simpa using m)).2
  · obtain ⟨⟨h1, h2, h3, h4⟩, t⟩ := h.shown p hp
    obtain ⟨l, el, v, n, r⟩ := IsVec.ten (h2 ▸ h3 ▸ hs.publics.at h1 h4) t
    have lt : p.val < s.publics.val.length := hs.publics.1 ▸ h1
    rw [getElem!_pos s.publics.val _ lt] at el
    rw [shownOf, show L.public = some p from hp, Option.elim_some, v]
    exact ⟨⟨l, by rw [List.getElem?_eq_getElem lt, el], r, rfl⟩, by simpa [Vec.ss] using n⟩
theorem plainP {L : Line} (r : L.ring = .Short) (i : ℕ) : inP (linearAt L (fun a => (x.points a).ss) (shownOf x L) i) = plain checkP x L i := by
  simp only [linearAt, plain, entry, if_pos (show L.ring = checkP.small from r), lanesP_getD, inP_sub, shownOf]
  cases L.form.linear <;> cases L.wire <;> cases L.public <;> simp [inP_zero]
theorem groupsP (hP : All.Base P) (hs : Stands P s x) {g} (h : Ready checkP (fun a => RedS a.val) P x g) :
    GroupsP s g (fun a => (x.points a).ss) ∧ leftsP g (fun a => (x.points a).ss) = leftLanes checkP elP g x.points ∧
      rightsP g (fun a => (x.points a).ss) = rightLanes checkP g x.points := by
  refine ⟨⟨h.grouped.weights, ⟨h.grouped.size.1, h.grouped.size.2, h.some⟩, fun e m => ⟨(h.grouped.entries e m).2.2, fun a ha => ?_⟩⟩, ?_, ?_⟩
  · have : HasGroup checkP P a.val e.group.val ∧ (x.points a.val).There := by
      rcases List.mem_pair.1 ha with rfl | rfl
      exacts [⟨(h.grouped.entries e m).1, (h.there e m).1⟩, ⟨(h.grouped.entries e m).2.1, (h.there e m).2⟩]
    have k := has_short hP hs ⟨this.1.1, this.1.2.1, rfl⟩ this.2
    exact ⟨k.1, k.2 ▸ this.1.2.2⟩
  · simp only [leftsP, leftLanes, lanesP_getD]; rfl
  · simp only [rightsP, rightLanes, lanesP_getD]; rfl

theorem splitP {t a b i l j} (e : manyBelowP t (a + b) i = some (l, j)) :
    ∃ k, manyBelowP t a i = some (l.take a, k) ∧ manyBelowP t b k = some (l.drop a, j) := by
  induction a generalizing i l with
  | zero => exact ⟨i, rfl, by simpa using e⟩
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, manyBelowP, Option.bind_eq_some_iff] at e
    obtain ⟨⟨x, k⟩, e1, e2⟩ := e
    obtain ⟨⟨l', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
    obtain ⟨m, h1, h2⟩ := ih e3
    exact ⟨m, by rw [manyBelowP, e1, Option.bind_some, h1]; rfl, h2⟩
theorem drawsP {t a b i l j} (e : checkP.draw t (a + b) i = some (l, j)) :
    l.length = a + b ∧ ∃ k, checkP.draw t a i = some (l.take a, k) ∧ checkP.draw t b k = some (l.drop a, j) := by
  obtain ⟨⟨u, j'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  rw [Nat.mul_add] at e1
  obtain ⟨k, h1, h2⟩ := splitP e1
  refine ⟨by simp [pList], k, Option.map_eq_some_iff.2 ⟨_, h1, ?_⟩, Option.map_eq_some_iff.2 ⟨_, h2, ?_⟩⟩ <;> refine Prod.ext ?_ rfl
  · refine List.ext_getElem (by simp [pList]) fun c h h' => ?_
    have hc : c < a := by simpa [pList] using h
    simp only [pList, List.getElem_map, List.getElem_range, List.getElem_take, List.drop_take, List.take_take]
    rw [min_eq_left (by omega)]
  · refine List.ext_getElem (by simp [pList]) fun c h h' => ?_
    simp only [pList, List.getElem_map, List.getElem_range, List.getElem_drop, List.drop_drop, Nat.mul_add]

theorem wholeP (W : Words64) : WholeLaws checkP (fun a => RedS a.val) elP fp.P.Insts.Seed_engineCheckWhole where
  clone _ := rfl
  clone' _ := rfl
  zero := by
    obtain ⟨z, e, rfl⟩ := spec_imp_exists fp.P.default_spec
    exact ⟨_, e, isP26_zero⟩
  plus := fp.P.plus_spec
  minus := fp.P.minus_spec
  times := fp.P.times_spec
  draw st t i n out l j hn ho g e := by
    obtain ⟨⟨u, j'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    exact (wholeP_holds W).1 st t i n out u j' hn ho g e1
  draws _ _ _ _ _ _ := drawsP
  none _ _ := rfl
  nodes := ⟨fieldP_holds.2.2.1, Nat.cast_one⟩
  node m hm := by
    show fp.P.Insts.Seed_engineCheckWhole.node m ⦃ _ ⦄
    unfold fp.P.Insts.Seed_engineCheckWhole.node
    simp only [lift, bind_tc_ok]
    refine spec_mono (fp.P.embed_spec _ (Short26.small_cast hm).1) fun r hr => ⟨hr.1, ?_⟩
    rw [hr.2, (Short26.small_cast hm).2, inP_nat]; rfl
  is_node := fp.P.is_node_spec
  basis n a hn ha := fp.P.basis_spec n a ha hn
  dot := fp.P.dot_spec
  of _ _ _ d v h t := spec_mono (dataP_spec d) fun r hr => by
    obtain ⟨a, rfl, rfl, l, g⟩ := IsVec.p26 h t
    rw [hr]; exact ⟨⟨g, rfl⟩, l⟩
  wrap _ _ v h _ := (spec_ok _).2 ⟨rfl, rfl, h, rfl⟩
  mix := (wholeP_holds W).2

theorem lawsP (W : Words64) : BigLaws checkP (fun a => RedS a.val) elP fp.P.Insts.Seed_engineCheckBig where
  whole := wholeP W
  pairs := rfl
  pack := ⟨⟨fp.P.Insts.Seed_engineCheckBig.PACK, rfl, by unfold fp.P.Insts.Seed_engineCheckBig.PACK; exact Short.degP⟩, by decide, by decide, nofun⟩
  grouping := nofun
  rings := ringsP
  lanes := lanesP
  star _ _ _ _ _ _ _ _ _ h _ _ _ _ := (spec_ok _).2 (no_stars h nofun nofun nofun ..)
  starless _ _ _ _ _ _ := rfl
  joined P s x hP hs L d w u v h e k t1 t2 hw hl lu lv := by
    have r : L.ring = .Short := h.ring
    refine spec_mono (joinsShorts_holds W s L d (fun a => (x.points a).ss) (shownOf x L) w u v
      ⟨e, k.sizes, k.room, fun a ha => ?_, k.alone.2.2.2⟩ (linearP hP hs h) hw hl lu lv) ?_
    · obtain ⟨c, hc, hd⟩ := k.sides a ha
      have := has_short hP hs (r ▸ hc) (by rcases List.mem_pair.1 ha with rfl | rfl <;> assumption)
      exact ⟨this.1, this.2 ▸ hd⟩
    · rintro ⟨a, u', v'⟩ ⟨h1, h2, h3⟩
      simp only [dotLefts, dotRights, e, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp only [plainP r] at h1
      exact ⟨h1, h2, h3⟩
  rows P s x hP hs L w products h hw hl := by
    have r : L.ring = .Short := h.ring
    refine spec_mono ((bigP_holds W P s fun a => (x.points a).ss).1 L (shownOf x L) w products h.count (linearP hP hs h) (fun p m a ha => ?_) hw hl)
      fun z hz => ⟨hz.1, hz.2.trans (sum_congr rfl fun i _ => ?_)⟩
    · have : a.val ∈ formWires L.form := List.mem_append_left _ (List.mem_flatMap.2 ⟨p, m, by rcases List.mem_pair.1 ha with rfl | rfl <;> simp⟩)
      exact has_short hP hs (h.form.1.2.2 _ this) (h.form.2 _ this)
    · rw [rowWeight, if_pos h.ring, rowP, inP_add, plainP r]
      refine congrArg _ (congrArg _ ?_)
      cases products
      · exact inP_zero
      · simp only [if_true, productsAt, entry, if_pos h.ring, lanesP_getD, ← inP_mul]
        exact (map_list_sum (AdjoinRoot.of _) _).trans (by rw [List.map_map]; rfl)
  cross P s x hP hs g h := by
    obtain ⟨a, e1, e2⟩ := groupsP hP hs h
    refine spec_mono ((bigP_holds W P s _).2 g a).1 fun r hr => ?_
    refine ⟨by simpa [elsP] using congrArg List.length hr.2, hr.1, fun m hm n hn => ?_⟩
    rw [show r.val.map elP = _ from hr.2, getD_range_map, if_pos (by omega), show (m * 8 + n) / 8 = m by omega, show (m * 8 + n) % 8 = n by omega,
      e1, e2]
    rfl
  fold P s x hP hs g h first next u v h8 hf _ hn hu hv := by
    obtain e | ⟨e, -⟩ := hn
    · obtain ⟨a, e1, e2⟩ := groupsP hP hs h
      have l : next.val.length = 1 := by simpa using congrArg List.length e
      refine spec_mono (((bigP_holds W P s _).2 g a).2 first next u v h8 hf hu hv) ?_
      rintro ⟨u', v'⟩ k
      rw [e1, e2] at k
      simp only [e, l, upto_one, blend_one (blend_length ..)]
      exact k
    · cases e
  second _ _ _ _ _ _ _ e := nomatch e

end Refine.SeedEngine.Batch.Check.Proof
