import Refine.GraupelKeygen.Proof.Program.EarlyLoops
/-! # Rounds 4 and 5 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
open graupel_keygen (draws.places.MAIN draws.places.OPENING draws.places.LOCK_KEY draws.places.LOCK_KEYS draws.places.OK
  draws.places.G draws.places.G_OK)
open graupel_keygen.program (Secrets Tests)
namespace Early
variable [graupel_keygen.Ext] {R : Prog.Run} {p : program.Program} {ls : List Line} {h c : ℕ} (s : St R p ls h c)

include s in
theorem multiply_locks_spec {x : Secrets} (hp : ls ++ [.tie 122880 15360] ++ [.tie 138240 4800] ++ (List.range 5).map .lock <+: order)
    (a : SetsAre x.sets.val ls) (hm : MapsAre x.maps)
    (pr : At p x.products.val[0]! 153728 (twin · 0) ∧ At p x.products.val[1]! 153728 (twin · 1))
    (ho : Has R p x.ok 15360 (okey R.vals)) (ro : Rdys p x.ok) (hg : Has R p x.g 4800 (lockKey R.vals)) (rg : Rdys p x.g)
    (e0 : x.lock_products.val = []) (hc : c + 2 ^ 23 < 2 ^ 31) :
    Secrets.multiply_locks x p ⦃ y => let ms := [Line.tie 122880 15360] ++ [.tie 138240 4800] ++ (List.range 5).map .lock
      Go R p y.2 ls ms h c (2 ^ 23) ∧ ∃ z v, y.1 = { x with sets := z, lock_products := v } ∧ SetsAre z.val (ls ++ ms) ∧
        Each R y.2 v.val 5 30464 fun j i => times R.vals (.lock j) (30464 * j + i) i ⦄ := by
  have hp2 := (List.prefix_append _ _).trans hp
  have hp1 := (List.prefix_append _ _).trans hp2
  unfold Secrets.multiply_locks
  refine spec_bind ok_val fun r hr => ?_
  refine spec_bind (tie_spec s a hp1 hr.1 (ho.congr fun i hi => secret_ok hi) ro (by omega)) ?_
  rintro ⟨x1, p1⟩ ⟨g1, z1, e1, a1⟩
  obtain rfl : x1 = _ := e1
  refine spec_bind g_val fun r1 hr1 => ?_
  refine spec_bind (tie_spec g1.st (x := { x with sets := z1 }) a1 hp2 hr1.1 ((hg.mono g1.later).congr fun i hi => secret_g hi)
    (rg.mono hg.valid g1.later) (by omega)) ?_
  rintro ⟨x2, p2⟩ ⟨g2, z2, e2, a2⟩
  obtain rfl : x2 = _ := e2
  have l2 : Later R p p2 := g1.later.trans g2.later
  have s2 := g2.st
  refine spec_bind (points_small_spec s2.good hm (ho.mono l2) (ro.mono ho.valid l2) (s2.room (by omega))) ?_
  rintro ⟨t, p3⟩ ⟨q3, ht, rt⟩
  have s3 := quiet s2 q3
  refine spec_bind (concat_points s3.good ht rt (s3.room (by omega))) ?_
  rintro ⟨u, p4⟩ ⟨q4, hu, ru⟩
  have s4 := quiet s3 q4
  have l4 : Later R p p4 := (l2.trans q3.toLater).trans q4.toLater
  refine spec_bind (locks_loop s4 (x := { x with sets := z2 }) hp hm ⟨pr.1.mono l4, pr.2.mono l4⟩ (hg.mono l4) (rg.mono hg.valid l4)
    hu ru e0 (by omega)) ?_
  rintro ⟨v, p5⟩ ⟨g5, ev⟩
  refine spec.ret ⟨go_of (l4.trans g5.later) g5.st (by simp) (by omega), z2, v, rfl, ?_, ev⟩
  have := a2.frame (ms := (List.range 5).map .lock) (by simp)
  simpa only [List.append_assoc] using this

/-- The lines of round 4 before the pairs, and those of round 5 before the comparisons. -/
def four : List Line := [.links] ++ [.trits] ++ [.thin 0] ++ ([.tie 122880 15360] ++ [.tie 138240 4800] ++ (List.range 5).map .lock)
def five : List Line := [.cubes] ++ [.thin 1] ++ (List.range 5).map fun j => .tie (143040 + 15360 * j) 15360

theorem keys4 {x : Secrets} {i : Usize} (hi : i.val = 1) (s : St R p [] h c) (a : Inv R p 4 x) (hc : c + 2 ^ 24 < 2 ^ 31) :
    Secrets.key_steps { x with round := i } p ⦃ y => y.1 = .Ok () ∧ Go R p y.2.2 [] four h c (2 ^ 24) ∧ ∃ z t k v,
      y.2.1 = { x with round := 1#usize, sets := z, trits := t, sk := k, lock_products := v } ∧ SetsAre z.val four ∧
      TritsAre R y.2.2 t ∧ Has R y.2.2 k 61440 (sk R.vals 1) ∧
      Each R y.2.2 v.val 5 30464 fun j i => times R.vals (.lock j) (30464 * j + i) i ⦄ := by
  obtain rfl : i = 1#usize := UScalar.eq_of_val_eq hi
  obtain ⟨rk, ro, rg, -, e1, -⟩ := a.start rfl
  have hk : Has R p x.sk 61440 (sk R.vals 0) := a.sk
  unfold Secrets.key_steps
  refine spec_bind (Pₘ := fun y => y.1 = 1#usize ∧ Go R p y.2.2.2 [] ([.links] ++ [.trits]) h c (2 ^ 22 + 2 ^ 16) ∧
    SetsAre y.2.1.val [.links] ∧ TritsAre R y.2.2.2 y.2.2.1) ?_ ?_
  · show (lift (alloc.vec.Vec.deref_mut x.sets) >>= _) ⦃ _ ⦄
    simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    refine spec_bind (link_keys_spec s (by exact a.sets) (by first | decide +kernel | exact pre rfl) (by omega)) ?_
    rintro ⟨p1, ss⟩ ⟨g1, a1⟩
    refine spec_bind (Pl.array_at _ (by decide)) ?_
    rintro _ rfl
    refine spec_bind (Pl.array_at _ (by decide)) ?_
    rintro _ rfl
    refine spec_bind (trits_new g1.st (by first | decide +kernel | exact pre rfl) (a.trit_twins.2.mono g1.later) (a.trit_twins.1.mono g1.later) (by omega)) ?_
    rintro ⟨t, p2⟩ ⟨g2, ht⟩
    exact spec.ret ⟨rfl, g1.trans g2, a1, ht⟩
  rintro ⟨i, z, t, p2⟩ ⟨e, g2, a2, ht⟩
  obtain rfl : i = 1#usize := e
  obtain ⟨th, e, hth⟩ := a.thinning 0 (by norm_num)
  refine spec_bind (Pₘ := fun y => Go R p2 y.2 ([.links] ++ [.trits]) [.thin 0] h (c + (2 ^ 22 + 2 ^ 16)) (2 ^ 19) ∧
    Has R y.2 y.1 61440 (sk R.vals 1)) (Pl.ite_spec (fun _ => ?_) fun n => absurd (by decide) n) ?_
  · refine spec_bind (Pl.sub_is (n := 0) rfl) fun j hj => ?_
    refine spec_bind (array_some _ (a := th) (by rw [hj]; exact e)) ?_
    rintro _ rfl
    exact thin_spec g2.st (by first | decide +kernel | exact pre rfl) (by norm_num) (thin_mono hth g2.later) (hk.mono g2.later) (rk.mono hk.valid g2.later) (by omega)
  rintro ⟨k, p3⟩ ⟨g3, hk'⟩
  have l3 : Later R p p3 := g2.later.trans g3.later
  refine spec_bind (multiply_locks_spec g3.st (x := { x with round := 1#usize, sets := z, trits := t, sk := k }) (by first | decide +kernel | exact pre rfl)
    (a2.frame (ms := [.trits, .thin 0]) (by simp)) a.maps ⟨a.products.1.mono l3, a.products.2.mono l3⟩ (a.okey.mono l3)
    (ro.mono a.okey.valid l3) (a.lockKey.mono l3) (rg.mono a.lockKey.valid l3) e1 (by omega)) ?_
  rintro ⟨x4, p4⟩ ⟨g4, z', v, e4, a4, ev⟩
  exact spec.ret ⟨rfl, go_of (l3.trans g4.later) g4.st rfl (by omega), z', t, k, v, e4, a4, ht.mono (g3.later.trans g4.later),
    hk'.mono g4.later, ev⟩

theorem keys5 {x : Secrets} {i : Usize} (hi : i.val = 2) (s : St R p (before 5) h c) (w : p.waiting.val = []) (a : Inv R p 5 x)
    (hc : c + 2 ^ 24 < 2 ^ 31) :
    Secrets.key_steps { x with round := i } p ⦃ y => y.1 = .Ok () ∧ Go R p y.2.2 (before 5) five h c (2 ^ 24) ∧ ∃ z t k,
      y.2.1 = { x with round := 2#usize, sets := z, trits := t, sk := k } ∧ SetsAre z.val (before 5 ++ five) ∧
      TritsAre R y.2.2 t ∧ t.opened.first.val = Line.cubes.start ∧ Has R y.2.2 k 61440 (sk R.vals 2) ⦄ := by
  obtain rfl : i = 2#usize := UScalar.eq_of_val_eq hi
  have hk : Has R p x.sk 61440 (sk R.vals 1) := a.sk
  unfold Secrets.key_steps
  refine spec_bind (Pₘ := fun y => y.1 = 2#usize ∧ y.2.1 = x.sets ∧ Go R p y.2.2.2 (before 5) [.cubes] h c (2 ^ 13) ∧
    TritsAre R y.2.2.2 y.2.2.1 ∧ y.2.2.1.opened.first.val = Line.cubes.start) ?_ ?_
  · refine spec_bind (trits_open s (by first | decide +kernel | exact pre rfl) (a.trits (.inl rfl)) (rdys_of_none w _) (by omega)) ?_
    rintro ⟨t, p2⟩ ⟨g2, ht⟩
    exact spec.ret ⟨rfl, rfl, g2, ht⟩
  rintro ⟨i, z, t, p2⟩ ⟨e, e', g2, ht, hf⟩
  obtain rfl : i = 2#usize := e
  obtain rfl : z = x.sets := e'
  obtain ⟨th, e, hth⟩ := a.thinning 1 (by norm_num)
  refine spec_bind (Pₘ := fun y => Go R p2 y.2 (before 5 ++ [.cubes]) [.thin 1] h (c + 2 ^ 13) (2 ^ 19) ∧
    Has R y.2 y.1 61440 (sk R.vals 2)) (Pl.ite_spec (fun _ => ?_) fun n => absurd (by decide) n) ?_
  · refine spec_bind (Pl.sub_is (n := 1) rfl) fun j hj => ?_
    refine spec_bind (array_some _ (a := th) (by rw [hj]; exact e)) ?_
    rintro _ rfl
    exact thin_spec g2.st (by first | decide +kernel | exact pre rfl) (by norm_num) (thin_mono hth g2.later) (hk.mono g2.later)
      ((rdys_of_none w _).mono hk.valid g2.later) (by omega)
  rintro ⟨k, p3⟩ ⟨g3, hk'⟩
  have l3 : Later R p p3 := g2.later.trans g3.later
  have el := a.locks rfl
  refine spec_bind (tie_locks_spec g3.st (x := { x with round := 2#usize, trits := t, sk := k }) (by first | decide +kernel | exact pre rfl) a.maps
    (by simpa only [List.append_assoc] using a.sets.frame (ms := [.cubes] ++ [.thin 1]) (by simp)) (el.mono l3)
    (all_rdy el w l3) (by omega)) ?_
  rintro ⟨x4, p4⟩ ⟨g4, z', e4, a4⟩
  exact spec.ret ⟨rfl, go_of (l3.trans g4.later) g4.st (by simp only [five, List.append_assoc]) (by omega), z', t, k, e4,
    by simpa only [five, List.append_assoc] using a4, ht.mono (g3.later.trans g4.later), hf, hk'.mono g4.later⟩
end Early
open Early

variable [graupel_keygen.Ext] (R : Prog.Run)
theorem stage4 : Stage R 4 := by
  intro x p s _ a
  rw [show test R.vals (4 - 1) = .ok () from rfl]
  obtain ⟨-, -, -, rc, -, e2⟩ := a.start rfl
  have r0 := a.round
  unfold Secrets.stage
  refine spec_bind (Pl.add_is (n := 1) (by simp; omega) (by norm_num)) fun i hi => ?_
  refine spec_bind (keys4 hi s a (by norm_num)) ?_
  rintro ⟨r, x1, p1⟩ ⟨e, g1, z, t, k, v, ex, a1, ht, hk, ev⟩
  obtain rfl : r = .Ok () := e
  obtain rfl : x1 = _ := ex
  refine spec_bind (branch_ok _) ?_
  rintro _ rfl
  refine spec_bind (pairs_loop g1.st (t := x.tests) (m := x.squares) (by first | decide +kernel | exact pre rfl)
    (MasksAt.mono a.squares g1.later) (a.candidates.1.mono g1.later) a.candidates.2
    (all_mono a.candidates.1 rc g1.later) e2 (by norm_num)) ?_
  rintro ⟨t2, p2, m⟩ ⟨g2, hm, w, et, ew⟩
  obtain rfl : t2 = _ := et
  have l : Later R p p2 := g1.later.trans g2.later
  refine spec.ret ⟨rfl, go_of l g2.st rfl (by norm_num), ?_⟩
  exact {
    round := rfl, sets := a1.frame (ms := (List.range 6).map .pairs) (by simp), maps := a.maps, squares := hm
    products := ⟨a.products.1.mono l, a.products.2.mono l⟩
    thinning := fun j hj => let ⟨t, e, h⟩ := a.thinning j hj; ⟨t, e, thin_mono h l⟩
    trit_twins := ⟨a.trit_twins.1.mono l, a.trit_twins.2.mono l⟩
    sk := hk.mono g2.later, okey := a.okey.mono l, lockKey := a.lockKey.mono l
    candidates := ⟨a.candidates.1.mono l, a.candidates.2⟩
    start := nofun, pairs := fun _ => ew, trits := fun _ => ht.mono g2.later, cubes := nofun
    locks := fun _ => ev.mono g2.later, mirror := nofun, points := nofun
    gram := fun h => absurd h (by norm_num), norm := fun h => absurd h (by norm_num)
    ranges := by simpa using a.ranges.mono l, good := nofun, chosen := fun h => absurd h (by norm_num)
    ends := by simpa using a.ends.mono l }

theorem stage5 : Stage R 5 := by
  intro x p s w a
  have w := w (by norm_num)
  rw [show test R.vals (5 - 1) = .ok () from rfl]
  have r0 := a.round
  have ep := a.pairs le_rfl
  have ra : CmpsAre R p x.tests.ranges [] False := by simpa using a.ranges
  unfold Secrets.stage
  refine spec_bind (Pl.add_is (n := 2) (by simp; omega) (by norm_num)) fun i hi => ?_
  refine spec_bind (keys5 hi s w a (by norm_num)) ?_
  rintro ⟨r, x1, p1⟩ ⟨e, g1, z, t, k, ex, a1, ht, hf, hk⟩
  obtain rfl : r = .Ok () := e
  obtain rfl : x1 = _ := ex
  refine spec_bind (branch_ok _) ?_
  rintro _ rfl
  refine Pl.ite_spec (fun _ => Pl.ite_spec (fun _ => ?_) fun n => absurd (show 2#usize ≤ 6#usize by decide) n)
    fun n => absurd (show 2#usize ≤ 2#usize by decide) n
  refine spec_bind (Pl.ite_spec (fun _ => compare_spec g1.st (t := x.tests) (a.candidates.1.mono g1.later)
    (all_rdy a.candidates.1 w g1.later) (ep.mono g1.later) (all_rdy ep w g1.later) ((ra.ready w).mono g1.later) (by norm_num))
    fun n => absurd rfl n) ?_
  rintro ⟨t2, p2⟩ ⟨g2, C, et, hC⟩
  obtain rfl : t2 = _ := et
  have l2 : Later R p p2 := g1.later.trans g2.later
  refine spec_bind (round_spec g2.st0 (l := .range 0) (by first | decide +kernel | exact pre rfl) rfl hC (J := 21) (by norm_num)
    (fun y hy => ?_) (by simp) (by simp [Line.len, joins]) (fun i hi => ?_) (used := 132) (MasksAt.mono a.squares l2)
    (by first | rfl | decide +kernel) (by decide) (by norm_num)) ?_
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
    simp [digits]
  · have : i / 21 < 6 := by have : (Line.range 0).len = 126 := rfl; omega
    rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map, List.getElem_range]
    rfl
  rintro ⟨C', p3, m⟩ ⟨g3, hC', hm⟩
  have l : Later R p p3 := l2.trans g3.later
  have l' : Later R p1 p3 := g2.later.trans g3.later
  rw [show (List.map (fun c => digits R.vals c Moulin.P) (List.range 6)).mapIdx (fun e y => join R.vals (.range 0) (21 * e) y) =
    (List.range 6).map (ranges R.vals · 1) from List.ext_getElem (by simp) fun i _ _ => by
      simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range]; rfl] at hC'
  refine spec.ret ⟨rfl, go_of l g3.st rfl (by norm_num), ?_⟩
  exact {
    round := rfl, sets := a1.frame (ms := [.range 0]) (by simp), maps := a.maps, squares := hm
    products := ⟨a.products.1.mono l, a.products.2.mono l⟩
    thinning := fun j hj => let ⟨t, e, h⟩ := a.thinning j hj; ⟨t, e, thin_mono h l⟩
    trit_twins := ⟨a.trit_twins.1.mono l, a.trit_twins.2.mono l⟩
    sk := hk.mono l', okey := a.okey.mono l, lockKey := a.lockKey.mono l
    candidates := ⟨a.candidates.1.mono l, a.candidates.2⟩
    start := nofun, pairs := fun _ => ep.mono l, trits := fun _ => ht.mono l', cubes := fun _ => hf
    locks := nofun, mirror := nofun, points := nofun
    gram := fun h => absurd h (by norm_num), norm := fun h => absurd h (by norm_num)
    ranges := by simpa using hC', good := nofun, chosen := fun h => absurd h (by norm_num)
    ends := by simpa using a.ends.mono l }
end Refine.GraupelKeygen.Program
