import Gyre.Async.Quantum.Proof.Hashed.FollowFit
import Gyre.Async.Quantum.Proof.Hashed.FollowOpen
open Gyre.Async.Coupling Gyre.Async.Dealing Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Digests Classical

section General
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {x : Proc P A} {D : Digs P A} {s : Sid P A}
def dealOk (c : Ctx K A P) (x : Proc P A) (s : Sid P A) (b : ℕ) (ks : List (List A)) (N : List ℕ) (j : ℕ) (prev : List Shape) : Bool :=
  (x.dealtHd s b).isNone && decide (ks.length = s.n) && ks.all (fun g => decide (g.length = s.f + 1)) && nOk s j N &&
    (decide (b = 1) || decide (b = 2) && x.has (.fellBack s) || decide (b = 3 ∧ c.circ.rows s prev ≠ 0))
theorem deal_iff {b ks N} : (c.actDeal .none x s b ks N).isSome ↔
    ∃ y prev, c.live x s = some y ∧ c.prevFor .none x s b = some prev ∧ dealOk c x s b ks N y.1 prev := by
  unfold Ctx.actDeal dealOk
  cases c.live x s <;> cases c.prevFor .none x s b <;> simp [Faults.none]
theorem dealing_some {au way b ks N y prev} (hy : c.live x s = some y) (hp : c.prevFor .none x s b = some prev)
    (ok : dealOk c x s b ks N y.1 prev) : ∃ r, act D c .none au x way (.deal (.deal s b ks N)) = some r ∧
      .dealt s ks (header D c s y.1 prev N ks y.2) ∈ r.facts ∧ ∀ s st run pub, .used s st run pub ∉ r.facts := by
  simp only [act, dealing, hy, hp, Option.bind_some]
  exact ⟨_, if_pos ok, List.mem_cons_self, by simp⟩
theorem send_iff {st v} : (c.actMulSend .none x s st v).isSome ↔ (c.live x s).isSome ∧ (c.gate .none x s st 2).isSome ∧
    (x.has (.fellBack s) && !x.provedIn s st 2) := by
  unfold Ctx.actMulSend
  cases c.live x s <;> cases c.gate .none x s st 2 <;> simp [Faults.none]
theorem sending_some {au way st v y pub} (hy : c.live x s = some y) (hg : c.gate .none x s st 2 = some pub)
    (ok : x.has (.fellBack s) && !x.provedIn s st 2) : ∃ r pf, act D c .none au x way (.arith (.mulSend s st v)) = some r ∧
      .proved s st 2 y.1 pf ∈ r.facts ∧ pf.hashes = (s.positions.map fun k => ([], D.vec s st y.1 k (vecFor
        (c.colsOn .none s pub st y.1 (c.myPt x s)) (c.masksOn .none s pub st y.1 (c.myPt x s)) k, v.getD (k - 1) 0))) ∧
      ∀ s' st' run pub, .used s' st' run pub ∈ r.facts → ∃ n, st' = .pre n := by
  obtain ⟨n, rfl⟩ := Hiding.pre_of_mul _ ((Opening.gate_spec hg).2.2.2.1.resolve_left (by decide)).2
  simp only [act, mulSend, hy, hg, Option.bind_some]
  refine ⟨_, _, if_pos ok, List.mem_cons_of_mem _ List.mem_cons_self, rfl, fun s' st' run pub' h => ?_⟩
  simp only [List.mem_cons, Fact.used.injEq, reduceCtorEq, false_or] at h
  rcases h with h | h
  · exact ⟨n, h.2.1⟩
  · split at h
    · split at h <;> simp at h
    · rcases List.mem_append.1 h with h | h <;> rcases Opening.mem_toAll h with e | ⟨_, e⟩ <;> cases e
theorem had_add {σ : State P A} {pid r y} (hx : σ.running pid = some x) (h : (σ.add pid x r).Had y) : y ∈ r.facts ∨ σ.Had y := by
  obtain ⟨z, hz, hy⟩ := h
  rcases List.mem_or_eq_of_mem_set hz with hz | rfl
  · exact .inr ⟨z, hz, hy⟩
  · exact (List.mem_append.1 hy).imp_right fun h => ⟨x, List.mem_of_getElem? (Basic.running_some.1 hx).1, h⟩
theorem root_header {i prev N ks sh l} (hl : l ∈ s.members) (hi : l ≠ i) : rootOf (header D c s i prev N ks sh) l =
    rootOn D s (prev.length + 1) i l (c.mkRoot s i prev N l (Ctx.keyOf ks l) (c.mkItem s i prev N ks sh l)) := by
  have hb := Dealing.members_bounds hl
  rw [rootOf, List.getD_eq_getElem?_getD, header, List.getElem?_append_left (by rw [List.length_map, positions_length]; omega),
    positions_map_get _ (members_positions hl), Option.getD_some, if_pos ⟨hl, hi⟩]
theorem take_header {i prev N ks sh} : (header D c s i prev N ks sh).roots.take s.n = s.positions.map fun l =>
    if l ∈ s.members ∧ l ≠ i then rootOn D s (prev.length + 1) i l
      (c.mkRoot s i prev N l (Ctx.keyOf ks l) (c.mkItem s i prev N ks sh l)) else [] :=
  List.take_left' (by rw [List.length_map, positions_length])
theorem sum_mkHeader {i prev N ks sh} : (c.mkHeader s i prev N ks sh).roots.getD s.n [] =
    totals c (c.colW s i prev N ((c.mkHeader s i prev N ks sh).roots.take s.n)) s i prev N ks sh := by
  rw [Dealing.take_roots_mkHeader, Dealing.roots_mkHeader, List.getD_eq_getElem?_getD,
    List.getElem?_append_right positionRoots_length.le, positionRoots_length, Nat.sub_self]
  rfl
end General

variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I} {k : ℕ} {y pid x}
theorem go_made {b r} (h : Z.Acts k y pid x b) (hr : act Z.S.dig Z.S.c .none (Z.S.c.auth (Z.σ k)) x y.2 b = some r)
    (hu : ∀ s st run pub, .used s st run pub ∈ r.facts → ∃ n, st = .pre n) : Z.σ (k + 1) = (Z.σ k).add pid x r := by
  have e : Z.S.go (Z.σ k) y = some ((Z.σ k).add pid x r) := by
    simp only [Scene.go, move, h.2.1, Option.bind_some, step, h.2.2, hr, Option.map_some, Option.filter_some]
    refine if_pos (decide_eq_true (capped_mono (capped _ k) fun s st run pub hs g => (had_add h.2.2 g).resolve_left fun g => ?_))
    obtain ⟨n, rfl⟩ := hu _ _ _ _ g
    simp at hs
  rw [Pairing.σ, Z.S.at_succ h.1, e]
  rfl
theorem filter_no {α : Type} (o : Option α) : (o.filter fun _ => false) = none := by cases o <;> rfl
theorem filter_yes {α : Type} (o : Option α) : (o.filter fun _ => true) = o := by cases o <;> rfl
theorem prevFor_tag {c c' : Ctx Fq (V L) ℕ} (h : c'.dealTag = c.dealTag) (x : Proc ℕ (V L)) :
    c'.prevFor .none x = c.prevFor .none x := by
  funext s b
  have e : c'.shapes .none s = c.shapes .none s := by
    funext ds
    simp only [Ctx.shapes, Ctx.shape, h]
  simp only [Ctx.prevFor, e]
theorem own_dealTag (σ circ) : (Z.own σ circ).dealTag = Z.S.p.tag := rfl
theorem c_dealTag : Z.S.c.dealTag = Z.S.p.tag := rfl
theorem tag_dealTag (σ circ) : (Z.tag circ).dealTag = (mid Z σ circ).dealTag := by
  rw [like_mid.1.2.2.2.2.1, tag_eq]
  rfl
theorem akin_tag (B : Z.Base) (σ circ) : Akin (Z.own σ circ) (Z.tag circ) :=
  have R := rel_mid B (σ := σ) (circ := circ)
  have a := Akin.of_calls (mid_calls (Z := Z) σ circ).2 like_mid.2.symm
  ⟨a.I.trans (Keep.I_eq R), a.cor.trans (Keep.cor_eq R),
    a.nmask.trans (Keep.nmask_eq R), a.rows.trans (congrArg (·.rows) (Keep.circ_eq R)), a.strm.trans R.strm⟩
theorem Akin.of_rel {c d : Ctx Fq (V L) ℕ} {O : Opn ℕ (V L)} (R : O.Rel c d) : Akin c d :=
  ⟨Keep.I_eq R, Keep.cor_eq R, Keep.nmask_eq R, congrArg (·.rows) (Keep.circ_eq R), R.strm⟩
theorem colW_set (c : Ctx Fq (V L) ℕ) (F M W CF CM Cw Pw W' l) :
    (Luck.Vec.setMul (Luck.rp c F M W CF CM Cw Pw) W' l).colW = Cw := rfl
theorem items_set (c : Ctx Fq (V L) ℕ) (W l) : (Luck.Vec.setMul c W l).itemVals = c.itemVals := rfl
theorem own_sumName (σ) : sumName (Z.own σ (circ₀ Z)) = sumName Z.S.c := by
  funext s i prev N
  rw [sumName, sumName, Mir.own_itemVals, Mir.mid_set, items_set]
theorem own_fit (B : Z.Base) (hk : k ≤ Z.n) (hx : x ∈ (Z.σ k).procs) {circ} (hr : circ.rows = (Z.E.c Z.ω).circ.rows) (σ) :
    ∀ s keys H z l, .dealt s keys H ∈ (Z.sh.proc x).mem → (Z.sh.proc x).joinedAt s = some z → l ∈ s.members → l ≠ z.1 →
      rootOf (Z.O.hd H) l = (Z.own σ circ).mkRoot s z.1 H.prev H.N l (Ctx.keyOf keys l) ((Z.own σ circ).mkItem s z.1 H.prev H.N keys z.2 l) := by
  intro s keys H z l h1 h2 hl hz
  rw [Mir.joinedAt_proc] at h2
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨f, hf, e⟩ := Mir.of_mem _ _ h1
  have : ∃ ks, f = .dealt s ks H ∧ keys = Z.sh.m.keys s H.b (Mv.position x.party s) ks := by
    cases f <;> cases e
    exact ⟨_, rfl, rfl⟩
  obtain ⟨ks, rfl, rfl⟩ := this
  have o := (own_roots B hk hr (mem_N B hk hx) (List.mem_map_of_mem (List.mem_map_of_mem (Opening.joinedAt_mem hw)))
    (List.mem_map_of_mem (List.mem_map_of_mem hf))).2.1
  obtain ⟨a1, a2, -⟩ := (akin_tag B σ circ).eq
  rw [← a1, ← a2, hd_eq, rootOf]
  exact (congrArg (List.getD · (l - 1) []) o).trans (Dealing.rootOf_mkHeader hl hz)
theorem own_totals (B : Z.Base) (hk : k ≤ Z.n) (hx : x ∈ (Z.σ k).procs) (σ) {s ks H j sh} (h1 : .dealt s ks H ∈ x.mem)
    (h2 : .joined s j sh ∈ x.mem) : let c := Z.own σ (circ₀ Z)
    totals c (c.weighs s j H) s j H.prev H.N (Z.sh.m.keys s H.b (Mv.position x.party s) ks) (Z.sh.μ.share s j sh) =
      totals Z.S.mid (Z.S.mid.weighs s j H) s j H.prev H.N ks sh := by
  intro c
  have := inj B
  have o : (Z.O.hd H).roots = ((Z.tag (circ₀ Z)).mkHeader s j H.prev H.N (Z.sh.m.keys s H.b (Mv.position x.party s) ks)
      (Z.sh.μ.share s j sh)).roots := by
    rw [hd_eq]
    exact (own_roots B hk (circ := circ₀ Z) (congrArg (·.rows) (game_circ B.ok).symm) (mem_N B hk hx)
      (List.mem_map_of_mem (List.mem_map_of_mem h2)) (List.mem_map_of_mem (List.mem_map_of_mem h1))).2.1
  have hI := Dealing.inv_reach B.lifted.good (B.lifted.reach k hk)
  have hx' : Z.S.O.proc x ∈ (Z.S.O.state (Z.σ k)).procs := List.mem_map_of_mem hx
  obtain ⟨-, j', sh', hj, hw⟩ := hI.facts _ hx' _ (List.mem_map_of_mem (f := Z.S.O.fact x.party) h1)
  obtain ⟨rfl, rfl⟩ := (hI.once _ hx').2 _ _ _ _ _ hj (List.mem_map_of_mem (f := Z.S.O.fact x.party) h2)
  have o' : (Z.S.O.hd H).roots = (Z.S.c₁.mkHeader s j' H.prev H.N ks sh').roots := congrArg Header.roots hw.hd
  have R := rel_mid B (σ := σ) (circ := circ₀ Z)
  have e1 := sum_mkHeader (c := Z.tag (circ₀ Z)) (s := s) (i := j') (prev := H.prev) (N := H.N)
    (ks := Z.sh.m.keys s H.b (Mv.position x.party s) ks) (sh := Z.sh.μ.share s j' sh')
  have e2 := sum_mkHeader (c := Z.S.c₁) (s := s) (i := j') (prev := H.prev) (N := H.N) (ks := ks) (sh := sh')
  rw [← o, (akin_tag B σ _).eq.2.2.2.2.2, Keep.hd_roots, ← List.map_take,
    ← show (mid Z σ (circ₀ Z)).colW = (Z.tag (circ₀ Z)).colW from colW_set .., R.colW] at e1
  rw [← o', Keep.hd_roots, ← List.map_take, B.lifted.rel.colW, (Akin.of_rel B.lifted.rel).eq.2.2.2.2.2] at e2
  refine e1.symm.trans (.trans ?_ ((congrArg (List.map Z.sh.m.leaf) e2).trans (Mir.totals_fixed ..)))
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases H.roots[s.n]? <;> rfl
theorem deal_make (B : Z.Base) {s n N} (h : Z.Acts k y pid x (.deal (.deal s n (keys Z.S.τ s n (positionOf x s)) N))) (m : Rec L) :
    let b' : Async.Local ℕ (V L) := .deal (.deal s n (keys Z.τ s n (positionOf x s)) N)
    Z.Mirror Z.S.mid (Z.own (Z.σ' k) (circ₀ Z)) x (Z.sh.proc x) (.deal (.deal s n (keys Z.S.τ s n (positionOf x s)) N)) b' ∧
      let X := Z.O.proc (Z.sh.proc x); let c := Z.tag (circ₀ Z)
      ∀ z prev, c.live X s = some z → c.prevFor .none X s n = some prev →
        (c.actDeal .none X s n (keys Z.τ s n (positionOf x s)) N).isSome → ∀ ms e,
        (mid Z (Z.σ' k) (circ₀ Z)).forms s z.1 prev N (c.mkHeader s z.1 prev N (keys Z.τ s n (positionOf x s)) z.2).roots ms e =
          c.forms s z.1 prev N (c.mkHeader s z.1 prev N (keys Z.τ s n (positionOf x s)) z.2).roots ms e := by
  have := inj B
  have hk := Mir.le_n h
  have hx := Mir.mem_procs h
  have hr : (circ₀ Z).rows = _ := rows_eq B m (Z.σ' k) x (.join s)
  have l1 := Mir.live_proc Z.sh x Z.S.c (Z.own (Z.σ' k) (circ₀ Z)) s
  have l2 := Keep.live_proc (O := Z.O) (Z.sh.proc x) (Z.own (Z.σ' k) (circ₀ Z)) (Z.tag (circ₀ Z)) s
  have p1 := congrFun (congrFun (Mir.prevFor_proc Z.sh x Z.S.c (Z.own (Z.σ' k) (circ₀ Z))
    ((own_dealTag ..).trans c_dealTag.symm)) s) n
  have p2 : (Z.tag (circ₀ Z)).prevFor .none (Z.O.proc (Z.sh.proc x)) s n =
      (Z.own (Z.σ' k) (circ₀ Z)).prevFor .none (Z.sh.proc x) s n :=
    (congrFun (congrFun (prevFor_tag (tag_dealTag (Z.σ' k) (circ₀ Z)) _) s) n).trans
      (Keep.prevFor_proc (rel_mid B (σ := Z.σ' k) (circ := circ₀ Z)) s n)
  have o1 (j prev) : dealOk (Z.own (Z.σ' k) (circ₀ Z)) (Z.sh.proc x) s n (keys Z.τ s n (positionOf x s)) N j prev =
      dealOk Z.S.c x s n (keys Z.S.τ s n (positionOf x s)) N j prev := by
    simp only [dealOk, Mir.dealtHd_proc, Mir.has_fellBack, keys, List.length_map, List.all_map, Function.comp_def]
    rfl
  have o2 (j prev) : dealOk (Z.tag (circ₀ Z)) (Z.O.proc (Z.sh.proc x)) s n (keys Z.τ s n (positionOf x s)) N j prev =
      dealOk (Z.own (Z.σ' k) (circ₀ Z)) (Z.sh.proc x) s n (keys Z.τ s n (positionOf x s)) N j prev := by
    simp only [dealOk, Keep.dealtHd_proc, Keep.has_fell, Option.isNone_map]
    rfl
  by_cases acc : (Z.S.c.actDeal .none x s n (keys Z.S.τ s n (positionOf x s)) N).isSome
  swap
  · have no : ¬ ((Z.own (Z.σ' k) (circ₀ Z)).actDeal .none (Z.sh.proc x) s n (keys Z.τ s n (positionOf x s)) N).isSome := fun g => by
      obtain ⟨z, prev, g1, g2, g3⟩ := deal_iff.1 g
      obtain ⟨w, g0, rfl⟩ := Option.map_eq_some_iff.1 (l1.symm.trans g1)
      exact acc (deal_iff.2 ⟨w, prev, g0, p1.symm.trans g2, (o1 ..).symm.trans g3⟩)
    refine ⟨⟨⟨(·.2.2.2.2), rfl, nofun⟩, ⟨rfl, nofun⟩, rfl, fun _ _ => rfl, fun _ _ => ?_, ?_, rfl⟩, fun z prev g1 g2 g => ?_⟩
    · rw [Mir.trees_mid]
      simp only [trees, Bool.eq_false_iff.2 acc, Bool.eq_false_iff.2 no, filter_no, Option.bind_none, Option.getD_none,
        List.map_nil]
    · rw [Mir.sums_mid]
      simp only [sums, Bool.eq_false_iff.2 acc, Bool.eq_false_iff.2 no, filter_no, Option.bind_none]
    · obtain ⟨z, prev, g1, g2, g3⟩ := deal_iff.1 g
      exact (no (deal_iff.2 ⟨z, prev, l2.symm.trans g1, p2.symm.trans g2, (o2 ..).symm.trans g3⟩)).elim
  obtain ⟨w, prev, g1, g2, g3⟩ := deal_iff.1 acc
  obtain ⟨r, hr1, hr2, hr3⟩ := dealing_some (D := Z.S.dig) (au := Z.S.c.auth (Z.σ k)) (way := y.2) g1 g2 g3
  have nx := go_made h hr1 fun _ _ _ _ g => (hr3 _ _ _ _ g).elim
  have hj := (Basic.live_some g1).2
  have hs : positionOf x s = w.1 := by rw [positionOf, Keep.live_joined g1]; rfl
  obtain rfl : n = prev.length + 1 := by
    have := DA.prevFor_length g2
    simp only [dealOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at g3
    omega
  have hz : ({ x with mem := r.facts ++ x.mem } : Proc ℕ (V L)) ∈ (Z.σ (k + 1)).procs :=
    nx ▸ List.mem_of_getElem? (Basic.add_self r h.2.2)
  obtain ⟨e1, e2, e3⟩ := own_roots B (k := k + 1) hk hr (mem_N B (k := k + 1) hk hz)
    (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_append_right _ hj)))
    (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_append_left _ hr2)))
  have tot := own_totals B (k := k + 1) hk hz (Z.σ' k) (List.mem_append_left _ hr2) (List.mem_append_right _ hj)
  generalize hH : header Z.S.dig Z.S.c s w.1 prev N (keys Z.S.τ s (prev.length + 1) (positionOf x s)) w.2 = H at e1 e2 e3 tot
  have h1 : H.prev = prev := hH ▸ rfl
  have h2 : H.N = N := hH ▸ rfl
  rw [← hd_eq, e1] at e2 e3
  simp only [Header.b, onHd, Opn.hd, h1, h2] at e1 e2 e3 tot
  rw [show Z.sh.m.keys s (prev.length + 1) (Mv.position x.party s) _ = _ from e1] at tot
  rw [hs] at *
  rw [g1] at l1
  have a := deal_iff.2 ⟨_, prev, l1, p1.trans g2, (o1 ..).trans g3⟩
  have gd : guard Z.S.mid x y.2 Z.S.dig (.deal (.deal s (prev.length + 1) (keys Z.S.τ s (prev.length + 1) w.1) N)) :=
    ⟨nofun, nofun, nofun, nofun, nofun⟩
  have f := (B.lifted.fit k y pid _ x h.1 h.2.1 h.2.2).1.tree gd
  have rc := (Mir.wood_mem h gd).2
  rw [Mir.trees_mid] at f rc
  simp only [trees, acc, g1, g2, filter_yes, Option.map_some, Option.bind_some, Option.getD_some, List.forall_mem_map] at f rc
  have tr l (m1 : l ∈ s.members) (m2 : l ≠ w.1) : (Z.own (Z.σ' k) (circ₀ Z)).mkRoot s w.1 prev N l
      (Ctx.keyOf (keys Z.τ s (prev.length + 1) w.1) l) ((Z.own (Z.σ' k) (circ₀ Z)).mkItem s w.1 prev N
        (keys Z.τ s (prev.length + 1) w.1) (Z.sh.μ.share s w.1 w.2) l) = (Z.S.c.mkRoot s w.1 prev N l
      (Ctx.keyOf (keys Z.S.τ s (prev.length + 1) w.1) l) (Z.S.c.mkItem s w.1 prev N (keys Z.S.τ s (prev.length + 1) w.1) w.2 l)).map
        Z.sh.m.leaf := by
    obtain ⟨a1, a2, -⟩ := (akin_tag B (Z.σ' k) (circ₀ Z)).eq
    rw [← a1, ← a2, ← Dealing.rootOf_mkHeader m1 m2, rootOf, ← e2, ← f l (List.mem_filter.2 ⟨m1, decide_eq_true m2⟩) m1,
      ← root_header m1 m2, hH]
    exact Keep.rootOf_hd (O := Z.O) rfl H l
  refine ⟨⟨⟨(·.2.2.2.2), rfl, nofun⟩, ⟨rfl, nofun⟩, rfl, fun _ _ => rfl, fun way g => ?_, ?_, rfl⟩, fun z prev' g4 g5 _ ms e => ?_⟩
  · rw [Mir.trees_mid]
    simp only [trees, acc, a, g1, l1, g2, p1, filter_yes, Option.map_some, Option.bind_some, Option.getD_some, List.map_map]
    refine List.map_congr_left fun l hl => ?_
    simp only [Function.comp_apply, tr l (List.mem_filter.1 hl).1 (of_decide_eq_true (List.mem_filter.1 hl).2)]
  · have e : (header Z.dig (Z.own (Z.σ' k) (circ₀ Z)) s w.1 prev N (keys Z.τ s (prev.length + 1) w.1)
        (Z.sh.μ.share s w.1 w.2)).roots.take s.n = H.roots.take s.n := by
      rw [← hH, take_header, take_header]
      refine List.map_congr_left fun l _ => ?_
      split_ifs with q
      · rw [tr l q.1 q.2, Mir.rootOn_moved B (rc l (List.mem_filter.2 ⟨q.1, decide_eq_true q.2⟩))]
      · rfl
    rw [Mir.sums_mid]
    simp only [sums, acc, a, g1, l1, g2, p1, filter_yes, Option.map_some, Option.bind_some, hH]
    rw [Mir.totals_mid] at tot
    rw [own_sumName, ← tot]
    simp only [Ctx.weighs, e, h1, h2]
    rfl
  · obtain rfl : z = _ := Option.some.inj ((g4.symm.trans l2).trans l1)
    obtain rfl : prev' = prev := Option.some.inj ((g5.symm.trans p2).trans (p1.trans g2))
    rw [← e2]
    refine forms_at B H.roots (fun _ => ?_) ms e
    rw [share_eq B hk.le (mem_N B hk.le hx) (List.mem_map_of_mem (List.mem_map_of_mem hj))]
    exact e3
end Gyre.Async.Hashed.Follow
