import LedgerRules.SafeLink
import LedgerRules.WitnessedChains
import DevicePrivacy.LedgerRules.TxidOrderDevice
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The recursive design in the games: every node is a witnessed chain. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Call W)}
section
variable {Au : Auth} {Sg : W × W → Prop} {look : Look W}
theorem moves_eq (hP : P.Ok) {b : Blk W} {t : Body W} {n id} (pos : 0 < t.As.length)
    (w : ∀ f ∈ t.facts o P (ancIn o b t), Wd Au N Sg D look f)
    (hk : ∀ a ∈ (wbOf o P look t (ancIn o b t) n id).aps o P, a.p.sp = true → a.isV o P = false) :
    moves o P b look t = (wbOf o P look t (ancIn o b t) n id).mv o P := by
  have e : ((range t.As.length).filterMap fun k => match look (.v (t.vpub o P (ancIn o b t) k)) with
      | some (.v _ w) => some (t.vpub o P (ancIn o b t) k, w) | _ => none) =
      (range t.As.length).map fun k => (t.vpub o P (ancIn o b t) k, vwOf o look (t.vpub o P (ancIn o b t) k)) := by
    rw [← filterMap_eq_map']
    refine filterMap_congr fun k m => ?_
    obtain ⟨_, _, e, _⟩ := (w _ (mem_facts hP (mem_range.1 m)).1).v
    rw [e]
  have f : ∀ {β} (p : AP W → Bool) (g : AP W → β) (l : List (AP W)), (l.filter p).map g = l.filterMap fun a => if p a then some (g a) else none :=
    fun p g l => by induction l <;> simp_all [filter_cons, filterMap_cons]; split <;> simp_all
  unfold moves; simp only [← ancIn.eq_1]; erw [e]
  have ps : (((range t.As.length).map fun k => (t.vpub o P (ancIn o b t) k, vwOf o look (t.vpub o P (ancIn o b t) k))).flatMap
      fun (x, w) => (x.g.zip w.pos).filterMap fun q => if q.1.1 && !q.2.isV (val o) P then some (q.1.2.1, w.rho, q.2) else none) =
      ((wbOf o P look t (ancIn o b t) n id).aps o P).filterMap fun a => if a.isV o P then none else some (a.g.1, a.rho, a.p) := by
    rw [flatMap_map, WB.aps, filterMap_flatMap]
    refine flatMap_congr fun k _ => ?_
    rw [WB.cell, filterMap_filterMap]; refine filterMap_congr fun q _ => ?_
    cases a : q.1.1 <;> cases b : q.2.isV (val o) P <;> simp [b, AP.isV, wbOf]
  rw [ps, WB.mv, WB.sps, WB.outs, f, f, filterMap_filterMap, filterMap_filterMap, filterMap_map]
  congr 1
  · exact filterMap_congr fun a m => by have := hk a m; cases h : a.p.sp <;> cases v : a.isV o P <;> simp_all [AP.note]
  · exact filterMap_congr fun a _ => by cases h : a.p.sp <;> cases v : a.isV o P <;> simp [h, v, AP.out]
  · obtain ⟨n, en⟩ : ∃ n, t.As.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
    rw [en, range_succ, filterMap_append, filterMap_eq_nil_iff.2 fun k m => by
      have := mem_range.1 m; have : ¬ k = n := by omega
      simp [Body.vpub, en, this]]
    simp [WB.chg, WB.c, wbOf, en, show ∀ a, (t.vpub o P a n).last = true by simp [Body.vpub, en],
      show ∀ a, (t.vpub o P a n).cmF = t.cmF by simp [Body.vpub, en], show ∀ a, (t.vpub o P a n).fee = t.fee by simp [Body.vpub, en]]
end

variable {E : Env W} {w : World (coreR o P Hs low)} {G : Ghost (coreR o P Hs low)}
  {ls : List (LedgerRules.Link (coreR o P Hs low))} {i : Nat} {n : Node (coreR o P Hs low)} {pl : Nat → W → Bool}
def toW (l : LedgerRules.Link (coreR o P Hs low)) : WBlk W := (l.blk, LedgerRules.look l.tab, l.id)
variable (o P Hs low) in
def ex (pl : Nat → W → Bool) (z : WB W) : Exec (coreR o P Hs low) :=
  ⟨(coreR o P Hs low).head z.b, z.mv o P, z.id, z.t / P.E, pl z.id (z.b.m o P)⟩
theorem toOption_ok {ε α} {x : Except ε α} {a} (h : x.toOption = some a) : x = .ok a := by cases x <;> cases h; rfl
theorem wch_chain (h : Wch E w ls i n) : Chain o P Hs ((ls.map toW).map (·.1)) n.st := by
  induction h with
  | nil => exact .nil
  | cons _ _ _ a _ _ _ _ _ _ ih =>
    obtain ⟨s, b, e⟩ := Option.map_eq_some_iff.1 a
    cases e; refine .cons ih ?_
    exact toOption_ok b
theorem wch_wd (hP : P.Ok) (k : (wits w).flatMap (witC N.sc) ⊆ D) (h : Wch E w ls i n) :
    ∀ l ∈ ls.map toW, ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o P y.2.2, Wd box N (SigOk E w) D l.2.1 f := by
  induction h with
  | nil => nofun
  | @cons _ _ _ l _ _ _ _ _ _ _ a cv g _ _ _ _ ih =>
    refine forall_mem_cons.2 ⟨fun y my f mf => ?_, ih⟩
    obtain ⟨s, _, e⟩ := Option.map_eq_some_iff.1 a
    cases e
    obtain ⟨p, mp, my⟩ := mem_flatten.1 my
    obtain ⟨x, mx, rfl⟩ := mem_map.1 (cv.1 ▸ mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨y, my, mf⟩⟩ : f ∈ l.tab.map Prod.fst)
    obtain ⟨m, sg, r, ok⟩ := g x mx
    refine ⟨x.2, cv.2 x mx, Option.isSome_iff_exists.2 ⟨sg, r⟩, fun _ q => k (mem_flatMap.2 ⟨x, m, q⟩), fun a b e1 e2 => ok _ ?_⟩
    change R o P Hs box x.1 x.2 = _ at r
    rw [e1, e2] at r
    simp only [R, hP.on, Option.ite_none_right_eq_some, Option.some.injEq] at r
    rw [← r.2]; exact .head _
theorem wch_head (h : Wch E w ls i n) : n.exec.map (·.head) = (mkZ o P (ls.map toW)).map fun z => (coreR o P Hs low).head z.b := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ _ ih => rw [map_cons, mkZ, map_append, map_append, ih, Link.heads, blkZ, map_map]; exact congrArg _ (map_map ..)
theorem wch_pl (h : Wch E w ls i n) : ∃ pl : Nat → W → Bool, ∀ l ∈ ls, pl l.id = l.pl := by
  induction h with
  | nil => exact ⟨fun _ _ => false, nofun⟩
  | @cons _ _ _ l _ _ _ _ h lt _ _ _ _ _ _ _ _ ih =>
    obtain ⟨pl, e⟩ := ih
    refine ⟨fun i => if i = l.id then l.pl else pl i, forall_mem_cons.2 ⟨by simp, fun x m => ?_⟩⟩
    have := h.le.2 x.id (h.path_eq ▸ mem_append_left _ (mem_map_of_mem m))
    simp [show x.id ≠ l.id by omega, e x m]
theorem wch_exec (c : Cx o P D) (k : (wits w).flatMap (witC N.sc) ⊆ D) (h : Wch E w ls i n) (hp : ∀ l ∈ ls, pl l.id = l.pl) {Sg}
    (p : ∀ z ∈ mkZ o P (ls.map toW), BOk box N Sg D z) : n.exec = (mkZ o P (ls.map toW)).map (ex o P Hs low pl) := by
  have wd := wch_wd c.ok k h
  induction h with
  | nil => rfl
  | @cons ls _ _ l _ _ _ _ h _ ep _ _ _ _ _ _ _ ih =>
    rw [map_cons, mkZ] at p ⊢
    rw [map_append, ← ih (fun l m => hp l (.tail _ m)) (fun z m => p z (mem_append_left _ m)) fun l m => wd l (.tail _ m), blkZ, map_map]
    refine congrArg _ ((map_map ..).trans (map_congr_left fun y my => ?_))
    have mz := mem_map_of_mem (f := fun y => wbOf o P (toW l).2.1 y.1 (ancIn o (toW l).1 y.1) (map toW ls).length (toW l).2.2) my
    obtain ⟨y', my', e1, e2⟩ := mem_blkZ mz
    have e3 : y.1 = y'.1 := congrArg WB.b e2
    have b := p _ (mem_append_right _ mz)
    have := moves_eq (n := (map toW ls).length) (id := l.id) c.ok (b.cells c).1 (e3 ▸ e1 ▸ wd _ (.head _) y' my')
      fun a m s => let ⟨_, _, q⟩ := b.ap m; q.real s
    simp only [Function.comp, ex, ep, nextEpoch, h.chain_eq, length_map, ← hp l (.head _)] at this ⊢
    congr 1

variable (c : Cx o P D)
include c
/-- the end of a witnessed chain of the game is a witnessed chain -/
theorem wch_ok (h : Wch E w ls i n) (k1 : chainC N.sc n.chain ⊆ D) (k2 : (wits w).flatMap (witC N.sc) ⊆ D) :
    ∃ Z pl, COk box N (SigOk E w) D (leaves o P n.chain) (views o P n.chain) Z ∧
    n.exec = Z.map (ex o P Hs low pl) ∧ Chain o P Hs n.chain n.st := by
  have e : n.chain = (ls.map toW).map (·.1) := by rw [h.chain_eq, map_map]; rfl
  have co := h.coins
  rw [← pairwise_map (f := fun x : Exec _ => x.head) (R := fun x y => x.ext.coin ≠ 0 → x.ext.coin ≠ y.ext.coin), wch_head h,
    pairwise_map] at co
  have H := link c (wch_chain h) (e ▸ k1) (wch_wd c.ok k2 h)
    co
  obtain ⟨pl, hp⟩ := wch_pl h
  exact ⟨_, pl, e ▸ H, wch_exec c k2 h hp fun z q => (H.body z q).1, e ▸ wch_chain h⟩
theorem ex_reads {Sg z} (h : BOk box N Sg D z) : (ex o P Hs low pl z).mv.ins.map sv = (z.sps o P).map (fun a => (a.cm o P, a.p.v.toNat)) ∧
    (ex o P Hs low pl z).made = (z.mks o P).map fun n => (n.cm o, n.v.toNat) := by
  refine ⟨(map_map ..).trans (map_congr_left fun a m => Prod.ext (note_cm (mem_filter.1 m).2) rfl), ?_⟩
  simp only [Exec.made, ex, WB.mv, WB.mks, map_append, map_map, map_cons, map_nil, (h.chg c).1]
  refine congrArg (· ++ _) (map_congr_left fun a m => ?_)
  obtain ⟨m, s⟩ := mem_filter.1 m
  obtain ⟨_, _, p⟩ := h.ap m
  exact Prod.ext (p.out c s).1 rfl
omit c in
theorem cast_sum {α} (f : α → Nat) (l : List α) : (l.map fun a => (f a : Int)).sum = ((l.map f).sum : Nat) := by
  induction l <;> simp_all
theorem COk.led {Sg lv vs Z} (H : COk box N Sg D lv vs Z) : Led (Z.map (ex o P Hs low pl)) := by
  have b := fun y (m : y ∈ Z.reverse) => (H.body y (mem_reverse.1 m)).1
  have := Led.of_laws (ex := ex o P Hs low pl) (H.laws c) ⟨fun y m => .of_eq (ex_reads c (b y m)).1, fun y m => .of_eq (ex_reads c (b y m)).2⟩
    (fun y m => by
      have := (b y m).bal c
      rw [← cast_sum, ← cast_sum] at this
      refine (congrArg List.sum (map_map ..)).trans (this.trans ?_)
      simp [totalS, ex, WB.mv, Function.comp_def]; rfl)
    fun y m z m' => (b y m).m_share c (b z m')
  rwa [reverse_reverse] at this
end DevicePrivacy.LedgerRules.Safe
