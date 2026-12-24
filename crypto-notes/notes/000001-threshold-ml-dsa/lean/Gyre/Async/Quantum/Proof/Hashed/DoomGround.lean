import Gyre.Async.Proof.Digests.Inst
import Gyre.Async.Proof.Digests.TabSwap
import Gyre.Async.Quantum.Proof.Hashed.DoomGroundTag
import Gyre.Async.Quantum.Proof.Hashed.DoomSteps
import Gyre.Async.Quantum.Proof.Hashed.LiftPlan
import Gyre.Async.Quantum.Proof.Hashed.Opens
open Gyre.Async.Coupling Gyre.Async.Digests Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {S : Scene L}
namespace Ground

theorem tabled (S : Scene L) : Opening.Tabled S.h S.D := fun y hy => by
  simp only [Scene.D, Link.graph, List.mem_toFinset, List.mem_map] at hy
  obtain ⟨x, -, rfl⟩ := hy
  rfl
theorem off_eq (h : S.Ok) (s b i l) : S.t.τ (.offset s b i l) = S.τ (.offset s b i l) := congrFun h.lies.fixed _
theorem leaf_eq (h : S.Ok) (d : S.p.Dims) :
    (mover (S.base d).E.p (S.base d).τ (S.base d).c).leaf = (mv S.q S.t).leaf := by
  funext lf
  simp only [Mv.leaf, mv, mover, off_eq h]
  rfl
variable (h : S.Ok) (d : S.p.Dims)
include h
theorem hd_eq (H) : ((S.base d).O S.D).hd H = onHd (mv S.q S.t).leaf (S.O.hd H) := by
  simp only [Base.O, leaf_eq h, Opn.hd, onHd, Scene.O, opn, List.map_map, Function.comp_def]
theorem stmt_eq (st) : ((S.base d).O S.D).stmt st = onStmt (mv S.q S.t).leaf (S.O.stmt st) := by
  simp only [Opn.stmt, onStmt, onSay, hd_eq h, List.map_map, Function.comp_def, Option.map_map]
theorem sts_eq (X) : ((S.base d).O S.D).sts X = onSts (mv S.q S.t).leaf (S.O.sts X) := by
  simp only [Opn.sts, onSts, stmt_eq h, List.map_map, Function.comp_def]
theorem dg_eq (y) : ((S.base d).O S.D).dg y = onDigest (mv S.q S.t).leaf (S.O.dg y) := by
  simp only [Opn.dg, onDigest, sts_eq h]
theorem pf_eq (s st run j y) : ((S.base d).O S.D).pf s st run j y = onProof (mv S.q S.t).leaf (S.O.pf s st run j y) := by
  simp only [Opn.pf, onProof, Option.map_map, Function.comp_def, ← dg_eq h d]
  rfl
omit h in
theorem had {σ : State ℕ (V L)} {x y} (hx : x ∈ (S.N σ).procs) (hy : y ∈ x.mem) : ∃ x' ∈ σ.procs, x'.party = x.party ∧
    ∃ y' ∈ x'.mem, y = (mv S.q S.t).fact x'.party (S.O.fact x'.party y') := by
  simp only [Scene.N, Mv.state, Opn.state, List.map_map, List.mem_map] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  simp only [Function.comp, Mv.proc, Opn.proc, List.map_map, List.mem_map] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨x', hx', rfl, y', hy', rfl⟩
theorem lies_tau : Lies sidOf S.τN := by
  have l : Lies sidOf S.t.τ := lies_inField _ _
  have e := field_retable S.q S.t.τ l S.t.τ
  rw [l.fixed] at e
  have k := lies_inField sidOf (retable S.q S.t.τ S.t.τ)
  rw [e] at k
  exact k
omit h in
theorem lies_ups : Lies (·.s) S.υN := by
  have l : Lies (·.s) S.t.υ := lies_inField _ _
  exact fun x => l (onMul (back S.q S.t.τ) x)
theorem good_cN : S.cN.Good :=
  good_game S.q S.u S.H S.τN S.υN S.π h.ok.dims (lies_tau h) lies_ups ⟨h.ok.2.2.1, h.ok.2.2.2.1⟩ h.binds
omit h in
theorem stage_inv (k : S.Lifted) : ∀ n ≤ S.l.length, S.cN.Reachable .none (S.N (S.at' n).1) ∧
    ∀ r, (S.N (S.at' n).1).Had (.ok (.committee r)) → Luck.epsNum r.n r.f r.t * q ^ (16 - degree r) ≤ S.p.eps := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨.refl, fun _ ⟨_, hx, _⟩ => nomatch hx⟩
  | succ n ih =>
    intro hn
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hy : S.l[n]? = some S.l[n] := List.getElem?_eq_getElem hn
    rw [S.at_succ hy]
    cases e : S.go (S.at' n).1 S.l[n] with
    | none => exact ⟨i1, i2⟩
    | some σ' =>
      have hp : S.Passes (S.at' n).1 S.l[n] := by
        by_contra hp
        rw [k.refuse _ _ hy hp] at e
        cases e
      have m := k.move _ _ hy hp
      rw [e, Option.map_some] at m
      obtain ⟨a, -, m⟩ := Option.bind_eq_some_iff.1 m
      obtain ⟨b, hr, hs⟩ := Option.bind_eq_some_iff.1 (Option.eq_some_of_filter_eq_some m)
      refine ⟨i1.tail ⟨b, hs⟩, ?_⟩
      rintro r ⟨x', hx', hm⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
      rcases Base.origin hs hi hm (by simp [Basic.factKind]) with ⟨x, hx, hm⟩ | ⟨t, rfl, e⟩ | ⟨x, bl, r', -, -, ha, hm⟩
      · exact i2 r ⟨x, List.mem_of_getElem? hx, hm⟩
      · cases e
        exact resolve_committee (p := S.q) hr
      · exact absurd (Basic.act_kinds ha _ hm) (zero_not_kind bl)
theorem ins (k : S.Lifted) : Luck.Ins (S.env d) S.H S.τN (S.N S.last) := by
  obtain ⟨hr, he⟩ := stage_inv k _ le_rfl
  have hG := good_cN h
  refine ⟨hG, hr, lies_tau h, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := S.cN.always_joinedOk hG _ hr s hs
  obtain ⟨j, sh, x, hx, hj⟩ := hs
  have ht := ((Basic.loc_reachF _ _ (from_of_reach hr) x hx).1 _ hj).2.2.1
  exact ⟨Luck.ranges_of h1 h2 (Basic.openOk_spec h3).2.2 (degree_le _).2 h.ok.2.1, he s.committee ⟨x, hx, ht⟩⟩
theorem strm_eq : S.cN.strm = (S.base d).c.strm := by
  have e (x : Place (V L)) (hx : (∃ s b i l, x = .offset s b i l) ∨ ∃ s b i l k u, x = .stream s b i l k u) : S.τN x = S.τ x := by
    rcases hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact congrFun h.lies.fixed _
  funext s b i l κ v
  show S.p.draw (S.τN (.stream s b i l (if S.p.pair s i l then κ + diag (S.τN (.offset s b i l) 0) else κ) v)) v = _
  rw [e _ (.inl ⟨_, _, _, _, rfl⟩), e _ (.inr ⟨_, _, _, _, _, _, rfl⟩)]
  rfl
omit h in
theorem kin_of {c c' : Ctx Fq (V L) ℕ} (h1 : c'.I = c.I) (h2 : c'.cor = c.cor) (h3 : c'.line = c.line) (h4 : c'.nmask = c.nmask)
    (h5 : c'.pad = c.pad) (h6 : c'.strm = c.strm) (h9 : c'.b1 = c.b1)
    (h10 : c'.b2 = c.b2) (h11 : c'.circ = c.circ) : Kin c c' := by
  cases c; cases c'
  dsimp only at *
  subst h1 h2 h3 h4 h5 h6 h9 h10 h11
  rfl
theorem kin : Kin (S.base d).c S.cN := by
  have e : S.cN.circ = (S.base d).c.circ := circuit_tag S.p _ S.u S.H
  exact kin_of rfl rfl rfl rfl rfl (strm_eq h d) rfl rfl e
variable (one : Opening.Single S.p S.D)
include one
theorem back_root (r) : (cls S.p S.D).G ((((S.base d).O S.D).G r).map (back S.q S.t.τ)) = r := by
  have e : (((S.base d).O S.D).G r).map (back S.q S.t.τ) = openRoot S.D r := by
    show ((openRoot S.D r).map _).map _ = _
    rw [leaf_eq h, List.map_map, back_mv, List.map_id]
  rw [e]
  exact Opening.cls_root (tabled S) one r
theorem back_hd (H) : (cls S.p S.D).hd (onHd (back S.q S.t.τ) (((S.base d).O S.D).hd H)) = H := by
  simp only [Opn.hd, onHd, List.map_map, Function.comp_def, back_root h d one, List.map_id']
theorem back_sts (X) : (cls S.p S.D).sts (onSts (back S.q S.t.τ) (((S.base d).O S.D).sts X)) = X := by
  simp only [Opn.sts, onSts, Opn.stmt, onStmt, onSay, List.map_map, Function.comp_def, Option.map_map, back_hd h d one,
    Option.map_id', List.map_id']
theorem back_dg (y) : (cls S.p S.D).dg (onDigest (back S.q S.t.τ) (((S.base d).O S.D).dg y)) = y := by
  simp only [Opn.dg, onDigest, back_sts h d one]
theorem mul_eq (s ds st j n pf) (hj : ¬ S.p.pair s j j) :
    S.υN ⟨s, ds.map ((S.base d).O S.D).sts, st, j, n, ((S.base d).O S.D).pf s st 2 j pf⟩ =
      inField (·.s) (muls S.h) ⟨s, ds, st, j, n, pf⟩ := by
  have e1 : (((S.base d).O S.D).hashes s st j pf.hashes).mapIdx (fun k z => if S.p.pair s j (k + 1) then
      (([] : List (V L)), S.e (s, st, j, k + 1)) else (cls S.p S.D).V s st j (k + 1) z) = pf.hashes := by
    refine List.ext_getElem (by simp [Opn.hashes]) fun n _ _ => ?_
    simp only [Opn.hashes, List.getElem_mapIdx]
    rw [if_neg fun e => hj fun x hx => e x (by simp at hx; simp [hx])]
    exact Opening.cls_vec (tabled S) ..
  have e2 : ((ds.map ((S.base d).O S.D).sts).map (onSts (back S.q S.t.τ))).map (cls S.p S.D).sts = ds := by
    simp only [List.map_map, Function.comp_def, back_sts h d one, List.map_id']
  refine congrArg (drop (degree s.committee)) ?_
  show muls S.h ⟨s, _, st, j, n, _⟩ = muls S.h _
  simp only [muls, onMul, onProof, Opn.pf, e2, show (2 : ℕ) ≠ 1 by decide, if_false, e1]
end Ground
open Gyre.Async.Hashed.Doom.Ground
def Singled (L : Type) [Field L] [Algebra Fq L] : Prop := ∀ S : Scene L, S.Ok → Opening.Single S.p S.D
theorem grounded [Fintype L] (lifting : Lifting L) (single : Singled L) : Grounded L := fun S h => by
  have k := lifting S h
  have one := single S h
  have d := h.ok.dims
  refine ⟨ins h _ k, kin h _, ?_, lies_ups, fun X => ?_, fun s i n Hd => ?_, fun dg => ?_, fun s st j b pf => ?_,
    fun s ds st j n pf hj => mul_eq h _ one s ds st j n pf hj, ?_, ?_, ?_, ?_⟩
  · exact (List.map_injective_iff.2 Mv.leaf_injective).comp (Opening.openRoot_inj S.p (tabled S))
  · rw [sts_eq h]
    exact (tag_leaf k.blind _).trans (k.rel.tag X)
  · exact congrArg (fun H => inField sidOf (calls S.h S.τ) (.deal s i n H)) (back_hd h _ one Hd)
  · have e := back_dg h d one dg
    have e' : (((S.base d).O S.D).dg dg).sid = dg.sid := rfl
    exact congrArg (fun y => drop (degree dg.sid.committee) (calls S.h S.τ (.kings y))) e
  · have e : (cls S.p S.D).pf s st 1 j (onProof (back S.q S.t.τ) (((S.base d).O S.D).pf s st 1 j pf)) = pf := by
      obtain ⟨_ | dg, hs, ts, v⟩ := pf
      · rfl
      · exact congrArg (fun y => (⟨some y, hs, ts, v⟩ : Proof ℕ (V L))) (back_dg h d one dg)
    exact congrArg (fun y => drop (degree s.committee) (calls S.h S.τ (.check s st j b y))) e
  · rintro s i Hd key item ⟨x, hx, hy⟩
    obtain ⟨x', hx', -, y', hy', e⟩ := had hx hy
    cases y' <;> cases e
    exact ⟨_, _, ⟨x', hx', hy'⟩, (hd_eq h _ _).symm⟩
  · rintro dg ⟨x, hx, hy⟩
    obtain ⟨x', hx', -, y', hy', e⟩ := had hx hy
    cases y' <;> cases e
    exact ⟨_, ⟨x', hx', hy'⟩, (dg_eq h _ _).symm⟩
  · rintro s st j pf ⟨x, hx, hy⟩
    obtain ⟨x', hx', -, y', hy', e⟩ := had hx hy
    cases y' <;> cases e
    exact ⟨_, ⟨x', hx', hy'⟩, (pf_eq h _ ..).symm⟩
  · rintro s st j i ds pf xs ⟨x, hx, hy⟩
    obtain ⟨x', hx', -, y', hy', e⟩ := had hx hy
    cases y' <;> cases e
    exact ⟨_, _, ⟨x', hx', hy'⟩, by simp only [List.map_map, Function.comp_def, ← sts_eq h d], (pf_eq h _ ..).symm⟩
end Gyre.Async.Hashed.Doom
