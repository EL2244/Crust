import Gyre.Async.Proof.Digests.Inst
import Gyre.Async.Proof.Digests.Step
import Gyre.Async.Proof.Digests.TabSwap
import Gyre.Async.Quantum.Proof.Hashed.KeepVals
import Gyre.Async.Quantum.Proof.Hashed.LiftPlan
import Gyre.Async.Quantum.Proof.Hashed.Sides
open Gyre.Async.Digests Gyre.Async.Game Gyre.Async.Rename Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Keyed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical

section Good
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
theorem act_good {au x b r} (h : c.act .none au x b = some r) {s i H key item} (hy : .good s i H key item ∈ r.facts) :
    ∃ xs, .pts s i H xs ∈ r.facts := by
  have hk := Basic.act_kinds h _ hy
  cases b with
  | deal a =>
    cases a with
    | deal s b keys N =>
      have hd : ∀ d : Ctx K A P, d.asDealer .none = d := fun d => rfl
      simp only [Ctx.act, Ctx.actDealing, Ctx.actDeal, hd, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
        Option.some.injEq] at h
      obtain ⟨z, -, prev, -, -, rfl⟩ := h
      simp only [List.mem_append, List.mem_cons, List.mem_map, reduceCtorEq, false_or, Fact.good.injEq, List.not_mem_nil,
        or_false, and_false, exists_false] at hy
      obtain ⟨rfl, rfl, rfl, -⟩ := hy
      exact ⟨_, List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
    | good s i H =>
      simp only [Ctx.act, Ctx.actDealing, Ctx.actGood, Option.bind_eq_some_iff] at h
      obtain ⟨z, -, pay, -, h⟩ := h
      split at h
      · obtain rfl := (Basic.ite_some h).2
        simp only [Ctx.goodFacts, List.mem_cons, Fact.good.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hy
        obtain ⟨rfl, rfl, rfl, -⟩ := hy
        exact ⟨_, .tail _ (.head _)⟩
      · cases h
    | _ => simp [Basic.actKinds, Basic.dealKinds, Basic.factKind] at hk
  | out a => cases a <;> simp [Basic.actKinds, Basic.outKinds, Basic.factKind] at hk
  | _ => simp [Basic.actKinds, Basic.calcKinds, Basic.factKind] at hk
theorem good_pts : ∀ σ, c.Reachable .none σ → ∀ (n : ℕ) x, σ.procs[n]? = some x → ∀ s i H key item,
    .good s i H key item ∈ x.mem → ∃ xs, .pts s i H xs ∈ x.mem := by
  refine Basic.reach_induct c .none (fun _ _ h => nomatch h) fun σ σ' a _ ih hs n x' hx' s i H key item hy => ?_
  cases hn : σ.procs[n]? with
  | none => rw [(Basic.step_new hs hn hx').2.2.1] at hy; cases hy
  | some x =>
    rcases Basic.step_row hs hn hx' with rfl | ⟨_, _, rfl⟩ | ⟨-, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
    · exact ih n _ hn _ _ _ _ _ hy
    · exact ih n x hn _ _ _ _ _ hy
    · rcases List.mem_append.1 hy with hy | hy
      · cases a with
        | approve => obtain ⟨-, -, rfl⟩ := hA; simp at hy
        | loc => obtain ⟨-, r, hr, rfl⟩ := hA; exact (act_good hr hy).imp fun _ => List.mem_append_left _
        | arrive => obtain ⟨-, m, -, -, rfl⟩ := hA; simpa [Basic.factKind] using Basic.take_kinds _ hy
        | inject => obtain ⟨-, -, rfl⟩ := hA; simpa [Basic.factKind] using Basic.take_kinds _ hy
        | _ => exact hA.elim
      · exact (ih n x hn _ _ _ _ _ hy).imp fun _ => List.mem_append_right _
    · exact ih n x hn _ _ _ _ _ hy
end Good

variable {L : Type} [Field L] [Algebra Fq L] {c c' : Ctx Fq (V L) ℕ} {σ σ' : State ℕ (V L)} {p : Game.Setup L} {u : Public}
theorem held_true (hG : c.Good) (hr : c.Reachable .none σ) (hL : c.NoLuck σ) {s b D} (he : σ.Had (.echoed (.deal s b D)))
    {d} (hd : d ∈ Ctx.counted .none s b D) {v} (hv : v ∈ c.layout s d.2.prev) :
    held c σ s d.1 d.2 v = c.truePt s 0 d.1 d.2 v := by
  have hI := Dealing.inv_reach hG hr
  obtain ⟨⟨js, h1, h2, h3⟩, -⟩ := Top.countedGood c hG σ hr s b D he d hd
  have fam := (Top.oneFamily c hG σ hr hL s b D he d hd).2
  obtain ⟨x₀, hx₀, e₀⟩ := he
  have ok : c.committeeOk s.committee = true := (hI.facts x₀ hx₀ _ e₀ s b D rfl).2
  have nd : s.committee.ps.Nodup := by
    simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    tauto
  unfold held
  dsimp only
  generalize hf : (fun j : ℕ => σ.procs.find? fun x => (x.joinedAt s).any (·.1 = j) && (x.ptsOn s d.1 d.2).isSome) = f
  have hf' (j : ℕ) : (σ.procs.find? fun x => (x.joinedAt s).any (·.1 = j) && (x.ptsOn s d.1 d.2).isSome) = f j := congrFun hf j
  simp only [hf']
  have len : s.f < (s.members.filter fun j => (f j).isSome).length := by
    obtain ⟨k1, k2⟩ := Dealing.memberSet_spec.1 h1
    refine h2.trans_le (List.subperm_of_subset k1 fun j hj => List.mem_filter.2 ⟨k2 j hj, ?_⟩).length_le
    obtain ⟨x, hx, hp, key, item, hg⟩ := h3 j hj
    obtain ⟨-, j', sh, hj', -⟩ := hI.facts x hx _ hg
    obtain rfl : j' = j := Dealing.party_inj nd (hI.facts x hx _ hj').1 hp
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨xs, hxs⟩ := good_pts σ hr n x hn _ _ _ _ _ hg
    obtain ⟨ys, hys⟩ := Opening.ptsOn_some hxs
    rw [← hf', List.find?_isSome]
    refine ⟨x, hx, ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, x.joinedAt s = some y :=
      Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨_, hj', by simp⟩)
    simp [hy, hys, ((hI.once x hx).2 _ _ _ _ _ (Opening.joinedAt_mem hy) hj').1]
  rw [interp_congr c.I (v' := fun j => c.truePt s j d.1 d.2 v) fun j hj => ?_]
  · refine interp_of_isPoly c.I ((Dealing.members_nodup.filter _).sublist (List.take_sublist ..)) (fun l hl => ?_)
      (Opening.truePt_isPoly c s d.1 d.2 v) (by rw [List.length_take]; omega) 0
    have := (Dealing.members_bounds (List.mem_filter.1 (List.mem_of_mem_take hl)).1).2
    have := (Dealing.sized ok).2.2.2
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 (List.mem_of_mem_take hj)).2
    rw [hx, Option.elim_some]
    rw [← hf'] at hx
    have k := List.find?_some hx
    simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at k
    obtain ⟨⟨y, hy, rfl⟩, xs, hxs⟩ := k
    rw [Ctx.myPt, hxs, Option.getD_some, fam x (List.mem_of_find?_eq_some hx) _ _ xs (Opening.joinedAt_mem hy)
      (Opening.ptsOn_mem hxs), Opening.getD_map_idxOf _ hv]
theorem keysIn_held (hG : c.Good) (hr : c.Reachable .none σ) (hL : c.NoLuck σ) : p.keysIn u c σ = keysIn p u c σ := by
  unfold Setup.keysIn keysIn
  refine List.filterMap_congr fun ⟨s, st, pub⟩ hz => ?_
  cases st with
  | pub =>
    obtain ⟨run, hu⟩ : ∃ run, σ.Had (.used s .pub run pub) := by
      obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 hz
      obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
      split at e <;> cases e
      exact ⟨_, x, hx, hy⟩
    have one : pub.deals.length = 1 := by
      rcases (Top.usedCounted c hG σ hr s _ run pub hu).2.2.2 with h | h
      · exact h.2
      · obtain ⟨_, e⟩ := Opening.pre_of_mul h.2.1
        cases e
    obtain ⟨D, hD⟩ := List.length_eq_one_iff.1 one
    obtain ⟨x, hx, hu⟩ := hu
    have he := (Top.heldCounts c hG σ hr s 1 D ⟨x, hx, (Top.afterHold c hG σ hr x hx s _ run pub hu).2.2.1 0 D
      (by rw [hD]; rfl)⟩).1
    have e : c.stepVals .none s pub .pub (c.truePt s 0) = c.stepVals .none s pub .pub (held c σ s) := by
      refine Opening.stepVals_congr (fun b d hd v hv => ?_) _
      rw [hD] at hd hv
      cases b with
      | zero =>
        have h0 : d.2.prev = [] := List.length_eq_zero_iff.1 (Nat.succ.inj (Opening.counted_b hd))
        exact (held_true hG hr hL he hd (h0 ▸ hv)).symm
      | succ b => simp [Ctx.countedAll] at hd
    simp only [e]
    rfl
  | _ => rfl
theorem keys_map (f : Pub ℕ (V L) → Pub ℕ (V L)) (hv : ∀ y, (f y).vals = y.vals)
    (hu : used σ' = (used σ).map fun z => (z.1, z.2.1, f z.2.2))
    (hm : ∀ g : Sd L → ℕ → Option Bytes, (σ'.procs.flatMap (·.mem.filterMap fun | .held (.msg s' _ m) => g s' m | _ => none)) =
      σ.procs.flatMap (·.mem.filterMap fun | .held (.msg s' _ m) => g s' m | _ => none))
    (hs : ∀ s y, c'.stepVals .none s (f y) .pub (held c' σ' s) = c.stepVals .none s y .pub (held c σ s)) :
    keysIn p u c' σ' = keysIn p u c σ := by
  unfold keysIn
  rw [hu, List.filterMap_map]
  refine List.filterMap_congr fun ⟨s, st, pub⟩ _ => ?_
  cases st with
  | pub =>
    simp only [Function.comp_apply, hs, hv]
    exact congrArg some (Prod.ext rfl (hm _))
  | _ => rfl
theorem held_map (g : Proc ℕ (V L) → Proc ℕ (V L)) (hp : σ'.procs = σ.procs.map g) (hI : c'.I = c.I) {s i H H'}
    (h1 : ∀ x, (g x).joinedAt s = x.joinedAt s) (h2 : ∀ x, (g x).ptsOn s i H' = x.ptsOn s i H)
    (h3 : ∀ x, c'.myPt (g x) s i H' = c.myPt x s i H) : held c' σ' s i H' = held c σ s i H := by
  funext v
  simp only [held, hp, hI, List.find?_map, Function.comp_def, h1, h2, Option.isSome_map]
  congr 1
  funext j
  cases List.find? _ σ.procs with
  | none => rfl
  | some x => exact congrFun (h3 x) v
theorem keys_open {O : Opn ℕ (V L)} (R : O.Rel c c') : keysIn p u c' (O.state σ) = keysIn p u c σ := by
  have := Keep.inj_of R
  refine keys_map O.pub (fun _ => rfl) ?_ (fun g => ?_) fun s y => Keep.stepVals_pub R s y (fun i H =>
    held_map O.proc rfl (Keep.I_eq R) (fun _ => Keep.joinedAt_proc ..) (fun _ => Keep.ptsOn_proc ..) fun _ => Keep.myPt_proc R ..) _
  · simp only [used, Opn.state, List.flatMap_map, List.map_flatMap, Opn.proc, List.filterMap_map, List.map_filterMap]
    congr 1; funext x; congr 1; funext y
    cases y <;> rfl
  · simp only [Opn.state, List.flatMap_map, Opn.proc, List.filterMap_map]
    congr 1; funext x; congr 1; funext y
    cases y <;> first | rfl | (rename_i e; cases e <;> rfl)
theorem keys_move {m : Mv Fq (V L) ℕ} (R : Rename.Rel m c') : keysIn p u c' (m.state σ) = keysIn p u m.c σ := by
  refine keys_map m.pub (fun _ => rfl) ?_ (fun g => ?_) fun s y => stepVals_key R s y _ fun i H =>
    held_map m.proc rfl R.I_eq (fun _ => joinedAt_proc _) (fun _ => ptsOn_proc ..) fun _ => myPt_proc R ..
  · simp only [used, Mv.state, List.flatMap_map, List.map_flatMap, Mv.proc, List.filterMap_map, List.map_filterMap]
    congr 1; funext x; congr 1; funext y
    cases y <;> rfl
  · simp only [Mv.state, List.flatMap_map, Mv.proc, List.filterMap_map]
    congr 1; funext x; congr 1; funext y
    cases y <;> first | rfl | (rename_i e; cases e <;> rfl)
theorem reach_move {m : Mv Fq (V L) ℕ} (R : Rename.Rel m c') (hr : m.c.Reachable .none σ) : c'.Reachable .none (m.state σ) := by
  induction hr with
  | refl => exact .refl
  | tail hr hs ih =>
    obtain ⟨a, hs⟩ := hs
    exact ih.tail ⟨_, (step_key R hr a).trans (by rw [hs]; rfl)⟩
variable {S : Scene L}
theorem lies_t : Lies sidOf S.t.τ := lies_inField _ _
theorem lies_tN : Lies sidOf S.τN := by
  have e := field_retable S.q S.t.τ lies_t S.t.τ
  rw [lies_t.fixed] at e
  exact (show S.τN = _ from e.symm) ▸ lies_inField _ _
theorem lies_uN : Lies (·.s) S.υN := fun x =>
  (show Lies (·.s) S.t.υ from lies_inField _ _) (onMul (back S.q S.t.τ) x)
theorem good_cN (h : S.Ok) : S.cN.Good :=
  good_game S.q S.u S.H S.τN S.υN S.π (Setup.Ok.dims (p := S.q) h.ok) lies_tN lies_uN ⟨h.ok.2.2.1, h.ok.2.2.2.1⟩ h.binds
theorem keys_calls (h : c' = withCalls c c') : keysIn p u c' σ = keysIn p u c σ := by
  have e (o : Ctx Fq (V L) ℕ) : (withCalls c o).wire = c.wire := by
    funext F s ys Ds pt w
    unfold Ctx.wire
    rfl
  rw [h]
  refine keys_map id (fun _ => rfl) (List.map_id' _).symm (fun _ => rfl) fun s y => ?_
  simp only [Ctx.stepVals, Ctx.wires, e]
  rfl
theorem mid_calls (p : Game.Setup L) (u h τ π e z S) : paramsAt p u h τ π e z S =
    withCalls (params p u h τ π z S) (paramsAt p u h τ π e z S) := rfl
theorem keys_lift (l : S.Lifted) (σ) : keysIn S.q S.u S.cN (S.N σ) = keysIn S.p S.u S.c σ :=
  (keys_move (p := S.q) (rel (t := S.t) l.blind)).trans ((keys_open l.rel).trans (keys_calls (mid_calls ..)))
theorem keys_same {q : Game.Setup L} {H τ τ' υ υ' π} :
    keysIn p u (q.game u H τ' υ' π) σ = keysIn p u (q.game u H τ υ π) σ := keys_calls (params_same ..)
end Gyre.Async.Hashed.Keyed
namespace Gyre.Async.Hashed
theorem keyed_of {L : Type} [Field L] [Algebra Fq L] (hl : Lifting L) : Keyed L := fun S h hL =>
  have l := hl S h
  ((Keyed.keysIn_held (Keyed.good_cN h) (Keyed.reach_move (rel (t := S.t) l.blind) (l.reach _ le_rfl))
    hL).trans (Keyed.keys_lift l _)).symm
end Gyre.Async.Hashed
