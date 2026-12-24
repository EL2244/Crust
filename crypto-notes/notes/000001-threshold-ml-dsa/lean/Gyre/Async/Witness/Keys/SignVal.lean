import Gyre.Async.Proof.Keys.CircTrue
import Gyre.Async.Proof.Keys.TrueEval
import Gyre.Async.Witness.Keys.Pure
import Gyre.Async.Witness.Keys.Attempt
import Gyre.Async.Witness.Keys.Val
open Gyre.Async.Circuit Common
noncomputable section
namespace Gyre.Async.Base.Wit.Sg
export Gyre.Async (own tAns tOps tCalls tReady tFin tStep InPlan preOf finOf preOf_true finOf_true mem_tCalls earlierTrue_of follows_prepare openSigs_prepare)
export Gyre.Async.JoinRun.Kg.Long (PreSteps LateSteps)
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Gyre.Async.Game.Sg.Sign Gyre.Async.Game Gyre.Async.Game.Wit Classical
attribute [local irreducible] prepare finish stepsOn passing signature Circuit.verify Circuit.accepts
variable [Pick]
abbrev H0 : Bytes → Common.Out := Pick.H
theorem key_runs : ∃ ws, Runs H0 (keygen picked.A) ws (some (material.s1, picked.t)) := keyRun H0 picked.A Pick.cube
structure On (s : Sid ℕ Wit48.U) (D : Stmts ℕ Wit48.U) : Prop where
  flat : Flat s D
  kind : s.hd.kind = .sign
  keyAt : quiet.keyAt pubAt s = picked
  wire : trueW Wit.ctx s D (.key 0) = vec material.s1
variable (s : Sid ℕ Wit48.U) (D : Stmts ℕ Wit48.U)
abbrev shp : Shape := Wit.ctx.shape .none s 1 D
abbrev ev : Sv →ₗ[Fq] Fq := Sc.ev (scal quiet (trueW Wit.ctx s D))
abbrev val (st : Step) : List Fq := tStep H0 picked (ev s D) (shp s D) (quiet.sizes.tau s (shp s D)) (quiet.mu H0 picked 0) st
def Has (vals : List (Step × List Wit48.U)) (us : List Step) : Prop := ∀ u ∈ us, valsAt vals u = padded s.f (lifted (val s D u))
variable {s D} {vals : List (Step × List Wit48.U)}
theorem pfx {vals : List (Step × List Wit48.U)} {us st} (hv : Has s D vals us) (h : st ∈ us) :
    val s D st <+: quiet.scalars (valsAt vals st) := hv st h ▸ scalars_padded _ _
theorem has_pre {vals : List (Step × List Wit48.U)} {n : ℕ} (hv : JoinRun.Holds s.f (fun k => lifted (val s D (.pre k))) n vals) :
    Has s D vals ((List.range n).map .pre) := fun u hu => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
  exact hv j (List.mem_range.1 hj)
theorem Has.append {vals : List (Step × List Wit48.U)} {a b : List Step} (ha : Has s D vals a) (hb : Has s D vals b) :
    Has s D vals (a ++ b) := fun u hu => (List.mem_append.1 hu).elim (ha u) (hb u)
variable (h : On s D)
include h
theorem On.at : SignAt Wit.ctx quiet H0 picked s ∧ Wit.ctx.circ.live s = (quiet.circ H0 picked).live s ∧
    Wit.ctx.circ.voids s = (quiet.circ H0 picked).voids s ∧ Wit.ctx.circ.accepts s = (quiet.circ H0 picked).accepts s ∧
    Wit.ctx.circ.result s = (quiet.circ H0 picked).result s ∧ Wit.ctx.circ.rows s [] = quiet.sizes.rows1 s ∧
    Wit.ctx.circ.maxAttempts s = quiet.sizes.tauMax s ∧ Wit.ctx.circ.attemptSet = 1 := by
  have hs := h.kind
  rw [← h.keyAt]
  refine ⟨⟨funext fun _ => funext fun _ => if_pos hs, rfl, funext fun _ => funext fun _ => funext fun _ => if_pos hs,
    funext fun _ => funext fun _ => if_pos hs, funext fun _ => if_pos hs, funext fun η => tau_eq quiet s η, ?_⟩,
    rfl, rfl, rfl, rfl, rows1_eq quiet hs, ?_, rfl⟩
  · funext η vals st
    show (decide (Plan.Allowed s η) && Plan.mayRun quiet.counts quiet.roots s vals st && (if s.hd.kind = .sign then _ else _)) =
      (decide (Plan.Allowed s η) && Plan.mayRun quiet.sizes quiet.ways s vals st && _)
    rw [if_pos hs, Plan.mayRun, Plan.mayRun, if_pos hs, if_pos hs]
  · show quiet.counts.tauMax s = quiet.sizes.tauMax s
    simp only [Plan.Sizes.tauMax, Plan.Sizes.most, need1_eq quiet hs, rows1_eq quiet hs]
attribute [local irreducible] Wit.ctx
theorem On.m : s.m = 4 := by simp [Sid.m, h.flat.four.2.2]
theorem On.shape : Wit.ctx.shape .none s 1 D = ⟨3, false, 0⟩ := by
  have hl : (Ctx.counted .none s 1 D).length = 4 := by
    rw [← List.length_map (f := fun d : ℕ × Header ℕ Wit48.U => d.1), h.flat.counted]; rfl
  have : Wit.ctx.dealTag D = 0 := by unfold Wit.ctx; rfl
  simp only [Ctx.shape, yieldOf, eta, hl, h.flat.len, h.flat.four.2.1, Faults.none, this]
  rfl
theorem On.allowed : Plan.Allowed s (⟨3, false, 0⟩ : Shape) := h.shape ▸ h.flat.allowed
theorem On.tau : 0 < quiet.sizes.tau s ⟨3, false, 0⟩ := by
  have hA := h.allowed
  have hmono : ∀ τ k, quiet.sizes.size1 s τ false k ≤ quiet.sizes.size1 s τ true k := fun τ k => by
    unfold Plan.Sizes.size1; split_ifs <;> first | exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _) | simp_all
  have hneed : quiet.sizes.need1 s 1 false ≤ quiet.sizes.need1 s 1 true := by
    unfold Plan.Sizes.need1 Plan.before
    exact Nat.add_le_add_left (List.sum_le_sum fun k _ => hmono 1 k) _
  have hrows : quiet.sizes.need1 s 1 true ≤ quiet.sizes.rows1 s * 3 := by
    unfold Plan.Sizes.rows1
    rw [if_pos h.kind]
    have h2 : quiet.sizes.need1 s 1 true ≤ 2 * Plan.cdiv (quiet.sizes.need1 s 1 true) (s.t - s.f) := by
      rw [h.flat.t, h.flat.four.2.1]; unfold Plan.cdiv; omega
    have := le_max_right (Plan.cdiv (quiet.sizes.need1 s quiet.sizes.B true) (s.m - s.f))
      (Plan.cdiv (quiet.sizes.need1 s 1 true) (s.t - s.f))
    omega
  unfold Plan.Sizes.tau
  rw [if_pos ⟨h.kind, hA⟩]
  exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_findGreatest (by omega) (hneed.trans hrows))
theorem On.rows : 137077 ≤ 3 * quiet.sizes.rows1 s := by
  have h1 : 137077 ≤ quiet.sizes.need1 s 1 true := le_trans (by simp [Plan.Sizes.own, h.kind, Game.Setup.sizes, Setup.sizes]) (Nat.le_add_right (quiet.sizes.own s 1) _)
  unfold Plan.Sizes.rows1
  rw [if_pos h.kind]
  have h2 : quiet.sizes.need1 s 1 true ≤ 2 * Plan.cdiv (quiet.sizes.need1 s 1 true) (s.t - s.f) := by
    rw [h.flat.t, h.flat.four.2.1]; unfold Plan.cdiv; omega
  have := le_max_right (Plan.cdiv (quiet.sizes.need1 s quiet.sizes.B true) (s.m - s.f))
    (Plan.cdiv (quiet.sizes.need1 s 1 true) (s.t - s.f))
  omega

theorem tau_pos : 0 < quiet.sizes.tau s (shp s D) := by rw [shp, h.shape]; exact h.tau

theorem On.s1 (c) : ev s D (keyS1 c) = material.s1 c := by
  rw [keyS1, Sc.ev_coord, scal, h.wire]
  exact (Coupling.sc_vec (p := quiet) _ _).trans (dif_pos c.2)
theorem core : ∃ rd e a b l, tReady H0 picked (ev s D) (shp s D) 0 = some rd ∧ (tAns H0 picked (ev s D) (shp s D) 0).length = 28 ∧
    Signed H0 picked material.s1 (rd.map (ev s D)) (quiet.enc 0) (quiet.mu H0 picked 0) e a b l ∧
    e <+: val s D (.w 0) ∧ val s D (.psi 0) = a ++ b ∧ val s D (.lam 0) = l := by
  have hη : (shp s D).eta = 3 := by rw [shp, h.shape]
  have tape : ∀ u < 137077, ev s D (own (shp s D) 0 u) = pat u := fun u hu => by
    rw [own, Sc.ev_coord, hη, scal, zero_mul, zero_add, trueW, h.flat.fresh u (h.at.2.2.2.2.2.1 ▸ hu.trans_le h.rows), fill, if_pos h.kind]
    exact sc_alg quiet.toSetup _
  have hk := h.s1
  have h1 : ev s D 1 = 1 := Sc.ev_one _
  unfold val
  generalize ev s D = φ at *
  generalize shp s D = η at *
  obtain ⟨ans, rd', run, hp, he'⟩ := pre_of_bits H0 picked.A (F := fun u => φ (own η 0 u)) tape
  obtain ⟨-, z, hz, he⟩ := preOf_true H0 picked φ η h1 0
  obtain ⟨rd, hz', hrd⟩ := Option.map_eq_some_iff.1 (he' _ he)
  subst hz'
  rw [← hrd] at run hp
  obtain ⟨ws, hw⟩ := key_runs
  obtain ⟨e, a, b, l, hs⟩ := signed H0 picked hw run hp (quiet.enc 0)
  have hr : tReady H0 picked φ η 0 = some rd := by unfold tReady; rw [hz]; rfl
  have fin : finOf H0 picked material.s1 (fun u => φ (own η 0 u)) (quiet.enc 0) = [e, a, b, l] := by
    rw [finOf_ret he]
    exact hs.opens _ _
  have hf : ∀ i < 4, (tFin H0 picked φ η 0 (quiet.mu H0 picked 0)).getD i [] = [e, a, b, l].getD i [] := fun i hi => by
    rw [← fin, finOf_true H0 picked φ η h1 material.s1 hk 0 rd hz _ i hi, tFin, hr]
    rfl
  refine ⟨rd, e, a, b, l, hr, ?_, hs, ⟨_, congrArg (· ++ _) (hf 0 (by omega)).symm⟩, congrArg₂ _ (hf 1 (by omega)) (hf 2 (by omega)), hf 3 (by omega)⟩
  rw [length_of_ends H0 (follows_prepare picked.A) _ 0 _ _ hz (by simp), openSigs_prepare]
  rfl

theorem pre_ne {k : ℕ} (hk : k < 11) : val s D (.pre k) ≠ [] := by
  have ht := tau_pos h
  obtain ⟨-, -, -, -, -, -, hl, -⟩ := core h
  obtain ⟨i, hi, hs⟩ : ∃ i < 28, stepAt i = k := by
    refine ⟨if k < 5 then k else if k = 5 then 14 else if k < 9 then 2 * k + 8 else k + 17, ?_, ?_⟩ <;>
      interval_cases k <;> decide
  have hg := trueAns_get (ev s D) H0 (own (shp s D) 0) (prepare picked.A) 0 hi
  rw [← opens_true H0 _ _ _ 0 hi.le, List.getElem?_eq_getElem (by rw [← hl] at hi; exact hi)] at hg
  obtain ⟨op, hop, -⟩ := Option.map_eq_some_iff.1 hg.symm
  have hsig := sig_of_opens H0 (follows_prepare picked.A) _ 0 _ i op hop
  have hsz : 0 < Forms.size op := by
    rw [openSigs_prepare] at hsig
    interval_cases i <;> cases op <;> simp [sig] at hsig <;> (simp only [Forms.size]; omega)
  intro e
  have := List.flatMap_eq_nil_iff.1 e ((0, i), op) (mem_tCalls.2 ⟨ht, hi, hs, hop⟩)
  have := congrArg List.length this
  simp only [value_length, List.length_nil] at this
  omega

theorem val_ne {st : Step} (hst : st ∈ .lam 0 :: sooner (.lam 0)) : val s D st ≠ [] := by
  obtain ⟨rd, e, a, b, l, -, -, hs, hw, hψ, hl⟩ := core h
  obtain ⟨n1, n2, n3, n4⟩ := hs.len
  simp only [sooner, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
  · rw [hl]; exact List.ne_nil_of_length_pos (by omega)
  · exact pre_ne h hj
  · exact List.ne_nil_of_length_pos (lt_of_lt_of_le (by omega) hw.length_le)
  · rw [hψ]; exact List.ne_nil_of_length_pos (by rw [List.length_append]; omega)
theorem ready_val {us rd} (hv : Has s D vals us) (hu : ∀ u ∈ sooner (.w 0), u ∈ us)
    (hr : tReady H0 picked (ev s D) (shp s D) 0 = some rd) : quiet.ready H0 picked s (shp s D) vals 0 = some rd :=
  (Sg.ready_eq (earlierTrue_of fun u h' => hv u (hu u h')) (tau_pos h)).trans hr
theorem live_val (hv : Has s D vals (sooner (.w 0))) : Wit.ctx.circ.live s (shp s D) vals 0 = true ∧
    ∀ st ∈ [Step.w 0, .psi 0, .lam 0], Wit.ctx.circ.runs s (shp s D) vals st = true := by
  obtain ⟨rd, -, -, -, -, hr, -⟩ := core h
  have hA : Plan.Allowed s (shp s D) := by rw [shp, h.shape]; exact h.allowed
  have ht := tau_pos h
  have e := ready_val h hv (fun _ => id) hr
  refine ⟨by rw [h.at.2.1, Wit48.live_eq, e]; rfl, fun st hst => ?_⟩
  rw [h.at.1.runs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;>
    simp [Setup.circ, Plan.circ, Setup.base, Plan.mayRun, h.kind, Step.attemptNo, hA, ht, e]
theorem voids_val (hv : Has s D vals [.w 0]) : Wit.ctx.circ.voids s (shp s D) vals 0 = false := by
  obtain ⟨rd, e, a, b, l, -, -, hs, hw, -⟩ := core h
  rw [h.at.2.2.1, Wit48.voids_eq, cut (hw.trans (pfx hv List.mem_cons_self)) hs.len.1]
  simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
  exact hs.clear
theorem accepts_val (hv : Has s D vals (sooner (.lam 0))) : Wit.ctx.circ.accepts s (shp s D) vals 0 = true := by
  obtain ⟨rd, e, a, b, l, hr, -, hs, -, hψ, -⟩ := core h
  obtain ⟨n1, n2, n3, n4⟩ := hs.len
  have h2 := pfx hv (st := .psi 0) (by simp [sooner])
  rw [hψ] at h2
  have e1 : (fun i : Fin (5 * 256) => (quiet.scalars (valsAt vals (.psi 0))).getD i 0) = fun i : Fin (5 * 256) => a.getD i 0 :=
    funext fun i => getD_prefix ((List.prefix_append a b).trans h2) (by omega)
  have e2 : (fun i : Fin (6 * 256) => ((quiet.scalars (valsAt vals (.psi 0))).drop 1280).getD i 0) =
      fun i : Fin (6 * 256) => b.getD i 0 := funext fun i => by
    obtain ⟨r, hr⟩ := h2
    rw [← hr, List.append_assoc, List.drop_left' n2]
    exact getD_prefix (List.prefix_append _ _) (by omega)
  rw [h.at.2.2.2.1]
  refine Wit48.accepts_of (ready_val h hv (fun _ => List.mem_append_left _) hr) ?_
  simp only [Setup.passes, Setup.late, List.getD_cons_succ, List.getD_cons_zero]
  rw [e1, e2]
  exact hs.accepts _ _
theorem result_val (hv : Has s D vals (.lam 0 :: sooner (.lam 0))) :
    (Wit.ctx.circ.result s (shp s D) 0 vals 0).isSome = true := by
  obtain ⟨rd, e, a, b, l, hr, -, hs, hw, hψ, hl⟩ := core h
  obtain ⟨n1, n2, n3, n4⟩ := hs.len
  have h1 := pfx hv (st := .w 0) (by simp [sooner])
  have h2 := pfx hv (st := .psi 0) (by simp [sooner])
  have h3 := pfx hv (st := .lam 0) List.mem_cons_self
  replace h1 := hw.trans h1
  rw [hψ] at h2; rw [hl] at h3
  rw [h.at.2.2.2.2.1]
  exact Wit48.result_of (ready_val h hv (fun _ hu => List.mem_cons_of_mem _ (List.mem_append_left _ hu)) hr) (cut h3 n4) hs.small
    ((congrArg (fun z => PrH H0 (z >>= Circuit.verify picked.rho picked.A picked.t))
      (signature_prefix h1 ((List.prefix_append a b).trans h2) n1 n2)).trans hs.sign)
theorem reads_eq {η : Shape} (hτ : 0 < quiet.sizes.tau s η) {st : Step} (hst : st ∈ .lam 0 :: sooner (.lam 0)) :
    Wit.ctx.circ.reads s η st = sooner st := by
  rw [h.at.1.reads]
  simp only [sooner, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | ⟨j, hj, rfl⟩ | rfl | rfl <;>
    simp only [Setup.circ, Plan.circ, Setup.base, sooner, need, Step.attemptNo, Option.any_some, hτ, decide_true, if_true,
      List.append_nil]
  rw [if_pos ⟨hj, trivial⟩]
theorem true_val {ms : List ℕ} (hm : ms.getLast?.getD 0 = 0) {vals : List (Step × List Wit48.U)} {st : Step}
    (hst : InPlan (quiet.sizes.tau s (shp s D)) st) (hv : Has s D vals (sooner st)) :
    trueVals Wit.ctx s ⟨[D], ms, none, vals⟩ st 0 = lifted (val s D st) := by
  have := Sg.Sign.stepVals_true (c := Wit.ctx) (p := quiet) (H := H0) (k := picked) (s := s) (D := D) (pub := ⟨[D], ms, none, vals⟩)
    (st := st) h.at.1 rfl rfl rfl hst (by rw [Pub.msg, hm]; exact hv)
  rw [Pub.msg, hm] at this
  exact this

omit h in
theorem pre_mem {k : ℕ} (hk : k < 11) : Step.pre k ∈ Step.lam 0 :: sooner (.lam 0) :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hk)))
theorem preSteps : PreSteps Wit.ctx s D fun k => lifted (val s D (.pre k)) where
  npre := by rw [h.at.1.npre]; exact if_pos (tau_pos h)
  reads k hk := reads_eq h (tau_pos h) (pre_mem hk)
  mode k := by rw [h.at.1.mode]; rfl
  runs k hk vals := by
    have := tau_pos h
    rw [shp, h.shape] at this
    rw [h.shape, h.at.1.runs]
    simp only [Setup.circ, Plan.circ, Setup.base, Plan.mayRun, h.kind, if_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h.allowed, by simp⟩, hk, this⟩
  vals k hk vals hv := true_val h rfl ⟨hk, tau_pos h⟩ (has_pre hv)
  ne k hk := Wit48.lifted_ne (val_ne h (pre_mem hk))
theorem attemptSets : 1 ≤ Wit.ctx.maxAttemptSets s := by
  have h1 := tau_pos h
  rw [shp, h.shape, Plan.Sizes.tau, if_pos ⟨h.kind, h.allowed⟩] at h1
  have h2 : 0 < quiet.sizes.tauMax s := by
    rw [Plan.Sizes.tauMax, if_pos h.kind]
    rw [h.flat.four.2.1]
    exact h1.trans_le (Finset.le_sup (f := fun x : ℕ × ℕ => quiet.sizes.most s (x.1 - 1) (decide (x.2 ≤ 3 * 1)))
      (b := (4, 4)) (by rw [h.flat.t, h.m]; decide))
  have e1 : Wit.ctx.circ.maxAttempts s = quiet.sizes.tauMax s := h.at.2.2.2.2.2.2.1
  have e2 : Wit.ctx.circ.attemptSet = 1 := h.at.2.2.2.2.2.2.2
  rw [Ctx.maxAttemptSets, e1, e2]
  omega
theorem lateSteps : LateSteps Wit.ctx s D (fun k => lifted (val s D (.pre k))) 0
    (lifted (val s D (.w 0))) (lifted (val s D (.psi 0))) (lifted (val s D (.lam 0))) where
  attempts := by rw [h.at.1.nattempts]; exact tau_pos h
  attemptSets := attemptSets h
  readsW := reads_eq h (tau_pos h) (by simp [sooner])
  readsPsi := reads_eq h (tau_pos h) (by simp [sooner])
  readsLam := reads_eq h (tau_pos h) (by simp)
  live vals hv := live_val h (has_pre hv)
  ne := ⟨Wit48.lifted_ne (val_ne h (by simp [sooner])), Wit48.lifted_ne (val_ne h (by simp [sooner])), Wit48.lifted_ne (val_ne h (by simp))⟩
  w vals hv := true_val h rfl (tau_pos h) (has_pre hv)
  voids vals hw := voids_val h (List.forall_mem_singleton.2 hw)
  psi vals hv hw := true_val h rfl (tau_pos h) ((has_pre hv).append (List.forall_mem_singleton.2 hw))
  accepts vals hv hw hp :=
    have e : Has s D vals (sooner (.lam 0)) :=
      (has_pre hv).append (List.forall_mem_cons.2 ⟨hw, List.forall_mem_singleton.2 hp⟩)
    ⟨accepts_val h e, true_val h rfl (tau_pos h) e⟩
  result vals hv hw hp hl := result_val h (List.forall_mem_cons.2
    ⟨hl, (has_pre hv).append (List.forall_mem_cons.2 ⟨hw, List.forall_mem_singleton.2 hp⟩)⟩)
end Gyre.Async.Base.Wit.Sg
