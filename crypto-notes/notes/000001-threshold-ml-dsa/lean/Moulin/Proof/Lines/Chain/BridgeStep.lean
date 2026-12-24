import Moulin.Proof.Gauss.Core.Base
import Moulin.Proof.Lines.Chain.BridgeCode
import Moulin.Proof.Lines.Chain.BridgeFill
import Moulin.Proof.Lines.Chain.BridgeUnits
open Common Shared.Games.Lifted
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Trees
open Classical Function Moulin.Proof.Renyi.Ad Shared.Games Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Gauss.Core (avg_map avg_bind' avg_const avg_prod coin_true)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (RealPair coin)
open scoped ENNReal
variable (C : Caps) (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq) (cls : Class) (rho : Key) (set : Cover)

def mode : Bool → Mode | true => .split | false => .sim
def Tw : Bool → Moulin.Rejection.Test (Fp × Chal) 1 | true => test cls.row s | false => (test cls.row s).ideal
def host (w : Bool) (x : Ask) (σ : Pair × State) : PMF (x.Reply × Pair × State) :=
  fixed g ((fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2)
def named (t : Attempts) : Pair × State := (s, ⟨A, T, some (cls, rho), t, set⟩)
variable {C g s A T cls rho set}
theorem mode_ne (w : Bool) : mode w ≠ .set := by cases w <;> exact fun h => nomatch h
theorem host_use {w u t} {γ : Type} {p : Common.P γ} {v : γ → u.Value} {t' : γ → Attempts}
    (h : late C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) = (fun x => some (v x, t' x, set)) <$> p) (F) :
    avg (host C g w (.use u) (named s A T cls rho set t)) F =
      avg (fixed g p) fun x => F (some (v x), named s A T cls rho set (t' x)) := by
  have e : code C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) =
      late C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) := by cases w <;> rfl
  simp only [host, named, reply, State.pk, e, h, fixed_map', avg_map]
theorem host_none {w u t} (h : late C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) = pure none) :
    host C g w (.use u) (named s A T cls rho set t) = .pure (none, named s A T cls rho set t) := by
  have e : code C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) =
      late C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) := by cases w <;> rfl
  simp only [host, named, reply, State.pk, e, h]; rfl
theorem avg_bool {p : PMF Bool} {x : ℝ} (h : p true = .ofReal x) (h0 : 0 ≤ x) (G : Bool → ℝ≥0∞) :
    avg p G = .ofReal x * G true + .ofReal (1 - x) * G false := by
  have e : p false + p true = 1 := by rw [← tsum_bool, p.tsum_coe]
  rw [avg, tsum_bool, add_comm, ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one, ← h,
    ENNReal.eq_sub_of_add_eq (p.apply_ne_top _) e]

variable {t : Attempts} {D K : Finset (Fin C.blocks)} {U : Finset (Fin C.blocks × Slot)}
variable (g s A T cls rho set) in
abbrev Is (x : Ask) (t : Attempts) (D K : Finset (Fin C.blocks)) (U : Finset (Fin C.blocks × Slot)) : Prop :=
  Game.Kind Kit.src (fun w _ => Tw s cls w) (host C g) (fun α β t => named s A T cls rho set (fill α β t)) (Inv C.opens) x t D K U
theorem is_none (inv : Inv C.opens t D K U) {u}
    (h : ∀ w (α : Fin C.blocks → Kit.Pub) (β : Fin C.blocks → Kit.Sec),
      late C (mode w) s cls.row ⟨rho, A, high T⟩ T u (fill α β t, set) = pure none) :
    Is g s A T cls rho set (.use u) t D K U :=
  .idle (.pure (none, t)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv) fun w α β F => by
    rw [host_none (h w α β), avg_pure, avg_pure]
theorem of_get_fill {α : Fin C.blocks → Kit.Pub} {β : Fin C.blocks → Kit.Sec} {no i τ'} (h : (fill α β t).get no i = some τ') :
    ∃ τ, t.get no i = some τ ∧ τ.stage = τ'.stage := by
  obtain ⟨τ, e, rfl⟩ := Option.map_eq_some_iff.1 ((get_fill α β t no i).symm.trans h)
  exact ⟨τ, e, rfl⟩
theorem get_fill_of (α : Fin C.blocks → Kit.Pub) (β : Fin C.blocks → Kit.Sec) {no i τ} (h : t.get no i = some τ) :
    (fill α β t).get no i = some (fillTry α β i τ) := by rw [get_fill, h]; rfl

theorem is_next1 (inv : Inv C.opens t D K U) (no i msg aw sh) :
    Is g s A T cls rho set (.use (.commit no i msg aw sh)) t D K U := by
  by_cases ok : ∃ τ, t.get no i = some τ ∧ τ.stage = .made ∧ t.mus.length < C.opens
  · obtain ⟨τ, h, st, room⟩ := ok
    refine .idle ((fixed g (opening cls.row ⟨rho, A, high T⟩ set msg aw sh)).map fun x => (some x.2.1,
      { t.put no i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus })) (fun r hr => ?_) fun w α β F => ?_
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.opened h st room (leaves_fixed' g (opening_picked msg aw sh) x hx)
    · rw [host_use (late_next1 (mode_ne w) (get_fill_of α β h) st room msg aw sh), avg_map]
      refine congrArg _ (funext fun x => congrArg (fun b => F (_, named s A T cls rho set ⟨b, _, _⟩)) ?_)
      exact congrArg Attempts.blocks (put_fill α β t no i { τ with stage := .opened x.1 x.2.1 x.2.2 })
  · refine is_none inv fun w α β => late_next1_none fun τ' h st room => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, e, e'.trans st, room⟩
theorem is_next2 (inv : Inv C.opens t D K U) (no i c) : Is g s A T cls rho set (.use (.test no i c)) t D K U := by
  by_cases ok : ∃ τ mu w p, t.get no i = some τ ∧ τ.stage = .opened mu w p
  · obtain ⟨τ, mu, v, p, h, st⟩ := ok
    refine .idle ((unif Fp).map fun gv => (some gv, t.put no i { τ with stage := .gated mu v p c gv }))
      (fun r hr => ?_) fun w α β F => ?_
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.gated h st c x
    · rw [host_use (late_next2 (get_fill_of α β h) st c), avg_map, fixed_sample']
      exact congrArg _ (funext fun gv => congrArg (fun b => F (_, named s A T cls rho set b))
        (put_fill α β t no i { τ with stage := .gated mu v p c gv }))
  · refine is_none inv fun w α β => late_next2_none fun τ' h mu v p st => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, e, e'.trans st⟩
theorem is_draw (inv : Inv C.opens t D K U) (no) : Is g s A T cls rho set (.use (.draw no)) t D K U := by
  by_cases ok : t.drawn.lookup no = none ∧ t.drawn.length < C.blocks
  · obtain ⟨new, keep, feq⟩ := inv.draw ok.1 ok.2
    refine .draw _ new (fun p => some p) (fun _ => { t with drawn := t.drawn ++ [(no, Classical.ofNonempty)] })
      (fun _ => keep _) fun w α β F => ?_
    have c : (fill α β t).drawn.lookup no = none ∧ (fill α β t).drawn.length < C.blocks :=
      ⟨(fillFrom_lookup_none α 0 t.drawn no).2 ok.1, (drawn_length_fill α β t).trans_lt ok.2⟩
    rw [host_use (p := sample (unif Kit.Pub)) (v := id)
      (t' := fun p => { fill α β t with drawn := (fill α β t).drawn ++ [(no, p)] }) ((late_draw).trans (if_pos c)),
      fixed_sample']
    refine congrArg _ (funext fun p => ?_)
    rw [feq]; rfl
  · refine is_none inv fun w α β => (late_draw).trans (if_neg fun c => ok ⟨?_, ?_⟩)
    · exact (fillFrom_lookup_none α 0 t.drawn no).1 c.1
    · exact (drawn_length_fill α β t).symm.trans_lt c.2
theorem is_block (inv : Inv C.opens t D K U) (no a) : Is g s A T cls rho set (.use (.block no a)) t D K U := by
  by_cases ok : t.drawn.lookup no ≠ none ∧ t.blocks.lookup no = none ∧ t.blocks.length < C.blocks
  · obtain ⟨B, BD, BK, look, keep, same⟩ := inv.block ok.1 ok.2.1
    let blank (e : Slot → Both Fp) (i : Slot) : Attempt :=
      ⟨0, B, 0, a i, (fun k => ((e i).1 k).valMinAbs, fun k => ((e i).2 k).valMinAbs), 0, .made⟩
    refine .make B BD BK ((unif _).map fun e => (some fun i => (blank e i).e, { t with blocks := t.blocks ++ [(no, blank e)] }))
      (fun r hr => ?_) fun w α β F => ?_
    · obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact keep _ fun _ => ⟨rfl, rfl⟩
    · have c : (fill α β t).blocks.lookup no = none ∧ (fill α β t).blocks.length < C.blocks :=
        ⟨by rw [lookup_fill, ok.2.1]; rfl, (length_fill α β t).trans_lt ok.2.2⟩
      have e1 : late C (mode w) s cls.row ⟨rho, A, high T⟩ T (.block no a) (fill α β t, set) =
          (fun τ => some (fun i => (τ i).e, { fill α β t with blocks := (fill α β t).blocks ++ [(no, τ)] }, set)) <$>
            sample (made (α B) a) := by
        rw [late_block, look α β]; exact if_pos c
      rw [host_use e1, fixed_sample', made, avg_map, avg_prod]
      refine congrArg _ (funext fun b => ?_)
      rw [avg_map]
      refine congrArg _ (funext fun e => congrArg (fun u => F (_, named s A T cls rho set u)) ?_)
      rw [← same α β b]
      simp only [fill, List.map_append, List.map_cons, List.map_nil]
      congr 2
      refine congrArg (fun f => [(no, f)]) (funext fun i => ?_)
      simp only [fillTry, blank, atP_val α B, atS_val (update β B b) B, update_self]
  · refine is_none inv fun w α β => (late_block a).trans ?_
    rcases hl : (fill α β t).drawn.lookup no with _ | p
    · rfl
    · refine if_neg fun c => ok ⟨fun h => ?_, ?_, (length_fill α β t).symm.trans_lt c.2⟩
      · have e : (fill α β t).drawn.lookup no = none := (fillFrom_lookup_none α 0 t.drawn no).2 h
        rw [e] at hl; cases hl
      · exact Option.map_eq_none_iff.1 ((lookup_fill α β t no).symm.trans c.1)
theorem acc_real (r : Row) (gv : Fp) {c : Chal} (h : Picked c) (x : Pair) :
    ((unif Coin).map fun u => decide (Accepts r gv (gv - (logRatio r x s c + u.gn)))) true = .ofReal ((test r s).p (gv, c) 0 x) := by
  have h' : (∃ o, c = sampleInBall o) ∧ Filter c := h
  have e : (Chain.test r s).p (gv, c) 0 x =
      (Shared.Gauss.Numbers.chance (unif Coin) fun u => Accepts r gv (gv - (logRatio r x s c + u.gn))).toReal := by
    simp only [Chain.test]; rw [if_pos h']
  rw [e, ENNReal.ofReal_toReal, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  · exact congrArg _ (Set.ext fun u => decide_eq_true_iff)
  · exact (PMF.toOuterMeasure_apply ..).trans_ne (PMF.tsum_coe_indicator_ne_top _ _)
theorem shift_real (cls : Class) (gv : Fp) {c : Chal} (h : Picked c) :
    ((unit cls.row.lift1 • ((test cls.row s).ν (gv, c)).1, unit cls.row.lift2 • ((test cls.row s).ν (gv, c)).2) : RealPair) =
      ((fun k => (scale c s.1 k : ℤ), fun k => (scale c s.2 k : ℤ)) : RealPair) := by
  have h' : (∃ o, c = sampleInBall o) ∧ Filter c := h
  have e : (Chain.test cls.row s).ν (gv, c) =
      ((fun k => (2 * cls.row.sc1 * scale c s.1 k : ℤ) / (1 - 1 / P), fun k => (2 * cls.row.sc2 * scale c s.2 k : ℤ) / (1 - 1 / P)) :
        Moulin.Rejection.RealPair) := by
    simp only [Chain.test]; rw [if_pos h']
  rw [e]
  exact Prod.ext (funext fun k => unit_shift (row_lift cls).1 _) (funext fun k => unit_shift (row_lift cls).2 _)
theorem is_next3 (ch : ∀ w, Game.Chances (fun _ : Fin C.blocks => Tw s cls w)) (inv : Inv C.opens t D K U) (no i) :
    Is g s A T cls rho set (.use (.release no i)) t D K U := by
  by_cases ok : ∃ τ mu w p gv, t.get no i = some τ ∧ τ.stage = .gated mu w (some p) p.c gv
  · obtain ⟨τ, mu, v, p, gv, h, st⟩ := ok
    obtain ⟨B, old, BD, gn, free, picked, keep⟩ := inv.done h st
    refine .use B i (gv, p.c) BD old free Pair _
      (meas_seen cls.row A (centre cls.row { τ with x := 0 }) (v + scale p.c T))
      (fun o => some (o.map fun Z => modq Z.1)) _ keep fun w α β F => ?_
    have x : (fillTry α β i τ).x = Kit.src.nonce (α B) (β B) i := by simp only [fillTry, gn, atP_val, atS_val]
    have put : (fill α β t).put no i { fillTry α β i τ with stage := .done } = fill α β (t.put no i { τ with stage := .done }) :=
      put_fill α β t no i { τ with stage := .done }
    have law (pa : PMF Bool) (pz : PMF Pair) (t' : Attempts) (e : late C (mode w) s cls.row ⟨rho, A, high T⟩ T (.release no i)
        (fill α β t, set) = sample pa >>= fun acc => sample pz >>= fun Z =>
          pure (some (if acc then some (modq Z.1) else none, t', set))) {y : ℝ} (hy : pa true = .ofReal y) (h0 : 0 ≤ y) :
        avg (host C g w (.use (.release no i)) (named s A T cls rho set (fill α β t))) F =
          .ofReal y * avg pz (fun Z => F (some (some (modq Z.1)), named s A T cls rho set t')) +
          .ofReal (1 - y) * F (some none, named s A T cls rho set t') := by
      rw [host_use (p := sample pa >>= fun acc => sample pz >>= fun Z => pure (acc, Z))
        (v := fun x => if x.1 then some (modq x.2.1) else none) (t' := fun _ => t') (e.trans (by
          simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]))]
      simp only [fixed_bind', fixed_sample', fixed_pure', avg_bind']
      rw [avg_bool hy h0]
      simp only [pure, avg_pure, if_true, Bool.false_eq_true, if_false, avg_const]
    have c := ch w B (gv, p.c) (Kit.src.nonce (α B) (β B) i)
    have ce : centre cls.row ⟨0, (fillTry α β i τ).gn, (fillTry α β i τ).gr, (fillTry α β i τ).a, (fillTry α β i τ).e,
        (fillTry α β i τ).y, (fillTry α β i τ).stage⟩ = centre cls.row ⟨0, τ.gn, τ.gr, τ.a, τ.e, τ.y, τ.stage⟩ := rfl
    have hy : (if mode w = .split then (unif Coin).map fun u =>
        decide (Accepts cls.row gv (gv - (logRatio cls.row (fillTry α β i τ).x s p.c + u.gn))) else coin (rate cls.row gv)) true =
        .ofReal ((Tw s cls w).p (gv, p.c) 0 (Kit.src.nonce (α B) (β B) i)) := by
      cases w
      · rw [if_neg fun h => nomatch h]; exact coin_true c.2
      · rw [if_pos (show mode true = .split from rfl), x]; exact acc_real cls.row gv picked _
    have hv : ((unit cls.row.lift1 • ((Tw s cls w).ν (gv, p.c)).1, unit cls.row.lift2 • ((Tw s cls w).ν (gv, p.c)).2) : RealPair) =
        if mode w = .split then ((fun k => (scale p.c s.1 k : ℤ), fun k => (scale p.c s.2 k : ℤ)) : RealPair) else 0 := by
      cases w
      · exact (Prod.ext (smul_zero _) (smul_zero _)).trans (if_neg fun h => nomatch h).symm
      · rw [if_pos (show mode true = .split from rfl), Tw]; exact shift_real (s := s) cls gv picked
    rw [law _ _ _ (late_next3 (get_fill_of α β h) st) hy c.1]
    rw [blur_eq _ _ _ _ x (Tw s cls w) (gv, p.c) _ hv]
    rw [put, ce]
    simp only [Option.map_some, Option.map_none]
  · refine is_none inv fun w α β => late_next3_none fun τ' h mu v p gv st => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, gv, e, e'.trans st⟩
theorem is_kind (ch : ∀ w, Game.Chances (fun _ : Fin C.blocks => Tw s cls w)) (x : Ask) (inv : Inv C.opens t D K U) :
    Is g s A T cls rho set x t D K U := by
  rcases x with y | ⟨c, k⟩ | u
  · refine .idle ((fixed g (Chain.read set y)).map (·, t)) (fun r hr => ?_) fun w α β F => ?_
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv
    · simp only [host, named, reply, fixed_map', avg_map]
  · exact .idle (.pure (none, t)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv) fun w α β F =>
      (avg_pure _ _).trans (avg_pure (none, t) fun r => F (r.1, named s A T cls rho set (fill α β r.2))).symm
  · cases u
    exacts [is_draw inv .., is_block inv .., is_next1 inv .., is_next2 inv .., is_next3 ch inv ..]
end Moulin.Proof.Lines.Trees
