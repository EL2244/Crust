import Block.Signer.Proof.Chain.BridgeFill
import Block.Signer.Proof.Chain.BridgeCode
/-! # The step by the rejection theorem, with a test for each block -/
open Common Common.Hop Shared.Games.Lifted Moulin.Proof.Lines Moulin.Proof.Lines.Chain Moulin.Proof.Lines.Box
open Moulin (Fp)
set_option linter.unusedSectionVars false
noncomputable section
namespace BlockSigner.Chain.Bridge
open Classical Function Shared.Games MeasureTheory
open Shared.Gauss.Core (avg_bind' avg_prod coin_true avg_zero)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (RealPair coin)
open Moulin.Proof.Lines.Trees (atP atS atP_val atS_val fillTry mode named mode_ne avg_bool acc_real unit unit_shift meas_seen blur_eq
  late_next2 late_next2_none late_next3 late_next3_none avg_ind avg_power avg_power_on lazy_power theta bound_mono opener tilted tilted_real)
open scoped ENNReal
variable [Kit] [Steer] (C : Caps) (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq) (cls : Moulin.Proof.Lines.Class) (rho : Key) (set : Cover)

def Tw (r : Row) : Bool → Moulin.Rejection.Test (Fp × Chal) 1 | true => test r s | false => (test r s).ideal
def host (w : Bool) (x : Ask) (σ : Pair × State) : PMF (x.Reply × Pair × State) :=
  fixed g ((fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2)
variable {C g s A T cls rho set}
theorem shift_real {r : Row} (hr : Fitted r) (gv : Fp) {c : Chal} (h : Picked c) :
    ((unit r.lift1 • ((test r s).ν (gv, c)).1, unit r.lift2 • ((test r s).ν (gv, c)).2) : RealPair) =
      ((fun k => (scale c s.1 k : ℤ), fun k => (scale c s.2 k : ℤ)) : RealPair) := by
  have h' : (∃ o, c = sampleInBall o) ∧ Moulin.Proof.Lines.Filter c := h
  have e : (Chain.test r s).ν (gv, c) =
      ((fun k => (2 * r.sc1 * scale c s.1 k : ℤ) / (1 - 1 / Moulin.P), fun k => (2 * r.sc2 * scale c s.2 k : ℤ) / (1 - 1 / Moulin.P)) :
        Moulin.Rejection.RealPair) := by
    simp only [Chain.test]; rw [if_pos h']
  rw [e]
  exact Prod.ext (funext fun k => unit_shift hr.1.1 _) (funext fun k => unit_shift hr.1.2 _)
theorem host_use {w u t} {γ : Type} {p : Common.P γ} {v : γ → u.Value} {t' : γ → Attempts}
    (h : late C (mode w) s (rowOf (number u)) ⟨rho, A, high T⟩ T u (t, set) = (fun x => some (v x, t' x, set)) <$> p) (F) :
    avg (host C g w (.use u) (named s A T cls rho set t)) F =
      avg (fixed g p) fun x => F (some (v x), named s A T cls rho set (t' x)) := by
  have e : code C (mode w) s (rowOf (number u)) ⟨rho, A, high T⟩ T u (t, set) =
      late C (mode w) s (rowOf (number u)) ⟨rho, A, high T⟩ T u (t, set) := by cases w <;> rfl
  simp only [host, named, reply, State.pk, e, h, fixed_map', Shared.Gauss.Core.avg_map]
theorem host_none {w u t} (h : late C (mode w) s (rowOf (number u)) ⟨rho, A, high T⟩ T u (t, set) = pure none) :
    host C g w (.use u) (named s A T cls rho set t) = .pure (none, named s A T cls rho set t) := by
  have e : code C (mode w) s (rowOf (number u)) ⟨rho, A, high T⟩ T u (t, set) =
      late C (mode w) s (rowOf (number u)) ⟨rho, A, high T⟩ T u (t, set) := by cases w <;> rfl
  simp only [host, named, reply, State.pk, e, h]; rfl
variable {t : Attempts} {D K : Finset (Fin C.blocks)} {U : Finset (Fin C.blocks × Slot)}
variable (g s A T cls rho set) in
abbrev Is (x : Ask) (t : Attempts) (D K : Finset (Fin C.blocks)) (U : Finset (Fin C.blocks × Slot)) : Prop :=
  Game.Kind Kit.src (fun w (B : Fin C.blocks) => Tw s (Steer.rowAt B) w) (host C g)
    (fun α β t => named s A T cls rho set (fill α β t)) (Inv C.opens) x t D K U
theorem is_none (inv : Inv C.opens t D K U) {u}
    (h : ∀ w (α : Fin C.blocks → Kit.Pub) (β : Fin C.blocks → Kit.Sec),
      late C (mode w) s (rowOf (number u)) ⟨rho, A, high T⟩ T u (fill α β t, set) = pure none) :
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
  by_cases ok : ∃ τ, t.get no.unpair.1 i = some τ ∧ τ.stage = .made ∧ t.mus.length < C.opens
  · obtain ⟨τ, h, st, room⟩ := ok
    refine .idle ((fixed g (opening no.unpair.2 ⟨rho, A, high T⟩ set msg aw sh)).map fun x => (some x.2.1,
      { t.put no.unpair.1 i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus })) (fun r hr => ?_) fun w α β F => ?_
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.opened h st room (leaves_fixed' g (opening_picked _ msg aw sh) x hx)
    · rw [host_use (late_next1 (mode_ne w) (get_fill_of α β h) st room msg aw sh), Shared.Gauss.Core.avg_map]
      refine congrArg _ (funext fun x => congrArg (fun b => F (_, named s A T cls rho set ⟨b, _, _⟩)) ?_)
      exact congrArg Attempts.blocks (put_fill α β t no.unpair.1 i { τ with stage := .opened x.1 x.2.1 x.2.2 })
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
    · rw [host_use ((late_test ..).trans (late_next2 (get_fill_of α β h) st c)), Shared.Gauss.Core.avg_map, fixed_sample']
      exact congrArg _ (funext fun gv => congrArg (fun b => F (_, named s A T cls rho set b))
        (put_fill α β t no i { τ with stage := .gated mu v p c gv }))
  · refine is_none inv fun w α β => (late_test ..).trans (late_next2_none fun τ' h mu v p st => ?_)
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, e, e'.trans st⟩
theorem draws_fill (α : Fin C.blocks → Kit.Pub) (β : Fin C.blocks → Kit.Sec) (no) : Draws C (fill α β t) no ↔ Draws C t no := by
  rw [Draws, lookup_drawn, Option.map_eq_none_iff]; rfl
theorem is_draw (inv : Inv C.opens t D K U) (no) : Is g s A T cls rho set (.use (.draw no)) t D K U := by
  by_cases ok : Draws C t no
  · obtain ⟨new, keep, feq⟩ := inv.draw ok.1 ok.2
    refine .draw _ new (fun p => some p) (fun _ => { t with drawn := t.drawn ++ [(no, Classical.ofNonempty)] })
      (fun _ => keep _) fun w α β F => ?_
    rw [host_use (p := sample (unif Kit.Pub)) (v := id)
      (t' := fun p => { fill α β t with drawn := (fill α β t).drawn ++ [(no, p)] })
      ((late_draw).trans (if_pos ((draws_fill α β no).2 ok))), fixed_sample']
    refine congrArg _ (funext fun p => ?_)
    rw [feq]; rfl
  · exact is_none inv fun w α β => (late_draw).trans (if_neg fun c => ok ((draws_fill α β no).1 c))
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
      have e1 : late C (mode w) s (rowOf no) ⟨rho, A, high T⟩ T (.block no a) (fill α β t, set) =
          (fun τ => some (fun i => (τ i).e, { fill α β t with blocks := (fill α β t).blocks ++ [(no, τ)] }, set)) <$>
            sample (made (α B) a) := by
        rw [late_block, Trees.late_block, look α β]; exact if_pos c
      rw [host_use e1, fixed_sample', made, Shared.Gauss.Core.avg_map, avg_prod]
      refine congrArg _ (funext fun b => ?_)
      rw [Shared.Gauss.Core.avg_map]
      refine congrArg _ (funext fun e => congrArg (fun u => F (_, named s A T cls rho set u)) ?_)
      rw [← same α β b]
      simp only [fill, List.map_append, List.map_cons, List.map_nil]
      congr 2
      refine congrArg (fun f => [(no, f)]) (funext fun i => ?_)
      simp only [fillTry, blank, atP_val α B, atS_val (update β B b) B, update_self]
  · refine is_none inv fun w α β => ((late_block ..).trans (Trees.late_block a)).trans ?_
    rcases hl : (fill α β t).drawn.lookup no with _ | p
    · rfl
    · refine if_neg fun c => ok ⟨fun h => ?_, ?_, (length_fill α β t).symm.trans_lt c.2⟩
      · rw [lookup_drawn, h] at hl; cases hl
      · exact Option.map_eq_none_iff.1 ((lookup_fill α β t no).symm.trans c.1)
theorem is_next3 (hF : Fits) (ch : ∀ w, Game.Chances (fun B : Fin C.blocks => Tw s (Steer.rowAt B) w)) (inv : Inv C.opens t D K U) (no i) :
    Is g s A T cls rho set (.use (.release no i)) t D K U := by
  by_cases ok : ∃ τ mu w p gv, t.get no i = some τ ∧ τ.stage = .gated mu w (some p) p.c gv
  · obtain ⟨τ, mu, v, p, gv, h, st⟩ := ok
    obtain ⟨B, old, BD, gn, par, free, picked, keep⟩ := inv.done h st
    have hk : Steer.rowAt B = rowOf no := congrArg Steer.rowAt par.symm
    refine .use B i (gv, p.c) BD old free Pair _
      (meas_seen (rowOf no) A (centre (rowOf no) { τ with x := 0 }) (v + scale p.c T))
      (fun o => some (o.map fun Z => modq Z.1)) _ keep fun w α β F => ?_
    have x : (fillTry α β i τ).x = Kit.src.nonce (α B) (β B) i := by simp only [fillTry, gn, atP_val, atS_val]
    have put : (fill α β t).put no i { fillTry α β i τ with stage := .done } = fill α β (t.put no i { τ with stage := .done }) :=
      put_fill α β t no i { τ with stage := .done }
    have law (pa : PMF Bool) (pz : PMF Pair) (t' : Attempts) (e : late C (mode w) s (rowOf no) ⟨rho, A, high T⟩ T (.release no i)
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
      simp only [pure, avg_pure, if_true, Bool.false_eq_true, if_false, Shared.Gauss.Core.avg_const]
    have c := ch w B (gv, p.c) (Kit.src.nonce (α B) (β B) i)
    dsimp only at c ⊢
    rw [hk] at c ⊢
    have ce : centre (rowOf no) ⟨0, (fillTry α β i τ).gn, (fillTry α β i τ).gr, (fillTry α β i τ).a, (fillTry α β i τ).e,
        (fillTry α β i τ).y, (fillTry α β i τ).stage⟩ = centre (rowOf no) ⟨0, τ.gn, τ.gr, τ.a, τ.e, τ.y, τ.stage⟩ := rfl
    have hy : (if mode w = .split then (unif Coin).map fun u =>
        decide (Accepts (rowOf no) gv (gv - (logRatio (rowOf no) (fillTry α β i τ).x s p.c + u.gn))) else coin (rate (rowOf no) gv)) true =
        .ofReal ((Tw s (rowOf no) w).p (gv, p.c) 0 (Kit.src.nonce (α B) (β B) i)) := by
      cases w
      · rw [if_neg fun h => nomatch h]; exact coin_true c.2
      · rw [if_pos (show mode true = .split from rfl), x]; exact acc_real (rowOf no) gv picked _
    have hv : ((unit (rowOf no).lift1 • ((Tw s (rowOf no) w).ν (gv, p.c)).1, unit (rowOf no).lift2 • ((Tw s (rowOf no) w).ν (gv, p.c)).2) : RealPair) =
        if mode w = .split then ((fun k => (scale p.c s.1 k : ℤ), fun k => (scale p.c s.2 k : ℤ)) : RealPair) else 0 := by
      cases w
      · exact (Prod.ext (smul_zero _) (smul_zero _)).trans (if_neg fun h => nomatch h).symm
      · rw [if_pos (show mode true = .split from rfl), Tw]; exact shift_real (s := s) (r := rowOf no) (hF (Steer.place no)) gv picked
    rw [law _ _ _ ((late_release ..).trans (late_next3 (get_fill_of α β h) st)) hy c.1]
    rw [blur_eq _ _ _ _ x (Tw s (rowOf no) w) (gv, p.c) _ hv]
    rw [put, ce]
    simp only [Option.map_some, Option.map_none]
  · refine is_none inv fun w α β => (late_release ..).trans (late_next3_none fun τ' h mu v p gv st => ?_)
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, gv, e, e'.trans st⟩
theorem is_kind (hF : Fits) (ch : ∀ w, Game.Chances (fun B : Fin C.blocks => Tw s (Steer.rowAt B) w)) (x : Ask) (inv : Inv C.opens t D K U) :
    Is g s A T cls rho set x t D K U := by
  rcases x with y | ⟨c, k⟩ | u
  · refine .idle ((fixed g (Chain.read set y)).map (·, t)) (fun r hr => ?_) fun w α β F => ?_
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
  · exact .idle (.pure (none, t)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv) fun w α β F =>
      (avg_pure _ _).trans (avg_pure (none, t) fun r => F (r.1, named s A T cls rho set (fill α β r.2))).symm
  · cases u
    exacts [is_draw inv .., is_block inv .., is_next1 inv .., is_next2 inv .., is_next3 hF ch inv ..]

def closing (o : Claim) (σ : Pair × State) : Common.P Bool :=
  (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (true → Good σ.2.A))) <$> ending o σ.2
variable {L : Constants} (g s A T)
def worth (C : Caps) (w : Bool) : Prog Ask Ask.Reply Claim → Pair × State → ℝ≥0∞ :=
  val (host C g w) fun o σ => fixed g (closing o σ) true
theorem worth_fails {cls : Moulin.Proof.Lines.Class} (h : ¬ Passes cls.row s) (rho w) (p : Prog Ask Ask.Reply Claim) (set t) :
    worth g C w p (named s A T cls rho set t) = 0 := by
  unfold worth
  induction p generalizing set t with
  | ret a =>
    have e : decide (∀ n ∈ (named s A T cls rho set t).2.named, Passes n.1.row (named s A T cls rho set t).1 ∧
      (true → Good (named s A T cls rho set t).2.A)) = false := decide_eq_false fun k => h (k _ rfl).1
    rw [Shared.Gauss.Core.val_ret, closing, e, fixed_map', ← avg_ind, Shared.Gauss.Core.avg_map]
    simp only [Bool.and_false]; exact avg_zero _
  | draw q k ih => simp only [Shared.Gauss.Core.val_draw, ih, avg_zero]
  | ask x k ih =>
    rw [Shared.Gauss.Core.val_ask]
    rcases x with y | ⟨c, k⟩ | u
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
      exact (congrArg _ (funext fun o => ih o set t)).trans (avg_zero _)
    · exact (avg_pure _ _).trans (ih none set t)
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
      refine (congrArg _ (funext fun o => ?_)).trans (avg_zero _)
      rcases o with _ | o
      exacts [ih none set t, ih (some o.1) o.2.2 o.2.1]
variable (hF : Fits) (hR : Rejects L) (hP : Placed C) (hT : Tested C L)
include hF hR hP hT
theorem worth_named (hs : InRange s) (cls rho set) (p : Prog Ask Ask.Reply Claim) :
    worth g C true p (named s A T cls rho set ⟨[], [], []⟩) ≤ tilted C L (worth g C false p (named s A T cls rho set ⟨[], [], []⟩)) := by
  by_cases h : Passes cls.row s
  · choose Bk hB hB0 fair flat using fun B : Fin C.blocks => hT B B.2 s hs ((Rows.passes_iff cls .c32 s).1 h)
    have ch : ∀ w, Game.Chances (fun B : Fin C.blocks => Tw s (Steer.rowAt B) w) := fun
      | true => fun B a x => ⟨(fair _).p_nonneg a 0 x, by
          show (test (Steer.rowAt B) s).p a 0 x ≤ 1; simpa using (fair B).p_le a x⟩
      | false => fun B a x => ⟨(fair _).p₀_nonneg a 0, by
          have := (fair B).p₀_le a; simp only [Fin.sum_univ_one] at this; show (test (Steer.rowAt B) s).p₀ a 0 ≤ 1; linarith⟩
    exact Game.prog_bound (N := Kit.src) (Tw := fun w (B : Fin C.blocks) => Tw s (Steer.rowAt B) w) (h := host C g)
      (fill := fun α β t => named s A T cls rho set (fill α β t))
      (Inv := Inv C.opens) (fin := fun o σ => fixed g (closing o σ) true) hR.2.2.2.2.2 (bound_mono hR) (w := true) (w' := false)
      (fun _ => rfl) Bk (fun B => ⟨hB _, hB0 _, fair _, flat _⟩) (fun t D K U inv => inv.cap)
      (fun x t D K U inv => is_kind hF ch x inv)
      (fun o t => ⟨fixed g (closing o (named s A T cls rho set t)), fun _ _ => rfl⟩) p (inv_start hP)
      (fun _ => Classical.ofNonempty) (fun _ => Classical.ofNonempty)
  · rw [worth_fails g s A T h]; exact zero_le
theorem worth_start (tools : Tools) (hs : InRange s) (p : Prog Ask Ask.Reply Claim) :
    worth g C true p (s, .start A T) ≤ tilted C L (worth g C false p (s, .start A T)) := by
  have θ := theta hR
  induction p with
  | ret a =>
    rw [worth, Shared.Gauss.Core.val_ret]
    exact (PMF.pure_apply_of_ne false true (by simp)).trans_le zero_le
  | draw q k ih =>
    simp only [worth, Shared.Gauss.Core.val_draw]
    exact avg_power tools θ.1 θ.2 q ih
  | ask x k ih =>
    have step (w) (r) (e : host C g w x (s, .start A T) = .pure r) :
        worth g C w (.ask x k) (s, .start A T) = worth g C w (k r.1) r.2 := by
      rw [worth, Shared.Gauss.Core.val_ask, e, avg_pure]
    rcases x with y | ⟨cls, rho⟩ | u
    · rw [step true (g y, s, .start A T) rfl, step false (g y, s, .start A T) rfl]; exact ih _
    · rw [step true (some T, named s A T cls rho (fun _ => none) ⟨[], [], []⟩) rfl,
        step false (some T, named s A T cls rho (fun _ => none) ⟨[], [], []⟩) rfl]
      exact worth_named g s A T hF hR hP hT hs ..
    · rw [step true (none, s, .start A T) rfl, step false (none, s, .start A T) rfl]; exact ih _
omit hF hR hP hT
def run (C : Caps) (w : Bool) (B : Chain.Inner) : Common.P Bool :=
  play opener (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2) closing B
theorem chance_eq (w : Bool) (B : Chain.Inner) : (core C (mode w) true).chance B =
    (lazy (fun _ : Bytes => unif Out) (run C w B) (fun _ => none) true).toReal := chance_on ..
theorem fixed_eq (w : Bool) (B : Chain.Inner) : fixed g (run C w B) true =
    avg (unif Mat) fun A => avg keyLaw fun s => worth g C w (B A) (s, .start A (image A s)) := by
  rw [run, play, fixed_bind', bind_true, opener, fixed_bind', fixed_sample', avg_bind']
  refine congrArg _ (funext fun A => ?_)
  rw [fixed_bind', fixed_sample', avg_bind']
  exact congrArg _ (funext fun s => (avg_pure _ _).trans (fixed_run ..))
end BlockSigner.Chain.Bridge
namespace BlockSigner.Chain
open Bridge Moulin.Proof.Lines.Trees
variable [Kit] [Steer]
theorem tilts (T : Tools) : Tilts := fun hF C L B hR hP hT => by
  have θ := theta hR
  have h := tilted_real (C := C) hR (PMF.apply_ne_top _ _) (lazy_power θ.1 θ.2 (fun _ : Bytes => unif Out)
    (p := Bridge.run C true B) (p' := Bridge.run C false B) fun g => by
      rw [Bridge.fixed_eq, Bridge.fixed_eq]
      exact avg_power T θ.1 θ.2 _ fun A => avg_power_on T θ.1 θ.2 _ fun s hs =>
        Bridge.worth_start g s A _ hF hR hP hT T (OneKey.key_range s hs) (B A))
  rwa [← Bridge.chance_eq, ← Bridge.chance_eq] at h
end BlockSigner.Chain
