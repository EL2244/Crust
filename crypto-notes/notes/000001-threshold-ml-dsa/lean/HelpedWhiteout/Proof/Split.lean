import HelpedWhiteout.Proof.PlanGame
import HelpedWhiteout.Proof.Base
import Common.Tools.Law
import Common.Tools.Verify
/-! # Two signatures at one point solve MSIS -/
noncomputable section
namespace HelpedWhiteout.Split
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {w : ℕ} {α : Type}

/-! ## A program on private oracles alone -/
section Private
variable {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α)
theorem lawWith_keeps (h : (x : Q) → σ → PMF (R x × σ)) (T : Tab V) (s : σ) :
    (lawWith h ((p.via fun z => call (R := Two R V) (Sum.inr z)).serve (keeps ν) T) s).map (·.1.1) = lazy ν p T := by
  induction p generalizing T with
  | ret a => exact PMF.pure_map _ _
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg q.bind (funext fun b => ih b T))
  | ask z k ih =>
    show (lawWith h ((keeps ν (.inr z) T : Prog Q R _) >>= fun r =>
      ((k r.1).via fun z => call (R := Two R V) (Sum.inr z)).serve (keeps ν) r.2) s).map _ = _
    rw [lazy]
    cases e : T z with
    | some v => simp only [keeps, e]; exact ih v T
    | none =>
      simp only [keeps, e]
      exact (PMF.map_bind ..).trans (congrArg (ν z).bind (funext fun v => ih v _))
theorem law_aside (E : Env Q R) : E.law (aside ν (p.via fun z => call (R := Two R V) (Sum.inr z))) = lazy ν p fun _ => none := by
  rw [aside, Env.law_map, Env.law, PMF.map_bind]
  simp only [PMF.map_comp]
  exact (congrArg E.start.bind (funext fun s => lawWith_keeps ν p E.answer _ s)).trans (PMF.bind_const ..)
end Private

/-! ## The run at a fixed table -/
/-- The game up to the adversary's output. -/
def run (𝒜 : Adversary G w) (y : Input G × Secrets G) : Prog (Point G) Point.Ans ((Output w × Mem G) × Secrets G) :=
  (hashH (PK.of y.1.a y.1.t).encode >>= fun o => (𝒜 y.1).serve (fun x s => step (take 64 o) s x) .start).serve real y.2
variable (g : (x : Point G) → x.Ans)
/-- The verifier's verdict and what it reads. -/
def seen (i : Input G) (f : Output w) : Prop × (Fin f.n → Read) :=
  eval g (verified (fun y => call (R := Point.Ans (G := G)) (Point.h y)) (.of i.a i.t) f)
theorem via_verified {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (pk : PK) (f : Output w) :
    (verified (call : Bytes → P Out) pk f).via hash = verified hash pk f := by
  simp only [verified, Common.via_bind, via_each, via_verify', via_recompute', Common.via_call, Common.via_pure]
theorem fixed_verified (i : Input G) (f : Output w) (s : Secrets G) :
    fixed g ((verified hashH (.of i.a i.t) f).serve real s) = .pure (seen g i f, s) := by
  have e : (fun y (s : Secrets G) => (hashH y).serve real s) =
      fun y s => (·, s) <$> call (R := Point.Ans (G := G)) (Point.h y) := rfl
  rw [← via_verified, serve_via, e, serve_still, via_verified, fixed_map, fixed_eval g (noDraw_verified (fun _ => noDraw_call _) ..)]
  exact PMF.pure_map _ _
theorem fixed_play (𝒜 : Adversary G w) (D : PMF (Input G × Secrets G)) {last : Input G → Output w → Mem G → Code G α}
    {v : Input G → Output w → Mem G → α} (h : ∀ i f s t, fixed g ((last i f s).serve real t) = .pure (v i f s, t)) (φ : α → ℝ≥0∞) :
    mean (fixed g (play (sample D) real (fun b _ => pure b) ((desk last).run 𝒜))) φ =
      mean D fun y => mean (fixed g (run 𝒜 y)) fun r => φ (v y.1 r.1.1 r.1.2) := by
  have e (y : Input G × Secrets G) : ((desk last).run 𝒜 y.1).serve real y.2 =
      run 𝒜 y >>= fun r => (last y.1 r.1.1 r.1.2).serve real r.2 := by
    rw [desk_run, run, ← LawfulMonad.bind_assoc, serve_seq]
  refine (mean_bind ..).trans (congrArg _ (funext fun y => ?_))
  show mean (fixed g (((desk last).run 𝒜 y.1).serve real y.2 >>= fun r => pure r.1)) φ = _
  simp only [e, fixed_bind, h, mean_bind, mean_pure]
  exact congrArg _ (funext fun r => mean_pure ..)

/-! ## Two signatures at one point -/
/-- A solution of MSIS for the matrix. -/
def Solves (A : Mat) (d : Vec 5 Fq × Vec 6 Fq) : Prop :=
  d ≠ 0 ∧ A.app d.1 + d.2 = 0 ∧ size (centred d.1) ≤ 1048182 ∧ size (centred d.2) ≤ 1047554
/-- What the reduction returns for the values that the verifier read. -/
def twin (A : Mat) (f : Output w) (x : Fin f.n → Read) : Vec 5 Fq × Vec 6 Fq :=
  let d := ((List.finRange f.n ×ˢ List.finRange f.n).find? fun e => e.1 ≠ e.2 ∧ (x e.1).2.1 = (x e.2).2.1).elim 0
    fun e => (f.sig e.1).z - (f.sig e.2).z
  (d, -A.app d)
theorem sig_ext : ∀ {s s' : Sig}, s.ct = s'.ct → s.z = s'.z → s.h = s'.h → s = s'
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
theorem solves_twin (i : Input G) (f : Output w) (ok : (seen g i f).1) (inj : Injective f.sig)
    (same : ¬ Injective fun k => ((seen g i f).2 k).2.1) : Solves i.a.2 (twin i.a.2 f (seen g i f).2) := by
  rw [seen, eval_verified] at ok same ⊢
  dsimp only at ok same ⊢
  generalize (fun y => eval g (call (R := Point.Ans (G := G)) (Point.h y)) : Bytes → Out) = H at ok same ⊢
  unfold twin
  cases e : (List.finRange f.n ×ˢ List.finRange f.n).find? fun e => e.1 ≠ e.2 ∧
      (readAt H (.of i.a i.t) f.msg (f.sig e.1)).2.1 = (readAt H (.of i.a i.t) f.msg (f.sig e.2)).2.1 with
  | none =>
    refine absurd (fun a b h => by_contra fun n => ?_) same
    exact List.find?_eq_none.1 e (a, b) (by simp) (decide_eq_true ⟨n, h⟩)
  | some p =>
    have k := List.find?_some e
    obtain ⟨n, h⟩ := of_decide_eq_true k
    have c : (f.sig p.1).ct = (f.sig p.2).ct := by rw [(ok p.1).2, (ok p.2).2, h]; rfl
    have h' : w1At (.of i.a i.t) (f.sig p.1) (H (f.sig p.2).ct) = w1At (.of i.a i.t) (f.sig p.2) (H (f.sig p.2).ct) :=
      (congrArg (fun t => w1At (.of i.a i.t) (f.sig p.1) (H t)) c.symm).trans h
    have z : (f.sig p.1).z ≠ (f.sig p.2).z := fun z => n (inj (sig_ext c z (hints_eq z h')))
    obtain ⟨a, b, c, d⟩ := two_signatures h' (ok p.1).1 (ok p.2).1 z
    exact ⟨a, b, c, d⟩

/-! ## The reduction on the game's own oracles -/
/-- The reduction with the test of its result. -/
def solver (𝒜 : Adversary G w) : Prog (Point G) Point.Ans Bool := sample (unif (Rho × Mat)) >>= fun a =>
  (fun d => decide (Solves a.2 d)) <$> play (sample (dealer a)) real (fun d _ => pure d) ((desk twins).run 𝒜)
theorem true_eq (p : PMF Bool) : p true = mean p fun b => ind b := by
  rw [← mean_ind_eq]
theorem msis_eq (𝒜 : Adversary G w) :
    World.rom.msis65 (toMsis 𝒜) = (lazy Point.law (solver 𝒜) (fun _ => none) true).toReal := by
  refine congrArg ENNReal.toReal ?_
  rw [← mean_ind_true, true_eq]
  refine (congrArg (mean · _) (Env.law_sample_seq ..)).trans ((mean_bind ..).trans (Eq.trans ?_ (mean_bind ..).symm))
  refine congrArg _ (funext fun a => ?_)
  refine (congrArg (mean · _) (Env.law_map _ (Solves a.2) (toMsis 𝒜 a))).trans ?_
  refine Eq.trans ?_ (congrArg (mean · _) (lazy_map ..)).symm
  rw [toMsis, mean_map, mean_map]
  simp only [decide_eq_true_eq]
  exact congrArg (mean · _) (law_aside ..)
theorem dealer_a {a : Rho × Mat} {y : Input G × Secrets G} (h : y ∈ (dealer a).support) : y.1.a = a := by
  obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  rw [(PMF.mem_support_pure_iff ..).1 h]
theorem fixed_judge (𝒜 : Adversary G w) (E : Event G w) :
    fixed g (play (sample (unif _ >>= dealer)) real (fun b _ => pure b) ((desk (judge E)).run 𝒜)) true =
      mean (unif (Rho × Mat)) fun a => mean (dealer a) fun y => mean (fixed g (run 𝒜 y)) fun r =>
        ind (E r.1.1 (seen g y.1 r.1.1).1 (seen g y.1 r.1.1).2 r.1.2) := by
  rw [true_eq, fixed_play g 𝒜 _ (v := fun i f s => decide (E f (seen g i f).1 (seen g i f).2 s)) fun i f s t => by
    rw [judge, serve_map, fixed_map, fixed_verified, PMF.pure_map], mean_bind']
  simp only [decide_eq_true_eq]
theorem fixed_solver (𝒜 : Adversary G w) : fixed g (solver 𝒜) true =
    mean (unif (Rho × Mat)) fun a => mean (dealer a) fun y => mean (fixed g (run 𝒜 y)) fun r =>
      ind (Solves a.2 (twin y.1.a.2 r.1.1 (seen g y.1 r.1.1).2)) := by
  rw [true_eq]
  refine (mean_bind ..).trans (congrArg _ (funext fun a => ?_))
  refine (congrArg (mean · _) (fixed_map ..)).trans ?_
  rw [mean_map, fixed_play g 𝒜 _ (v := fun i f _ => twin i.a.2 f (seen g i f).2) fun i f s t => by
    rw [twins, serve_seq, fixed_bind, fixed_verified, PMF.pure_bind]; rfl]
  simp only [decide_eq_true_eq]
end HelpedWhiteout.Split

namespace HelpedWhiteout.Plan
open Common Common.Hop Classical Function Split
theorem splits : Plan.Splits := fun G w 𝒜 => by
  unfold twinTerm
  split_ifs with c
  · rw [msis_eq, odds, odds, vault, chance_on, chance_on]
    refine toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
    refine (lazy_le _ _ (solver 𝒜) _ 1 0 fun g => ?_).trans (by rw [one_mul, add_zero])
    simp only [one_mul, add_zero, fixed_judge, fixed_solver, ← mean_add]
    refine mean_mono _ fun a _ => mean_mono _ fun y hy => mean_mono _ fun r _ => (ind_mono fun h => ?_).trans (ind_or_le ..)
    rw [← dealer_a hy]
    exact (Classical.em _).symm.imp (solves_twin g y.1 r.1.1 h.1 h.2.1) fun k => ⟨h, k⟩
  · have e : (Points : Event G w) = Wins := by
      funext f ok x s
      refine propext (and_iff_left fun a b _ => Fin.ext ?_)
      have := f.few; omega
    rw [e, zero_add]
theorem odds_mono {G : Setting} {w : ℕ} (𝒜 : Adversary G w) {E E' : Event G w} (h : ∀ f ok x s, E f ok x s → E' f ok x s) :
    odds 𝒜 E ≤ odds 𝒜 E' := by
  rw [odds, odds, vault, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (lazy_le Point.law _ (play (sample (unif _ >>= dealer)) real (fun b _ => pure b) ((desk (judge E')).run 𝒜)) (pure false) 1 0
    fun g => le_add_right (le_add_right ?_)).trans_eq (by simp [lazy_pure])
  simp only [one_mul, fixed_judge]
  exact mean_mono _ fun a _ => mean_mono _ fun y _ => mean_mono _ fun r _ => ind_mono (h _ _ _ _)
theorem operated : Operated := fun _ g _ 𝒜 room => odds_mono 𝒜 fun _ _ _ _ ⟨a, b, c, d⟩ => ⟨a, b, c, .inr ⟨g, room, d⟩⟩
end HelpedWhiteout.Plan
