import Graupel.Adaptive.Keygen.Proof.Net.Moves
import Graupel.Adaptive.Keygen.Proof.Net.Transport
import Moulin.Proof.Engine.EndLaw
/-! # Key generation on the lattice engine under adaptive corruption: a win is a win in one of T static games -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs distM draws)
open Moulin.Engine.End (stringP lawM_string)
open Graupel.Keygen.Whole (lead)
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Program (rules)
open Plays (Real Lone Tied)
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}

/-! ## The common string -/
theorem mean_draws {Q α β σ : Type} {R : Q → Type} (g : (x : Q) → σ → PMF (R x × σ)) (p : Moulin.Engine.M α) (f : α → Prog Q R β) (s φ) :
    mean (lawWith g (draws p >>= f) s) φ = mean (distM 0 p) fun a => mean (lawWith g (f a) s) φ := by
  induction p with
  | ret a => exact (mean_pure a fun a => mean (lawWith g (f a) s) φ).symm
  | coin m k ih => exact (mean_bind ..).trans ((congrArg _ (funext ih)).trans (mean_bind ..).symm)
  | ask x k ih =>
    cases x with
    | hash y => exact ih _
    | gauss a b => exact (mean_bind ..).trans ((congrArg _ (funext ih)).trans (mean_bind ..).symm)
    | pick μ => exact (mean_bind ..).trans ((congrArg _ (funext ih)).trans (mean_bind ..).symm)
theorem string_law (C C' : Finset Party) : (stringP (setup N C)).map string = stringP (setup N C') := by
  simp only [stringP, PMF.map_bind, PMF.pure_map]
  rfl

/-! ## The game -/
variable (N) in
def World.empty : World N := ⟨fun _ => [], [], fun _ => [], false⟩
variable (loads c) in
/-- The chance that the forgery f wins on the last state a and the tables X. -/
def verdicts (f : Forgery types) (a : Real T N D F) (X : Tables N) : ℝ≥0∞ :=
  mean (lawWith (ro (tables N)) (later N ((host T N loads D F c).last f a)) X) fun r => ind r.1
theorem verdicts_merge (f) (a : Real T N D F) (t τ) : verdicts loads c f a (merge t τ) = Plays.verdict loads c f a t :=
  (congrArg (mean · _) (law_later ..)).trans (mean_map ..)
variable (A : Adversary T N D F)
theorem forge_eq : .ofReal (forge T N loads D F c n A) = mean (stringP (Base N)) fun s => mean (Real.law T N D F) fun a =>
    mean (lawWith (ro (tables N)) ((A s).serve (plainly loads c n s) (.empty N, a)) fun _ => none) fun r =>
      verdicts loads c r.1.1 r.1.2.2 r.2 := by
  rw [forge, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_draws ..).trans ?_)
  rw [lawM_string]
  refine congrArg _ (funext fun s => ?_)
  simp only [Real.law, mean_bind', mean_pure']
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rename_i ω x K
  exact mean_lawWith_seq (ro (tables N)) _ ((A s).serve (plainly loads c n s) (.empty N, Plays.opening T N F ω x K))
    (fun r => later N ((host T N loads D F c).last r.1 r.2.2)) _
variable (h) in
/-- Fewer than T parties have fallen, and h is the least party that has not. -/
def Leads (a : Real T N D F) : Prop := #(fallen T N F a.2.2.1) < T ∧ lead N (fallen T N F a.2.2.1) = h.party
variable (loads c n h) in
/-- The chance of a win in the cell of h, with the tosses drawn at the tags of h. -/
def share (s : Crs (Base N)) (a : Real T N D F) : ℝ≥0∞ :=
  mean (lawWith (under (ro (tables N)) (eager loads c n h s)) (A s) ((.empty N, a), fun _ => none)) fun r =>
    ind (Leads h r.2.1.2) * verdicts loads c r.1 r.2.1.2 r.2.2
theorem share_eq (s a) : (mean (lawWith (ro (tables N)) ((A s).serve (plainly loads c n s) (.empty N, a)) fun _ => none) fun r =>
    ind (Leads h r.1.2.2) * verdicts loads c r.1.1 r.1.2.2 r.2) = share loads c n h A s a :=
  mean_touched (tables N) (plainly loads c n s) (fun u => touch h u.1) (A s) (fun f u => later N ((host T N loads D F c).last f u.2))
    (fun u => Leads h u.2) _ _
omit A in
theorem le_cells (room : T ≤ N) (most : N ≤ 128) {a : Real T N D F} (few : #(fallen T N F a.2.2.1) < T) (x : ℝ≥0∞) :
    x ≤ ∑ h : Seat N with h.val < T, ind (Leads h a) * x := by
  have lt := (Plays.lead_mem room most few).2
  have e : Leads ⟨_, lt.trans_le room⟩ a := ⟨few, Fin.ext (party_val most ⟨_, lt.trans_le room⟩).symm⟩
  exact le_trans (by rw [ind_pos e, one_mul]) (single_le_sum (f := fun h : Seat N => ind (Leads h a) * x) (fun _ _ => zero_le)
    (mem_filter.2 ⟨mem_univ _, lt⟩))
theorem run_le (room : T ≤ N) (most : N ≤ 128) (s) {a : Real T N D F} (few : #(fallen T N F a.2.2.1) < T) :
    (mean (lawWith (ro (tables N)) ((A s).serve (plainly loads c n s) (.empty N, a)) fun _ => none) fun r =>
      verdicts loads c r.1.1 r.1.2.2 r.2) ≤ ∑ h : Seat N with h.val < T, share loads c n h A s a := by
  rw [← sum_congr rfl fun h _ => share_eq A s a, ← mean_sum]
  have all := lawWith_serve_inv (g := ro (tables N)) (k := plainly loads c n s) (Inv := fun u _ => #(fallen T N F u.2.2.2.1) < T)
    (fun x u X few r hr => (plainly_moves hr).2 few) (A s) (s := (.empty N, a)) (t := fun _ => none) few
  exact mean_mono _ fun r hr => le_cells room most (all r hr) _
theorem forge_le (room : T ≤ N) (most : N ≤ 128) (pos : 1 ≤ T) : .ofReal (forge T N loads D F c n A) ≤
    ∑ h : Seat N with h.val < T, mean (stringP (Base N)) fun s => mean (Real.law T N D F) (share loads c n h A s) := by
  rw [forge_eq, ← mean_sum]
  refine mean_mono _ fun s _ => ?_
  rw [← mean_sum]
  exact mean_mono _ fun a ha => run_le A room most s ((congrArg card (Plays.fallen_start ha)).trans_lt pos)

/-! ## The static game -/
variable (loads c n h) in
/-- The chance of a win in the static game, from the string s and the first states u. -/
def remote (s : Crs (Far N h)) (u : Desk D × Lone T N F) : ℝ≥0∞ :=
  mean (lawWith (under (far T N F c n h) (serving T N loads D F c n h (string s))) (A (string s))
    ((.empty N, u.1, fun _ => none), state n s ⟨[], [], [], []⟩ false u.2 fun _ => none)) fun r =>
      mean (lawWith (ro dist) ((solo T N h.party F c).last (kept N h.party r.2.1.2.1.fallen r.1) r.2.2.1.2.2.1.2 : Keygen.Code Prop) r.2.2.2)
        fun y => ind y.1
attribute [local irreducible] Moulin.Engine.crs in
theorem chance_eq : .ofReal (((afterwards T N F c h).real (rules N N (rivals N h) 0 n)).chance (cell T N loads D F c n h A)) =
    mean (stringP (Far N h)) fun s => mean ((Desk.law h.party D).bind fun k => (Lone.law T N F).map (k, ·)) (remote loads c n h A s) := by
  have e : ((afterwards T N F c h).real (rules N N (rivals N h) 0 n)).play (cell T N loads D F c n h A) =
      (draws Moulin.Engine.crs >>= fun s => (solo T N h.party F c).init >>= fun y => (cell T N loads D F c n h A ((), s)).serve
        (stat T N F c n h) (state n s ⟨[], [], [], []⟩ false y.2 fun _ => none).1 >>= fun r =>
          (decide ·) <$> (solo T N h.party F c).last r.1 r.2.2.2.1.2 : Keygen.Code Bool) := by
    simp only [Game.play, Moulin.Engine.After.real, Moulin.Engine.After.under, Hop.raise_lower, Hop.play]
    refine (LawfulMonad.bind_assoc ..).trans (congrArg (draws Moulin.Engine.crs >>= ·) (funext fun s => ?_))
    refine (LawfulMonad.bind_assoc ..).trans ((bind_map_left ..).trans ((bind_map_left ..).trans ?_))
    refine congrArg (_ >>= ·) (funext fun y => ?_)
    exact congrArg ((cell T N loads D F c n h A ((), s)).serve (stat T N F c n h)
      (state n s ⟨[], [], [], []⟩ false y.2 fun _ => none).1 >>= ·) (funext fun r => (Functor.map_map (fun x : Prop => decide x) _
        ((solo T N h.party F c).last r.1 r.2.2.2.1.2 : Keygen.Code Prop)).trans (congrArg (· <$> _) (funext fun x => by simp)))
  rw [Hop.chance_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), lazy_eq_lawWith, ← mean_ind_eq, mean_map, e]
  refine (mean_draws (ro dist) ..).trans ?_
  rw [lawM_string]
  refine congrArg _ (funext fun s => ?_)
  rw [mean_bind]
  simp only [mean_map]
  refine Eq.trans ?_ (mean_comm ..)
  simp only [Lone.law, mean_bind', mean_pure']
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rename_i f x K
  refine (mean_layered (ro dist) (serving T N loads D F c n h (string s)) (stat T N F c n h) (Desk.law h.party D) (A (string s))
    (.empty N, ·, fun _ => none) (fun r => kept N h.party r.2.2.1.fallen r.1) (fun r => (decide ·) <$>
      (solo T N h.party F c).last r.1 r.2.2.2.1.2) (state n s ⟨[], [], [], []⟩ false (Plays.lonely T N F f x K) fun _ => none).1 _ _).trans ?_
  refine congrArg _ (funext fun k => congrArg _ (funext fun r => (mean_lawWith_map ..).trans (congrArg _ (funext fun y => ?_))))
  simp
theorem share_le (fit : Plays.Fit T N h.party) (s : Crs (Far N h)) {a} {u : Desk D × Lone T N F}
    (tied : Tied T N h.party D F a u.1 u.2) (waits : ∀ j, a.2.1.round j = 21) :
    share loads c n h A (string s) a ≤ remote loads c n h A s u := by
  have run := Keygen.Whole.Mirror.run (eager_stays (loads := loads) (c := c) (n := n) (string s)) (joined_step transports fit s)
    (A (string s)) (s := ((.empty N, a), fun _ => none)) (t := ((.empty N, u.1, fun _ => none), state n s ⟨[], [], [], []⟩ false u.2 fun _ => none))
    ⟨_, _, _, _, merge_none.symm, rfl, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ q => absurd rfl q,
      fun _ => rfl, fun _ _ => rfl, nofun⟩, tied, fun _ => waits⟩
  refine (run _ _ (fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _)) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨f, ⟨w, a⟩, X⟩ ⟨f', ⟨w', k, p⟩, Y⟩ (e | ⟨e, t, τ, W, z, e₁, e₂, -, tied, -⟩)
  · exact (mul_eq_zero_of_left (ind_neg fun m => (Plays.mem_honest.1 (m.2 ▸ (Plays.lead_mem fit.1 fit.2.1 m.1).1)).2 e) _).le.trans zero_le
  · dsimp only at e e₁ e₂ tied ⊢
    subst e e₁ e₂
    exact (congrArg (_ * ·) (verdicts_merge f a t τ)).trans_le (Plays.cell_le fit (.inr tied) f t)
omit A in
theorem splits : Splits := fun T N loads D E F c n A pos room most => by
  have nonneg (h : Seat N) : 0 ≤ ((afterwards T N F c h).real (rules N N (rivals N h) 0 n)).chance (cell T N loads D F c n h A) :=
    ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun h _ => nonneg h), ENNReal.ofReal_sum_of_nonneg fun h _ => nonneg h]
  refine (forge_le A room most pos).trans (sum_le_sum fun h hh => ?_)
  have fit : Plays.Fit T N h.party := ⟨room, most, (party_val most h).trans_lt (mem_filter.1 hh).2⟩
  rw [chance_eq, ← string_law (rivals N h) ∅, mean_map]
  exact mean_mono _ fun s _ => (Plays.tied_start (h := h.party) (share loads c n h A (string s)) (remote loads c n h A s)
    (fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _))
    fun a u e => share_le A fit s e.1 e.2).trans_eq (by rw [one_mul, add_zero])
end Graupel.Adaptive.Keygen.Net
