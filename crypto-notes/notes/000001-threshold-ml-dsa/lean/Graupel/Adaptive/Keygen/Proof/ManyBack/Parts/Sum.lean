import Graupel.Adaptive.Keygen.Proof.ManyBack.Parts.Joint
import Graupel.Adaptive.Keygen.Proof.NetBack.Parts
import Graupel.Adaptive.Keygen.Proof.Back.Void
/-! # Part (b) for many key generations: the split from its steps -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Part
open Classical Finset Function Common Common.Threshold
open Common.Hop (leaves_bind leaves_true)
open Moulin.Engine (Crs)
open Moulin.Engine.End (stringP)
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Program (rules)
open Net (Seat Base World Far Stat Tosses far state string afterwards)
open Many (farther masked Leads proj)
open NetBack (ending empty)
open NetBack.Part (final chance_of)
open Plays (Real Lone Tied)
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ}

theorem final_spoilt (f) (v : Stat T N F c h × Answers) : final c (spoilt f) v = 0 := by
  refine le_antisymm (mean_le _ fun r q => (ind_neg (lawWith_leaves (P := Not) ?_ _ r q)).le) zero_le
  refine leaves_bind (P := Not) (Back.Shown.leaves_through _ (leaves_bind (P := Not) (leaves_bind (P := Not) (leaves_bind (P := Not)
    (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun y _ u => ?_) fun _ n u => n u.1) fun _ n u => n u.1)
      fun _ n u => n u.1)) fun _ n u => n u.2
  have := congrArg List.length u.2
  rw [take, List.length_take, List.length_ofFn] at this
  exact absurd (show 0 = min 48 256 from this) (by decide)
variable (c h) in
def worth (f : Forgery types) (u : Seatings N D × Tosses N × Stat T N F c h × Answers) : ℝ≥0∞ :=
  final c (ending N D h f (u.1.1, u.1.2.1, u.1.2.2, fun _ => none)) u.2.2
theorem worth_spoilt (f) (u : Seatings N D × Tosses N × Stat T N F c h × Answers) : worth c h (spoilt f) u = 0 := by
  unfold worth ending kept
  split_ifs <;> exact final_spoilt f _
variable (c h) in
/-- The chance of the layer H around X, from the string s and the first states k and b. -/
def remote (H : (x : Bare T N F) → Seatings N D → Many.Under T N F c h (x.Ans T N D F × Seatings N D)) (X : Lower T N D F (Forgery types))
    (s : Crs (Far N h)) (k : Desk D) (b : Lone T N F) : ℝ≥0∞ :=
  mean (lawWith (under (farther T N F c h) H) X ((False, empty N, k), fun _ => none, state 1 s ⟨[], [], [], []⟩ false b fun _ => none))
    fun r => worth c h r.1 r.2
theorem share_le (B : Many.Adversary T N D F) (fit : Plays.Fit T N h.party) (s : Crs (Far N h)) {a k b} (first : fallen T N F a.2.2.1 = ∅)
    (tied : Tied T N h.party D F a k b) (waits : ∀ j, a.2.1.round j = 21) : Many.share loads c n h m B (string s) a ≤
      remote c h (tabled T N loads D F c n h m (string s)) (sorted T N loads D F c (B (string s))) s k b := by
  have blank : proj h m false (World.empty N) = .empty N := by simp [proj, World.empty]
  have run := Keygen.Whole.Mirror.run (Many.eager_stays (loads := loads) (c := c) (n := n) (m := m) (string s) a) (clean_step fit s a)
    (B (string s)) (s := (Many.start, fun _ => none))
    (t := (((False, [], [], []), False, .empty N, k), fun _ => none, state 1 s ⟨[], [], [], []⟩ false b fun _ => none))
    ⟨id, id, ⟨nofun, nofun⟩, _, fun _ => none, _, _, _, a, false, merge_none.symm, rfl, ⟨by
      dsimp only [shed]
      rw [show (Many.start : Many.Stand T N D F).1 = .empty N from rfl, blank]
      exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ q => absurd (ite_self _) q, fun _ => rfl,
        fun _ _ => rfl, nofun⟩,
      rfl, fun _ _ _ => rfl, fun _ => rfl, nofun, fun _ _ => rfl⟩, Many.sound_empty, rfl, tied,
      first, ⟨nofun, fun ⟨_, q, _⟩ => nomatch q⟩, nofun, nofun, fun _ => ⟨rfl, rfl, waits⟩⟩
  have abs := lawWith_abs (h := both loads c n h m (string s)) (fun v => (v.1.1, v.1.2, v.2))
    (h' := under (under (farther T N F c h) (tabled T N loads D F c n h m (string s))) (plain T N loads D F c))
    (fun x v => by rw [both, joint, lawWith_serve, under, PMF.map_comp, PMF.map_comp]; rfl) (B (string s))
    (((False, [], [], []), False, .empty N, k), fun _ => none, state 1 s ⟨[], [], [], []⟩ false b fun _ => none)
  refine le_trans ?_ (le_of_eq ((mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ((congrArg (mean · _) abs.symm).trans (mean_map ..)))).symm)
  refine (run _ _ (fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _)) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨f, ⟨w, L, S⟩, X⟩ ⟨f', ⟨⟨bad, L', S', l⟩, lost, w', k⟩, Y⟩ e
  by_cases q : Leads h m f.1 (w, L, S)
  swap
  · exact (mul_eq_zero_of_left (ind_neg q) _).le.trans zero_le
  obtain e | ⟨e, good, no, flag, t, τ, τ', W, z, a, b, e₁, e₂, -, -, e₃, tied, held⟩ := e
  · exact absurd (List.mem_toFinset.2 e) (Plays.mem_honest.1 (q.1.2 ▸ (Plays.lead_mem fit.1 fit.2.1 q.1.1).1)).2
  dsimp only [shed] at e e₁ e₂ e₃ tied good no flag ⊢
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₃
  subst e e₁ e₂
  obtain ⟨lead, v, run, g⟩ := q
  have at' : (S.map (masked h m))[f.1]? = some (v.1, none) := by
    simp only [List.getElem?_map, show S[f.1]? = some v from run, Option.map_some, masked, g, if_true]
  have := Plays.cell_le (loads := loads) (c := c) fit (.inr tied) f.2 t
  rw [held.fallen, ind_pos lead, one_mul, ← Net.verdicts_merge f.2 a t τ] at this
  rw [ind_pos ⟨lead, v, run, g⟩, one_mul, if_pos ⟨good, v.1, at'⟩, lawWith_pure, mean_pure, worth, ending,
    if_neg (not_or.2 ⟨no, not_not.2 (flag.2 ⟨_, List.mem_of_getElem? at', rfl⟩)⟩)]
  refine le_of_eq_of_le ?_ this
  show mean (lawWith _ (S[f.1]?.elim _ _) _) _ = _
  rw [show S[f.1]? = some v from run, Option.elim_some, (held.state v (List.mem_of_getElem? run) g).1]
  rfl
theorem cell_eq (A : Adversary T N D F) (s : Crs (Far N h)) (b) :
    (mean (lawWith (far T N F c 1 h) (cell T N loads D F c n h m A ((), s)) (state 1 s ⟨[], [], [], []⟩ false b fun _ => none)) fun r =>
      final c r.1 r.2) = mean (Back.fitted D) fun y => mean (unif _) fun x => remote c h (serving T N loads D F c n h m (string s))
        (covering T N D F (focused T N loads D F c A) (string s)) s (Back.Part.seated h.party y x) b := by
  iterate 2 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  refine (mean_lawWith_seq ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_serve ..).trans ?_)))
  exact congrArg _ (funext fun r => mean_pure ..)
theorem cell_bound (refactors : Refactors) (exact : Exact) (A : Adversary T N D F) (fit : Plays.Fit T N h.party) :
    (mean (stringP (Base N)) fun s => mean (Plays.Real.law T N D F) (Many.share loads c n h m (padding T N D F A) s)) ≤
      .ofReal (Real.exp (N * n * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ))) *
        .ofReal (((afterwards T N F c h).real (rules N N (Net.rivals N h) 0 1)).chance (cell T N loads D F c n h m A)) := by
  rw [chance_of, ← Net.string_law (Net.rivals N h) ∅, mean_map, ← mean_mul]
  refine mean_mono _ fun s _ => ?_
  refine ((Keygen.Whole.Mirror.with_left (Plays.tied_start (h := h.party)) (fun a => Plays.fallen_start)
    (Many.share loads c n h m (padding T N D F A) (string s)) (fun u => remote c h (tabled T N loads D F c n h m (string s))
      (sorted T N loads D F c (padding T N D F A (string s))) s u.1 u.2)
    (fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _))
    fun a u e => share_le _ fit s e.1 e.2.1 e.2.2).trans_eq (by rw [one_mul, add_zero])).trans ?_
  rw [funext (cell_eq A s), Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc, mean_comm (Plays.Lone.law T N F)]
  refine le_trans ?_ (mul_le_mul_right (Back.Part.fitted_le.mean_le _) _)
  rw [Desk.law]
  simp only [mean_bind', mean_pure', mean_bind, mean_map, ← mean_mul]
  refine mean_mono _ fun ω _ => ?_
  rw [mean_comm (Plays.Lone.law T N F)]
  exact mean_mono _ fun x _ => mean_mono _ fun b _ => (refactors T N loads D E F c A _ _ _ _ (worth c h)
    (fun _ _ => mean_le_one _ fun _ => ind_le_one _) worth_spoilt).trans (exact T N loads D E F c n h m _ _ _ _ _ _ _ _)
theorem parts_of (refactors : Refactors) (exact : Exact) : Parts := fun T N loads D E F c n A pos room most => by
  have nonneg (h : Seat N) (m) : 0 ≤ ((afterwards T N F c h).real (rules N N (Net.rivals N h) 0 1)).chance
    (cell T N loads D F c n h m A) := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun h _ => sum_nonneg fun m _ => nonneg h m)),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_sum_of_nonneg fun h _ => sum_nonneg fun m _ => nonneg h m, mul_sum]
  refine (Many.forge_le _ room most pos).trans (sum_le_sum fun h hh => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun m _ => nonneg h m, mul_sum]
  exact sum_le_sum fun m _ => cell_bound refactors exact A ⟨room, most, (Net.party_val most h).trans_lt (mem_filter.1 hh).2⟩
end Graupel.Adaptive.Keygen.ManyBack.Part
