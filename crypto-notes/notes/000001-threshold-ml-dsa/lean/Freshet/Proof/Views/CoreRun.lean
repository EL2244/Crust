import Freshet.Proof.Views.Joint
/-! # Two locks: the core's game with the reduction, as one host

`Core.chance` of `toCore κ 𝒜` unfolds into a run of the adversary `𝒜` against one host (`hostC`): the reduction's step,
its table of `G` below it, the core's step below that, and `H` as a random oracle at the bottom. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}
/-- The reduction's table of `G`. -/
abbrev GTab (St : Setting) := (z : GIn St) → Option z.Ans
/-- The reduction's state with its table of `G`. -/
abbrev RTab (St : Setting) := (State St × Extra St) × GTab St
/-- With the core's state. -/
abbrev RCore (St : Setting) := RTab St × Core.State St.S
/-- With the table of `H`. -/
abbrev RAll (St : Setting) := RCore St × Tab (fun _ : Bytes => Out)

variable (St)
/-- The reduction's step over its table of `G`, as one host of core moves. -/
def redTab (a : Rho × Mat) (κ : ℕ) (x : Move St) (u : RTab St) :
    Prog (Core.Move St.S.X St.S.Off) Core.Move.Reply (x.Reply × RTab St) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (redStep St a κ x u.1).serve (tabHost St) u.2
/-- The same with the core's step below, as one host of calls of `H`. -/
def redCore (a : Rho × Mat) (κ : ℕ) (x : Move St) (u : RCore St) : Prg (x.Reply × RCore St) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (redTab St a κ x u.1).serve (Core.step St.S a) u.2
/-- **The reduction's host**, with `H` as a random oracle. -/
def hostC (a : Rho × Mat) (κ : ℕ) : (x : Move St) → RAll St → PMF (x.Reply × RAll St) :=
  under (ro fun _ : Bytes => unif Out) (redCore St a κ)
/-- The first state of the reduction's run, with the core's share. -/
def cStart (sh : Pair) : RAll St := ((((.empty, .empty), fun _ => none), ⟨sh, none, 0, fun _ => none⟩), fun _ => none)
variable {St}
/-- The chance that the core's last test passes from the end of a run. -/
def coreMass (consent : (ℕ → Option Core.Slot) → Bytes → Prop) (a : Rho × Mat) (f : Forgery) (u : RAll St) : ℝ≥0∞ :=
  mean (lawWith (ro fun _ : Bytes => unif Out) (Core.wins consent a (St.body f.M, f.salt, f.sig) u.1.2) u.2) fun r => ind r.1

/-- **The core's chance with the reduction, as one run.** -/
theorem coreChance_eq (consent : (ℕ → Option Core.Slot) → Bytes → Prop) (κ : ℕ) (𝒜 : Adversary St) :
    ENNReal.ofReal (Core.chance St.S consent (toCore κ 𝒜)) =
      mean (unif (Rho × Mat)) fun a => mean St.S.share fun sh =>
        mean (lawWith (hostC St a κ) (𝒜 a) (cStart St sh)) fun r => coreMass consent a r.1 r.2 := by
  rw [Core.chance, Common.Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), law_eq_lazy, ← mean_ind_true,
    lazy_eq_lawWith, mean_map]
  show mean (lawWith (ro fun _ : Bytes => unif Out) (Core.game St.S consent (toCore κ 𝒜)) fun _ => none)
    (fun r => ind r.1) = _
  rw [Core.game, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun sh => ?_)
  have hX := serve_serve_pair (redStep St a κ) (tabHost St) (𝒜 a) ((.empty : State St), (.empty : Extra St))
    (fun _ => none : GTab St)
  have hY := serve_serve_pair (redTab St a κ) (Core.step St.S a) (𝒜 a)
    (((.empty : State St), (.empty : Extra St)), (fun _ => none : GTab St))
    (⟨sh, none, 0, fun _ => none⟩ : Core.State St.S)
  rw [show toCore κ 𝒜 a = (((𝒜 a).serve (redStep St a κ) (.empty, .empty)).serve (tabHost St) (fun _ => none) >>=
      fun r => pure (St.body r.1.1.M, r.1.1.salt, r.1.1.sig)) from rfl, serve_seq, hX, serve_map]
  erw [hY]
  rw [mean_lawWith_seq, mean_lawWith_seq]
  simp only [mean_lawWith_map]
  rw [mean_lawWith_serve]
  simp only [serve_pure, mean_lawWith_pure, mean_lawWith_seq]
  rfl
end Freshet.Views
