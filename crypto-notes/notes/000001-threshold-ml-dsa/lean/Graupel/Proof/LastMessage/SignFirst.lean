import Graupel.Proof.SignTableRun
import Graupel.Proof.TwoSignPlan
import Graupel.Statement.LastMessage.SignBox
open Common Common.Hop Graupel.Rejection
/-! # Graupel: runs of the games whose last step reads no list -/
namespace Graupel.Proof.Sign.Blind
export Graupel.Proof.Two.Sign.Blind (plain)
end Graupel.Proof.Sign.Blind
noncomputable section
/-- The signature is valid. -/
abbrev Graupel.Proof.Sign.Code.valid {Q Z β γ ρ σ : Type} {R : Q → Type} {V : Z → Type} (c : Sign.Code R V β γ ρ σ) (pk : PK)
    (o : Sign.Output) (s : Sign.Tries β × σ) : Prog Q R Bool := c.forges pk o (Sign.blank s)
namespace Graupel.Proof.Sign.Blind.Table
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool Graupel.Proof.Sign.Table
open Graupel (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable (C : Caps) (E : Engine) (B : Caller E)
/-- The run of the game after its first step. -/
def after (k : Holder × GeneratorSeed) (i : Public E) : Prog Top (Top.Ans E) Bool :=
  (B i).serve (hosting C (signing C E) (·.1.pk)) (k, Tries.start, ()) >>= fun y => (signing C E y.2.1).forges y.2.1.1.pk y.1 (blank y.2.2)
/-- The chance of a win when the three cells are read from the plant. -/
def won (rho seed : Key) (A : Mat) (k : Holder) (r : Rowed E) : ℝ≥0∞ := lazy (Top.dist E)
  ((after C E B (k, r.1) ⟨rho, k.T, seed, r.2.1.2, r.2.2.2⟩).via (route ⟨rho, seed, A, r.2.1.1, r.2.2.1⟩)) (fun _ => none) true
end Graupel.Proof.Sign.Blind.Table
namespace Graupel.Proof.Sign.Blind.SetAt
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open scoped ENNReal
variable (C : Caps) (E : Engine)
/-- The chance that the caller forges against the holder k, with no stop. -/
def worth (m : Mode) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) (k : Holder) : ℝ≥0∞ :=
  lazy Inner.dist (run (code C E m k) C k.pk ((code C E m k).valid k.pk) (B k.given) (.start, fun _ => none)) (fun _ => none) true
theorem worth_le (m B k) : worth C E m B k ≤ 1 := PMF.coe_le_one ..
end Graupel.Proof.Sign.Blind.SetAt
namespace Graupel.Proof.Sign.Blind
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Games
open Graupel (Key)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine)
/-- The worth of a mode for one holder. -/
def running (m : Mode) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) (k : Holder) : Prog Inner Inner.Ans Bool :=
  run (code C E m k) C k.pk ((code C E m k).valid k.pk) (B k.given) (.start, fun _ => none)
def worth (m : Mode) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) (k : Holder) : ℝ≥0∞ :=
  lazy Inner.dist (running C E m B k) (fun _ => none) true
theorem worth_le (B k) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) :
    worth C E .hidden B k ≤ .ofReal phi ^ C.tries * worth C E .early B k := by
  refine (lazy_le _ _ (running C E .early B k) (pure false) (.ofReal phi ^ C.tries) 0 fun g => ?_).trans
    (by simp [lazy_pure, worth])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [running, running, run, run, fixed_run, fixed_run]
  refine val_le_scaled (Twins E) (left C E) (fun o s t h => ?_) (twins_step C E g k T G) _ _ _
    ⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩
  have y (s : Cover) := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s
  rw [(yields_forges _ _ o (blank s) (y s.2)).fixed, (yields_forges _ _ o (blank t) (y t.2)).fixed, h.set]
  exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi))
section
variable (shot : E.Shot) (k : Holder)
def environment (p : Prog (Call Inner (Fin 8)) InReply Output) : Prog Rejection.Call Rejection.Call.Reply Bool :=
  aside Inner.dist (run (aiming C k) C k.pk ((aiming C k).valid k.pk) p (.start, fun _ => none))
def fired (p : Prog (Call Inner (Fin 8)) InReply Output) : ℝ≥0∞ := lazy Inner.dist
  (run (shooting C E shot k) C k.pk ((shooting C E shot k).valid k.pk) p (.start, fun _ => none)) (fun _ => none) true
theorem fired_eq (p) : fired C E shot k p = val (answers C E shot) (fun b _ => indB b) (environment C k p) ([], []) := by
  rw [environment, val_aside]
  refine lazy_same _ fun g => ?_
  rw [run, run, fixed_run, fixed_nest]
  refine val_eq_rel (Joined E) (fun o s u h => ?_) (joined_step C E shot k g) _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, .slnil⟩
  have y := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s.2
  rw [(yields_forges _ _ o (blank s) y).fixed, fixed_map, h.set]
  have := yields_forges (aiming C k) k.pk o (blank u.1) (under_read (δ := Bool) C E shot g u.2 u.1.2) pure
  rw [bind_pure] at this
  exact congrArg (· true) ((congrArg (PMF.map Prod.fst) this).trans (PMF.pure_map ..)).symm
theorem fired_real (p) : (completes C E shot).chance (fun _ => environment C k p) = (fired C E shot k p).toReal := by
  rw [completes_eq, fired_eq]
end
theorem flags_fired (law) (k : Holder) (p) : (flags E law C.tries).chance
    (fun _ => Prod.fst <$> (environment C k p).serve (flagging C E) ([], [])) =
    (avg law fun r => fired C E (E.mock r) k p).toReal := by
  rw [flags_eq]
  exact congrArg _ (congrArg _ (funext fun r => (val_map ..).trans ((flagged ..).symm.trans (fired_eq ..).symm)))
theorem plain_eq (t B) : (plain C E t).chance B = (avg (unif Mat) fun A => avg (t A) fun T => avg (unif Key) fun rho =>
    avg (gridGaussian C.bits) fun r => fired C E (E.mock r) (bare rho A T) (B (rho, A, T))).toReal := by
  rw [plain, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun A => (bind_true ..).trans (congrArg _ (funext fun T => ?_)))))
  refine (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => (Hops.Core.avg_map ..).trans ?_)))
  refine congrArg _ (funext fun r => congrArg (lazy Inner.dist · _ true) ?_)
  exact (congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..)
theorem fired_le (shot k p) : fired C E shot k p ≤ 1 := PMF.coe_le_one _ _
end Graupel.Proof.Sign.Blind
