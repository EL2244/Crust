import Graupel.Proof.TwoUpMoreSign
import Graupel.Turns.Whole.Proof.SmudgeBase
/-! The signer with tokens and the layer toSign over it, read step by step under fixed oracles. -/
open Common Common.Hop
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Fix Part avg_under fin_on first_on first_under fix_comp)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Name Public Batch Holder Open)
open Graupel.Proof.Sign.Tokens (Entry Shut shown tokens)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (heldOf opened tableOf)
open Graupel.Turns (Token lockLength)
open scoped ENNReal
variable {α : Type} {E : Engine} (C : Caps) (g : (z : Sign.Top) → z.Ans E) (v : Ends E α)

abbrev Entries := Name → Option (Entry (Vec 5 Fq))
abbrev Inside (E : Engine) := (Holder × GeneratorSeed) × (Sign.Tries E.Block × Unit) × Entries
def boxed : (y : Sign.Tokens.Call ⊕ Empty) → Inside E → PMF (Two (Sign.Tokens.Call.Reply E) Nothing y × Inside E) :=
  beside (V := Nothing) (fun e => e.elim) ((tokens C E v).fix g).host
theorem reads_below : Reads g (boxed C g v) fun z => below (.ora z) := fun _ _ =>
  (congrArg (PMF.bind · _) (host_on ..)).trans (PMF.pure_bind ..)
section
variable {k : Holder × GeneratorSeed} {u : Sign.Tries E.Block} {en : Entries}
theorem val_below (x fin s) : Hop.val (boxed C g v) fin (below x) (k, s) =
    Hop.val (still g) (fun r _ => fin r.1 (k, r.2)) (Sign.Tokens.answer C E k x s) () :=
  (val_call (boxed C g v) (Sum.inl x) _ _).trans ((congrArg (avg · _) (host_on ..)).trans ((fixed_still ..).trans (val_map ..)))
theorem box_more {x : Batch} (h : u.blocks.length + x.nb < C.blocks) (fin) :
    Hop.val (boxed C g v) fin (below (.more x)) (k, (u, ()), en) = avg (unif Dig) fun d => fin (some d) (k, ({ u with
      blocks := u.blocks ++ List.ofFn fun b => E.generate k.2 (streamsOf g (tauOf g (x.pre ++ List.ofFn d ++ x.post)) x.nb b) }, ()), en) :=
  (val_below ..).trans ((val_map ..).trans ((Sums.val_below C g (.more x) fun a s => fin a (s.1, s.2, en)).symm.trans (Sums.box_more C g h _)))
theorem box_moment {x : Open} {b} (r : Sign.Ready C x u b) (A j fin) :
    Hop.val (boxed C g v) fin (below (.moment x A j)) (k, (u, ()), en) = avg (Sign.dither E x b) fun y => let h := heldOf g k.1 x b y
      avg (unif (Token #A)) fun a => fin (some (Common.image k.1.pk.A y, h.map (·.2.1.v)))
        (k, (opened g u k.1.pk x h, ()), update en x.τ (some ⟨A, j, a, false, (h.map (·.2.2)).getD 0⟩)) := by
  refine (val_below ..).trans ((val_bind ..).trans ?_)
  refine (Sums.val_below C g (.use (.moment x)) fun a s => Hop.val (still g) (fun r _ => fin r.1 (k, r.2))
    (Option.elim a (pure (none, (u, ()), en)) fun w => (fun tk => (some w, s.2, update en x.τ (some ⟨A, j, tk, false,
      match s.2.1.stage x.τ with | .ready _ _ z => z | _ => 0⟩))) <$> sample (unif (Token #A))) ()).symm.trans ?_
  refine (Sums.box_moment C g r _).trans (congrArg _ (funext fun y => (val_map ..).trans ((val_sample ..).trans ?_)))
  simp only [opened, update_self]
  cases heldOf g k.1 x b y <;> rfl
theorem box_lock {x : Shut} {n a z o} (e : u.stage x.τ = .ready n a z) (e' : en x.τ = some o) (l : lockLength #o.A ≤ 10380) (fin) :
    Hop.val (boxed C g v) fin (below (.lock x)) (k, (u, ()), en) =
      avg (each (lockLength #o.A) fun π => (wrappedDraw (2 ^ C.bits) x.rest (Lock.mask (multOf g x.τ n x.l') k.1.D (a.delta x.l')
        (a.rejected x.l') (π.castLE (by omega)) + o.offset x π)).map Int.cast) fun y =>
        fin (some (shown (lockLength #o.A) y)) (k, ({ u with stage := update u.stage x.τ .over }, ()), en) := by
  refine (val_below ..).trans ?_
  have y {δ} (f : δ → Unit → ℝ≥0∞) := (reads_still (g := g)).yields f ()
  simp only [Sign.Tokens.answer, e, e', dif_pos l]
  refine Eq.trans (yields_mult (y _) x.τ n x.l' _) ?_
  exact (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun v => val_pure ..)))
theorem box_test {τ o} (x) (e : en τ = some o) (n : o.tested = false) (s fin) :
    Hop.val (boxed C g v) fin (below (.test τ x)) (k, s, en) =
      fin (some (if o.Passes x then some o.y else none)) (k, s, update en τ (some { o with tested := true })) := by
  refine (val_below ..).trans ((val_pure ..).trans ?_)
  simp only [e, n, Bool.false_eq_true, if_false]
end

variable {S : Setup E} (R : Rosters S) (H : ℕ)
def layered : Fix (Public E) (Call.Reply (S := S)) α := ((tokens C E v).fix g).under (toSign R C H α) fun e => e.elim
def layeredPart : Part ((toSign R C H α).comp (tokens C E v)) (Top.dist E) :=
  have : IsEmpty (toSign R C H α).Z := inferInstanceAs (IsEmpty Empty)
  (Up.Part.self (tokens C E v)).bare (toSign R C H α)
theorem layered_eq : Game.fix ((toSign R C H α).comp (tokens C E v)) ((layeredPart C v R H).pull g) = layered C g v R H :=
  (fix_comp ..).trans (congrArg _ (funext fun e => e.elim))
theorem layered_host (x T s u F) : avg ((layered C g v R H).host x ((T, s), u)) F = val (boxed C g v) (fun r u => F (r.1, (T, r.2), u))
    (serve R C H T (fun T r => calling (R.at r) T) (fun _ _ => sample (each 40 fun _ => (gauss (NoiseDraw.deviation .blind)).map Int.cast)) x s)
    u := (avg_under ..).trans (val_map ..)
theorem layered_fin (a s k u en) : (layered C g v R H).fin a (s, k, (u, ()), en) = fixed g (v a k.1.pk u.mus) true :=
  (val_pure ..).trans (fin_on ..)
theorem layered_first (F) : avg (layered C g v R H).first F = avg (fixed g (start E)) fun κ =>
    F (κ.table.toPublic, (tableOf g κ.table.toPublic, State.start), ((κ.k, E.key κ.x), (Sign.Tries.start, ()), fun _ => none)) := by
  have e : Sign.start E = (fun κ => (κ.table.toPublic, κ.k, E.key κ.x)) <$> start E := rfl
  refine (first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_))
  refine (congrArg (avg · _) ((congrArg _ e).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun κ => ?_)))
  have y {δ} (f : δ → Inside E → ℝ≥0∞) := (reads_below C g v).yields f
  exact (y _ _ _ _).trans ((y _ _ _ _).trans ((y _ _ _ _).trans (val_pure ..)))
end Graupel.Proof.Two.Up.Tokens.Held
