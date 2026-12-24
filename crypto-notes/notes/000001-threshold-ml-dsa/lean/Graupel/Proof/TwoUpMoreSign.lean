import Graupel.Proof.TwoUpSumLaw
import Graupel.Proof.UpMoreSign
import Graupel.Proof.UpTool
import Graupel.Statement.Reductions.RealSums
open Common Common.Hop Graupel.Proof.Sign
namespace Graupel.Proof.Two.Up.Sums
export Graupel.Proof.Up.Sums (Inside heldOf opened tableOf)
end Graupel.Proof.Two.Up.Sums
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Keys Reads below beside cellsOf fixed_still host_on maskOf multOf reads_still still streamsOf tauOf val_call val_yields yields_hash yields_mult)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Sums
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel (Key)
open Common (Game Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Top Caps Output Yields Batch Holder Held Open Close forgesOf keepOf armOf staged signing raised)
open Graupel.Proof.Two.Sign (Engine)
open scoped ENNReal
variable {E : Sign.Engine} (C : Caps) (g : (z : Sign.Top) → z.Ans E)

def boxed : (y : Sign.Call Sign.Top Batch ⊕ Empty) → Inside E → PMF (Two (Sign.Reply E) Nothing y × Inside E) :=
  beside (V := Nothing) (fun e => e.elim) ((Sign.sign C E).fix g).host
theorem reads_below : Reads g (boxed C g) fun z => below (.ora z) := fun _ _ =>
  (congrArg (PMF.bind · _) (host_on ..)).trans (PMF.pure_bind ..)
variable {k : Holder × GeneratorSeed} {u : Sign.Tries E.Block}
theorem val_below (x fin) : Hop.val (boxed C g) fin (below x) (k, u, ()) =
    Hop.val (still g) (fun r _ => fin r.1 (k, r.2)) ((signing C E k).serve C k.1.pk x (u, ())) () :=
  (val_call (boxed C g) (Sum.inl x) _ _).trans ((congrArg (avg · _) (host_on ..)).trans ((fixed_still ..).trans (val_map ..)))
theorem box_more {x : Batch} (h : u.blocks.length + x.nb < C.blocks) (fin) :
    Hop.val (boxed C g) fin (below (.more x)) (k, u, ()) = avg (unif Dig) fun d => fin (some d) (k, { u with
      blocks := u.blocks ++ List.ofFn fun b => E.generate k.2 (streamsOf g (tauOf g (x.pre ++ List.ofFn d ++ x.post)) x.nb b) }, ()) := by
  refine (val_below ..).trans ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (if_pos h)).trans ((val_bind ..).trans ?_)))
  refine (val_sample ..).trans (congrArg _ (funext fun d => ?_))
  have y {δ} (f : δ → Unit → ℝ≥0∞) := (reads_still (g := g)).yields f ()
  refine (y _ _ _).trans (Eq.trans (Yields.each (w := fun b => E.generate k.2 (streamsOf g _ x.nb b))
    (fun b => (y _ _).bind ((y _ _).map _)) _) (val_pure ..))
theorem box_moment {x : Open} {b} (r : Sign.Ready C x u b) (fin) :
    Hop.val (boxed C g) fin (below (.use (.moment x))) (k, u, ()) = avg (Sign.dither E x b) fun y => let h := heldOf g k.1 x b y
      fin (some (Common.image k.1.pk.A y, h.map (·.2.1.v))) (k, opened g u k.1.pk x h, ()) := by
  refine (val_below ..).trans ?_
  have y {δ} (f : δ → Unit → ℝ≥0∞) := yields_hash ((reads_still (g := g)).yields f ())
  unfold heldOf opened
  cases e : x.m with
  | none => rw [Sign.serve_split _ _ _ _ r e]; exact (val_map ..).trans ((val_map ..).trans (val_sample ..))
  | some m =>
    rw [Sign.serve_opens _ _ _ _ r e]
    refine (Sign.yields_digest (y _) _ _ _).trans ((val_bind ..).trans ((val_bind ..).trans ((val_sample ..).trans ?_)))
    refine congrArg _ (funext fun v => ?_)
    refine Eq.trans (Yields.each (w := cellsOf g k.1.pk.A _ _) (fun j => y _ _) _) ?_
    refine Eq.trans (Sign.yields_arm (y _) _ _ _ _ _ _ _) ?_
    exact (val_yields ((Sign.yields_keep (y _) _ _ _ _).map _)).trans (val_pure ..)
theorem box_lock {x : Close} {n a z} (e : u.stage x.τ = .ready n a z) (fin) :
    Hop.val (boxed C g) fin (below (.use (.lock x))) (k, u, ()) = avg (unif Key) fun sd =>
      avg (Sign.placed C (x.ask sd) (Lock.mask (multOf g x.τ n x.l') k.1.D (a.delta x.l') (a.rejected x.l'))) fun y =>
        fin (some (y, raised z + maskOf g x.τ x.j sd)) (k, u.closed x, ()) := by
  refine (val_below ..).trans ?_
  have y {δ} (f : δ → Unit → ℝ≥0∞) := (reads_still (g := g)).yields f ()
  rw [Sign.serve_lock _ _ _ _ e]
  refine (val_map ..).trans ((val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun sd => ?_))))
  refine Eq.trans (yields_mult (y _) x.τ n x.l' _) ?_
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun v => ?_)))
  exact val_yields (((y _ _).map _).map _)

theorem start_keys {κ : Keys E} (h : κ ∈ (fixed g (start E)).support) :
    tableOf g κ.table.toPublic = κ.table ∧ κ.k.pk = κ.table.pk := by
  simp only [start, sample, call, bind, pure, Prog.bind, fixed, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    Sign.holder, PMF.mem_support_map_iff] at h
  obtain ⟨_, -, _, -, _, ⟨_, -, _, -, _, -, rfl⟩, _, -, _, -, _, -, _, -, rfl⟩ := h
  exact ⟨rfl, rfl⟩
end Graupel.Proof.Two.Up.Sums
