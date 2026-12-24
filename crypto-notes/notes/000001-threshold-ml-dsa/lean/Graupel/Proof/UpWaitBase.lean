import Common.Hops.Proof.Basic
import Graupel.Proof.CommitVia
import Graupel.Proof.Layer.Prim.Law
import Graupel.Proof.UpPadSpec
open Common.Hop Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Up.Wait
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Common.Hop (val)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Common (via_call via_sample via_self via_each via_ite)
open Graupel.Proof.Sign (Engine Top Caps)
open scoped ENNReal
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {h : (x : Q) → σ → PMF (R x × σ)}

def Reads (h : (x : Q) → σ → PMF (R x × σ)) (r : (z : Z) → Prog Q R (V z)) (g : (z : Z) → V z) : Prop :=
  ∀ z F s, Hop.val h F (r z) s = F (g z) s
theorem Reads.via {r : (z : Z) → Prog Q R (V z)} {g} (u : Reads h r g) (p : Prog Z V α) (F s) :
    Hop.val h F (p.via r) s = avg (fixed g p) (F · s) := by
  induction p with
  | ret a => exact (val_pure ..).trans (avg_pure a (F · s)).symm
  | draw q k ih => exact (Hyb.val_draw ..).trans ((congrArg _ (funext ih)).trans (Hyb.avg_bind' ..).symm)
  | ask z k ih => exact (val_bind ..).trans ((u z _ s).trans (ih _))
theorem fixed_each {g : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (u : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (funext (·.elim0))
  | succ n ih =>
    rw [each, fixed_bind, u, PMF.pure_bind, fixed_bind, ih (v := Fin.tail v) fun i => u i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem leaves_fixed {g : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (u : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret b => intro a m; cases (PMF.mem_support_pure_iff ..).1 m; exact u
  | draw q k ih => intro a m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (u b) a m
  | ask z k ih => exact ih _ (u _)

section
variable {W M : Type} [AddCommGroup W] (n : M) (P : Finset Party) (j : Party)
def padAt (u : M × Party × Party → W) : W := ∑ k, signed j k (if j ∈ P ∧ k ∈ P.erase j then u (n, min j k, max j k) else 0)
theorem fixed_among (u : M × Party × Party → W) : fixed (V := fun _ => W) u (among call n P j) = .pure (padAt n P j u) := by
  rw [among, fixed_map, fixed_each (v := fun k => if j ∈ P ∧ k ∈ P.erase j then u (n, min j k, max j k) else 0)
    fun k => by split_ifs <;> rfl, PMF.pure_map]; rfl
theorem among_via (r : M × Party × Party → Prog Q R W) :
    (among call n P j : Prog _ (fun _ => W) W).via r = among r n P j := by
  simp only [among, Hop.via_map, via_each, via_ite, Common.via_call, Hop.via_pure]
end

variable {G : Commit.Setup} {s : State G} {g : (z : Z) → V z} {k : Handle G}
theorem lot_le {st b φ φ'} (no : φ (none, s) ≤ φ' (none, s)) (yes : ∀ c y, y.isSome = b →
    φ (some (c, y), s.sealAt k st c) ≤ φ' (some (c, y), s.sealAt k st c)) :
    avg (fixed g (s.lot (unif Dig) k st b)) φ ≤ avg (fixed g (s.lot (unif Dig) k st b)) φ' := by
  by_cases ok : s.stage k = .new ∧ G.kind st = k.1
  · rw [lot_new ok.1 ok.2]
    refine (Hyb.avg_bind' ..).trans_le ((avg_le_avg fun c _ => ?_).trans (Hyb.avg_bind' ..).ge)
    refine (Hyb.avg_bind' ..).trans_le ((avg_le_avg fun y m => ?_).trans (Hyb.avg_bind' ..).ge)
    refine (avg_pure ..).trans_le ((yes c y ?_).trans (Eq.ge (avg_pure ..)))
    cases b
    · cases (PMF.mem_support_pure_iff ..).1 m; rfl
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl
  · rw [lot_no ok, fixed_pure, avg_pure, avg_pure]; exact no
theorem opens_le {x φ φ'} (no : φ (none, s) ≤ φ' (none, s)) (yes : ∀ st c n,
    φ (some n, s.openAt k st (c, x) n) ≤ φ' (some n, s.openAt k st (c, x) n)) :
    avg (fixed g (s.opens k x)) φ ≤ avg (fixed g (s.opens k x)) φ' := by
  by_cases ok : ∃ st c, s.stage k = .sealed st c
  · obtain ⟨st, c, e⟩ := ok
    rw [opens_sealed e, fixed_map, Hyb.avg_map, Hyb.avg_map]; exact avg_le_avg fun n _ => yes st c n
  · rw [opens_no fun st c e => ok ⟨st, c, e⟩, fixed_pure, avg_pure, avg_pure]; exact no
theorem test_stage (cell : Cell G → Prog Z V (Value G)) (b st c n) :
    Leaves (fun r => r.2.stage = s.stage) (s.test cell b st c n) := by
  unfold State.test; split_ifs
  exacts [rfl, Hop.leaves_map _ fun _ => rfl]
end Graupel.Proof.Up.Wait
