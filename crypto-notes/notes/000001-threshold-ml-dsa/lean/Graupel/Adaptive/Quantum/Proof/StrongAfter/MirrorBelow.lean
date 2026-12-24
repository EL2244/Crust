import Graupel.Adaptive.Quantum.Proof.StrongAfter.MirrorMoved
/-! # The strong form after influenced keys: the layers front and noting after the change, at fixed tables -/
noncomputable section
namespace Graupel.Adaptive.After.Strong.Mirroring
open Classical Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After.Mirror (still beside_still keysOver sim_run leaves_law Holds hold moved)
open Graupel.Adaptive.After.Steady.Lift (Pair lateHost floor_after reply_sim)
open Graupel.Adaptive.Strong (Note Taken noted)
open Graupel.Adaptive.Strong.Mirroring (Beats Spent Agrees ending_one)
open Graupel.Falls.Mirror (Data World)
open Graupel.Falls.Mirror.Steady (Floor reply)
open Graupel.Falls.Wide (Dealt)
open Graupel.Proof.Up (Fix beside)
open scoped ENNReal
variable {E : Evaluator} (D : Data) (K : Picked) (S : Source) (F : Primitives E) (T N : ℕ) (h : Digest) (κ : Dealt)
  (e : (z : Empty) → Common.Nothing z)
attribute [local irreducible] deal

/-- The game on single attempts with the verdict on notes at these tables, and the same under the layer noting. -/
abbrev ground := (still D).under (keyed S F T N noted) D.ground
abbrev upper := (ground D S F T N).under (noting S F T N) e
abbrev Held (E : Evaluator) := Table × Taken E × List (Note E)
/-- Its state and its host after the change. -/
def settled (b : Bool) (s : Held E × Floor E) : (upper D S F T N e).σ := (.inr (true, h, s.1), Steady.Lift.after D K S F T N true h κ b s.2)
def notedHost (x : Wide.Call E) (s : Held E × Floor E) : PMF (x.Reply × Held E × Floor E) :=
  (lawWith (beside e (lateHost D K F T N h κ)) ((Adaptive.Strong.noting (named F h) T N).host x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem upper_later (b x s) : (upper D S F T N e).host (.inl (.inl x)) (settled D K S F T N h κ e b s) =
    (notedHost D K F T N h κ e x s).map fun r => (r.1, settled D K S F T N h κ e b r.2) := by
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg _
    ((lawWith_widen _ (floor_after D K S F T N true h κ b) e _ s.2).trans (congrArg _ (lawWith_map ..)))))).trans ?_
  refine Eq.trans ?_ (Eq.symm (PMF.map_comp ..))
  exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))
/-- The world after the change. -/
abbrev world : World E := ⟨named F h, T, N, true, keysOver D K, κ⟩
theorem noted_sim (x) (s : Floor E) (t : Held E × Floor E) (u : Pair D K s t.2 ∧ Agrees (world D K F T N h κ) t.1 s.1) :
    Sim (fun a b => a.1 = b.1 ∧ Pair D K a.2 b.2.2 ∧ Agrees (world D K F T N h κ) b.2.1 a.2.1)
      (.pure (reply (named F h) T N true (keysOver D K) κ (.inl x) s)) (notedHost D K F T N h κ e x t) := fun G G' l => by
  obtain ⟨t', agree, run⟩ := u.2.host x
  have := sim_run (H := fun y u => PMF.pure (reply (named F h) T N true (keysOver D K) κ y u)) (H' := beside e (lateHost D K F T N h κ))
    (Pair D K) (by rintro (y | y) a b v; exacts [reply_sim D K F T N true h κ y a b v, y.elim])
    ((Adaptive.Strong.noting (named F h) T N).host x t.1) s t.2 u.1
  rw [notedHost, avg_map, avg_pure]
  refine le_of_eq_of_le ?_ (this.supp (fun a => G (a.1.1, a.2)) _ fun a b r => ?_)
  · exact ((congrArg (avg · fun a => G (a.1.1, a.2)) run).trans (avg_pure ..)).symm
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 ((congrArg (a ∈ PMF.support ·) run).mp r.1)
    obtain ⟨b, s'⟩ := b
    obtain ⟨-, rfl, v⟩ := r
    exact l _ _ ⟨rfl, v, agree⟩
theorem end_le (o) (s : Floor E) (t : Held E × Floor E) (u : Pair D K s t.2) (v : Agrees (world D K F T N h κ) t.1 s.1) :
    ind (Beats (world D K F T N h κ) (Spent (world D K F T N h κ) s.1) o s) ≤ (upper D S F T N e).fin o (settled D K S F T N h κ e true t) := by
  by_cases win : Beats (world D K F T N h κ) (Spent (world D K F T N h κ) s.1) o s
  swap; · rw [ind_neg win]; exact zero_le
  obtain ⟨m, γ, c⟩ := s
  obtain ⟨t, _, _, c'⟩ := t
  obtain ⟨⟨⟩, ⟨⟩, -⟩ := u
  obtain ⟨⟨f, a, y, d, n⟩, flags⟩ := win
  have one := ending_one (G := ⟨named F h, T, N, true, D, κ⟩) (o := (o, t.2.2)) (s := (m, γ, c'))
    ⟨⟨f, a, y, d, fun ⟨k, B, a, z, u, w⟩ => n ⟨k, B, a, z, v.notes _ _ _ _ _ u, w⟩⟩, flags⟩
  refine (ind_le_one _).trans (one.symm.trans ?_).le
  refine Eq.trans ?_ (Eq.symm (val_ret ..))
  refine (avg_true _).symm.trans ((avg_map _ (·, ()) fun r => indB r.1).symm.trans (congrArg (avg · _) ?_))
  exact (lawWith_flat ..).symm.trans (congrArg (lawWith · _ ()) (beside_still D).symm)
variable {F T N h}
/-- The layer front over the steady answers at the new data lies below the last stage of both layers in three stages. -/
theorem front_le (p : Prog _ (Moves F T N) (Forgery types)) (g : Holding F T N) (s : Floor E) (t : Held E × Floor E) (u : Holds h g) (v : Pair D K s t.2)
    (w : Agrees (world D K F T N h κ) t.1 s.1) :
    val (Falls.Mirror.Steady.right (named F h) T N true (keysOver D K) κ) (fun f s => ind (Beats (world D K F T N h κ)
        (Spent (world D K F T N h κ) s.2.1) (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) s.2))
      (moved F _ T N p) (hold F _ T N g, s) ≤ rest (beside e (upper D S F T N e).host) (upper D S F T N e).fin
        (fun x g => (fronting F T N x g).via widen)
        (fun f _ => pure (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)) p g (settled D K S F T N h κ e true t) := by
  rw [Mirror.val_moved]
  refine val_le_rel (fun a b => ∃ g s t, a = (hold F _ T N g, s) ∧ b = (g, settled D K S F T N h κ e true t) ∧ Holds h g ∧ Pair D K s t.2 ∧
    Agrees (world D K F T N h κ) t.1 s.1) ?_ ?_ p _ _ ⟨g, s, t, rfl, rfl, u, v, w⟩
  · rintro f _ _ ⟨g, s, t, rfl, rfl, -, v, w⟩
    exact (end_le D K S F T N h κ e _ s t v w).trans_eq (Eq.symm (val_ret ..))
  rintro x _ _ G G' ⟨g, s, t, rfl, rfl, u, v⟩ l
  rw [Falls.Mirror.Steady.right, Mirror.fronting_moved x g u, lawWith_map, avg_map, avg_map, avg_map, avg_map]
  refine le_of_le_of_eq ?_ ((congrArg (avg · _) (lawWith_widen _ (upper_later D K S F T N h κ e true) e _ t)).trans (avg_map ..)).symm
  refine (sim_run (fun s t => Pair D K s t.2 ∧ Agrees (world D K F T N h κ) t.1 s.1) ?_ (fronting F T N x g) s t v).supp _ _ ?_
  · rintro (y | y) a b v
    exacts [noted_sim D K F T N h κ e y a b v, y.elim]
  · rintro ⟨a, s⟩ ⟨_, t⟩ ⟨m, rfl, v⟩
    refine le_of_eq_of_le (congrArg (fun r => G (r, _)) (Mirror.back_forth x a.1)) (l _ _ _ ⟨_, _, _, rfl, rfl, ?_, v⟩)
    exact leaves_law (Mirror.fronting_holds x g u) _ _ m
end Graupel.Adaptive.After.Strong.Mirroring
