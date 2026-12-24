import MoulinUnaided.Proof.Whole.Flat.KeyRareCaught
import MoulinUnaided.Proof.Whole.Flat.KeyTop
import MoulinUnaided.Proof.Whole.Flat.KeyTopPairCount
import MoulinUnaided.Whole.ConsistentTerms
open Moulin.Engine MoulinUnaided.Layout MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines.KeyPairs
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open MoulinUnaided.Whole.CrsLayer (marks RarePair watch)
open MoulinUnaided.Whole.Lines.Key (Meets broken_meets unfit_meets)
open _root_.Common (Gains Sends)
open Common.Hop (tools)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {last : Unit → State G → X Bool} {nb : ℕ}
attribute [local irreducible] layoutOf placing Game.chance Layer.run soundnessError
variable (box : RarePair) (ok : G.Ok) {B : Parts.Inner G Unit} {u : Gains} {N : ℕ} {y : ℝ} (h : Key.Meets last y)
  (hm : CheckKeys.Unmarked (spare last) ∧ Spares last)
include box ok h hm
theorem below_le {l : Places} {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} (hi : ∀ x ∈ lines l, Idle x (idle x))
    (cut : Costs l nb last idle) (hv : u.Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B)
    (hs : Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B N) {N' N''} (e : N'' = N + 2) (e' : N' = 2 * (2 * (N + 2) + 2)) :
    (flat l nb last true).chance B ≤ below l nb last idle B (u.under id (4096 * N'')) N' (y + hides G) := by
  subst e e'
  refine (cut B).trans (sum_le_sum fun x hx => sum_le_sum fun z _ => ?_)
  obtain ⟨⟨c1, c2, c3⟩, d1, d2, d3⟩ := passing G l nb last (idle x) x z
  obtain ⟨a, b⟩ := Parts.step tools (apart l nb last (idle x) x z) (⟨[], [], [], [], [], 0⟩,
    (.empty, ⟨[], [], [], []⟩, ([], CheckLayer.start ⟨(.init, []), fun _ => none, 0⟩), none, fun _ => none, false), ()) c1 c2 c3 hv hs
  obtain ⟨a', b'⟩ := Parts.step tools (watch (ProtocolLayer.face G) z) ([], 0, []) d1 d2 d3 a b
  rw [show (u.under id (4096 * (N + 2))).under id (0 * (2 * (N + 2) + 2)) = u.under id (4096 * (N + 2)) by
    simp only [Gains.under, id, zero_mul, mul_zero, add_zero]] at a'
  exact le_of_near (near_of Parts.low a' b' ok hm.1
    (boxed_le Parts.low caught box ok a' b' (fun _ => cleared G l nb last (idle x) x z B ok (hi x hx)) hm.2 h.unlisted h.blind h.unread h.off))
theorem within {l : Places} {k : Committees.Kit G} {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} (hk : Kit.Ok k)
    (hi : ∀ x ∈ lines l, Idle x (idle x)) (cut : Costs l k.nb last idle) {A : Player k (world l k last)} {v : Gains} {M : ℕ}
    (hv : v.Bounds (isOra k _) A) (hs : Sends (isOra k _) A M) : Within idle A v M (y + hides G) :=
  fun ι L d g => by
  obtain ⟨a, b⟩ := (fronts G Unit _ _ _ _ k (world l k last) 2048 (world_counts l k last) A 0).1 v M hv hs
  exact (Committees.OneWorld.above G Unit _ _ _ _ k (world l k last) ok hk.1 (world_ok l k last (Parts.low.fits G k.nb) hk) A ι L d g).trans
    ((Fin.sum_univ_one _).trans_le (below_le box ok h hm hi cut a b (by omega) (by omega)))
omit ok h hm in
theorem keys_of (S : Splits) : Keys :=
  ⟨fun G ok l k idle hk hi => against tools fun _ _ _ hv hs =>
      within box ok (broken_meets ok) ⟨fun _ _ _ _ => rfl, broken_spares⟩ hk hi (S G l k.nb idle ok hi).1 hv hs,
    fun G ok l k idle hk hi => against tools fun _ _ _ hv hs =>
      within box ok (unfit_meets ok) ⟨fun _ _ _ _ => rfl, unfit_spares⟩ hk hi (S G l k.nb idle ok hi).2 hv hs⟩
end MoulinUnaided.Whole.Lines.KeyPairs
