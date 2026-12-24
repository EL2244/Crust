import MoulinUnaided.Proof.Shared.Low
import MoulinUnaided.Proof.Whole.Committees.StayWorldTop
import MoulinUnaided.Proof.Whole.Flat.Share
import MoulinUnaided.Proof.Whole.Flat.Spare
open Moulin.Engine Moulin.Proof MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open MoulinUnaided.Whole.CrsLayer (marks)
open MoulinUnaided.Whole.Marking (onClaim onLeak)
open _root_.Common (Layer Game Gains Nothing Sends)
open Common.Hop (Tools)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {l : Places} {k : Committees.Kit G} {last : α → State G → X Bool}

structure Layers : Prop where
  (low : Parts.Low) (above : Above) (fronts : Fronts) (splits : Splits) (passing : Passing)
attribute [local irreducible] layoutOf placing Game.chance Layer.run soundnessError
variable (T : Tools) (P : Layers)
variable {A : Player k (world l k last)} {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} {name : (ℕ → ℕ) → α → α} {v : Gains} {M : ℕ}
  (hv : v.Bounds (isOra k _) A) (hs : Sends (isOra k _) A M)
include T P hv hs in
theorem lined_counts (x) : (ahead v M).Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) (lined A idle name x) ∧
    Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) (lined A idle name x) (24 * M + 124) := by
  obtain ⟨a, b⟩ := (P.fronts G α _ _ _ _ k (world l k last) 2048 (world_counts l k last) A 0).1 v M hv hs
  obtain ⟨c1, c2, c3⟩ := P.passing G α l k.nb last (idle x) x name
  obtain ⟨d, e⟩ := step T (apart l k.nb last (idle x) x name) (⟨[], [], [], [], [], 0⟩, (one l k last).init 0) c1 c2 c3 a b
  exact ⟨d, fun i => Law.calls_mono (e i) (by omega)⟩
include T P hv hs in
theorem within (ok : G.Ok) (hk : Kit.Ok k) (hu : Unmarked last) (hc : Costs l k.nb last idle name) {y : Fin 128 → ℝ}
    (h : ∀ x, Parts.chance (but x) last (boxedOf (but x) k.nb (lined A idle name x)) ≤ y x) : Within A idle name v M y := fun ι L d g =>
  (P.above G α _ _ _ _ k (world l k last) ok hk.1 (world_ok l k last (P.low.fits G k.nb) hk) A ι L d g).trans
    ((Fin.sum_univ_one _).trans_le ((hc _).trans (sum_le_sum fun x _ => by
      have n := near_of P.low (lined_counts T P hv hs x).1 (lined_counts T P hv hs x).2 ok hu (h x)
      rw [show 2 * (24 * M + 124) + 4 = 48 * M + 252 by ring, show 24 * M + 124 + 2 = 24 * M + 126 from rfl] at n
      exact le_of_near n)))
theorem signing_eq (x C a) (out : α → Sim G → Box.Boxed Box.Output) :
    signingOf (but x) k.nb (lined A idle name x) C a (ahead v M) (24 * M + 124) out = signing A idle name x C a v M out := by
  rw [signingOf, show 5 * (24 * M + 124) + 16 = 120 * M + 636 by ring]; rfl
theorem silent (fronts : Fronts) : Silent := fun G l k idle r x A e =>
  silent_of r (Chain.leaves_run (apart l k.nb _ (idle x) x onClaim) (P' := (· matches .found ..))
    ((fronts G _ _ _ _ _ k (world l k _) 2048 (world_counts l k _) A 0).2 _ e) fun o _ e => by
      cases o
      · cases e
      · rfl)
include T P in
theorem claims_of (box : Chain.Bound) (marks : Relaxes) (ho : ∀ G c b m, Law.Calls c (Sim.leak (G := G) b m) 1) : Claims :=
  ⟨fun G _ _ ok hG hM h1 h2 l k idle hk hi =>
      ⟨against T fun _ _ _ hv hs => within T P hv hs ok hk (marks.2 G).1 (P.splits G l k.nb idle ok hi).1 fun x =>
          (unmet_le T P.low box ok hG hM h1 h2 (lined_counts T P hv hs x).1 (lined_counts T P hv hs x).2).trans_eq (signing_eq ..),
        against T fun _ _ M hv hs => within T P hv hs ok hk (marks.2 G).2.1 (P.splits G l k.nb idle ok hi).2.1 fun x =>
          (unsigned_le T P.low box ok hG hM h1 h2 (lined_counts T P hv hs x).1 (lined_counts T P hv hs x).2).trans_eq (by
            rw [signing_eq, show 5 * (24 * M + 124) + 16 = 120 * M + 636 by ring,
              show 1300 * (24 * M + 124) + 4424 = 31200 * M + 165624 by ring]; rfl)⟩,
    fun G _ _ ok hG hM h1 h2 l k idle hk hi => against T fun _ _ _ hv hs =>
      within T P hv hs ok hk (marks.2 G).2.2 (P.splits G l k.nb idle ok hi).2.2 fun x =>
        (leaked_le T P.low box ok hG hM h1 h2 (ho G) (lined_counts T P hv hs x).1 (lined_counts T P hv hs x).2).trans_eq (by rw [signing_eq]),
    silent P.fronts, spare, served⟩
end MoulinUnaided.Whole.Lines
