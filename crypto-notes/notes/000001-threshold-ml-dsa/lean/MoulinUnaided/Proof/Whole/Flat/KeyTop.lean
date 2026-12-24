import Moulin.Proof.Majority.Roster.FourKey
import MoulinUnaided.Proof.Shared.KeyCaught
import MoulinUnaided.Proof.Shared.KeyTop
import MoulinUnaided.Proof.Shared.LowAll
import MoulinUnaided.Proof.Whole.Committees.StayTops
import MoulinUnaided.Proof.Whole.Committees.StayWorldTop
import MoulinUnaided.Proof.Whole.Flat.Key
import MoulinUnaided.Proof.Whole.Flat.KeyCount
import MoulinUnaided.Proof.Whole.Flat.KeyEven
import MoulinUnaided.Proof.Whole.Flat.Share
open Moulin Moulin.Engine Moulin.Proof MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines.Key
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open Moulin.Engine.Maj (veils)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (marks entire RareEven Even four)
open Moulin.Proof.Taken.Lone (Grows broken_grows unfit_grows veils_rare)
open MoulinUnaided.Whole.Committees.Births (all)
open _root_.Common (Gains Sends)
open Common.Hop (tools)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {last : Unit → State G → X Bool} {D : Finset (Fin 256)} {nb : ℕ}
attribute [local irreducible] layoutOf placing Game.chance Layer.run soundnessError

structure Meets (last : Unit → State G → X Bool) (y : ℝ) : Prop where
  (grows : Grows last) (unmarked : Unmarked (all last))
  (unlisted : Unlisted fun (b : Unit × List ℕ) s => last b.1 (s.but b.2))
  (blind : Join.Blind fun (b : Unit × List ℕ) s => last b.1 (s.but b.2))
  (unread : PadLayer.Unread fun (b : Unit × List ℕ) s => last b.1 (s.but b.2)) (off : ∀ A, (offGame last).chance A ≤ y)
theorem broken_meets (ok : G.Ok) : Meets (brokenAt (G := G)) ((G.R + G.Rh) / 2 ^ 146 + checks G) :=
  ⟨broken_grows, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun B => (keyOff G B ok).1⟩
theorem unfit_meets (ok : G.Ok) : Meets (unfitAt (G := G)) (checks G) :=
  ⟨unfit_grows, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun B => (keyOff G B ok).2⟩
variable (rare : RareEven) (ok : G.Ok) {B : Parts.Inner G Unit} {u : Gains} {N : ℕ} {y : ℝ} (h : Meets last y)
include rare ok h
theorem boxed_le (hv : u.Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B) (hs : Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B N)
    (one : ∀ i, CrsLayer.Even (B i) none) : Parts.chance D (all last) (boxedOf D nb B) ≤ y + Parts.hides G +
      four D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false (all last)) (rules G nb) veils B (1 / Moulin.P ^ 3) u N := by
  have P := Parts.low
  have a := P.hidden G _ _ _ _ _ _ _ _ (tallied (boxedOf D nb B)) (good D P ok)
    (fun y => Law.calls_map.1 (tallied_fst (boxedOf D nb B) y ▸ P.covers.out G _ D nb B y)) h.unlisted
  rw [ideal_eq P h.blind h.unread, Tally.spared last (Parts.ideal (tallied (boxedOf D nb B)))
    (Tally.relayed (Tally.padded (Tally.lately _ _ (tallied_reports _))) ())] at a
  obtain ⟨-, narrow, profile, more⟩ := P.carried G Unit (all last)
  have b := rare _ _ _ D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false (all last)) (rules G nb) Join.Ask.isOra B u N
    ((serves G).2.2.2 ok) (P.fits G nb) narrow (fun c => ((more _ _ _ (pure c)).2 nb ok).1) profile hv hs one veils (1 / Moulin.P ^ 3)
    (by positivity) fun _ => veils_rare
  have c : Parts.chance D (all last) (boxedOf D nb B) ≤ Parts.chance D (fun (b : Unit × List ℕ) s => last b.1 (s.but b.2))
      (tallied (boxedOf D nb B)) + Parts.chance D (fun (b : Unit × List ℕ) _ => pure (decide (b.2 ≠ []))) (tallied (boxedOf D nb B)) := by
    refine le_of_eq_of_le (congrArg _ (funext (tallied_fst (boxedOf D nb B))).symm) ?_
    exact on_split _ _ (fun b (z : _ × Post G) => last b.1 (z.2.2.2.2.w.1.but b.2)) _
  linarith [caught G Unit D nb (all last) B ok, h.off (fun i => Prod.fst <$> Parts.ideal (tallied (boxedOf D nb B)) i),
    show Parts.hides G = CheckKeys.hides G _ from rfl]
theorem below_le {l : Places} {idle : Fin 128 → Box.Party G × Engine.Task (eng G)} {n : ℕ} (hi : ∀ x ∈ lines l, Idle x (idle x))
    (cut : Costs l nb last idle n) (hv : u.Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B)
    (hs : Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B N) {N' N''} (e : N'' = N + 2) (e' : N' = 2 * (N + 2)) :
    (flat l nb last true).chance B ≤ below l nb last idle B n (u.under id (4096 * N'')) N' (y + Parts.hides G) := by
  subst e e'
  refine (cut B).trans (add_le_add le_rfl (sum_le_sum fun x hx => sum_le_sum fun i _ => ?_))
  obtain ⟨c1, c2, c3⟩ := passing G Unit l nb last (idle x) x i
  obtain ⟨a, b⟩ := Parts.step tools (apart l nb last (idle x) x i) (⟨[], [], [], [], [], 0⟩,
    (.empty, ⟨[], [], [], []⟩, ([], CheckLayer.start ⟨(.init, []), fun _ => none, 0⟩), none, fun _ => none, false), ()) c1 c2 c3 hv hs
  exact (entire_le h.grows _).trans (le_of_near (near_of Parts.low a b ok h.unmarked
    (boxed_le rare ok h a b fun _ => evened G Unit l nb last (idle x) x i B (hi x hx))))
theorem within {l : Places} {k : Committees.Kit G} {idle : Fin 128 → Box.Party G × Engine.Task (eng G)} {n : ℕ} (hk : Kit.Ok k)
    (hi : ∀ x ∈ lines l, Idle x (idle x)) (cut : Costs l k.nb last idle n) {A : Player k (world l k last)} {v : Gains} {M : ℕ}
    (hv : v.Bounds (isOra k _) A) (hs : Sends (isOra k _) A M) : Within idle A n v M (y + Parts.hides G) :=
  fun ι L d g => by
  obtain ⟨a, b⟩ := (fronts G Unit _ _ _ _ k (world l k last) 2048 (world_counts l k last) A 0).1 v M hv hs
  exact (Committees.OneWorld.above G Unit _ _ _ _ k (world l k last) ok hk.1 (world_ok l k last (Parts.low.fits G k.nb) hk) A ι L d g).trans
    ((Fin.sum_univ_one _).trans_le (below_le rare ok h hi cut a b (by omega) (by omega)))
omit ok h in
theorem keys_of (S : Splits) : Keys :=
  ⟨fun G ok l k idle hk hi n => against tools fun _ _ _ hv hs =>
      within rare ok (broken_meets ok) hk hi (S G l k.nb idle n ok hi).1 hv hs,
    fun G ok l k idle hk hi n => against tools fun _ _ _ hv hs =>
      within rare ok (unfit_meets ok) hk hi (S G l k.nb idle n ok hi).2 hv hs⟩
end MoulinUnaided.Whole.Lines.Key
