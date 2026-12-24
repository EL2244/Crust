import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.StringLaw
import Moulin.Proof.Majority.Roster.FirmLow
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Placing.A5
import MoulinUnaided.Proof.Shared.FirmStringAfter
import MoulinUnaided.Proof.Shared.Low
import MoulinUnaided.Proof.Shared.NumberLift
open Moulin.Engine Moulin.Proof MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Parts.Layouts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.Parts.Firm
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (lawful_back relaxed_back tops_back)
open MoulinUnaided.Whole.CrsLayer (marks entire swapping naming)
open Moulin.Engine.Maj (Relaxed)
open MoulinUnaided.Whole.SeedLayer (lower pulled Narrow)
open MoulinUnaided.Whole.KeyStore (Store)
open Moulin.Proof.Taken.Firm (Firms Lifted)
open Moulin.Proof.FirmUp (Book Plea)
open _root_.Common (Game Gains Sends)
open Common.Hop (Tools)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type}

abbrev chance (D : Finset (Fin 256)) (last : α → Box.State G → FirmUp.Book → X Bool) :=
  (pulled (Taken.Firm.booked false last) Store.ring (withTrapdoors D)).ideal.chance
theorem carried (L : Lifted) (last : α → Box.State G → FirmUp.Book → X Bool)
    (same : ∀ C, (tops (Taken.Firm.booked true last)).chance C = (tops (Taken.Firm.booked false last)).chance C) :
    let K := booked false last; let K' := booked true last
    (∀ B, (Game.on K'.ν K'.init K'.around K'.last).chance B = (Game.on K.ν K.init K.around K.last).chance B) ∧ Narrow K ∧
    K.ideal.Profile (Join.Ask.isOra ·.1) (fun _ => false) (fun _ => 1) ∧ ∀ (ι Y : Type) (ring : Y → ι → _) k,
      (∀ B, (pulled K ring k).ideal.chance B = (pulled (Taken.Firm.booked false last) ring k).ideal.chance B) ∧ ∀ nb, G.Ok →
        (pulled K ring k).IdealRules (rules G nb).lay ∧
        ((∀ l, Unmarked fun b s => last b s l) → Relaxed (pulled K ring k) (rules G nb).lay False) := by
  obtain ⟨h2, h3, h4, -⟩ := L G α last
  have ha (t : Moulin.Engine.Task (eng G)) (ht : t.Ok) := Proof.Placing.placingOk _ (valid ht)
  refine ⟨fun B => ?_, fun v k k' e z h => h2 v k k' { e with t := e.t.back } z (e.t.back_old.symm ▸ h), h3,
    fun ι Y ring k => ⟨fun _ => rfl, fun nb hG => ⟨?_, fun hu => ?_⟩⟩⟩
  · exact (tops_back (Taken.Firm.booked true last) B).trans ((same _).trans (tops_back (Taken.Firm.booked false last) B).symm)
  · exact lawful_back (F := lower (CheckLayer.face G) ι Y) (box' := (lower (ProtocolLayer.face G) ι Y).box) (ρ := Layouts.rules G nb)
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) ((h4 ι Y ring k).2 hG ha).1
  · exact relaxed_back (F := lower (CheckLayer.face G) ι Y) (box' := (lower (ProtocolLayer.face G) ι Y).box)
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (((h4 ι Y ring k).2 hG ha).2 hu)
section
variable (D : Finset (Fin 256)) (nb : ℕ)
def engineOf (last : α → Box.State G → FirmUp.Book → X Bool) (B : Inner G α) (x : ℝ) : ℝ :=
  let K := coordinated (pulled (booked false last) Store.ring (withTrapdoors D)); let ν := CrsLayer.naming D (eng G)
  trapdoorTerms ν (rules G nb) K ((coinsOf D nb).run B) + soundnessError nb +
    factor nb * (hidingTerms ν (rules G nb) K ((coinsOf D nb).run B) + x)
end
attribute [local irreducible] layoutOf placing Game.chance Layer.run soundnessError
variable (P : Low) (W : Firms) {D : Finset (Fin 256)} {nb : ℕ} {u : Gains} {N : ℕ}
section
variable {B : Inner G α} (hv : u.Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B)
  (hs : Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B N)
include P W hv hs in
theorem near_of {last : α → Box.State G → FirmUp.Book → X Bool} (ok : G.Ok) (hu : ∀ l, Unmarked fun b s => last b s l)
    (same : ∀ C, (tops (Taken.Firm.booked true last)).chance C = (tops (Taken.Firm.booked false last)).chance C) {x}
    (h : chance D last (boxedOf D nb B) ≤ x) :
    Near ((CrsLayer.entire D sidOf (fun no => (recOf no).run) (booked true last) (rules G nb)).chance B) (engineOf D nb last B x)
      (G.coins * max 0 (u.freshX 1 (2 * N + 4) 1 (1 / 2 ^ 512)) + max 0 (u.freshX 1 (N + 2) (3 * nb) (1 / 2 ^ 512)))
      (CrsLayer.trapdoorTerm D sidOf (fun no => (recOf no).run) (booked false last) (rules G nb) B + swapping (eng G) nb +
        G.coins * max 0 (u.freshE 1 (2 * N + 4) 1 (1 / 2 ^ 512)) + max 0 (u.freshE 1 (N + 2) (3 * nb) (1 / 2 ^ 512)) +
        (G.coins ^ 2 + 9 * nb ^ 2) / 2 ^ 512) := by
  have e := (serves G).2.2.2 ok
  obtain ⟨same, narrow, profile, more⟩ := carried W.lifted last same
  rw [P.swap _ _ _ _ _ _ _ _ _ _ same]
  have h5 := P.committed _ _ α D sidOf (fun no => (recOf no).run) (booked false last) (rules G nb) Join.Ask.isOra
    B _ _ e (P.fits G nb) narrow (fun c => ((more _ _ _ (pure c)).2 nb ok).1) profile hv hs
  obtain ⟨a1, -, a3, -⟩ := P.hubs _ _ α (pulled (booked false last) Store.ring (withTrapdoors D)) fun _ => false
  have h6 := P.gives _ _ α (CrsLayer.naming D (eng G)) (coordinated (pulled (booked false last) Store.ring (withTrapdoors D))) (rules G nb)
    ((coinsOf D nb).run B) e (P.named _ D e) (P.fits G nb) (a1 _ (((more _ _ _ _).2 nb ok).2 hu))
  rw [a3, (more _ _ _ _).1] at h6
  exact near_mono h5 (h6.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (Real.exp_pos _).le)))
end
end MoulinUnaided.Whole.Parts.Firm
