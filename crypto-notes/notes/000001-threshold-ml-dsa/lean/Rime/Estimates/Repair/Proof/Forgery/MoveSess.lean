import Rime.Estimates.Repair.Proof.Forgery.MoveBase
import Rime.Proof.Game.MoveSess
open Common.Hop Rime.Estimates.Masked Rime.Model.Moves
noncomputable section
namespace Rime.Estimates.Repair.Model.Shift
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Masked
open Rime.Model.Moves (via_each via_ite via_elim via_digest via_steer pm_bind pm_pure pm_ite update_map)
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

def ask : (x : Ask (setting ρ W) (Masked.Point ρ W)) → Z ρ (counting W h) (x.Reply Masked.Point.Ans)
  | .h x => .ask (.h (mvTag h x)) fun a => .ret (backTag h x a)
  | .f y => .ask (.f y) .ret | .own u => .ask (.own u) .ret | .pair j u => .ask (.pair j u) .ret
theorem ask_answer (a : Held (setting ρ W)) (x : Ask (setting ρ W) (Masked.Point ρ W)) :
    (ask h x).via ((mvHeld h a).answer (T := signer ρ (counting W h))) = (a.answer (T := signer ρ W) x).via (ren h) := by
  cases x <;> rfl
theorem noise_ask (sid : Dig) (i : Party (setting ρ W)) :
    (noise (G := setting ρ W) (A := Masked.Point.Ans) (.estimate sid) id i).via (ask h) =
      noise (G := setting ρ (counting W h)) (A := Masked.Point.Ans) (.estimate sid) id i := by
  simp only [noise, Hop.via_bind, Model.Moves.via_each, Model.Moves.via_ite]; rfl
variable (g : Rime.Group (setting ρ W)) (a : Share (setting ρ W))
theorem offer_ask : (offer (W := W)).via (ask h) = offer := rfl
theorem values_ask (u : Dig) (salt : Key) : (values g a u salt).via (ask h) = values (mvBase h g) (mvShare h a) u salt := by
  simp only [values, Hop.via_bind, Hop.via_pure, Model.Moves.via_each, Hop.via_map]; rfl
theorem masks_ask (S : SignerSet (setting ρ W)) (l : Dig) : (masks a S l).via (ask h) = masks (mvShare h a) S l := by
  simp only [masks, Hop.via_bind, Hop.via_pure, Model.Moves.via_each, Hop.via_map, Model.Moves.via_ite]; rfl
theorem share_ask (S : SignerSet (setting ρ W)) (v lb k c) : (share a S v lb k c).via (ask h) = share (mvShare h a) S v lb k c := by
  simp only [share, Hop.via_bind, Hop.via_pure, masks_ask]; rfl
theorem flag_ask (R v lb k c) : (flag (W := W) R v lb k c).via (ask h) = flag (W := counting W h) R v lb k c := by
  simp only [flag, Hop.via_bind, Hop.via_pure]; rfl
theorem picks_ask (c : Session ρ W) (pad) :
    (picks g (fips (W := W)) c pad).via (ask h) = picks (mvBase h g) (fips (W := counting W h)) (mvContent h c) pad := by
  simp only [picks, Model.Moves.via_each, via_steer]; rfl
def backRep : (y : Req ρ W) → (moveReq h y).Rep → y.Rep
  | .offer, r | .commit .., r | .reveal .., r | .sign .., r | .answer .., r => r
theorem session_ask (g : Group (setting ρ W)) (y : Req ρ W) (s : Store ρ W) :
    (fun r => (r.1.map (backRep h y), r.2)) <$> session (mvGroup h g) (mvShare h a) (moveReq h y) (mvStore h s) =
    (fun r => (r.1, mvStore h r.2.1, r.2.2.map (mvNote h))) <$> (session g a y s).via (ask h) := by
  cases y with
  | offer => rfl
  | commit u salt =>
    simp only [session, moveReq, Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, values_ask, offer_ask, pm_bind, pm_pure, pm_ite]
    rfl
  | reveal u S cms sum ctx msg =>
    obtain ⟨o, c, r, f⟩ := s
    simp only [session, moveReq, mvStore]
    cases c u with
    | none => rfl
    | some v =>
      simp only [Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, Model.Moves.via_digest, pm_bind, pm_pure, pm_ite, update_map]
      rfl
  | sign u sd =>
    obtain ⟨o, c, r, f⟩ := s
    simp only [session, moveReq, mvStore]
    cases r u with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, Model.Moves.via_each, via_elim, picks_ask, flag_ask, pm_bind,
        pm_pure, pm_ite, update_map]
      erw [noise_ask]
      rfl
  | answer u want =>
    obtain ⟨o, c, r, f⟩ := s
    simp only [session, moveReq, mvStore]
    cases f u with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, Model.Moves.via_each, via_elim, Hop.via_map, share_ask, pm_bind,
        pm_pure, pm_ite, update_map]
      rfl
end Rime.Estimates.Repair.Model.Shift
