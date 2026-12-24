import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Counted.Proof.Coordinator.EndLow
import MoulinHelped.Counted.Proof.Coordinator.FormDefs
import MoulinHelped.Counted.Proof.Programs.AlgVals
import MoulinHelped.Counted.Proof.Programs.ByteLeanCut
import MoulinHelped.Counted.Proof.Programs.WirePay
import MoulinHelped.Proof.Packed.SizeForms
open Cost MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.Counted.Cheaters
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Moulin.Proof.Box (Ora)
variable {G : Setup} (l : Link G)

def wordLow (key : KeyInfo) (h : ByteBlame.RoundLog G) (r : Broadcast G) (m : Party G → Parts G) : Acts G Bytes :=
  if l.n = 1 ∨ l.n = 2 then fresh 64 else if l.n = (if l.task.slots = 0 then 3 else 6) then
    imageWord l h r <$> oraLow (call (Ora.a key.rho)) else pure (clearWord l h m)
theorem word_eq (key : KeyInfo) (h : ByteBlame.RoundLog G) (r : Broadcast G) (m : Party G → Parts G) :
    (if l.n = 1 ∨ l.n = 2 then ByteBlame.drawn 64 else if l.n = (if l.task.slots = 0 then 3 else 6) then
      imageWord l h r <$> ByteBlame.oracles (call (Ora.a key.rho)) else pure (clearWord l h m)) = onLow (wordLow l key h r m) := by
  simp only [wordLow, onLow_ite, onLow_map, onLow_pure, drawn_eq, oracles_eq]
def takingLow (v : ByteBlame.View G) : Acts G (Link G × Broadcast G × Cut G) := do
  let x := (l.cut v.common (v.own l.party)).getD ⟨[], []⟩
  let rid ← if l.n = 0 then hashLow "rid" (l.parts ++ l.task.partyList.map x.bytes) else pure l.sid
  let dg ← hashLow "view" [if l.n = 0 then rid else l.digest, v.common]
  let l := { l with sid := rid, n := l.n + 1, digest := dg }
  let a ← if l.n = 3 then gLow "audit" [rid, x.word] else pure 0
  let r := l.common x ⟨fun _ => [], [], [], [], []⟩ a v.common
  pure ({ l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited }, r, x)
theorem taking_eq (v : ByteBlame.View G) : taking l v = onLow (takingLow l v) := by
  simp only [taking, takingLow, onLow_bind, onLow_ite, onLow_pure, gAt_eq, hashAt_eq]
variable (k : Kit G) {X Y : Type}
def Runs (s : ℕ) (r : ℕ → _root_.Cost.Rep X) (f : X → Acts G Y) (r' : ℕ → X → _root_.Cost.Rep Y) (P : Programs.Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ x w, r β x w → _root_.Cost.Ex E δ (wiredPort β φ) w (f x) (r' β x) c (P.at β π φ)
end MoulinHelped.Counted.Cheaters
