import Rime.Reasons.Model.Reasons
import Rime.Witness.Live.KeyEval
/-! # Rime: the reasons as formulas

At a table g of the oracles, the reasons of Rime.Reasons.Model.Reasons for a reply, for Recover and for Sign are
formulas in the values of g. This module writes these formulas, and Values says that the programs compute them. The
other reasons read no oracle. Live.val of Rime.Witness.Live.KeyEval runs a program on the table, and would take an
arbitrary point at a draw. It reads why and four routines of the protocol (piece, keyId, check and unbox). None of
them draws. Ties of Rime.Reasons.Statement states this for why, and the proof shows it for the routines
(Rime.Witness.InnerControls.KeyBase). The tie to the Rust code (ties/Refine/Rime/Reasons.lean) reads these formulas. -/
open Common Rime.Model
noncomputable section
namespace Rime.Reasons.Formulas
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (g : (z : Ora (signer ρ W)) → z.Ans)

/-- The answer of the table g at a point of the hash of key generation. -/
abbrev hk (x : Point (setting ρ W)) : x.Ans := g (.h x)
/-- The first party of l that fails, by its number. -/
def naming (l : List (Party (setting ρ W))) (fails : Party (setting ρ W) → Prop) : Option Why :=
  (l.find? fun j => decide (fails j)).map fun j => .party (number j)
/-- The same with no name. -/
def unnamed (l : List (Party (setting ρ W))) (fails : Party (setting ρ W) → Prop) : Option Why :=
  (l.find? fun j => decide (fails j)).map fun _ => .nobody
/-- The name over all parties, for the checks of Load, which name only a party below i. -/
def namingBelow (i : Party (setting ρ W)) (fails : Party (setting ρ W) → Prop) : Option Why :=
  ((parties _).find? fun j => decide (fails j)).map fun j => if j < i then .party (number j) else .nobody
variable (p : Description (setting ρ W))
/-- The name at reply 1: the first party with a wrong digest of an empty deal (V2). -/
def first (e : Party (setting ρ W) → FirstEntry) : Option Why := naming (parties _) fun j =>
  ∃ k ∈ above j, sent j k = [] ∧ (e j).deal j k ≠ some (hk g (.dealDigest (hk g (.description p)) j k []))
/-- The reason at reply 2: nobody if a signature fails (V3), then a name by the validity of the encapsulation keys, then by
the openings of the coins (V4). -/
def second (vw₁ : Dig) (e₁ : Party (setting ρ W) → FirstEntry) (e : Party (setting ρ W) → SecondEntry (setting ρ W) × W.identity.Sig) : Option Why :=
  unnamed (parties _) (fun j => ¬ W.identity.verify (p.keys j) (context "round")
      (hk g (.round vw₁ 2 (number j) (hk g (.entry (.two (e j).1))))).bytes (e j).2) <|>
    naming (parties _) (fun j => ¬ W.kem.valid (e j).1.ek) <|>
    naming (parties _) fun j => hk g (.coin (hk g (.description p)) j (e j).1.coin) ≠ (e₁ j).coin
section
variable (vw₂ : Dig) (e₃ : Party (setting ρ W) → ThirdEntry (setting ρ W)) (e : Party (setting ρ W) → Option Seed)
/-- The image of a piece, as its dealer's opening shows it, if its entries lie below q. -/
def imageOf (C : PieceSet (setting ρ W)) : Option (Vec 6 Fq) := do
  let j ← dealer C; let k := (dealtBy j).idxOf C
  Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (List.ofFn (hk g (.image vw₂ j (← e j))).2)[k]?))
/-- The name at reply 4 from public values: first by the heads that the openings give, then by images with entries out of
range (V7). -/
def fourth : Option Why :=
  naming (parties _) (fun j => ∃ op ∈ e j, (e₃ j).images.map (·.1) ≠ some (hk g (.image vw₂ j op)).1) <|>
    naming (parties _) fun j => ∃ C ∈ dealtBy j, imageOf g vw₂ e₃ e C = none
/-- The public values after reply 4. -/
def published (rho : Key) (sid : Dig) : Public (setting ρ W) :=
  ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (imageOf g vw₂ e₃ e C).getD 0⟩
end
/-- The reason at Load. A wrong identifier of the party's own key names nobody. Then come the identifiers of the pair
keys, the draws of the pieces and their images (V8), then the key check (V9), and else nobody. -/
def load (P : Public (setting ρ W)) (i : Party (setting ρ W)) (secret : List Key) : Why :=
  let seed (C : PieceSet (setting ρ W)) := secret.getD (ρ.n + (held i).idxOf C) 0
  let E (C : PieceSet (setting ρ W)) := Live.val g (piece (seed C) P.sid C)
  if Live.val g (keyId (hk g (.rootKey (secret.getD 0 0))).1 P.sid i i) ≠ some (P.ids i).1 then .nobody else
  (namingBelow i (fun j => j ≠ i ∧ (P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? ≠
      Live.val g (keyId (secret.getD (1 + (others i).idxOf j) 0) P.sid i j)) <|>
    namingBelow i (fun j => ∃ C ∈ held i, dealer C = some j ∧ E C = none) <|>
    namingBelow i fun j => ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ E C, Common.image (g (.a P.rho)) x.2 ≠ P.img C).getD
    (if ∀ S : SignerSet (setting ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off
      (shareOf (fun C => if C ∈ held i then ((E C).map (·.2)).getD 0 else 0) i S) then .nobody else .keyCheck)
/-- The reason at a reply with the right lengths. A changed own entry, or a reply for another round, names the
coordinator. At reply 3 all tags come before all deals (V6), and at reply 4 Load follows the checks on public values. -/
def round (i : Party (setting ρ W)) : Run (setting ρ W) → Reply (setting ρ W) → Why
  | .one _ _ mine, .one e => if e i ≠ mine then .coordinator else (first g p e).getD .nobody
  | .two _ _ vw₁ e₁ mine, .two e => if e i ≠ mine then .coordinator else (second g p vw₁ e₁ e).getD .nobody
  | .three run _ vw₁ vw₂ e₁ _ _ _ mine, .three e x => if e i ≠ mine then .coordinator else
    let ps (j : Party (setting ρ W)) : Dig := hk g
      (.pair (W.kem.dec (W.kem.gen (hk g (.draw run vw₁ .kem))).2 (x j).1) vw₂ (number j) (number i) (x j).1)
    (naming (below i) (fun j => (e j).tags[(above j).idxOf i]? ≠ some (hk g (.tag (ps j) (x j).2))) <|>
      naming (below i) fun j => (e₁ j).deal j i ≠
        some (hk g (.dealDigest (hk g (.description p)) j i (hide (x j).2 (hk g (.pad (ps j))))))).getD .nobody
  | .four _ rs vw₂ _ rho sid e₃ ps got mine, .four e => if e i ≠ mine then .coordinator else
    (fourth g vw₂ e₃ e).getD <| load g (published g vw₂ e₃ e rho sid) i <|
      hk g (.dealDraw rs .root) :: ((others i).map fun j => hk g (.pairKey (ps j))) ++
        (held i).map fun C => (dealer C).elim 0 fun j =>
          if j = i then hk g (.dealDraw rs (.seed C)) else (got j).getD ((sent j i).idxOf C) 0
  | _, _ => .coordinator
/-- The reason at Recover on data with the right lengths: nobody if Check or the mac fails, and else that of Load. -/
def recover (seed : Key) (i : Party (setting ρ W)) (r : RecoveryData (setting ρ W)) : Why :=
  ((Live.val g (check p r)).bind fun k => Live.val g (unbox seed k.gid (number i) (r.certifications i).1)).elim .nobody
    fun secret => load g r.publicValues i (keys secret)
/-- The reason at Sign: the first signer whose seed does not open its commitment (V15), or the coordinator if this is the
party itself, and refused if all seeds open. -/
def sign (gid : Dig) (i : Party (setting ρ W)) (c : Masked.Session ρ W) (sd : Fin ρ.n → Seed) : Why :=
  (((List.finRange ρ.n).filter (· ∈ c.S.1)).find? fun j => decide ((g (.s (.commit gid j (sd j)))).1 ≠ c.commits j)).elim .refused
    fun j => if j = i then .coordinator else .party (number (G := setting ρ W) j)
/-- The lengths of a reply to party i. -/
def Shaped (i : Party (setting ρ W)) : Reply (setting ρ W) → Prop
  | .one e => ∀ j, (e j).deals.length = (above j).length
  | .two _ => True
  | .three e x => (∀ j ∈ below i, (x j).2.length = (sent j i).length) ∧ ∀ j, (e j).tags.length = (above j).length ∧
      Listed j (e j).pairIds (e j).sessionKey ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length
  | .four e => ∀ j, (e j).isSome ↔ dealtBy j ≠ []
/-- At each table and state, for a party outside C, the reason at a reply to a run that has not ended is round, or
coordinator if the lengths are wrong. At Recover it is recover, or malformed if the lengths are wrong. At Sign on a
revealed state it is sign. -/
def Values : Prop := ∀ (ρ : Row) (W : World ρ.n) (g : (z : Ora (signer ρ W)) → z.Ans) (C : Finset (Fin ρ.n)) (s : Model.State ρ W),
  (∀ p ∈ s.description, ∀ m j a r, s.runs[m]? = some (j, some a) → j ∉ C → Live.val g (why C (.deliver m r) s) =
    some (if Shaped j r then round g p j a r else .coordinator)) ∧
  (∀ p ∈ s.description, ∀ j r, j ∉ C → Live.val g (why C (.recover j r) s) =
    some (if ∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j
      then recover g p (s.seed j) j r else .malformed)) ∧
  ∀ m k a hd sd v c, s.processes[m]? = some (k, a) → a.i ∉ C → (s.kept m).revealed hd = some (v, c) →
    Live.val g (why C (.request m (.sign hd sd)) s) = some (sign g k.gid a.i c sd)
end Rime.Reasons.Formulas
