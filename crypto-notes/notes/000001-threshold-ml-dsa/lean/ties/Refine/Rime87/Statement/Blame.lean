import Refine.Rime87.Statement.Bytes
/-! # Why a step refuses

The model's steps give nothing at a failed check. The code also says why. These functions give that reason from the
checks, in the order in which the code runs them. The reason of Load, at round 4 and at Recover, depends on the party's secrets.
In key generation a party is named only for a false entry under its signature (V4). -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
open Classical Common Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-- The reasons: bytes that do not decode, an own message that the coordinator changed or a reply of key generation that does not decode or a value that the coordinator had to test before
it relayed it, a party's value that fails a check, a failure that names nobody, a request that does not fit the state or finds no attempt with a pick, and a
share that fails the key check. -/
inductive Why | malformed | coordinator | party (j : ℕ) | nobody | refused | keyCheck
/-- The first party of the list that fails, by its number. -/
def naming (l : List (Party (G φ κ))) (fails : Party (G φ κ) → Prop) : Option Why :=
  (l.find? fun j => decide (fails j)).map fun j => .party (number j)
/-- A failure that names nobody, since the values are unsigned or the check reads secrets that no other party can test. -/
def unnamed (l : List (Party (G φ κ))) (fails : Party (G φ κ) → Prop) : Option Why :=
  (l.find? fun j => decide (fails j)).map fun _ => .nobody
variable (O : Oracles φ κ) (p : Description (G φ κ))
def pid : Dig := hk O (.description p)

/-! ## The checks on entries that need no secret -/
def firstBlame (e : Party (G φ κ) → FirstEntry) : Option Why := unnamed (parties _) fun j =>
  ∃ k ∈ above j, sent j k = [] ∧ (e j).deal j k ≠ some (hk O (.dealDigest (pid O p) j k []))
def secondBlame (vw₁ : Dig) (e₁ : Party (G φ κ) → FirstEntry) (e : Party (G φ κ) → SecondEntry (G φ κ) × B 4627) : Option Why :=
  unnamed (parties _) (fun j => ¬ φ.verify (p.keys j) (context "round")
      (hk O (.round vw₁ 2 (number j) (hk O (.entry (.two (e j).1))))).bytes (e j).2) <|>
    naming (parties _) (fun j => ¬ φ.valid (e j).1.ek) <|>
    naming (parties _) fun j => hk O (.coin (pid O p) j (e j).1.coin) ≠ (e₁ j).coin
variable (vw₂ : Dig) (e₃ : Party (G φ κ) → ThirdEntry (G φ κ)) (e : Party (G φ κ) → Option Seed)
/-- The image of a piece, as its dealer's opening shows it, if its values lie below q. -/
def imageOf (C : PieceSet (G φ κ)) : Option (Vec 8 Fq) := do
  let j ← dealer C; let k := (dealtBy j).idxOf C
  Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (List.ofFn (hk O (.image vw₂ j (← e j))).2)[k]?))
def fourthBlame : Option Why :=
  unnamed (parties _) (fun j => ∃ op ∈ e j, (e₃ j).images.map (·.1) ≠ some (hk O (.image vw₂ j op)).1) <|>
    unnamed (parties _) fun j => ∃ C ∈ dealtBy j, imageOf O vw₂ e₃ e C = none
/-- The public values of a key. -/
def published (rho : Key) (sid : Dig) : Public (G φ κ) :=
  ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (imageOf O vw₂ e₃ e C).getD 0⟩

/-! ## Load and the rounds of a party -/
def loadBlame (P : Public (G φ κ)) (i : Party (G φ κ)) (secret : List Key) : Why :=
  let seed (C : PieceSet (G φ κ)) := secret.getD (ρ.n + (held i).idxOf C) 0
  let E (C : PieceSet (G φ κ)) := run O () (piece (seed C) P.sid C)
  if run O () (keyId (hk O (.rootKey (secret.getD 0 0))).1 P.sid i i) ≠ some (P.ids i).1 then .nobody else
  (unnamed (parties _) (fun j => j ≠ i ∧ (P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? ≠
      run O () (keyId (secret.getD (1 + (others i).idxOf j) 0) P.sid i j)) <|>
    unnamed (parties _) (fun j => ∃ C ∈ held i, dealer C = some j ∧ E C = none) <|>
    unnamed (parties _) fun j => ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ E C, image (O.matrix P.rho) x.2 ≠ P.img C).getD
    (if ∀ S : SignerSet (G φ κ), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off
      (shareOf (fun C => if C ∈ held i then ((E C).map (·.2)).getD 0 else 0) i S) then .nobody else .keyCheck)
/-- Why party i refuses a reply that decodes. -/
def roundBlame (i : Party (G φ κ)) : Run (G φ κ) → Reply (G φ κ) → Why
  | .one _ _ mine, .one e => if e i ≠ mine then .coordinator else (firstBlame O p e).getD .nobody
  | .two _ _ vw₁ e₁ mine, .two e => if e i ≠ mine then .coordinator else (secondBlame O p vw₁ e₁ e).getD .nobody
  | .three run _ vw₁ vw₂ e₁ _ _ _ mine, .three e x => if e i ≠ mine then .coordinator else
    let ps (j : Party (G φ κ)) : Dig := hk O
      (.pair (φ.dec (hk O (.draw run vw₁ .kem)) (x j).1) vw₂ (number j) (number i) (x j).1)
    (unnamed (below i) (fun j => (e j).tags[(above j).idxOf i]? ≠ some (hk O (.tag (ps j) (x j).2))) <|>
      unnamed (below i) fun j => (e₁ j).deal j i ≠
        some (hk O (.dealDigest (pid O p) j i (hide (x j).2 (hk O (.pad (ps j))))))).getD .nobody
  | .four _ rs vw₂ _ rho sid e₃ ps got mine, .four e => if e i ≠ mine then .coordinator else
    (fourthBlame O vw₂ e₃ e).getD <| loadBlame O (published O vw₂ e₃ e rho sid) i <|
      hk O (.dealDraw rs .root) :: ((others i).map fun j => hk O (.pairKey (ps j))) ++
        (held i).map fun C => (dealer C).elim 0 fun j =>
          if j = i then hk O (.dealDraw rs (.seed C)) else (got j).getD ((sent j i).idxOf C) 0
  | _, _ => .coordinator
/-- Why Recover refuses recovery data that decode. -/
def recoverBlame (seed : Key) (i : Party (G φ κ)) (r : RecoveryData (G φ κ)) : Why :=
  ((run O () (check p r)).bind fun g => run O () (unbox seed g.gid (number i) (r.certifications i).1)).elim .nobody
    fun secret => loadBlame O r.publicValues i (keys secret)
/-- Why Sign refuses a request that decodes and names its handle: a seed that does not open, which the coordinator tests first, or else
the lack of any attempt with a pick. -/
def signBlame (gid : Dig) (c : Masked.Session ρ (φ.world87 κ)) (sd : Fin ρ.n → Seed) : Why :=
  ((listOf c.S.1).find? fun j => decide ((hs O (.commit gid j (sd j))).1 ≠ c.commits j)).elim .refused
    fun _ => .coordinator
end Rime.Mldsa87.MaskedForm.Tie
