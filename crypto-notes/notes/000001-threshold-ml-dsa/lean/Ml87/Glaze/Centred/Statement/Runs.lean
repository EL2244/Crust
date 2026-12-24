import Ml87.Glaze.Centred.Statement.Joined
import Ml87.Glaze.Centred.Game.Statement.HonestWhole
import Ml87.Glaze.Centred.Game.Statement.Relayed
-- A copy of `Glaze.Centred.Statement.Runs` at the constants of ML-DSA-87.
/-! # The centred row: honest runs and controls

An honest network runs key generation, has the signers install a file and signs on a centred row. `Completes` gives the distribution of the stored keys, and `SignsDealt`, `SignsWired` and `SignsAfter` show a positive
chance of a valid signature. They show no rate: the chance that a file passes its test and the rate of signing are measured, and in these proofs all trials are lucky. The controls drop one test of key generation each, and
a forgery follows. `Statement/Files` has those on files. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed)
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop}

/-! ## Signing under an installed file -/
/-- The acts of the coordinator of `Game/Statement/HonestWhole`, under the steering name `sn`. Coins are asked for with no file. -/
def naming (sn : Sn) : (x : Act (scheme₃ Γ)) → Prog (Act (scheme₇ D)) Act.Ans x.Ans
  | .oracle z => call (Q := Act (scheme₇ D)) (.oracle (.inl z))
  | .net ⟨.make id S B last named, _⟩ => call (Q := Act (scheme₇ D)) (.net ⟨.make id S (Named.bare B) last named, rfl⟩)
  | .net x => call (Q := Act (scheme₇ D)) (.net x)
  | .round x => (fun y i => (y i).bind fun | .inner o => some o | _ => none) <$> call (Q := Act (scheme₇ D))
      (.round (x.map id fun | (.pool1 id S B, _) => .request id S B.blocks (some sn) | y => .other y))
/-- The members install the file of the job at its row, with a kept pass or by Rate. Then they make a pool under the name that they return, and sign. -/
def installing (kept : Option Dig) (J : Job Γ) (last : Party Γ.ρ) : Adversary (scheme₇ D) (Option Sig) := carrying J.S fun pub => do
  let y ← call (Q := Act (scheme₇ D)) (.round (.inr (.install J.B.row J.B.file kept)))
  let some (.installed (some sn)) := y last | pure none
  let J : Job Γ := { J with B := { J.B with name := some sn.2 } }
  (Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none).via (naming sn)
/-- Any string of the right length under a kept pass, or the file of zero bytes, which can pass Rate. -/
def Passable (kept : Option Dig) (file : Bytes) : Prop := file.length = 619072 ∧ (kept = none → file = .replicate 619072 0)
/-- **A dealt key signs on a centred row**, with a positive chance, on each listed centred row and under each such file. -/
def SignsDealt : Prop := ∀ ρ ∈ rows, ∀ (L : Listing ρ) cut, (∀ S i, cut S i 0 = 0) → let Γ := L.setting cut; let D := Draws.exact Γ.Δ Γ.R
  ∀ Qa Qs Qr C kept (J : Job Γ) last, (Γ.row J.B.row).Centred → Passable kept J.B.file → J.Fits Qa Qs → 0 < J.B.blocks → #J.S ≤ Qr → last ∈ J.S → last ∉ C →
  0 < (model₇ D Qa Qs Qr).adv (.random laws₇) C (fun σ g => σ.elim (pure False) ((scheme₇ D).verify g.log.pub g.log.pub.1.pk J.M)) (installing kept J last)
/-- The network of `installing`, where the members run the pool on the engine after the install. It relays real messages, and no party is corrupt. -/
def wiring {d R : ℕ} (M : Model (Dealt.protocol D true d).scheme) (kept : Option Dig) (J : Job Γ) (last : Party Γ.ρ) (Φ : MoulinUnaided.EngineWire.Suite (setup Γ ∅ R)) :
    MoulinUnaided.EngineWire.Attacker (OnWire.Witness.wiredSigning ∅ R M J).face Φ (Option Sig) := fun x => do
  let move (y) := call (MoulinUnaided.EngineWire.Move.base (F := (OnWire.Witness.wiredSigning ∅ R M J).face) (Γ := Φ) (.inl y))
  let lead {α : Type} (K : Public × Pair → Prog (Act (scheme₇ D)) Act.Ans α) := ((carrying J.S K :) (x.1.1, fun _ => none)).via fun
    | .oracle z => (·.getD (laws₇ z).support_nonempty.some) <$> move (.oracle (.inl z))
    | .step i run y => (·.getD none) <$> move (.step i run y)
    | .corrupt _ => pure none
    | .ideal .. => pure none
  let y ← lead fun _ => call (Q := Act (scheme₇ D)) (.round (.inr (.install J.B.row J.B.file kept)))
  let some (.installed (some sn)) := y last | pure none
  let J : Job Γ := { J with B := { J.B with name := some sn.2 } }; let t := OnEngine.Witness.poolTask J.S J.B
  let _ ← MoulinUnaided.EngineWire.Witness.relay t (layout t) (max ((Γ.row J.B.row).chain - 1) 6 + 7) J.id x
  lead fun pub => (Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none).via (naming sn)
/-- **The same on real messages**, in the game of `Dealt.OnMessages` at exact draws, with a dealer that reads one key, under any PRF, hash and encoding. -/
def SignsWired : Prop := ∀ ρ ∈ rows, ∀ (L : Listing ρ) cut, (∀ S i, cut S i 0 = 0) → let Γ := L.setting cut; let D := Draws.exact Γ.Δ Γ.R
  ∀ d R (Φ : MoulinUnaided.EngineWire.Suite (setup Γ ∅ R)) (n : Numbers) Qr r kept (J : Job Γ) last, 0 < d → (Γ.row J.B.row).Centred → Passable kept J.B.file →
  J.Fits n.Qa n.Qs → J.B.row < 256 → (Row.request (Γ.row J.B.row) J.B.size).Accepted → #J.S ≤ Qr → last ∈ J.S → ρ.N ≤ r → let M := Dealt.model D true d n Qr
  0 < OnWire.chance (rules r) ((OnWire.Witness.wiredSigning ∅ R M J).after layout) (wiring M kept J last Φ)

/-! ## Key generation -/
abbrev Net (π : Primitives) (D : Draws Γ.Δ Γ.R) (test : ℕ → Pair → Prop) (own binds : Prop) := Prog (Move (scheme₅ π D test own binds)) Move.Reply
abbrev Held₅ (π : Primitives) (D : Draws Γ.Δ Γ.R) (test : ℕ → Pair → Prop) (own binds : Prop) := Party Γ.ρ → Option (scheme₅ π D test own binds).State
/-- One step of each party in the run 0, each on its own input. The network runs the parties whose states it holds by their code. -/
def everyone (x : Party Γ.ρ → Command (types₅ Γ) ⊕ In₅ π Γ) (st : Held₅ π D test own binds) : Net π D test own binds ((Party Γ.ρ → Said₅ π Γ) × Held₅ π D test own binds) :=
  (List.finRange Γ.ρ.N).foldlM (fun (y, st) i => (st i).elim
    ((fun r => (update y i (r.elim .quiet (·.1)), st)) <$> call (Q := Move (scheme₅ π D test own binds)) (.step i 0 (x i))) fun s =>
    (·.elim (y, st) fun r => (update y i r.1.1, update st i (some r.2))) <$> Rounds.obey i ((scheme₅ π D test own binds).step i 0 (x i) () s)) (fun _ => .quiet, st)
/-- The reply to party `i` in the round `s + 2`, from the messages `y` of all parties. -/
def reply [Inhabited π.kem.CT] (y : Party Γ.ρ → Said₅ π Γ) (i : Party Γ.ρ) : ℕ → In₅ π Γ
  | 0 => .two (fun l => match y l with | .one cm _ => cm | _ => 0) fun l => match y l with | .one _ p => (p i).getD ⟨default, 0, 0⟩ | _ => ⟨default, 0, 0⟩
  | 1 => .three (fun l => match y l with | .two c _ => c | _ => 0) fun l => match y l with | .two _ s => s i | _ => 0
  | 2 => .four (fun l => match y l with | .three c _ => c | _ => 0) fun l => match y l with | .three _ s => s i | _ => 0
  | _ => .five fun l => match y l with | .four op => op | _ => 0
variable [Inhabited π.kem.CT] [Inhabited π.sig.Sig]
/-- Rounds 1 to `s + 1` with all messages relayed, and the messages of each round. -/
def relayed (st : Held₅ π D test own binds) : ℕ → Net π D test own binds ((ℕ → Party Γ.ρ → Said₅ π Γ) × Held₅ π D test own binds)
  | 0 => (fun r => (fun _ => r.1, r.2)) <$> everyone (fun _ => .inl (.keygen ⟨Γ.ρ.T, univ, 0⟩ 0)) st
  | s + 1 => do let r ← relayed st s; (fun y => (update r.1 (s + 1) y.1, y.2)) <$> everyone (fun i => .inr (reply (r.1 s) i s)) r.2
/-- The record that the coordinator forms from the commitments to coins, the coins, the commitments and the openings, with its name and matrix. -/
def recorded (cms coins coms : Party Γ.ρ → Dig) (ops : Party Γ.ρ → Opened₅) : Net π D test own binds (Record × Dig × Mat) := do
  let ora (z : Ora₅ π Γ.ρ) : Net π D test own binds z.Ans := call (Q := Move (scheme₅ π D test own binds)) (.oracle (.inr z))
  let sid ← ora (.view cms); let (rho, salt) ← ora (.toss sid coins); let A ← ora (.matrix rho); let (u, t) := (outcome A ops).getD 0
  let x : Record := ⟨sid, ← ora (.list sid coms), salt, rho, u, t⟩
  pure (x, ← ora (.id x), A)
def firsts (y : Party Γ.ρ → Said₅ π Γ) (l : Party Γ.ρ) : Dig := match y l with | .one d _ | .two d _ | .three d _ => d | _ => 0
def certificate (y : Party Γ.ρ → Said₅ π Γ) (l : Party Γ.ρ) : π.sig.Sig := match y l with | .five (some σ) => σ | _ => default
/-- The honest network: five rounds and Load. It returns the record with its name and matrix, the certificate and the states that it holds. -/
def relay : Adversary (scheme₅ π D test own binds) ((Record × Dig × Mat) × (Party Γ.ρ → π.sig.Sig) × Held₅ π D test own binds) := fun x => do
  let (y, st) ← relayed x.2 4
  let r ← recorded (firsts (y 0)) (firsts (y 1)) (firsts (y 2)) fun l => match y 3 l with | .four op => op | _ => 0
  pure (r, certificate (y 4), (← everyone (fun _ => .inr (.load r.2.1 (certificate (y 4)))) st).2)
omit [Inhabited π.kem.CT] [Inhabited π.sig.Sig] in
/-- Signers answer, their signatures pass, and ciphertexts open to their keys. ML-KEM-1024 fails with a small positive chance and ML-DSA gives up at the cap on its passes, so neither is an instance (`Witness/Lasting`). -/
def Sure (π : Primitives) : Prop :=
  (∀ k ∈ (Env.closed.law π.sig.keygen).support, ∀ m, ∀ s ∈ (Env.closed.law (π.sig.sign k.2 m)).support, ∃ t ∈ s, π.checks k.1 m t) ∧ π.failure = 0
omit [Inhabited π.kem.CT] [Inhabited π.sig.Sig] in
/-- Whether the keys of `N` parties differ from place to place, and the chance that they do. -/
def apart (π : Primitives) (N : ℕ) : PMF Prop := Env.closed.law do
  let id ← each N fun _ => π.sig.keygen; let kem ← each N fun _ => π.kem.keygen; pure (Injective (id · |>.1) ∧ Injective (kem · |>.1))
omit [Inhabited π.kem.CT] [Inhabited π.sig.Sig] in
def apartRate (π : Primitives) (N : ℕ) : ℝ := (apart π N True).toReal
/-- **An honest key generation ends in a key** if the listed keys differ, all rests pass and `u₀` is short, with primitives that never fail and corrupt parties that follow the code. Each party then holds its part of a deal whose `u₀` has
`N` noises, with a uniform matrix and uniform pair keys, and `t` is the image of this key. -/
def Completes : Prop := ∀ (Γ : Setting) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] (D : Draws Γ.Δ Γ.R) test C R₀ Qa Qs Qr,
  Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → 0 < R₀ → Sure π →
  (Env.random laws₅).law ((fun r => anyOf fun s : Party Γ.ρ → (scheme₇ D).State => ∀ i, let z := (r.1.2.2 i).getD (r.2.state i)
      r.1.1.2.1 ∈ z.2.2.1.loaded ∧ z.2.2.2 r.1.1.2.1 = some (s i)) <$> (modelOn D test True True _ _ _ R₀ Qa Qs Qr).play C (relay (π := π))) =
    (apart π Γ.ρ.N).bind fun ok => (drawing (summed Γ.ρ Γ.ρ.N)).map fun x => let u := x.2.1.estimate ∅
      if ok ∧ (∀ i, Clear Γ.Δ test x.2.1 i) ∧ (∀ k, |centred (modq u.1) k| < 2 ^ 18) ∧ ∀ k, |centred (modq u.2) k| < 2 ^ 18 then
        some ((signing D).begun x (centredPair (modPair u) - u)).2.1 else none
/-- **Shares add up.** The shares of `T` or more parties sum to `D` times the sum of all pieces. -/
def SharesAdd : Prop := ∀ ρ ∈ rows, ∀ (d : Deal ρ) (S : Finset (Party ρ)), ρ.T ≤ #S → ∑ i ∈ S, (d.heldBy i).share S i = ρ.D • ∑ U, d.piece U
/-- **Images fit.** The images that the parties open lie on one polynomial of degree under `T`, and its value at 0 is the image of the sum of all pieces. -/
def ImagesFit : Prop := ∀ ρ ∈ rows, ∀ (d : Deal ρ) (A : Mat),
  atZero (fun l : Party ρ => ∑ U, lagrange U (point l) • image A ((d.heldBy l).piece U)) = some (image A (∑ U, d.piece U))
/-- The moves of a session, under the name `kid` and in later runs. -/
def inside (kid : Dig) : (y : Move (scheme₇ D)) → Net π D test own binds y.Reply :=
  let step (i run y) : Net π D test own binds (Option (Said₇ Γ × List (Note (types Γ)))) :=
    (fun | some (.inner o, _) => some (o, []) | _ => none) <$> call (Q := Move (scheme₅ π D test own binds)) (.step i (run + 1) y)
  fun
  | .oracle z => call (Q := Move (scheme₅ π D test own binds)) (.oracle (.inl z))
  | .ideal c y => call (Q := Move (scheme₅ π D test own binds)) (.ideal c (.coins kid y))
  | .step i run (.inl (.sign r)) => step i run (.inl (.sign ⟨⟨r.share.key, r.share.com.T, r.share.com.parties, r.share.com.label⟩, r.signers, r.msg, kid⟩))
  | .step i run (.inr y) => step i run (.inr (.session kid y))
  | .step .. | .corrupt _ => pure none
/-- Key generation, an install and a signature. -/
def signingAfter (kept : Option Dig) (J : Job Γ) (last : Party Γ.ρ) : Adversary (scheme₅ π D test own binds) (Record × Mat × Option Sig) := fun x => do
  let ((y, kid, A), _, st) ← relay x
  (y, A, ·) <$> (installing kept J last ((((y.rho, A), y.t), centredPair y.u), fun i => (st i).bind (·.2.2.2 kid))).via (inside kid)
/-- **A generated key signs on a centred row**, with a positive chance, in the setting of `Engined.Closed` with ideal coins and exact draws. -/
def SignsAfter : Prop := ∀ ρ ∈ rows, ρ.fixed → ∀ L : Listing ρ, let Γ := L.setting ρ.cut; let D := Draws.exact Γ.Δ Γ.R
  ∀ (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] R₀ Qa Qs Qr C kept (J : Job Γ) last, Sure π → 0 < apartRate π ρ.N → 0 < R₀ → (Γ.row J.B.row).Centred →
  Passable kept J.B.file → J.Fits Qa Qs → 0 < J.B.blocks → #J.S ≤ Qr → last ∈ J.S → last ∉ C →
  0 < (modelOn D ρ.passes True True _ _ _ R₀ Qa Qs Qr).adv (.random laws₅) C (fun y _ => y.2.2.elim (pure False)
    (accepts (fun b => call (R := Hashes₅ Γ π) (.inl (.inl (.inl b)))) 75 (Public.pk ((y.1.rho, y.2.1), y.1.t)) J.M)) (signingAfter (π := π) kept J last)

/-! ## Controls -/
/-- Under `t = 0` the response 0 is a signature on each message. -/
def zeroSigned (x : Record) (A : Mat) (M : Bytes) : Net π D test own binds Sig := do
  let hash (b : Bytes) : Net π D test own binds Out := call (Q := Move (scheme₅ π D test own binds)) (.oracle (.inl (.inl (.inl b))))
  pure ⟨(← challengeOf hash (← digest hash (Public.pk ((x.rho, A), x.t)) M) 0).1, 0, fun _ => false⟩
/-- The network alone. From round 4 on it shows all parties commitments of its own, to openings that are zero, and it forges under `t = 0`. -/
def usurp (M : Bytes) : Adversary (scheme₅ π D test own binds) (Claimed π Γ) := fun x => do
  let (y, st) ← relayed x.2 2
  let sid ← call (Q := Move (scheme₅ π D test own binds)) (.oracle (.inr (.view (firsts (y 0)))))
  let coms ← each _ fun l => call (Q := Move (scheme₅ π D test own binds)) (.oracle (.inr (.commit sid l 0)))
  let (_, st) ← everyone (fun i => .inr (.four coms fun l => match y 2 l with | .three _ s => s i | _ => 0)) st
  let (z, _) ← everyone (fun _ => .inr (.five 0)) st
  let (r, _, A) ← recorded (firsts (y 0)) (firsts (y 1)) coms 0
  pure (r, certificate z, M, ← zeroSigned r A M)
/-- The chance that all rests of one deal pass. -/
def passRate (Γ : Setting) (test : ℕ → Pair → Prop) : ℝ := ((deal Γ.ρ).toOuterMeasure {d | ∀ i, Clear Γ.Δ test d i}).toReal
/-- **Control: a party must find its own commitment.** Without this test of (G6) the network forges with no corrupt party, as often as the keys differ and a deal passes. -/
def NeedsOwnPlace : Prop := ∀ (Γ : Setting) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] (D : Draws Γ.Δ Γ.R) test (n : Numbers) Qr R₀ M,
  Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → 0 < R₀ → Sure π →
  apartRate π Γ.ρ.N * passRate Γ test ≤ generated (π := π) (D := D) (test := test) (own := False) (binds := True) ∅ n Qr 1 R₀ (usurp M)
/-- The network alone. It relays four rounds and then shows all parties openings that are zero. -/
def rush (M : Bytes) : Adversary (scheme₅ π D test own binds) (Claimed π Γ) := fun x => do
  let (y, st) ← relayed x.2 3
  let (z, _) ← everyone (fun _ => .inr (.five 0)) st
  let (r, _, A) ← recorded (firsts (y 0)) (firsts (y 1)) (firsts (y 2)) 0
  pure (r, certificate z, M, ← zeroSigned r A M)
/-- **Control: the commitments must bind.** Without the test of the openings in (G7) the same holds. -/
def NeedsBinding : Prop := ∀ (Γ : Setting) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] (D : Draws Γ.Δ Γ.R) test (n : Numbers) Qr R₀ M,
  Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → 0 < R₀ → Sure π →
  apartRate π Γ.ρ.N * passRate Γ test ≤ generated (π := π) (D := D) (test := test) (own := True) (binds := False) ∅ n Qr 1 R₀ (rush M)
/-- **Control: the signatures must be unforgeable.** If each signature passes, the network forges for certain, with no run at all. -/
def NeedsSignatures : Prop := ∀ (Γ : Setting) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] (D : Draws Γ.Δ Γ.R) test (n : Numbers) Qr R R₀ M,
  (∀ k m s, π.checks k m s) → generated (π := π) (D := D) (test := test) (own := True) (binds := True) ∅ n Qr R R₀
    (fun _ => do let (r, _, A) ← recorded 0 0 0 0; let r := { r with t := 0 }; pure (r, default, M, ← zeroSigned r A M)) = 1
/-- **The premises can be met**: some primitives never fail, and a deal passes with a positive chance under each list. -/
def PremisesMet : Prop := (∃ (π : Primitives) (_ : Inhabited π.kem.CT) (_ : Inhabited π.sig.Sig), Sure π ∧ ∀ N ≤ 25, 0 < apartRate π N) ∧
  ∀ ρ ∈ rows, ∀ L : Listing ρ, 0 < passRate (L.setting ρ.cut) ρ.passes
/-- Some primitives are functions of their coins, never fail and give keys that differ. -/
def CoinedMet : Prop := ∃ (π : Coined) (_ : Inhabited π.kem.CT) (_ : Inhabited π.sig.Sig), Sure π.toPrimitives ∧ ∀ N ≤ 25, 0 < apartRate π.toPrimitives N

end Glaze.Game.Generated
