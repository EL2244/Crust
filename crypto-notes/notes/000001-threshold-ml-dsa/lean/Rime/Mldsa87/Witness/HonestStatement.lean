import Rime.Mldsa87.Witness.GameControlsStatement
/-! # Rime at ML-DSA-87: honest runs, on each table of the oracles

The claims run the game's own steps for honest parties in turn, at each table of the typed oracles and on each draw,
at all rows. Ceremony takes primitives that work. Key generation stops if a piece or a share fails its check, and
otherwise all parties certify one view and recover one group. In Meeting a session stops if a nonce is void or Steer
has no pick, and otherwise each signer answers. If all flag an attempt, the masks cancel and the pick is released. The
claims do not bound the chance of a stop or of a flag, and do not show that Combine finds hints or that Verify passes. -/
open Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α : Type}
/-- A run stops with true at a draw or key check that fails or if no attempt has a pick, and with false at any other
failure. -/
abbrev Run (ρ : Row) (W : World ρ.n) := ExceptT Bool (X (signer ρ W))
/-- It runs p, and stops with the given bit if p fails. -/
def must (stop : Bool) (p : Y (signer ρ W) α) : Run ρ W α := do (← ExceptT.lift p.run).elim (throw stop) pure
/-- It stops with false if the value is missing. -/
def known (o : Option α) : Run ρ W α := o.elim (throw false) pure
/-- The primitives never fail: the signer always returns a signature that verifies, generated keys of the KEM are valid,
and it decapsulates its own ciphertexts. -/
structure Kind (W : World ρ.n) : Prop where
  (signs : ∀ y c m rnd, (W.identity.sign (W.identity.gen y).2 c m rnd).isSome) (sound : Sound W) (valid : ∀ d, W.kem.valid (W.kem.gen d).1)
  (opens : Live.Sound W)

/-- The pieces that the dealers draw, if each draw succeeds and each share passes the key check for each signer set. -/
def drawn (rs : Fin ρ.n → Dig) (sid : Dig) : Y (signer ρ W) (PieceSet (setting ρ W) → Pair) := do
  let E ← (pieceSets _).mapM fun C => do piece (← H (.dealDraw (rs (← need (dealer C))) (.seed C))) sid C
  let E (C : PieceSet (setting ρ W)) : Pair := (E[(pieceSets _).idxOf C]?.map (·.2)).getD 0
  test (∀ i (S : SignerSet (setting ρ W)), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf E i S)); pure E
/-- The value rs from which a run derives its coin, root, seeds and opening. -/
def role : Mldsa87.Run (setting ρ W) → Dig | .one _ rs _ | .two _ rs .. | .three _ rs .. | .four _ rs .. => rs
/-- The pieces, and the group and share that each party recovers. -/
structure Made (ρ : Row) (W : World ρ.n) where (E : PieceSet (setting ρ W) → Pair) (got : Fin ρ.n → Group (setting ρ W) × Held (setting ρ W))
variable (x : Tests) (p : Description (setting ρ W)) (seed : Fin ρ.n → Key)
/-- Each party runs its next step on its reply. -/
def turn (a : Fin ρ.n → Option (Mldsa87.Run (setting ρ W))) (r : Fin ρ.n → Reply (setting ρ W)) :
    Run ρ W (Fin ρ.n → Model.Message ρ W × Option (Mldsa87.Run (setting ρ W))) :=
  each ρ.n fun i => do must false (Model.round x p (seed i) i (← known (a i)) (r i))
/-- A key generation in which all parties run honest code and the coordinator forwards each message, through Recover. -/
def ceremony : Run ρ W (Made ρ W) := do
  let o₁ ← each ρ.n fun i => must false (round1 p (seed i) i)
  let e₁ ← each ρ.n fun i => known (match (o₁ i).1 with | .one e => some e | _ => none)
  let o₂ ← turn x p seed (fun i => (o₁ i).2) fun _ => .one e₁
  let e₂ ← each ρ.n fun i => known (match (o₂ i).1 with | .two e => some e | _ => none)
  let vw₁ ← must false (do view (← H (.description p)) 1 fun j => .one (e₁ j))
  let E ← must true (do drawn (fun i => role (o₁ i).2) (← H (.rho vw₁ fun j => (e₂ j).1.coin)).2)
  let o₃ ← turn x p seed (fun i => (o₂ i).2) fun _ => .two e₂
  let e₃ ← each ρ.n fun i => known (match (o₃ i).1 with | .three e l => some (e, l) | _ => none)
  let o₄ ← turn x p seed (fun i => (o₃ i).2) fun i => .three (fun j => (e₃ j).1) fun j =>
    (e₃ j).2[(above (G := setting ρ W) j).idxOf i]?.getD ((W.kem.enc (e₂ j).1.ek 0).1, [])
  let e₄ ← each ρ.n fun i => known (match (o₄ i).1 with | .four e => some e | _ => none)
  let o₅ ← turn x p seed (fun i => (o₄ i).2) fun _ => .four e₄
  let e₅ ← each ρ.n fun i => known (match (o₅ i).1 with | .certification vw pub s => some ((vw, pub), s) | _ => none)
  must false (test (∀ i, (e₅ i).1 = (e₅ W.h).1))
  let r : RecoveryData (setting ρ W) := ⟨(e₅ W.h).1.1, (e₅ W.h).1.2, fun i => (e₅ i).2⟩
  pure ⟨E, ← each ρ.n fun i => must false (recover p (seed i) i r)⟩
/-- The images are those of the pieces, each party has its number and the pieces that it holds, and pair keys agree. -/
def Agreed (g : Group (setting ρ W)) (E : PieceSet (setting ρ W) → Pair) (a : Fin ρ.n → Held (setting ρ W)) : Prop :=
  (∀ C, g.img C = image g.A (E C)) ∧ ∀ i, (a i).i = i ∧ (∀ C, i ∉ C.1 → (a i).E C = E C) ∧ ∀ j ≠ i, (a i).pairKeys j = (a j).pairKeys i
/-- On each table of the typed oracles, with no checks on zero outputs, primitives that never fail and a description that
lists the parties' own keys, the run ends with one group and agreed shares, or it stops with true in a world whose
pieces can fail their checks. -/
def Ceremony : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Kind W → ∀ (τ : (z : Ora (signer ρ W)) → z.Ans) e p seed,
  (∀ i, p.keys i = (W.identity.gen (τ (.h (.identity (seed i))))).1) → ∀ o ∈ (fixed τ (ceremony ⟨false, e⟩ p seed).run).support,
  (o = .error true ∧ ¬ Controls.Passes W) ∨ ∃ m g, o = .ok m ∧ (∀ i, (m.got i).1 = g) ∧ g.A = τ (.a g.rho) ∧ Agreed g m.E fun i => (m.got i).2

/-- The values of the signers, the picks of Steer on the true sums, the responses and the records. -/
structure Signed (ρ : Row) (W : World ρ.n) where
  (v : Fin ρ.n → Masked.Values ρ) (pick : Fin ρ.K → Option Pick) (z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq))
  (log : List (Fin ρ.n × Note (setting ρ W)))
section
variable (g : Group (setting ρ W)) (a : Fin ρ.n → Held (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes) (salt : Fin ρ.n → Key)
/-- A step of the party i on its share. -/
def member (i : Fin ρ.n) (q : Masked.Z ρ W α) : Run ρ W α := ExceptT.lift (q.via ((a i).answer (T := signer ρ W)))
/-- A reply, the kept states and the records of a step. -/
abbrev Back (ρ : Row) (W : World ρ.n) (β : Type) := Option β × Store ρ W × List (Note (setting ρ W))
/-- An honest session. All parties get each request, and after Offer the run tests the replies of the signers alone. -/
def meeting : Run ρ W (Signed ρ W) := do
  let o₁ ← each ρ.n fun i => member a i (session g (a i).toShare .offer ⟨fun _ => false, fun _ => none, fun _ => none⟩)
  let hd ← each ρ.n fun i => known (o₁ i).1
  let v ← each ρ.n fun i => member a i (Masked.values g (a i).toShare (hd i) (salt i))
  must true (test (∀ i ∈ S.1, ∀ k, ((v i).nonce k).isSome))
  let o₂ ← each ρ.n fun i => member (α := Back ρ W (Dig × Masked.Wraps ρ × Dig)) a i
    (session g (a i).toShare (.commit (hd i) (salt i)) (o₁ i).2.1)
  must false (test (∀ i ∈ S.1, (o₂ i).1.isSome))
  let c (i : Fin ρ.n) : Dig × Masked.Wraps ρ × Dig := (o₂ i).1.getD 0
  let o₃ ← each ρ.n fun i => member (α := Back ρ W Seed) a i
    (session g (a i).toShare (.reveal (hd i) S (fun j => (c j).1) (∑ j ∈ S.1, (c j).2.1) ctx msg) (o₂ i).2.1)
  must false (test (∀ i ∈ S.1, (o₃ i).1.isSome))
  let f (y : Bytes) : X (signer ρ W) Out := call (Ora.f y)
  let mu ← ExceptT.lift (digest f g.pk (format ctx msg))
  let pick ← ExceptT.lift (each ρ.K fun k => steer f g.A g.key ρ.hidden mu
    (openSum ρ.t (∑ i ∈ S.1, (cellOf (image g.A (((v i).nonce k).getD 0))).wrap)))
  must true (test (∃ k, (pick k).isSome))
  let o₄ ← each ρ.n fun i => member (α := Back ρ W (Fin ρ.K → Option (Vec 7 Fq))) a i
    (session g (a i).toShare (.sign (hd i) fun j => (o₃ j).1.getD 0) (o₃ i).2.1)
  must false (test (∀ i ∈ S.1, (o₄ i).1.isSome))
  pure ⟨v, pick, fun i => (o₄ i).1.getD fun _ => none,
    (List.finRange ρ.n).flatMap fun i => ((o₃ i).2.2 ++ (o₄ i).2.2).map (i, ·)⟩
end
/-- All signers answer the attempt k. -/
def Flagged (S : SignerSet (setting ρ W)) (m : Signed ρ W) (k : Fin ρ.K) : Prop := ∀ i ∈ S.1, (m.z i k).isSome
/-- On each table, from agreed shares and with a context of under 256 bytes, a session stops with true (a nonce draw
fails, or no attempt has a pick) or is answered. If all signers answer an attempt, its pick is released and the
responses sum to y + c s₁, so the masks cancel. Here y sums the first parts of the signers' nonces, and s₁ those of
all pieces. -/
def Meeting : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) g E a S ctx msg salt, Agreed g E a →
  List.length ctx < 256 → ∀ o ∈ (fixed τ (meeting g a S ctx msg salt).run).support, o = .error true ∨ ∃ m, o = .ok m ∧
    ∀ k, Flagged S m k → ∃ y ∈ m.pick k, Released m.log y.point ∧ ∑ i ∈ S.1, (m.z i k).getD 0 =
      modq (∑ i ∈ S.1, (((m.v i).nonce k).getD 0).1) + scale y.c (modq (∑ C, (E C).1))
/-- At each row of liveRows, some world and table meet the premises, and each signer set has a session with an attempt
that all answer. -/
def Met : Prop := ∀ ρ ∈ liveRows, ∃ (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans), Kind W ∧ (∀ z, τ z ∈ z.law.support) ∧
  ∃ g E a, Agreed g E a ∧ ∀ S, ∃ m k, .ok m ∈ (fixed τ (meeting g a S [] [] 0).run).support ∧ Flagged S m k

/-- Unless N = T + 1, some pair of parties has an empty deal. With primitives that never fail, a wrong digest on an empty
deal stops the step after round 1 with the check on empty deals, and does not stop it without. -/
def Apart : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, (ρ.n ≠ ρ.t + 1 → ∃ j k : Party (setting ρ W), j < k ∧ Mldsa87.sent j k = []) ∧
  (Kind W → ∀ (τ : (z : Ora (signer ρ W)) → z.Ans) r p seed i run rs (e : Party (setting ρ W) → FirstEntry) j k, j < k → Mldsa87.sent j k = [] →
    (∀ j, (e j).deals.length = (above j).length) → (e j).deal j k ≠ some (τ (.h (.dealDigest (τ (.h (.description p))) j k []))) →
    fixed τ (Model.round ⟨r, true⟩ p seed i (.one run rs (e i)) (.one e)).run = .pure none ∧
    ∃ o, fixed τ (Model.round ⟨r, false⟩ p seed i (.one run rs (e i)) (.one e)).run = .pure (some o))
/-- The claims together. -/
def Claims : Prop := Ceremony ∧ Meeting ∧ Met ∧ Apart
end Rime.Mldsa87.MaskedForm.Witness.Honest
