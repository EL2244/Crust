import Rime.Proof.Game.Down
/-! # Rime: the forgery game with accept bits first

This module defines the game for the form that sends accept bits first (suite 2). At Sign a party sends only its
flags. The coordinator then asks with Respond for the masked responses of at most four attempts (V17), and the party
sends those of the named attempts whose flags are set. Key generation, Offer, Commit, Reveal and the win are those of
the masked game, whose state is kept whole as the base.

*What counts as released.* Sign records the pick of each attempt whose flag it sends set, and Respond records nothing.
So an attempt is released once every honest signer has sent its flag set, whether or not a Respond followed.

*The layer.* lift makes an adversary of the masked game from one of this game. It answers Sign by the masked Sign
below, keeps the responses, sends the flags, and at Respond sends the kept responses that are asked for. -/
noncomputable section
namespace Rime.Model.Flags
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α : Type}

inductive Req (ρ : Row) (W : World ρ.n)
  | offer | commit (hd : Dig) (salt : Key)
  | reveal (hd : Dig) (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sum : Masked.Wraps ρ) (ctx msg : Bytes)
  | sign (hd : Dig) (sd : Fin ρ.n → Seed) | respond (hd : Dig) (want : Fin ρ.K → Bool)
abbrev Req.Rep : Req ρ W → Type
  | offer => Dig | commit .. => Dig × Masked.Wraps ρ × Dig | reveal .. => Seed | sign .. => Fin ρ.K → Bool
  | respond .. => Fin ρ.K → Option (Vec 5 Fq)
/-- What Sign keeps for Respond: the values of the Commit, the signers, the label of the masks, and the challenge of each
attempt whose flag is set. -/
structure Flagged (ρ : Row) (W : World ρ.n) where
  (v : Masked.Values ρ) (S : SignerSet (setting ρ W)) (lb : Dig) (c : Fin ρ.K → Option Challenge)
section
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
def flag (S : SignerSet (setting ρ W)) (v : Masked.Values ρ) (lb : Dig) (k : Fin ρ.K) (c : Challenge) : Masked.Z ρ W Bool := do
  let N := shareOf a.E a.i S; let x := (v.nonce k).getD 0; let u ← Masked.own (.coins (← Masked.H (.coin v.token lb k)))
  pure (accept ρ.Z ρ.L ρ.lnMZ c N x fun j => u (.ofNat _ j))
def response (S : SignerSet (setting ρ W)) (v : Masked.Values ρ) (lb : Dig) (k : Fin ρ.K) (c : Challenge) : Masked.Z ρ W (Vec 5 Fq) := do
  let N := shareOf a.E a.i S; let x := (v.nonce k).getD 0
  pure (modq x.1 + scale c ((ρ.L : Fq)⁻¹ • modq N.1) + (← Masked.masks a S (← Masked.H (.mask lb k))))
/-- Sign up to the accept test (steps 11 to 15). It uses up the state of Reveal, sends the flags, keeps a flagged state
under the handle, and records the picks of the flagged attempts. -/
def signStep (hd : Dig) (sd : Fin ρ.n → Seed) (s : Store ρ W) (f : Dig → Option (Flagged ρ W)) :
    Masked.Z ρ W (Option (Fin ρ.K → Bool) × (Store ρ W × (Dig → Option (Flagged ρ W))) × List (Note (setting ρ W))) :=
  match s.revealed hd with
  | some (v, c) => do
    let s' := { s with revealed := update s.revealed hd none }
    let o ← each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
    if ∀ j, (o j).1 = c.commits j then do
      let pk ← Masked.picks g Masked.fips c (∑ j, (o j).2)
      if ∃ k, (pk k).isSome then do
        let lb ← Masked.H (.challenges c.ssid fun k => (pk k).elim (List.replicate 48 0) (·.ctilde))
        let b ← each ρ.K fun k => (pk k).elim (pure false) fun y => flag a c.S v lb k y.c
        let q (k : Fin ρ.K) := (pk k).filter fun _ => b k
        pure (some b, (s', update f hd (some ⟨v, c.S, lb, fun k => (q k).map (·.c)⟩)),
          [.answer c.ssid ((List.finRange ρ.K).filterMap fun k => (q k).map (k, ·.point))])
      else pure (none, (s', f), [])
    else pure (none, (s', f), [])
  | none => pure (none, (s, f), [])
/-- Respond (steps 18 and 19). It uses up the flagged state, also when the request names more than four attempts. -/
def respondStep (hd : Dig) (want : Fin ρ.K → Bool) (f : Dig → Option (Flagged ρ W)) :
    Masked.Z ρ W (Option (Fin ρ.K → Option (Vec 5 Fq)) × (Dig → Option (Flagged ρ W))) :=
  match f hd with
  | some e => if #{k | want k} ≤ 4 then do
      let z ← each ρ.K fun k => ((e.c k).filter fun _ => want k).elim (pure none) fun c => some <$> response a e.S e.v e.lb k c
      pure (some z, update f hd none)
    else pure (none, update f hd none)
  | none => pure (none, f)
end

inductive Move (ρ : Row) (W : World ρ.n)
  | name (p : Description (setting ρ W)) | start (i : Fin ρ.n) | deliver (m : ℕ) (r : Reply (setting ρ W))
  | recover (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | ack (i : Fin ρ.n) (gid : Dig) | request (m : ℕ) (y : Req ρ W)
abbrev Move.Reply : Move ρ W → Type
  | name _ => Unit | start _ | deliver .. => Option (Message ρ W) | recover .. => Bool | ack .. => Option W.identity.Sig
  | request _ y => Option y.Rep
structure State (ρ : Row) (W : World ρ.n) where (base : Model.State ρ W) (flagged : ℕ → Dig → Option (Flagged ρ W))
def onBase {β : Type} (t : Model.State ρ W → X (signer ρ W) (β × Model.State ρ W)) (s : State ρ W) :
    X (signer ρ W) (β × State ρ W) :=
  (fun r => (r.1, { s with base := r.2 })) <$> t s.base
def opening : X (signer ρ W) (Keys ρ W × State ρ W) := (fun r => (r.1, ⟨r.2, fun _ _ => none⟩)) <$> setup
variable (x : Tests)
def answer : (y : Move ρ W) → State ρ W → X (signer ρ W) (y.Reply × State ρ W)
  | .name p, s => onBase (Model.answer x (.name p)) s
  | .start j, s => onBase (Model.answer x (.start j)) s
  | .deliver m r, s => onBase (Model.answer x (.deliver m r)) s
  | .recover j r, s => onBase (Model.answer x (.recover j r)) s
  | .ack j gid, s => onBase (Model.answer x (.ack j gid)) s
  | .request m .offer, s => onBase (Model.answer x (.request m .offer)) s
  | .request m (.commit hd salt), s => onBase (Model.answer x (.request m (.commit hd salt))) s
  | .request m (.reveal hd S cms sum ctx msg), s =>
    onBase (Model.answer x (.request m (.reveal hd S cms sum ctx msg))) s
  | .request m (.sign hd sd), s => match s.base.processes[m]? with
    | some (g, a) => (fun r => (r.1,
        ⟨{ s.base with kept := update s.base.kept m r.2.1.1, log := r.2.2.map (g.gid, a.i, ·) ++ s.base.log },
          update s.flagged m r.2.1.2⟩)) <$>
        (signStep g a.toShare hd sd (s.base.kept m) (s.flagged m)).via (a.answer (T := signer ρ W))
    | none => pure (none, s)
  | .request m (.respond hd want), s => match s.base.processes[m]? with
    | some (_, a) => (fun r => (r.1, { s with flagged := update s.flagged m r.2 })) <$>
        (respondStep a.toShare hd want (s.flagged m)).via (a.answer (T := signer ρ W))
    | none => pure (none, s)
variable (Φ : Face (signer ρ W))
abbrev Replies := Two Φ.Rep (Move.Reply (ρ := ρ) (W := W))
abbrev Player (α : Type) := Keys ρ W → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α
def host : (y : Φ.O ⊕ Move ρ W) → State ρ W → Prog Φ.Z Φ.V (Replies Φ y × State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer x y s).via Φ.text
def game (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies Φ) (Output ρ W × ℕ) :=
  .on Φ.ν (opening.via Φ.text) (host x Φ) fun f s => (final k least weak f s.base).via Φ.text
def tallied {Φ : Face (signer ρ W)} (A : Player Φ α) : Player Φ (α × ℕ) := fun vk =>
  (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
def printed (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game x Φ k least weak).chance (tallied A)
def chance (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game x Φ k least weak).chance fun vk => (·, 0) <$> A vk

section
variable {O : Type} {Rep : O → Type}
abbrev Kept (ρ : Row) := ℕ × Dig → Option (Fin ρ.K → Option (Vec 5 Fq))
abbrev Below (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Prog ((O ⊕ Model.Move ρ W) ⊕ Empty) (Two (Upper ρ W Rep) Nothing)
def send (y : Model.Move ρ W) : Below ρ W Rep y.Reply := call (Sum.inl (Sum.inr y))
def relay : (y : Move ρ W) → Kept ρ → Below ρ W Rep (y.Reply × Kept ρ)
  | .name p, s => (·, s) <$> send (.name p)
  | .start j, s => (·, s) <$> send (.start j)
  | .deliver m r, s => (·, s) <$> send (.deliver m r)
  | .recover j r, s => (·, s) <$> send (.recover j r)
  | .ack j gid, s => (·, s) <$> send (.ack j gid)
  | .request m .offer, s => (·, s) <$> send (.request m .offer)
  | .request m (.commit hd salt), s => (·, s) <$> send (.request m (.commit hd salt))
  | .request m (.reveal hd S cms sum ctx msg), s => (·, s) <$> send (.request m (.reveal hd S cms sum ctx msg))
  | .request m (.sign hd sd), s => (fun r : Option (Fin ρ.K → Option (Vec 5 Fq)) =>
      (r.map fun z k => (z k).isSome, r.elim s fun z => update s (m, hd) (some z))) <$> send (.request m (.sign hd sd))
  | .request m (.respond hd want), s => pure ((s (m, hd)).bind fun z =>
      if #{k | want k} ≤ 4 then some fun k => if want k then z k else none else none, update s (m, hd) none)
variable (ρ W Rep) in
/-- The adversary of the masked game that runs an adversary of this game. It makes no oracle call and no draw of its own. -/
def lift (α : Type) : Layer (Keys ρ W) (Two Rep (Move.Reply (ρ := ρ) (W := W))) α (Keys ρ W) (Upper ρ W Rep) α where
  σ := Kept ρ
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, fun _ => none)
  host
    | .inl o, s => .ask (.inl (.inl o)) fun r => .ret (r, s)
    | .inr y, s => relay y s
  last f _ := pure f
end
abbrev lifted {Φ : Face (signer ρ W)} (A : Player Φ α) : Model.Player Φ α := (lift ρ W Φ.Rep α).run A
end Rime.Model.Flags
