import MoulinUnaided.Carries.Statement.EngineWhole
import MoulinUnaided.Carries.Witness.EngineRun
import MoulinUnaided.Witness.EnginePlayed
/-! # A relay that plays the corrupt parties on the whole network

The relay passes the messages of honest parties on, as that of `EngineWireRelay` does, and it runs the engine's code for each corrupt
party of the session. Such a party commits to the piece 0, reads the tosses from `G`, and makes its tags, ciphertexts and pad under
the default key. The session is a key generation, a batch or a resharing, and its honest runs have the numbers from `o`. The chances
are shown to be positive and no more.
Each definition repeats the one whose name lacks the last letter `C`. No claim says that a carry on these paths is other than 0. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played
open Common Common.Channels Moulin.Engine Classical Finset
open Witness (bodies tagsFor sumFor takes)
export Moulin.Engine (Party Task Layout Dealt Kept Run Tag World Coins Digest Setup Face Rules Crs Body Common Echo Got Sent Steps Mid Scene)
variable {G : Setup} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) {β : Type}

/-! ## The session -/
variable (t : Task G) (o : ℕ)
def roundC (F : Face G) (L : Layout G) (z : Stage Γ) (_ : ℕ) : Player F Γ (Stage Γ) := do
  let d : Digest G := (t, z.cs); let held := Engine.Witness.heldC t L (bodies z.y)
  let r := Γ.fill t ⟨Engine.Witness.commonC t L (bodies z.y), nonces t o, fun j => (z.y j).elim [] (·.listed), 0⟩
  let y ← turn (crowd t) none fun c i => move (.reply (o + c) r (held i) (sumFor t z.y i) (tagsFor t z.y i))
  let own ← turn (bought t) (.inl none) fun _ j => match z.own j with
    | .inr (m, k) => do
      let v ← m.echo.elim (pure Value.none.1) fun e => tossed e d r
      let given := if j ∈ t.new then sumFor t z.y j - ∑ i ∈ t.old.erase j, (known (Γ := Γ) (.inr (nameOf d, i, j))).2 +
        if j ∈ t.old then m.dealing j else 0 else 0
      onward (k ⟨r.body, if z.cs = [] ∧ j ∈ t.old then cells (ownPad Φ j (t, [bare r])) else held j, given, v.1,
        if m.echo = some .four then v.2 else 0, none⟩)
    | done => pure done
  pure ⟨r :: z.cs, fun j => if j ∈ G.C then some (speak j (t, r :: z.cs) (own j)) else y j, own⟩
/-- A session on the string `s` with `n` rounds of replies. The word `v` at the last echo may read the digest. The relay gets the reply
of the later game, what the corrupt parties hold, that digest, and the public values of a batch. -/
def sessionC (s : Crs G) (ρ : Rules G) (n : ℕ) (v : Piece → F.W) :
    Player F Γ (Option F.T × (Party G → Option (Kept G)) × Piece × Option (List Moulin.Fp)) := do
  let _ ← turn (crowd t) false fun _ j => move (.start j t)
  let y ← turn (crowd t) none fun c _ => move (.begin (o + c) (nonces t o))
  let own ← turn (bought t) (.inl none, []) fun _ j => do
    pure (← onward (if j ∈ t.old then (do (scene ρ s t).partyC j (← drawn j)) else newcomer j (t.to.getD 0) : Steps G _).run,
      ← vows (t, nonces t o) j)
  let z ← (List.range n).foldlM (roundC Φ t o F (ρ.lay t))
    ⟨[], fun j => if j ∈ G.C then some { speak j (t, []) (own j).1 with listed := (own j).2 } else y j, fun j => (own j).1⟩
  let d := chain (Γ.hash ∘ .inl) (t, nonces t o) (Digest.near (t, z.cs)).2
  let r ← (honest t.old).head?.elim (pure none) fun h => move (.pass o (v d) (tagsFor t z.y h))
  pure (r, fun j => (z.own j).getLeft?.join, d, Engine.Witness.toldBy (ρ.lay t) z.cs)
/-- **The whole network can be played.** With the programs of the specification, under any PRF, hash and encoding, and with any
corrupt set below the threshold, a key generation passes with real pads and with a positive chance. -/
def RelayedC : Prop := ∀ (Z : Joined.Members) C R n ρ (Γ : Suite (Z.setup C R)) (Φ : Wider Γ) (L : Limits), Z.Ok C → 0 < R → Z.n ≤ n →
  let t : Task (Z.setup C R) := ⟨.make ρ⟩; t.Ok → L.first = ρ → 0 < L.tries →
  0 < wholeChanceC Φ (Joined.rules n) L ((takes _).after Joined.layout) fun x =>
    (·.1.isSome) <$> sessionC Φ t 0 x.2 (Joined.rules n) 21 fun _ => ()
/-- **So can a resharing after it**, from any computing set to another committee, on the matrices of the tossed seed. The corrupt
parties run their code on the constant matrices, which equal those of the seed on the path. -/
def RehandedC : Prop := ∀ (Z : Joined.Members) C R n ρ ρ' P no (Γ : Suite (Z.setup C R)) (Φ : Wider Γ) (L : Limits), Z.Ok C → 1 < R →
  2 * Z.n ≤ n → let t : Task (Z.setup C R) := ⟨.make ρ⟩; let t' : Task (Z.setup C R) := ⟨.hand P ρ no ρ'⟩
  t.Ok → t'.Ok → L.first = ρ → 1 < L.tries → no % (L.tries + 1) = 1 →
  0 < wholeChanceC Φ (Joined.rules n) L ((takes _).after Joined.layout) fun x => do
    let a ← sessionC Φ t 0 x.2 (Joined.rules n) 21 fun _ => ()
    let b ← sessionC Φ t' (crowd t).length x.2 (Joined.rules n) 9 fun _ => ()
    pure (a.1.isSome && b.1.isSome)
end MoulinUnaided.EngineWire.Played
