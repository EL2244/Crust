import MoulinUnaided.Statement.EngineWhole
import MoulinUnaided.Witness.EngineWireRelay
import MoulinUnaided.Witness.EngineTold
/-! # A relay that plays the corrupt parties on the whole network

The relay passes the messages of honest parties on, as that of `EngineWireRelay` does, and it runs the engine's code for each corrupt
party of the session. Such a party commits to the piece 0, reads the tosses from `G`, and makes its tags, ciphertexts and pad under
the default key. The session is a key generation, a batch or a resharing, and its honest runs have the numbers from `o`. The chances
are shown to be positive and no more. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played
open Common Common.Channels Moulin.Engine Classical Finset
open Witness (bodies tagsFor sumFor takes)
export Moulin.Engine (Party Task Layout Dealt Kept Run Tag World Coins Digest Setup Face Rules Crs Body Common Echo Got Sent Steps Mid Scene)
variable {G : Setup} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) {β : Type}

abbrev Player (F : Face G) (Γ : Suite G) := Prog (Move F Γ ⊕ Small Γ) (Asking F Γ)
def move (x : Move F Γ) : Player F Γ x.Reply := .ask (.inl x) .ret
/-- One action for each party of the list, with its place there. -/
def turn (l : List (Party G)) (d : β) (f : ℕ → Party G → Player F Γ β) : Player F Γ (Party G → β) :=
  (fun r j => r.getD (l.idxOf j) d) <$> l.zipIdx.mapM fun x => f x.2 x.1
/-- Where the code of a party stands: at its end, or at a message with the steps that follow. -/
abbrev Stop (G : Setup) := Option (Kept G) ⊕ Sent G × (Got G → PartyProg G (Option (Kept G)))
def onward (p : PartyProg G (Option (Kept G))) : Player F Γ (Stop G) := sample (lawD false (Engine.Witness.upTo p))

/-! ## A corrupt party -/
def known (y : Input G (Digest G) (Name G)) : Γ.Tag × Dealt := Γ.F default (Γ.hashed y)
/-- Its message at the digest `d`. -/
def speak (j : Party G) (d : Digest G) (r : Stop G) : Message Γ := let m : Sent G := r.elim (fun _ => { echo := some .final }) (·.1)
  match m.echo.filter (j ∈ ·.senders d.1) with
  | none => ⟨m.body, [], [], []⟩
  | some e => let x := if e ≠ .final ∧ j ∈ e.pieces d.1 then [0] else []
    ⟨m.body, x, (((d.1.old ∪ d.1.new).erase j).sort (· ≤ ·)).map fun i => (known (.inl (e, j, i, between j i d, x))).1,
      if e = .one ∧ j ∈ d.1.old then ((d.1.new.erase j).sort (· ≤ ·)).map fun i : Party G =>
        m.dealing i + (known (Γ := Γ) (.inr (nameOf d, j, i))).2 else []⟩
/-- Its commitments to the piece 0, with the opening 0. -/
def vows (s : Name G) (j : Party G) : Player F Γ (List ℕ) := List.flatten <$> [Echo.one, .two, .three, .four].mapM fun e =>
  if j ∈ e.pieces s.1 then (fun y => [y.1.val, (Γ.enc.symm (y.2 + Γ.enc 0)).val]) <$> move (.G (.commit (s, e) j 0)) else pure [0, 0]
/-- The toss, from the commitments in `d` and the openings in `r`. -/
def tossed (e : Echo) (d : Digest G) (r : Common G) : Player F Γ (Coins G × Coin) := do
  let s := (nameOf d, e)
  let m ← ((holders s).sort (· ≤ ·)).mapM fun i =>
    (fun y => Γ.enc.symm ((Γ.plan.list s (view e d) i).2 - y.2)) <$> move (.G (.commit s i (((r.aux i).headD 0 : ℕ) : Piece)))
  move (.G (.toss s m.sum))
/-- Its zero-share. -/
def ownPad (j : Party G) (d : Digest G) : Pad := ∑ i ∈ d.1.old.erase j,
  let y := (Φ.F default (.inr (min j i, max j i, chain (Γ.hash ∘ .inl) (nameOf d) (Γ.marked j i d).2))).2; if j < i then y else -y

/-! ## The session -/
variable (t : Task G) (o : ℕ)
/-- The honest parties in the order of their runs, and the corrupt ones. -/
def crowd : List (Party G) := honest t.old ++ honest (t.new \ t.old)
def bought : List (Party G) := ((t.old ∪ t.new) ∩ G.C).sort (· ≤ ·)
def nonces (i : Party G) : ℕ ⊕ ℕ := if i ∈ (t.old ∪ t.new) \ G.C then .inl (o + (crowd t).idxOf i) else .inr 0
/-- The replies so far, the last message of each party, and where the corrupt parties stand. -/
structure Stage (Γ : Suite G) where (cs : List (Common G)) (y : Party G → Option (Message Γ)) (own : Party G → Stop G)
def round (F : Face G) (L : Layout G) (z : Stage Γ) (_ : ℕ) : Player F Γ (Stage Γ) := do
  let d : Digest G := (t, z.cs); let held := Engine.Witness.held t L (bodies z.y)
  let r := Γ.fill t ⟨Engine.Witness.common t L (bodies z.y), nonces t o, fun j => (z.y j).elim [] (·.listed), 0⟩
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
def session (s : Crs G) (ρ : Rules G) (n : ℕ) (v : Piece → F.W) :
    Player F Γ (Option F.T × (Party G → Option (Kept G)) × Piece × Option (List Moulin.Fp)) := do
  let _ ← turn (crowd t) false fun _ j => move (.start j t)
  let y ← turn (crowd t) none fun c _ => move (.begin (o + c) (nonces t o))
  let own ← turn (bought t) (.inl none, []) fun _ j => do
    pure (← onward (if j ∈ t.old then (do (scene ρ s t).party j (← drawn j)) else newcomer j (t.to.getD 0) : Steps G _).run,
      ← vows (t, nonces t o) j)
  let z ← (List.range n).foldlM (round Φ t o F (ρ.lay t))
    ⟨[], fun j => if j ∈ G.C then some { speak j (t, []) (own j).1 with listed := (own j).2 } else y j, fun j => (own j).1⟩
  let d := chain (Γ.hash ∘ .inl) (t, nonces t o) (Digest.near (t, z.cs)).2
  let r ← (honest t.old).head?.elim (pure none) fun h => move (.pass o (v d) (tagsFor t z.y h))
  pure (r, fun j => (z.own j).getLeft?.join, d, Engine.Witness.toldBy (ρ.lay t) z.cs)
/-- **The whole network can be played.** With the programs of the specification, under any PRF, hash and encoding, and with any
corrupt set below the threshold, a key generation passes with real pads and with a positive chance. -/
def Relayed : Prop := ∀ (Z : Joined.Members) C R n ρ (Γ : Suite (Z.setup C R)) (Φ : Wider Γ) (L : Limits), Z.Ok C → 0 < R → Z.n ≤ n →
  let t : Task (Z.setup C R) := ⟨.make ρ⟩; t.Ok → L.first = ρ → 0 < L.tries →
  0 < wholeChance Φ (Joined.rules n) L ((takes _).after Joined.layout) fun x =>
    (·.1.isSome) <$> session Φ t 0 x.2 (Joined.rules n) 21 fun _ => ()
/-- **So can a resharing after it**, from any computing set to another committee, on the matrices of the tossed seed. The corrupt
parties run their code on the constant matrices, which equal those of the seed on the path. -/
def Rehanded : Prop := ∀ (Z : Joined.Members) C R n ρ ρ' P no (Γ : Suite (Z.setup C R)) (Φ : Wider Γ) (L : Limits), Z.Ok C → 1 < R →
  2 * Z.n ≤ n → let t : Task (Z.setup C R) := ⟨.make ρ⟩; let t' : Task (Z.setup C R) := ⟨.hand P ρ no ρ'⟩
  t.Ok → t'.Ok → L.first = ρ → 1 < L.tries → no % (L.tries + 1) = 1 →
  0 < wholeChance Φ (Joined.rules n) L ((takes _).after Joined.layout) fun x => do
    let a ← session Φ t 0 x.2 (Joined.rules n) 21 fun _ => ()
    let b ← session Φ t' (crowd t).length x.2 (Joined.rules n) 9 fun _ => ()
    pure (a.1.isSome && b.1.isSome)
/-- **These premises can be met**, with a corrupt party among the old parties and one among the new. -/
def Movable : Prop := ∃ (Z : Joined.Members) (C : Finset ℕ) (P : Finset (Fin Z.n)), let G := Z.setup C 2; let t' : Task G := ⟨.hand P 0 1 1⟩
  Z.Ok C ∧ (⟨.make 0⟩ : Task G).Ok ∧ t'.Ok ∧ (t'.old ∩ G.C).Nonempty ∧ (t'.new ∩ G.C).Nonempty
end MoulinUnaided.EngineWire.Played
