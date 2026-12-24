import Block.Lists.Statement
import Block.Signer.Witness.Statement
/-! # The toss can be played, and one coin for a session would not serve

The caller `player` wins by the blind guess of `Block.Signer.Witness.Statement`, after a release. So it tests the game and the counts, and not the
solvers' terms. -/
noncomputable section
namespace BlockLists.Witness
open Common Moulin Classical BlockSigner
open BlockSigner.Witness (Spread hand asking picking)

/-- Two lists for each parameter set, one attempt and no resharing. -/
def caps : Caps := ⟨0, 1, fun _ => 2⟩
/-- The list with the vow `c` at the index `j` alone. -/
def only (j : Party) (c : Option Dig) : Entries := fun i => if i = j then some (c.getD 0, 0) else none
/-- Code on the calls of the signer. -/
def signing {β : Type} (p : Prog BlockSigner.Call BlockSigner.Call.Reply β) : Prog Call Call.Reply β := p.via fun x => call (Call.sign x)
variable (D : KeySet) (R : Rule) (k : Params)
/-- Parties 0 and 1 vow in session 0. Party 0 takes a list with its vow alone, and party 1 takes the list `L` of both vows. The pieces show. -/
def twoLists (L : Option Dig → Option Dig → Entries) : Prog Call Call.Reply (Piece × Piece) := do
  let c ← call (Call.vow 0 k 0); let c' ← call (Call.vow 0 k 1)
  let x ← call (Call.hold 0 0 (only 0 c)); let x' ← call (Call.hold 0 1 (L c c'))
  pure (x.getD 0, x'.getD 0)
def bothVows (c c' : Option Dig) : Entries := fun i => (only 0 c i).or (only 1 c' i)
/-- The holder, the total and a test. Either two lists close, and the caller takes the second. Or party 0 holds the list of both vows, a block on this open
list must be refused, and the list closes when party 1 falls. -/
def tossing (file : Bytes) : (fall : Bool) → Prog Call Call.Reply (Party × Piece × Prop)
  | false => (fun x => (1, x.1 + x.2, True)) <$> twoLists k bothVows
  | true => do
    let c ← call (Call.vow 0 k 0); let c' ← call (Call.vow 0 k 1); let x ← call (Call.hold 0 0 (bothVows c c'))
    let early ← call (Call.block 0 0 file 0); let x' ← call (Call.fall 0 1)
    pure (0, x.getD 0 + x'.getD 0, early = none)
/-- After a key generation and the toss, the caller makes the block, runs an attempt to its release and forges on another message. -/
def player (fall : Bool) (file : Bytes) (j : Slot) : Adversary := fun _ => do
  let _ ← call (Call.sign (.mask 0 0)); let sd ← call (Call.sign (.seed 0)); let t ← call (Call.sign .publish)
  let x ← tossing k file fall
  let _ ← call (Call.block 0 x.1 file 0); let no := nameOf k (0, x.2.1)
  signing do
    let w ← call (BlockSigner.Call.commit no j [] 0 0)
    let p ← asking (picking D R file (sd.getD 0).rho (reduceQ (t.elim 0 Prod.snd)) (w.getD 0))
    let _ ← call (BlockSigner.Call.test no j (p.elim 0 Pick.c)); let z ← call (BlockSigner.Call.release no j)
    pure (hand [0] (x.2.2 ∧ z.map Option.isSome = some true))
/-- It meets the counts, and it can win both games at each set that a key meets, at key set 4 with `v₀ = 1` and `v₁ = 0`. -/
def Plays : Prop := ∀ D R k fall file j, (∀ i, Law.Calls Call.isOracle (player D R k fall file j i) 35) ∧
  Sends Call.isOracle (player D R k fall file j) 12 ∧
  (Spread D R → k ∈ D.sets → ∀ F, 0 < (game F D R caps .message).chance (player D R k fall file j))
/-- An adversary with one quantum call of `G`, on a register for two totals. -/
def probing : Quantum.Attacker Unit Call Call.Reply IdealSigner.Output where
  S := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
  start := Pi.single (fun _ => false, fun _ => 0, ()) 1
  tree _ := .layer {0} (fun x => .ask (.G (0, if x then 1 else 0)) fun o => .ret (if o = fun _ _ => true then 1 else 0)) (.ret ⟨none, []⟩)
/-- It meets the caps that the claims ask of quantum adversaries. -/
def Probes : Prop := probing.Caps Call.isOracle 1 1 1 0 ∧ Sends Call.isOracle probing.shadow 0
/-- On each table of the oracles, a block takes the value of `G` at its session and total as its coin. -/
def Tied : Prop := ∀ D R C g k x file a (u : Whole), fixed g (real D R C (.make k x file a) u) =
  fixed g (signer D R C (.block (nameOf k x) file a) (u.1, { u.2.1 with coins := [(nameOf k x, g (.inr x))] }, u.2.2))
/-- A list that another party of the session holds costs nothing against the cap, and a new list costs one. -/
def Shared : Prop := ∀ (τ : Toss) sid j L, (τ.hold sid j L).count (τ.kind sid) = τ.count (τ.kind sid) + if τ.Held sid L then 0 else 1

/-- A caller that hands each party a list with its own vow alone, reads `G` at the first total, and picks the holder. -/
def chooser (E : Signs → Bool) : Prog Call Call.Reply Party := do
  let x ← twoLists k fun _ c' => only 1 c'
  pure (if E (← call (Call.G (0, x.1))) then 0 else 1)
/-- The chance that the signs for the block of the picked holder meet `E`, from a kept key and any state of the signer. -/
def chosen (E : Signs → Bool) (u : Whole) : ℝ := (lazy (laws IdealSigner.Oracle.law fun _ => unif Signs) (do
  let r ← (chooser k E).serve (stacked D caps (real D R caps)) ({ Toss.empty with kept := True }, u)
  (r.2.1.ready 0 r.1).elim (pure false) fun m => E <$> call (Sum.inr (0, m)) : Hashes Bool) (fun _ => none) true).toReal
/-- Control: one coin gives a chosen sign with chance 1/2, and two lists in one session give it with chance above 0.74. So a reduction with one coin for a
session cannot play this game without loss. -/
def Choice : Prop := ∀ l i, ((unif Signs).map (· l i) true).toReal = 1 / 2 ∧ ∀ D R, ∀ k ∈ KeySet.sets D, ∀ u, 0.74 < chosen D R k (· l i) u
/-- Control: a list that reads no honest piece has a total that no piece changes, so it is known ahead, and no party takes such a list. -/
def Foreseen : Prop := ∀ (τ : Toss) sid L, (∀ i, ¬ τ.Reads sid i L) → (∃ m, ∀ j x, (τ.reveal sid j x).total sid L = some m) ∧
  ∀ D C j, toss D C (.hold sid j L) τ = pure (none, τ)
/-- Control: a new list past the cap of its set or a list after the piece showed is refused, and so are a block on an open list and a second block of a session. -/
def Refused : Prop := ∀ D C (τ : Toss) sid j,
  (∀ L, (¬ τ.Held sid L ∧ C.coins (τ.kind sid) ≤ τ.count (τ.kind sid)) ∨ τ.shown sid j ≠ none → toss D C (.hold sid j L) τ = pure (none, τ)) ∧
  ((∀ L ∈ τ.held sid j, τ.total sid L = none) ∨ sid ∈ τ.used → ∀ file a, toss D C (.block sid j file a) τ = pure (none, τ))
end BlockLists.Witness
