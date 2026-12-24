import AllLive.Statement.Quantum
/-! # The all-live signer: witnesses

The premises of the theorem can be met at rows of the specification, and the game can be played and won. The runs below
have a positive chance and no more: they follow one path, on which all pieces are zero. -/
noncomputable section
namespace AllLive.Witness
open Classical Common Common.Hop Finset
open Rime (Key)

/-- Each row meets the conditions of the proof, and its table has one entry of at most `2^63` for each cell. -/
def RowsFit : Prop := ∀ r ∈ rows, r.Ok ∧ r.tab.length = 20 * r.m + 2 ∧ ∀ x ∈ r.tab, x ≤ 2 ^ 63
/-- At each row a draw of each party's piece passes its test with a positive chance. -/
def PiecesPass : Prop := ∀ r ∈ rows, 0 < r.π
/-- At the stock row for 3 of 5, nine draws of a piece in ten pass the test, at the least. -/
def PassRate : Prop := 9 / 10 ≤ stock3of5.π
/-- The table of each row meets the conditions of the masked sum, for each number of honest parties and each order. The
bounds on the tails are coarse, so the cost that they give is finite and not small. -/
def FiguresMet : Prop := ∀ r ∈ rows, ∀ g ≤ r.N, ∀ α, Nonempty (Figures r g α)
/-- At the stock row for 3 of 5 and the order 128, a release costs at most `2^-59` and an accept bit at most `2^-78`, for each
number of honest parties. -/
def SharpCosts : Prop := ∀ g, 3 ≤ g → g ≤ 5 → ∃ F : Figures stock3of5 g 128, F.release ≤ 1 / 2 ^ 59 ∧ F.bit ≤ 1 / 2 ^ 78

/-- A KEM that hides nothing and never fails. -/
def toy : Kem := ⟨Dig, Unit, Key, fun s => (s, ()), fun _ => true, fun _ k => (k, k), fun _ ct => ct⟩
/-- No corrupt party, one Commit for each party and one session. -/
abbrev plain (r : Row) : Setting := ⟨r, toy, ∅, r.N, 1⟩
variable {r : Row}
abbrev Moves (r : Row) := Prog (Ora r toy ⊕ Req (plain r)) (Reply (plain r))
def send (x : Req (plain r)) : Moves r x.Rep := call (R := Reply (plain r)) (.inr x)
def hash (y : Bytes) : Moves r Out := call (R := Reply (plain r)) (.inl (.inl y))
def read' (x : Point r toy) : Moves r x.Ans := call (R := Reply (plain r)) (.inl (.inr x))
def nothing : Output := ([], [], ⟨[], 0, fun _ => false⟩)
/-- A forger that bets on a key with no high part. It asks for no session. -/
def forger (r : Row) : Adversary (plain r) := fun _ => do
  (← send (.deal fun _ => (0 : Dig))).elim (pure nothing) fun d => do
    let mu ← digest hash ⟨d.1.rho, 0, d.1.t1⟩ (format [] [])
    pure ([], [], ⟨take 48 (← hash (mu ++ w1Encode 0)), 0, fun _ => false⟩)
/-- The game can be won. -/
def Won : Prop := ∀ r ∈ rows, r.kind = .stock → Counted (forger r) 3 1 ∧ 0 < (game (plain r)).chance (forger r)

/-- One slot with two inputs and one bit of the answer. -/
abbrev bit : Quantum.Regs := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
/-- A bit of the hash at one of two points. -/
def ask (r : Row) (x : Bool) : Moves r (ZMod 2) := (fun o => ((o 0).val : ZMod 2)) <$> hash (if x then [0] else [1])
/-- It starts with the amplitudes 3/5 and 4/5 on the two inputs, calls the hash on them in superposition, and then runs the forger. -/
def querier (r : Row) : QuantumAdversary (plain r) :=
  ⟨bit, fun z => if z.2.1 0 = 0 then if z.1 0 then 3 / 5 else 4 / 5 else 0,
    fun i => .layer Finset.univ (ask r) (Quantum.after (forger r i) .ret)⟩
/-- At each stock row that adversary meets the caps of one call in superposition, three classical calls and one request, it
meets no caps without such a call, and it wins. It does not read the answer of that call. So the caps of the quantum bound can
be met by an adversary that is not classical, and it is not shown that such a call helps. -/
def WonQuantum : Prop := ∀ r ∈ rows, r.kind = .stock →
  (querier r).Caps Sum.isLeft 1 1 1 3 ∧ (∀ d h, ¬ (querier r).Caps Sum.isLeft 1 0 d h) ∧
    Sends Sum.isLeft (querier r).shadow 1 ∧ 0 < (game (plain r)).chance (querier r).shadow

/-- An honest coordinator that runs one session on the empty message and combines the responses of attempt `k`. -/
def coordinator (r : Row) (k : Fin r.K) : Adversary (plain r) := fun _ => do
  (← send (.deal fun _ => (0 : Dig))).elim (pure nothing) fun d => do
    let _ ← each r.N fun i => send (.load i (d.2 i))
    let c ← each r.N fun i => (·.getD 0) <$> send (.commit i)
    let sum := ∑ i, (c i).2
    let sd ← each r.N fun i => (·.getD 0) <$> send (.reveal i [] [] (fun j => (c j).1) sum)
    let _ ← each r.N fun i => send (.flag i sd)
    let z ← each r.N fun i => (fun z => (z.bind (· k)).getD 0) <$> send (.respond i {k})
    let A ← read' (.expandA d.1.rho); let gid ← read' (.group d.1); let t := scaleUp d.1.t1 + modq d.1.t0
    let pads ← each r.N fun j => read' (.commitPad gid j (sd j) k)
    let mu ← digest hash ⟨d.1.rho, A, d.1.t1⟩ (format [] [])
    let X := Rime.cells A r.hid (r.opened (sum k - ∑ j, pads j))
    let ch ← each 8 fun j => challengeOf hash mu (X.w1 j)
    pure (((r.choose t X fun j => (ch j).2).bind fun j =>
      Rime.combine A t (X.w1 j) (ch j).1 (ch j).2 (Rime.shiftOf X.shift + ∑ i, z i)).elim nothing fun s => ([], [], s))
/-- The game whose verdict is a valid signature on a message that all honest parties bound in one session. -/
def signed (G : Setting) : Game (Input G) (Reply G) Output := { game G with
  last := fun o s => lower <| (s.2.2.dealt : Option (Dealt G.r G.κ)).elim (pure false : G.Code Bool) fun d => do
    let ok ← accepts fips 55 ⟨d.record.rho, ← H (.expandA d.record.rho), d.record.t1⟩ (format o.1 o.2.1) o.2.2
    pure (decide (ok ∧ ¬ Unbound s.2.2.bound o.1 o.2.1)) }
/-- The game can be played: a whole session gives a signature that the verifier accepts, and it is no win. -/
def Played : Prop := 0 < (signed (plain stock3of5)).chance (coordinator stock3of5 ⟨0, by decide⟩)
end AllLive.Witness
