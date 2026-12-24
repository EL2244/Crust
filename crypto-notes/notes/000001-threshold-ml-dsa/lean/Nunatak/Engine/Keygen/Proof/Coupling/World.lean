import Nunatak.Engine.Keygen.Proof.Coupling.Claims
/-! # The values of a run, from what the end of the run fixes

The coupling of the two games over one table is chosen for each value of what a run fixes by its end (`Ctx`): the roles, the
names and pair keys that the honest parties form, the dealing that a corrupt dealer sends, and the digests and coins of the
honest parties' proofs. Given these, each value of a run is a function of the honest pair's record `v`, and `Match` lists
what the records of the two games have in common: all that the corrupt party sees of them, and the ideal key. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type}

/-- The digests and coins of a proof. -/
@[ext] structure Coins (G : FieldQ) where
  (g : Fin 6 → Str64) (w : Weights G) (pre : Str32) (pts : Fin 5 → G.E)
/-- What a run fixes by its end. -/
@[ext] structure Ctx (G : FieldQ) where
  roles : Roles
  formed : Party → Option (Str64 × (Party → Str32))
  dealt : Option Dealt
  delta : Fin 3 → Str64
  salt : Fin 3 → Str32
  coins : Fin 3 → Coins G

/-- The chain before the point that closes level `i`. -/
def Coins.chain (C : Coins G) : ℕ → List (ChainItem G)
  | 0 => [.dg (C.g 0), .pre C.pre, .dg (C.g 1)]
  | 1 => [.dg (C.g 0), .pre C.pre, .dg (C.g 1)] ++ [.pt (C.pts 0), .dg (C.g 2)]
  | 2 => [.dg (C.g 0), .pre C.pre, .dg (C.g 1)] ++ [.pt (C.pts 0), .dg (C.g 2)] ++ [.pt (C.pts 1), .dg (C.g 3)]
  | 3 => [.dg (C.g 0), .pre C.pre, .dg (C.g 1)] ++ [.pt (C.pts 0), .dg (C.g 2)] ++ [.pt (C.pts 1), .dg (C.g 3)] ++
      [.pt (C.pts 2), .dg (C.g 4)]
  | _ => [.dg (C.g 0), .pre C.pre, .dg (C.g 1)] ++ [.pt (C.pts 0), .dg (C.g 2)] ++ [.pt (C.pts 1), .dg (C.g 3)] ++
      [.pt (C.pts 2), .dg (C.g 4)] ++ [.pt (C.pts 3), .dg (C.g 5)]

/-- The key whose coefficient `c` is `3 x[2c] + x[2c + 1] - 4`. -/
def keyOf (x : Digits) : Pair :=
  (fun i => 3 * ((digitAt x (2 * i)).val : ℤ) + (digitAt x (2 * i + 1)).val - 4,
    fun i => 3 * ((digitAt x (2 * (5 * 256 + i))).val : ℤ) + (digitAt x (2 * (5 * 256 + i) + 1)).val - 4)

namespace Ctx
variable (F : Str32 → Name → Yb × KRec G) (c : Party) (x : Ctx G)

/-- The name that party `i` forms. -/
def sid (i : Party) : Str64 := ((x.formed i).map (·.1)).getD 0
/-- The record of the pair key `K_p` with the corrupt party, at its honest holder. -/
def known (p : Party) : KRec G :=
  (F (((x.formed (third p c)).map (·.2)).getD 0 p) (.inr (x.sid (third p c)))).2
/-- The party that lacks piece `K`. -/
def lacker (K : Piece) : Party := x.roles (lacking K)
variable (v : Plain G)
/-- The values of the three records, with `v` the honest pair's. -/
def val (p : Party) : Plain G := if p = c then v else plainOf (x.known F c p)
/-- The values of the record of piece `K`. -/
def rcd (K : Piece) : Plain G := x.val F c v (x.lacker K)
def o₂ : Dealt :=
  if c = x.roles 0 then x.dealt.getD 0 else dealtTwo (x.rcd F c v 0).digit (x.rcd F c v 1).digit (x.rcd F c v 0).dealt
def d₁ : ModPair := dOf (x.rcd F c v 0).dealt (x.rcd F c v 2).digit (x.rcd F c v 0).piece
def d₂ : ModPair := dOf (x.o₂ F c v) (x.rcd F c v 2).digit (x.rcd F c v 1).piece
/-- The first verifier's factors. -/
def u : Fin 3 → ℕ → Fq
  | 0 => u₀ (x.rcd F c v 0).digit | 1 => uOf (x.rcd F c v 0).dealt | 2 => uOf (x.o₂ F c v)
/-- The first verifier's constants. -/
def l₁ : Fin 3 → ℕ → Fq
  | 0 => negDealt (x.rcd F c v 0).dealt | 1 => negPiece (x.rcd F c v 0).piece | 2 => negPiece (x.rcd F c v 1).piece
/-- The second verifier's factors. -/
def w : Fin 3 → ℕ → Fq
  | 0 => v₀ (x.rcd F c v 1).digit | 1 => vOf (x.rcd F c v 2).digit | 2 => vOf (x.rcd F c v 2).digit
/-- The second verifier's constants. -/
def l₂ : Fin 3 → ℕ → Fq
  | 0 => negDealt (x.o₂ F c v) | 1 => negPiece (x.d₁ F c v) | 2 => negPiece (x.d₂ F c v)
/-- The statement. -/
def stmt : Fin 3 → Dealt ⊕ ModPair
  | 0 => .inl (x.o₂ F c v) | 1 => .inr (x.d₁ F c v) | 2 => .inr (x.d₂ F c v)
def st₁ (q : Fin 3) : Tape G := (x.rcd F c v (PState.firstPair q)).proof q
def pv (q : Fin 3) : G.E := (x.rcd F c v (PState.secondPair q)).proof q 0
/-- The honest prover's level `i` on the weights `w` and the points `pts`. -/
def levelAt (q : Fin 3) (w : Weights G) (pts : Fin 5 → G.E) (i : Fin 5) : Vals G :=
  cut (Check.level G.φ G.nodes (shape q) (x.u F c v q) (x.w F c v q) (x.l₁ F c v q) (x.l₂ F c v q) (weightSeq w)
    (seq (x.st₁ F c v q)) (x.pv F c v q) pts i)
/-- The honest prover's levels. -/
def levels (q : Fin 3) : Levels G := x.levelAt F c v q (x.coins q).w (x.coins q).pts
/-- The first verifier's final. -/
def final₁ (q : Fin 3) : Final G :=
  (Check.pair₁ G.φ G.nodes (shape q) (x.u F c v q) (x.l₁ F c v q) (weightSeq (x.coins q).w) (seq (x.st₁ F c v q))
    (x.coins q).pts, (x.coins q).pts 4)
/-- The second verifier's final on the honest levels. -/
def final₂ (q : Fin 3) : Final G :=
  (Check.pair₂ G.φ G.nodes (shape q) (x.w F c v q) (x.l₂ F c v q) (weightSeq (x.coins q).w)
    (fun i => seq (x.levels F c v q i)) (x.pv F c v q) (x.coins q).pts, (x.coins q).pts 4)
/-- The piece that the corrupt party lacks. -/
def hidden : ModPair := if c = x.roles 0 then pieceC (x.d₁ F c v) (x.d₂ F c v) (x.rcd F c v 2).digit else v.piece
/-- The dealt values of the signer that proves proof `q`. -/
def dealtOf (q : Fin 3) : Dealt := if q = 1 then (x.rcd F c v 0).dealt else x.o₂ F c v

/-- What the records `v` of the simulator's game and `v'` of the ideal game share, with the ideal key `a`. Of a proof with an
honest prover, a corrupt second verifier sees the statement, the levels and the first verifier's final, and a corrupt first
verifier the second verifier's final. The seed and the digits of `v` complete those of the other two records to the ideal
key's. -/
structure Match (v v' : Plain G) (a : Rho × Pair) : Prop where
  second : ∀ q, x.roles q ≠ c → x.lacker (PState.firstPair q) = c →
    x.stmt F c v q = x.stmt F c v' q ∧ x.levels F c v q = x.levels F c v' q ∧
      (¬ Check.IsNode G.nodes ((x.coins q).pts 4) → x.final₁ F c v q = x.final₁ F c v' q)
  first : ∀ q, x.roles q ≠ c → x.lacker (PState.secondPair q) = c →
    ¬ Check.IsNode G.nodes ((x.coins q).pts 4) → x.final₂ F c v q = x.final₂ F c v' q
  rho : v.rho = xor (xor a.1 (x.known F c (c + 1)).rho) (x.known F c (c + 2)).rho
  key : a.2 = keyOf ((x.rcd F c v 0).digit + (x.rcd F c v 1).digit + (x.rcd F c v 2).digit)
end Ctx

/-- **The records can be matched**: a uniform record of the simulator's game against a uniform record and an independent key
of the ideal game. -/
def RecordsMatch (G : FieldQ) (Yb : Type) : Prop :=
  ∀ (F : Str32 → Name → Yb × KRec G) (c : Party) (x : Ctx G),
    Joint (fun v (b : Plain G × Rho × Pair) => x.Match F c v b.1 b.2) (unif (Plain G))
      ((unif (Plain G)).bind fun v' => keyLaw.map (v', ·))

/-- **The pieces sum to the key** if the three statements hold, and each holds for the values that its prover forms. -/
def PiecesSum : Prop :=
  (∀ xA xB o₁, Check.Holds (shape 0) (u₀ xA) (v₀ xB) (negDealt o₁) (negDealt (dealtTwo xA xB o₁))) ∧
  (∀ q o xC s, q ≠ 0 → Check.Holds (shape q) (uOf o) (vOf xC) (negPiece s) (negPiece (dOf o xC s))) ∧
  ∀ xA xB xC o₁ o₂ sA sB d₁ d₂, Check.Holds (shape 0) (u₀ xA) (v₀ xB) (negDealt o₁) (negDealt o₂) →
    Check.Holds (shape 1) (uOf o₁) (vOf xC) (negPiece sA) (negPiece d₁) →
    Check.Holds (shape 2) (uOf o₂) (vOf xC) (negPiece sB) (negPiece d₂) →
    sA + sB + pieceC d₁ d₂ xC = (modq (keyOf (xA + xB + xC)).1, modq (keyOf (xA + xB + xC)).2)

end Nunatak.Engine.Keygen.Couple
