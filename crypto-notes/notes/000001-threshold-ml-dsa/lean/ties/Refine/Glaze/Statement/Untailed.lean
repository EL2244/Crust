import Refine.Glaze.Statement.Pairs
/-! # Commit on the whole stream

In Statement/Bytes the bytes of a Commit past L are drawn at the call. Here a signer reads the whole stream of the table, and
the adversary still sees the first L bytes of each stream that it names. The claim compares this game with the games of
Statement/Bytes at greater lengths n, where the same adversary drops all bytes past L. A Commit ends at some place of almost
every stream, so the chance here is at most the upper limit of the chances there. No rate in n is claimed, and none is
needed: the game with direct draws sees the same adversary at each n, so the bound of Statement/Crate has its
solver at the length L. No code is refined here. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Prog fixed lawWith call)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} (K : Funs Y) (A : Reader Y)

/-- hostBytes, with the table h as the hash of Commit. -/
def hostWhole (h : Spot → Flow) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) :
    (y : Asked Y) → Hosted Y → PMF (Shown₆ Y y × Hosted Y)
  | .inr (.send i S (.commit m)), s => if ¬ HasSigner i S then .pure (none, s) else (Common.unif B32).map fun seed =>
    let X := (K.over h).X g 0
    match (s.signers i S).step { programsFor X (dealt i) i S fun _ => 0 with H := X.H } (Y.numbers X (dealt i).1) (keyFor X (dealt i) i S)
      (.commit m (str seed)) with
    | some (y, σ) => (some y, { s with signers := update s.signers i (update (s.signers i) S σ) })
    | none => (none, { s with broke := true })
  | y, s => hostBytes K h g dealt y s
def winsWhole (t : (Spot → Flow) × Y.Tables) : ENNReal := ((fixed t.2 Y.S.setup).bind fun d =>
  (lawWith (hostWhole K t.1 t.2 fun i => (d.2.1 i).1.1.1) (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z =>
    Wins t.2 d.1.1 z.1 z.2) True
def chanceWhole : ℝ := (⨅ (u : (Spot → Flow) × Y.Tables → ENNReal) (_ : Measurable u) (_ : winsWhole K A ≤ u),
  ∫⁻ t, u t ∂streams.prod (Measure.infinitePi fun z => (Streams.oracles Y.N z).toMeasure)).toReal

/-! ## The same adversary at the length n -/

abbrev Setup.longer (Y : Setup) (n : ℕ) : Setup := { Y with L := n }
variable (n : ℕ)
def firstOf {L : ℕ} (x : Fin n → Fin 256) (j : Fin L) : Fin 256 := if h : j.val < n then x ⟨j, h⟩ else 0
/-- A tape is cut to L bytes, and all other values stay. -/
def cutTo : (z : Y.Point) → Streams.Hashes₅ (Y.longer n).N z → Streams.Hashes₅ Y.N z
  | .inr (.commit ..), v => firstOf n v
  | .inl _, v | .inr (.pool ..), v | .inr (.salt ..), v | .inr (.score ..), v | .inr (.start ..), v | .inr (.block ..), v => v
def Asked.longer : Asked Y → Asked (Y.longer n)
  | .inl (.inl z) => .inl (.inl ⟨z.1, by
      obtain ⟨z, h⟩ := z; revert h; rcases z with (_ | (z | z) | z) | z <;> (try cases z) <;> exact id⟩)
  | .inl (.inr y) => .inl (.inr y)
  | .inr (.send i S x) => .inr (.send i S x) | .inr (.coins c x) => .inr (.coins c x)
def Asked.back : (y : Asked Y) → Shown₆ (Y.longer n) (y.longer n) → Shown₆ Y y
  | .inl (.inl z), v => cutTo n z.1 v | .inl (.inr _), v => firstOf n v | .inr (.send ..), v | .inr (.coins ..), v => v
def Reader.longer : Reader (Y.longer n) := fun x => (A x).via fun y => y.back n <$> call (R := Shown₆ (Y.longer n)) (y.longer n)
/-- The functions K' at the length n are those of K on the cut table. -/
def OnCut (K' : Funs (Y.longer n)) : Prop := K'.φ = K.φ ∧ ∀ h g B, (K'.over h).X g B = (K.over h).X (fun z => cutTo n z (g z)) B

/-- **The whole stream gives no more than long tapes do.** Functions that read the tables exist at each length, the chance on
whole streams is at most the upper limit of the chances with tapes, for any functions on the cut table, and the counts stay. -/
def Untailed : Prop := ∀ Y : Setup, Y.ρ ∈ rows →
  (∀ (K : Calls Y) n, Y.L ≤ n → ∃ K' : Calls (Y.longer n), OnCut K.toFuns n K'.toFuns) ∧
  (∀ (K : Funs Y) (K' : ∀ n, Funs (Y.longer n)) (A : Reader Y) m (ε : ℝ), (∀ n, Y.L ≤ n → OnCut K n (K' n)) → 0 < ε →
    ∃ n ≥ m, chanceWhole K A ≤ chanceBytes (K' n) (A.longer n) + ε) ∧
  ∀ (A : Reader Y) n (o : Asked (Y.longer n) → Bool) q x, Common.Law.Calls (fun y => o (y.longer n)) (A x) q → Common.Law.Calls o (A.longer n x) q
/-- Control: the game on whole streams can be won on some typed table, for each table of streams. In the proof SHAKE256 is zero
on the table, and the adversary makes no call. -/
def CanWinWhole : Prop := ∀ (Y : Setup) (K : Funs Y), ∃ g A, Y.Drawn g ∧ ∀ h, winsWhole K A (h, g) = 1

end Refine.Glaze.Play
