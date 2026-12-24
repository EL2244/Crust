import Refine.Glaze.Statement.InBytes
import Refine.Glaze.Statement.Honest
import Glaze.Game.Statement.Honest
/-! # An honest session signs

The coordinator of Statement/Honest plays in the game of Statement/Carried, with proofs in the crate's bytes (Statement/InBytes). It makes the coins of a pool of one block, sends the
requests of Session.call to each member, names the first attempt that has a pick and lies in the window, and combines the
responses as the game's coordinator does, if each member gave one. It opens the sums and steers by the game's oracles. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Prog Pair fixed lawWith call)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} (S : Finset (Party Y.ρ)) (id : B32) (M : Bytes)

/-- A call without its seed. -/
def asked : Call → Request
  | .start m _ => .start m | .echo m => .echo m | .toss m => .toss m | .link m => .link m | .check m _ => .check m
  | .settle m => .settle m | .ready m => .ready m | .commit m _ => .commit m | .reveal m a => .reveal m a | .score m _ => .score m
  | .prove m _ => .prove m | .answer m => .answer m | .retire b => .retire b | .takeCoins _ => .retire 0
/-- The replies, by round and member. -/
abbrev Heard₅ := ℕ → ℕ → Option Bytes
/-- What the coordinator knows of the session. Session.call reads no other field. -/
def script (k : ℕ) (y : Heard₅) : Session :=
  ⟨str id, M, across (G := Y.G) S (·.val), 1, 0, k, fun _ => ⟨0, [], 0, default, [], [], [], [], 0, 0, 0, 0, 0, 0, none, true⟩,
    fun _ => ⟨[], [], 0, [], 0, 0, none, []⟩,
    fun _ _ _ _ => none, fun _ _ => [], fun n i => (y n i).elim (.error .nobody) .ok, fun _ _ => ⟨none, none, none⟩⟩
/-- Round n, on the attempt k. -/
def roundOf (k : ℕ) (y : Heard₅) (n : ℕ) : Above₅ Y Heard₅ :=
  (fun v => update y n fun j => if h : j < Y.ρ.N then v ⟨j, h⟩ else none) <$> forMembers (Γ := Y.G) S none fun i =>
    call (R := Replies Y) (.inr (.send i S (asked ((script S id M k y).call Y.sizes i n))))
def relay (last : Party Y.ρ) : Player Y := fun x => do
  let hash (b : Bytes) : Above₅ Y Common.Out := look (.inl (.inl b))
  let _ ← call (R := Replies Y) (.inr (.coins none ⟨.make id S 1 last 0, rfl⟩))
  let y ← (List.range 10).foldlM (roundOf S id M 0) fun _ _ => none
  let sums := (anyOf (padded (G := Y.G) · = (script S id M 0 y).sums Y.sizes)).getD 0
  let mu ← Common.digest hash x.1.1.pk ([0, 0] ++ M)
  let picks ← Common.each Y.ρ.K fun k => do
    let pads ← forMembers (Γ := Y.G) S 0 fun j => look (.inl (.inr (.inl (.inl (.cellPad id j 0 (cut 32 ((y 8 j).getD [])) k)))))
    steered Y.rules hash x.1.1 mu (sums k - ∑ j ∈ S, pads j)
  let some (k, p) := (List.finRange Y.ρ.K).findSome? fun k : Fin Y.ρ.K => if Y.ρ.InWindow (∑ j ∈ S, (number ((script S id M k y).sent j) : Score))
    then (picks k).map (k, ·) else none | pure ([], [])
  let y ← [10, 11].foldlM (roundOf S id M k) y
  let z : Response := fun c => ∑ j ∈ S, ((unpack 23 1280 ((y 11 j).getD [])).getD [])[c.val]!
  pure (if ∀ j ∈ S, (y 11 j).isSome then ([0, 0] ++ M, (Glaze.Game.combine x.1.1 x.1.2 p z).elim [] Fips204.encodeSig) else ([], []))
/-- The chance on the tables g that each call ends and that the verifier accepts the output as a signature on M. -/
def signs (K : Funs Y) (g : Y.Tables) (A : Player Y) : ENNReal := ((fixed g Y.S.setup).bind fun d =>
  (lawWith (host K g fun i => (d.2.1 i).1.1.1) (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z =>
    z.2.broke = false ∧ z.1.1 = [0, 0] ++ M ∧ fixed g (Y.S.verify d.1 d.1.1.pk z.1.1 (Fips204.decodeSig z.1.2)) = .pure True) True

/-- Witness: at one row, with a sound dealer, the steering of the specification and no corrupt party, the coordinator gets a valid
signature with a positive chance in the mean, for each message below 2^32 bytes and all functions that read the tables. The host does not read φ. No rate
is shown, and the other premises of SecureInBytes are not claimed. In the proof the row is 8 of 8, key, matrix, direction, kappa^-1 and phi
are zero, the pair keys pass the code's test in Pool1, of which the claim does not speak, and SHAKE256 has one value. -/
def Relayed : Prop := ∃ (Y : Setup) (R : ℝ) (S : Finset (Party Y.ρ)) (last : Party Y.ρ), Y.ρ ∈ rows ∧ Y.Δ.Sound R ∧
  Y.rules = .spec Y.ρ.T Y.ρ.dev₂ ∧ Y.C = ∅ ∧ ∀ (C : Crated Y) V (φ : Form), C.Steers → (∀ g, Y.Drawn g → Vets g (V g (C.X g 0).H)) →
  ∀ M : Bytes, M.length < 2 ^ 32 → ∃ u : Y.Tables → ENNReal, Measurable u ∧
    (∀ g, Y.Drawn g → u g ≤ signs M ⟨φ, C.under V⟩ g (relay S 0 M last)) ∧ 0 < ∫⁻ g, u g ∂Measure.infinitePi fun z => (Streams.oracles Y.N z).toMeasure

end Refine.Glaze.Play
