import ExactSeeds.Joined.Statement.WholeCalls
import ExactSeeds.Joined.Statement.WholeMoved
/-! # One run of the game with many keys, and of the whole game

A coordinator makes a key with the holders, and then prepares a batch and signs under this key. In the whole game it first relays a
set-up, and all holders admit their runs. The claims show that these steps pass in turn among nine holders, at counts within the caps
of the figures. `KeySigns` is in the game with many keys, and the claims on the whole game are in the moved games that `WholeDeployed`
bounds.

**Limits.**
* A signature is shown unless the key is *odd*: its matrix misses the premise `Further.Regular`, or less than three quarters of its
  challenges are calm. No claim says how many keys are odd under a given hash. `NeverOdd` has one matrix, and in its proof one
  challenge, of weight one, where SampleInBall runs out of bytes. ML-DSA is easy to forge there, and no run with a challenge
  of weight 49 is shown. The chance 1/8 is the rate of one pass, although 32 attempts run.
* The game with many keys has ideal streams, and beside corrupt holders the coordinator names one table of known streams itself.
* In the whole game all holders are honest, and `F` and the function under pair keys are uniform functions. Streams are read as exact
  values, which no layout of bytes meets. The nine names of runs allow one set-up. The coordinator is fixed before `F` and reads no
  message of the set-up, so `Transfers` carries honest runs and no adversary.
* The coordinator is some program, and its work is not bounded. The counts leave out the asks that name streams, approve, fail,
  close, drop and restart, and the messages of the set-up. No clause counts attempts. Circuits are shown to exist and are not written. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common
open Shares (Engine)
open SeedEngine.Setting (real)
open SeedEngine.Setup.Setting (Serves Wire above wired atHolders)
open scoped BigOperators

namespace Suite
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (H : Bytes → Out) (C : Finset G.H) {α : Type}
variable (S) in
/-- A test of the result, of what the parties have stored, and of their state under each key. -/
abbrev Test (α : Type) := α → S.Memory → ((kid : S.Kid) → kid.J.State) → Prop
/-- The chance of a test in the game with many keys. -/
def keysChance (B : S.Caller α) (φ : S.Test α) : ℝ := (real S.X).Pr do
  let (a, m, w) ← B.serve (host call C (apart H C)) (⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none)
  pure (φ a m fun kid => (w kid).elim (.start _) (·.1.1))
/-- All honest parties have stored their points of one short key with the image `t`, on polynomials of degree `f`. -/
def Stored : S.Test (S.Kid × Bytes × Sig) := fun a m _ => ∃ (s : Pair) (named : G.H → G.Wires), size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧
  a.1.pk.2 = image a.1.pk.1.2 s ∧ ∀ i ∉ C, m.keys i a.1 = some fun c w => if Shares.Wire.batch c w = none then
    Engine.wires (Shares.Wire.value a.1.pk.1.2 s (Held.empty noRule)) named (some i) c w else 0
/-- The parties have also signed the message and given the signature under this key, and the verifier accepts it. -/
def Issued : S.Test (S.Kid × Bytes × Sig) := fun a m st => Stored C a m st ∧ (st a.1).Signed C a.2.1 ∧
  (st a.1).GivenOn H C a.1.pk (fun i => (m.keys i a.1).getD 0) a.2.1 a.2.2 ∧
  accepts (LowerBounds.Exact.fixedHash H) 55 (.of a.1.pk.1 a.1.pk.2) a.2.1 a.2.2 = pure True
/-- The key is odd for the message: its matrix misses the premise, or less than three quarters of the challenges are calm. -/
def Odd (kid : S.Kid) (msg : Bytes) : Prop := ¬ Further.Regular ((Γ.f + 1) * 1023) kid.pk.1.2 ∨
  ∃ mu, digest (LowerBounds.Exact.fixedHash H) (.of kid.pk.1 kid.pk.2) msg = pure mu ∧ Further.calm H kid.pk.2 mu < 3 / 4
/-- A signature on `msg` is issued, or the key is odd for `msg`. -/
def Served (msg : Bytes) : S.Test (S.Kid × Bytes × Sig) := fun a m st => a.2.1 = msg ∧ (Issued H C a m st ∨ Odd H a.1 msg)

/-- The asks that name known streams under a key take the tables `κ`. -/
def retell (κ : (kid : S.Kid) → kid.J.E.Table × G.Streams) : (c : S.Calls) → S.Caller (S.Answers c)
  | .inr (.under kid (.inr (.fix ..))) => call (R := S.Answers) (.inr (.under kid (.inr (.fix (fun _ => (κ kid).1) (κ kid).2 0))))
  | c => call c
/-- The program on the known streams `κ₀` for key generation and `κ` under keys. -/
def onKnown (κ₀ : S.E.Table) (κ : (kid : S.Kid) → kid.J.E.Table × G.Streams) (B : S.Caller α) : S.Caller α :=
  call (R := S.Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => B.via (retell κ)
/-- The test reads the memories of the parties, and not the tables that were named. -/
def Test.Blind (φ : S.Test α) : Prop := ∀ a m st st', (∀ kid, (st kid).party = (st' kid).party) → φ a m st → φ a m st'

variable (Y : S.Keyring) {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
/-- The chance of a test in the whole game. -/
def wholeChance (B : Prog (Acts S P W) (Acts.Ans W) α) (φ : S.Test α) : ℝ := wired (above T S.X F do
  let (a, m, w) ← B.serve (parties Y W call C fun kid => onStore Y H C kid (streamed Y W kid))
    (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)
  pure (φ a m fun kid => (w kid).1))
/-- The coordinator relays a set-up on the terms `τ`, where holder `j` runs as `run j`, all holders admit their runs, and `B` follows. -/
def afterSetUp (τ : P.Terms) (run : P.H → P.Id) (c₀ : W.κ.CT) (B : S.Caller α) : Prog (Acts S P W) (Acts.Ans W) α := do
  let say (c : Wire W) := call (R := Acts.Ans W) (.inl (.inl (.inl c)))
  let salts ← atHolders τ fun j => say (.start (run j) j τ)
  let cts ← atHolders τ fun j => say (.name (run j) fun l => (salts l).getD (Classical.arbitrary _))
  let sent ← atHolders τ fun j => say (.deal (run j) fun l => ((cts l).bind (·.2 j)).getD c₀)
  let macs ← atHolders τ fun j => say (.echo (run j) fun U => (sent (P.maker τ U)).getD 0 j U)
  let _ ← atHolders τ fun j => some <$> say (.finish (run j) fun l => (macs l).getD 0 j)
  univ.toList.forM fun j : S.E.H => call (R := Acts.Ans W) (.inl (.inr (S.holder.symm j, run (T.same j))))
  B.via fun c => call (R := Acts.Ans W) (.inr c)
instance : Fintype (P.Dg → Y.keying.Fn) := inferInstance
instance : Fintype P.Known := @Pi.instFintype _ _ (Classical.decEq _) inferInstance fun z => SeedEngine.Setup.Setting.Label.fin P z
instance : Fintype (P.K → P.Known) := inferInstance
/-- The mean chance of a test after the set-up, over uniform functions in place of `F` and of the function under pair keys. -/
def meanChance (τ : P.Terms) (run : P.H → P.Id) (c₀ : W.κ.CT) (B : S.Caller α) (φ : S.Test α) : ℝ :=
  𝔼 F : P.Dg → Y.keying.Fn, 𝔼 F' : P.K → P.Known, wholeChance H C Y T F { W with F := F' } (afterSetUp Y T _ τ run c₀ B) φ
end Suite
open Suite

/-- **The whole game plays as the game with many keys,** after an honest set-up among honest holders, on uniform functions. A
chance that holds on all known streams holds there too, but for one failure of decapsulation for each slot. -/
def Transfers : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (W : P.Wiring) (k : ℕ) (τ : P.Terms) (run : P.H → P.Id)
    (c₀ : W.κ.CT) (α : Type) (B : S.Caller α) (φ : S.Test α) (c : ℝ), P.Ok → S.Fits expandA ∅ k → (∀ A, (S.J A).Fits A ∅ k) →
    G.Fits ∅ k → Y.Reads 0 0 → T.fits τ → Set.InjOn run (P.holders τ) → φ.Blind →
    (∀ κ₀ κ, c ≤ keysChance H ∅ (onKnown κ₀ κ B) φ) →
  c - Fintype.card P.Slot * W.κ.failure ≤ meanChance H ∅ Y T W τ run c₀ B φ
/-- Counts of `2³⁰`, with one input for key generation and one for a batch. -/
def fewKeys : SeedEngine.Setting.Counts := ⟨2 ^ 30, 2 ^ 30, 2 ^ 30, 2 ^ 30, 1⟩
def fewUnder : Counts := ⟨fewKeys, 2 ^ 30, 2 ^ 30, 2 ^ 30, 2 ^ 30⟩
/-- The premises for no corrupt holder, the sizes of `KeysMet`, and the caps of the figures at these counts. -/
def Suite.Full {Γ : Profile} {G : Engine Γ} (S : Suite Γ G) (expandA : Rho → Mat) : Prop :=
  G.Fits ∅ (q ^ 11) ∧ S.Fits expandA ∅ (q ^ 11) ∧ S.E.Paired 256 ∧ S.E.Rings 256 S.X.used ∧ S.K.c = 6308 ∧ S.K.g = 630 ∧
    Fintype.card S.E.Place ≤ 2 ^ 20 ∧ (∀ ν, ∃ x z, S.X.parse x = some z ∧ z.salt = ν ∧ z.prog.last ≤ 78 ∧ z.prog.nodeChance < 1 / 2 ^ 200) ∧
    fewKeys.Capped S.X ∧ Sized S.J 256 fewUnder ∧ ∀ A, (S.J A).Fits A ∅ (q ^ 11) ∧ Fintype.card (S.J A).E.Place ≤ 2 ^ 28 ∧
      (∃ x, (S.J A).order x ≠ none) ∧ ∀ x z, (S.J A).X.parse x = some z → z.prog.last ≤ 151
/-- Nine holders, `f = 4`, the design's slots, and kept parts that may be carried. -/
def Nine (Γ : Profile) : Prop := Γ.σ = design ∧ Γ.N = 9 ∧ Γ.f = 4 ∧ Γ.carry = true
/-- **A key is made, and a signature comes out under it** unless the key is odd. One suite serves each hash, message and corrupt set. -/
def KeySigns : Prop := ∃ Γ, Nine Γ ∧ ∀ expandA : Rho → Mat, ∃ (G : Engine Γ) (S : Suite Γ G), S.Full expandA ∧
  ∀ (H : Bytes → Out) (msg : Bytes) (C : Finset G.H) (U : SeedEngine.Sets G.H Γ.f), C ⊆ U.1 →
  ∃ B : (S.under C U).Forger, Suite.Keeps B fewKeys fewUnder ∧
    1 - 1 / 2 ^ 60 ≤ keysChance (S := S.under C U) H C B (Stored (S := S.under C U) C) ∧
      1 / 8 ≤ keysChance (S := S.under C U) H C B (Served (S := S.under C U) H C msg)

namespace Installation
variable {Γ : Profile} (I : Installation Γ) (U : SeedEngine.Sets I.G.H Γ.f) (H : Bytes → Out) (τ : I.P.Terms) (run : I.P.H → I.P.Id)
  (c₀ : I.W.κ.CT)
/-- The moved data for no corrupt party, with `F` and `F'` as the keyed functions of the deployment. -/
abbrev honest (F : I.P.Dg → I.Y.keying.Fn) (F' : I.P.K → I.P.Known) : Installation Γ :=
  Installation.under { I with F := F, W := { I.W with F := F' } } ∅ U
/-- The mean chance of a test in these games after the set-up, over uniform keyed functions. -/
def meanChance {α : Type} (B : (I.under ∅ U).S.Caller α) (φ : (I.under ∅ U).S.Test α) : ℝ := 𝔼 F, 𝔼 F', let I' := I.honest U F F'
  wholeChance (S := I'.S) H (I.holders ∅) I'.Y I'.T I'.F I'.W (afterSetUp (S := I'.S) I'.Y I'.T I'.W τ run c₀ B) φ
/-- The mean chance of a win. -/
def meanGame (cap : ℕ) (strong : Bool) (B : (I.under ∅ U).S.Forger) : ℝ := 𝔼 F, 𝔼 F', let I' := I.honest U F F'
  wholeGame (S := I'.S) I'.Y I'.T I'.F I'.W H (I.holders ∅) cap strong (afterSetUp (S := I'.S) I'.Y I'.T I'.W τ run c₀ B)
end Installation
/-- One deployment among nine holders, with a set-up at the sizes of `Setup.AtSize`, meets the premises of `WholeDeployed` and has the
property `ψ`, for each ExpandA, each three hashes of the set-up and each KEM. No premise reads the KEM or the keyed functions. -/
def OnNine (ψ : ∀ {Γ : Profile} (I : Installation Γ), I.P.Terms → (I.P.H → I.P.Id) → Prop) : Prop :=
  ∃ Γ, Nine Γ ∧ ∀ expandA : Rho → Mat, ∃ (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting),
    S.Full expandA ∧ Fintype.card Y.Key = 2 ^ 256 ∧ Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧
    Fintype.card P.Id = 9 ∧ Fintype.card P.H = 9 ∧
    ∀ h₁ h₂ h₃, let P' : SeedEngine.Setup.Setting := { P with hashName := h₁, hashKey := h₂, hashList := h₃ }
      ∃ (T : Serves S.E Y.keying P') (τ : P'.Terms) (run : P'.H → P'.Id), ∀ F W, let I : Installation Γ := ⟨G, S, Y, P', T, F, W⟩
        I.Fits expandA ∅ (q ^ 11) 0 0 ∧ ψ I τ run
/-- **One run of the whole game,** from the set-up to a signature, for each hash, message and set of the proof. -/
def WholeSigns : Prop := OnNine fun I τ run => ∀ H msg U, ∃ B : (I.under ∅ U).S.Forger, ∀ c₀,
  Attacker.Keeps (afterSetUp _ (I.under ∅ U).T (I.under ∅ U).W τ run c₀ B) fewKeys fewUnder 0 ∧
  1 - 1 / 2 ^ 60 - 81 * I.W.κ.failure ≤ I.meanChance U H τ run c₀ B (Stored (S := (I.under ∅ U).S) (I.holders ∅)) ∧
  1 / 8 - 81 * I.W.κ.failure ≤ I.meanChance U H τ run c₀ B (Served (S := (I.under ∅ U).S) H (I.holders ∅) msg)
/-- **Control: the whole game can be won.** A forger within the counts, with no bound on its work, wins the ordinary and the strong
game. It asks each holder for one start, so by `OneCap` it also wins the game with a cap of one name. The counts are
stated on the deployment's own function under pair keys, and no claim carries them to the others in the mean. In the proof it relays the set-up,
runs key generation and finds a short key. -/
def WholeWins : Prop := OnNine fun I τ run => ∀ H U cap strong, ∃ B : (I.under ∅ U).S.Forger, ∀ c₀,
  Attacker.Keeps (afterSetUp _ (I.under ∅ U).T (I.under ∅ U).W τ run c₀ B) fewKeys fewUnder 0 ∧
  (∀ i, (afterSetUp _ (I.under ∅ U).T (I.under ∅ U).W τ run c₀ B).Calls
    (Acts.mark fun | .inr (.start j _) => j = i | _ => false) 1) ∧
  1 - 1 / 2 ^ 68 - 81 * I.W.κ.failure ≤ I.meanGame U H τ run c₀ cap strong B
/-- **Some keys are never odd.** There are a matrix and an answer such that, under each hash that gives this answer on strings of 48
bytes, no key with this matrix is odd at `f = 4`. The hash is free elsewhere, so the verifier computes the high bits again. -/
def NeverOdd : Prop := ∃ (A : Mat) (o : Out), ∀ H : Bytes → Out, (∀ x : Bytes, x.length = 48 → H x = o) →
  ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (kid : S.Kid) (msg : Bytes), Γ.f = 4 → kid.pk.1.2 = A → ¬ Odd H kid msg
end ExactSeeds.Joined
