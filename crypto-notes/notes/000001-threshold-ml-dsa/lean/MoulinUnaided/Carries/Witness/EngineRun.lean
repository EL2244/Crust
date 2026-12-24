import MoulinUnaided.Carries.Proof.Model.Simulator
import MoulinUnaided.Carries.Witness.EngineParty
import MoulinUnaided.Witness.EngineRun
/-! # Carries under an honest coordinator, part 2: Decode, whole runs, and what each test is for

A name that ends in `C` stands for the definition of `MoulinUnaided.Witness.EngineRun` without this letter. `cellsC` and `heldC` are
the new Decode. The common part of the reply still lists the sums of the digits, which no party reads and the written
Decode does not return. `Settled` speaks of the pairs of the layout. The coordinators in the proofs of `NeededC` name the
carry 0, and `FalseCarry` names another. No control opens a slot in round 3 or shows that the mask `pm` is needed. `hideC`, `plantTermC`
and `boundC` lie in `Proof/Model/Simulator`. -/
open _root_.Common Shared.Circuit.Stock Moulin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α σ : Type}

variable (t : Engine.Task G) (L : Layout G)
/-- Decode: the carry `κ = ⌈C/T⌉` for the sum `C` of the digits. -/
def carries (m : Party G → Body G) (p : Fin 192) : O := onCo (MirroredPick.carry #t.old) (∑ i ∈ t.old, (m i).ring (.x p))
/-- Decode: an opened slot has the value of its sum, less that slot of `Q κ`. -/
def cellsC (m : Party G → Body G) (p : Fin 192) (c : Cell) : Fp :=
  ∑ i ∈ t.old, (m i).cells p c - cell ((Engine.Q : ℤ) • carries t m p) c
/-- The common part of the reply to the messages `m`. -/
def commonC (m : Party G → Body G) : Body G where
  ring := ∑ i ∈ t.old, (m i).ring
  pr := ∑ i ∈ t.old, (m i).pr
  cells p c := if L.Shown t p c then cellsC t m p c else 0
  vals := sums t.old (m · |>.vals)
  y := ∑ i ∈ t.new, (m i).y
/-- The carries that go to party `j`, coefficient by coefficient: those of its pairs that have a hidden cell. -/
def heldC (m : Party G → Body G) (j : Party G) (p : Fin 192) (n : Cell) : Fp :=
  if p.val % #t.old = #{i ∈ t.old | i < j} ∧ ∃ c, ¬ L.Shown t p c then co (carries t m p) n else 0
/-- The whole reply to party `j`. The first three tosses are the values of the least party, and `g` is the toss that tests
the dealing. -/
def relayC (g : Coin) (m : Party G → Sent G) (j : Party G) : Got G :=
  ⟨commonC t L (m · |>.body), heldC t L (m · |>.body) j, ∑ i ∈ t.old, (m i).dealing (some j),
    ((m j).echo.bind fun _ => (t.old.sort (· ≤ ·)).head?.bind (m · |>.coin)).getD (0, 0, 1, 0),
    if (m j).echo = some .four then g else 0, none⟩
variable (D : Scene G)
/-- A run under the honest coordinator on the table samplers, with the steps `p j` at party `j`. -/
def honestRunC (g : Coin) (p : Party G → Steps G (Kept G)) : PMF (Party G → Option (Kept G)) :=
  lawD false (together (D.t.old ∪ D.t.new) (relayC D.t D.L g) 32 fun j =>
    (if j ∈ D.t.old then p j else newcomer j (D.t.to.getD 0)).run)
/-- **Room for the carry.** On all draws of the table samplers and for up to 128 parties, the value `sp` of Lemma 1 has
`T sp / Q` within `2^-20`, where the lemma asks for `1/4`. -/
def Room : Prop := ∀ (G : Setup) (D : Scene G) (τ : Party G → Tape G) p, G.Ok → D.t.Ok →
  (∀ j ∈ D.t.old, τ j ∈ (lawD false (taped j)).support) → let ph (k : Fin 176) := ∑ j ∈ D.t.old, D.phase (τ j).x k
  2 ^ 20 * D.T * Engine.size (D.dot p ph ph - ∑ j ∈ D.t.old, (τ j).ow D p + ∑ j ∈ D.t.old, (τ j).pm p) ≤ Engine.Q
/-- Under an honest coordinator the tests on sums never fail, and a run in which nobody stops early is settled. -/
def PassesC : Prop := ∀ (G : Setup) (D : Scene G) g (τ : Party G → Tape G) (c : Party G → Fin 3 → Coins G), Start D →
  (∀ j ∈ D.t.old, τ j ∈ (lawD false (taped j)).support) →
  let run (skip : Set Test) := honestRunC D g fun j => (τ j).replayC D j skip (c j)
  run ∅ = run {.e1, .e2, .binds, .claims, .ko, .e6, .e7} ∧
  (∀ k ∈ (run .univ).support, Halts D g (τ · |>.x) ∨ Settled D k) ∧
  ∀ k ∈ (run ∅).support, (∀ j ∈ D.t.old, (k j).isSome) → Settled D k

/-- A party stops at a test on its own masks with probability at most `1.97 · 10^-4`. -/
def DeclinesC : Prop := ∀ (G : Setup) (t : Engine.Task G) L j (sc : Crs G → Tape G → Coins G → Scene G), G.Ok → t.Ok → L.Fits t →
  j ∈ t.old → (∀ s τ c, (sc s τ c).s = s ∧ (sc s τ c).t = t ∧ (sc s τ c).L = L ∧ (sc s τ c).c1 = c.1 ∧
    ∀ cu gm, (sc s { τ with x.cu := cu, x.gm := gm } c).lane = (sc s τ c).lane) →
  mean (lawH 0 crs) (fun s => mean (lawD false (taped j)) fun τ => mean (PMF.uniformOfFintype (Coins G)) fun c =>
    if τ.GoesC (sc s τ c) j (challenge c.2.2) then 0 else 1) ≤ 197 / 1000000
/-- **Correctness.** An honest run of `T` parties is settled, but with probability `T · 1.97 · 10^-4` and that of the
program's own tests. -/
def CompletesC : Prop := ∀ (G : Setup) (t : Engine.Task G) L n g, G.Ok → t.Ok → L.Fits t → Plain t L n → #t.old ≤ 128 ∧
  1 ≤ #t.old * (197 / 1000000) + mean (lawH 0 crs) fun s => let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
    mean (honestRunC D g fun j => do D.partyC j (← drawn j)) (fun k => if Settled D k then 1 else 0) +
      mean (lawD false (family drawn)) fun x => if Halts D g x then 1 else 0
/-- **Correctness with pads.** Each value modulo the modulus of Ko can be named as a pad. The bound of `Completes`, where
the pads are zero, holds also for pads that sum to zero modulo that modulus, as zero-shares do. A pad may depend on
the common part of the first reply. -/
def PaddedC : Prop := (∀ y : O, ∃ v, padOf v = pos QK y) ∧
  ∀ (G : Setup) (t : Engine.Task G) L n g (v : Party G → Body G → Fin 192 → Cell → Fp), G.Ok → t.Ok → L.Fits t → Plain t L n →
  (∀ b, pos QK (∑ j ∈ t.old, padOf (v j b)) = 0) →
  1 ≤ #t.old * (197 / 1000000) + mean (lawH 0 crs) fun s => let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
    mean (honestRunC D g fun j => .mk (naming (v j) (do D.partyC j (← drawn j) : Steps G _).run))
      (fun k => if Settled D k then 1 else 0) + mean (lawD false (family drawn)) fun x => if Halts D g x then 1 else 0

/-- **Control.** Without the test `n`, some coordinator has a false value or parts that are too long accepted with probability at least `p`. -/
def NeededC (n : Test) (p : ℝ≥0∞) : Prop := ∃ (G : Setup) (D : Scene G) (j : Party G) (σ : Type) (h : Network G σ) (u : σ),
  D.Ok j ∧ D.s.Binding ∧ p + long false D.s ≤ unsound D j (copyC {n} D j) h u
/-- A network in which the other parties add nothing. It returns each message as the sum, and names the carry `κ` in round 3. -/
def echoing (κ : Fin 192 → Cell → Fp) : Network G ℕ := fun m n =>
  .pure (⟨m.body, if n = 2 then κ else 0, 0, (0, 0, 1, 0), 0, some (0, 0)⟩, n + 1)
/-- **Control** for the carry. Without E7, this coordinator has a false value accepted with probability at least `1/2` by the
carry 1. By the carry 0 the probability is at most that of a stop at the party's own tests. With all tests the carry 1 passes with
at most `2^-130.74`. Both upper bounds are up to `long`. -/
def FalseCarry : Prop := ∃ (G : Setup) (D : Scene G) (j : Party G), D.Ok j ∧ D.s.Binding ∧
  1 / 2 + long false D.s ≤ unsound D j (copyC {.e7} D j) (echoing fun _ n => if n = 0 then 1 else 0) 0 ∧
  unsound D j (copyC {.e7} D j) (echoing 0) 0 ≤ 197 / 1000000 + long false D.s ∧
  unsound D j (copyC ∅ D j) (echoing fun _ n => if n = 0 then 1 else 0) 0 ≤ pow2 (-130.74) + long false D.s
/-- **Control** on a party's tests of its own values. -/
def OwnNeededC : Prop := ∀ (G : Setup) (j : Party G), let p := (lawD false (taped j)).support
  (∃ τ ∈ p, ∀ D : Scene G, ¬ E2 1 (τ.pr D)) ∧
  ∃ τ ∈ p, ∀ (D : Scene G) c, τ.E4 (challenge c) ∧ ¬ Lines D j (τ.sentC D j (challenge c)) (challenge c) (τ.pr D)

/-- For an adversary that starts no run the terms for runs vanish, so the bound can be small. -/
def IdleC : Prop := ∀ (G : Setup) (F : Face G) (α : Type) H ρ (𝒜 : Adv F α) (U : Upper F) event,
  (∀ i s, (𝒜 i s).Calls (· matches .start ..) 0) → hideC ρ 𝒜 U event H = ρ.nb * 2 ^ (-135 : ℝ) ∧
  ((∀ i s s', 𝒜 i s = 𝒜 i s') → plantTermC ρ 𝒜 U event H = G.n / 2 ^ 294 ∧
    (ρ.nb ≤ 2 ^ 64 → G.n ≤ 2 ^ 64 → ∀ x, 0 ≤ x → boundC ρ 𝒜 U event H x ≤ 1 / 2 ^ 66 + 1.001 * x))
end MoulinUnaided.Engine.Witness
