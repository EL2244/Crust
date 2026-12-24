import Block.Engine.Witness.Party
import MoulinUnaided.Witness.EngineRun
/-! # The engine at both sets of constants under an honest coordinator, part 2: whole runs, and what each test is for -/
open _root_.Common Shared.Circuit.Stock Moulin MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export MoulinUnaided.Engine (Witness.Floods Witness.sums)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α σ : Type}

variable (t : Task G) (L : Layout G)
/-- The cells that the coordinator reads from the messages of Multiply. -/
def cells (m : Party G → Body G) (p : Fin 728) : Cell → Fp := cell (products #t.old (∑ i ∈ t.old, (m i).ring (.x p)))
/-- The common part of the reply to the messages `m`. -/
def common (m : Party G → Body G) : Body G where
  ring := ∑ i ∈ t.old, (m i).ring
  pr := ∑ i ∈ t.old, (m i).pr
  cells p c := if L.Shown t p c then cells t m p c else 0
  vals := sums t.old (m · |>.vals)
  y := ∑ i ∈ t.new, (m i).y
/-- The hidden cells that go to party `j`. -/
def held (m : Party G → Body G) (j : Party G) (p : Fin 728) (c : Cell) : Fp :=
  if p.val % #t.old = #{i ∈ t.old | i < j} ∧ ¬ L.Shown t p c then cells t m p c else 0
/-- The whole reply to party `j`. The first three tosses are the values of the least party, and `g` is the toss that tests
the dealing. -/
def relay (g : Coin) (m : Party G → Sent G) (j : Party G) : Got G :=
  ⟨common t L (m · |>.body), held t L (m · |>.body) j, ∑ i ∈ t.old, (m i).dealing (some j),
    ((m j).echo.bind fun _ => (t.old.sort (· ≤ ·)).head?.bind (m · |>.coin)).getD (0, 0, 1, 0),
    if (m j).echo = some .four then g else 0, none⟩
/-- Runs a program up to its next message or its end. -/
def upTo : PartyProg G α → PartyProg G (α ⊕ Sent G × (Got G → PartyProg G α))
  | .ret a => pure (.inl a)
  | .coin n k => .coin n fun i => upTo (k i)
  | .ask (.draw l) k => .ask (.draw l) fun z => upTo (k z)
  | .ask (.send m) k => pure (.inr (m, k))
/-- The parties `P` run side by side for at most `n` rounds. The run stops when a party sends nothing. -/
def together (P : Finset (Party G)) (hub : (Party G → Sent G) → Party G → Got G) :
    ℕ → (Party G → PartyProg G (Option α)) → PartyProg G (Party G → Option α)
  | 0, _ => pure fun _ => none
  | n + 1, p => do
    let r ← family fun j => if j ∈ P then upTo (p j) else pure (.inl none)
    if ∀ j ∈ P, (r j).isRight then
      together P hub n fun j => (r j).elim pure fun x => x.2 (hub (fun i => (r i).elim (fun _ => {}) (·.1)) j)
    else pure fun j => (r j).getLeft?.join
variable (D : Scene G)
/-- A run under the honest coordinator on the table samplers, with the steps `p j` at party `j`. -/
def honestRun (g : Coin) (p : Party G → Steps G (Kept G)) : PMF (Party G → Option (Kept G)) :=
  lawD false (together (D.t.old ∪ D.t.new) (relay D.t D.L g) 32 fun j =>
    (if j ∈ D.t.old then p j else newcomer j (D.t.to.getD 0)).run)
/-- On each path each opened formula meets `ok`. -/
def All (ok : Form → Prop) : Rounds G α → Prop
  | .done _ => True
  | .step _ _ v k => (∀ f ∈ v, ok f) ∧ ∀ h, All ok (k h)
/-- Each path has at most `n` rounds, and each path that gives outputs has `n`. -/
def Runs : Rounds G (Option α) → ℕ → Prop
  | .done b, n => b.isSome → n = 0
  | .step _ _ _ k, n => 0 < n ∧ ∀ h, Runs (k h) (n - 1)
/-- What an honest run asks of a program beyond the fit: no opened formula reads a cell that was opened at once, and the
program has `n` rounds, at most 16. In a resharing it has two, and the first opens the six weighted sums of the values at the point 0 before any other value. -/
structure Plain (n : ℕ) : Prop where
  clear : ∀ cells g signs, All (fun f => ∀ p c, L.Shown t p c → f.1 (.inr (p, c)) = 0) (L.run cells g signs)
  runs : n ≤ 16 ∧ ∀ cells g signs, Runs (L.run cells g signs) n
  hand : ¬ t.new ⊆ t.old → n = 2 ∧ ∀ cells g signs toss say v k, L.run cells g signs = .step toss say v k →
    ∀ (val : Var → Fp) l,
    vec (v.map fun f => f.on val + f.2) l = said g (fun p => (base L t p).on val, 0) l
/-- The scene at the start of a run. -/
def Start : Prop := G.Ok ∧ D.t.Ok ∧ (D.L.Fits D.t ∧ ∃ n, Plain D.t D.L n) ∧ D = ⟨D.s, D.t, D.L, 0, 0, 0, 0⟩ ∧ D.s.Rings
/-- Each party reaches the final check, shares sum to values with exact products, and each opened value is true. -/
def Settled (k : Party G → Option (Kept G)) : Prop := ∃ (a : Party G → Kept G) (fresh : Spot → Fp),
  let val := D.L.exact fresh
  (∀ j ∈ D.t.old ∪ D.t.new, k j = some (a j)) ∧
  (∀ v, InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown D.t p c) → ∑ j ∈ D.t.old, (a j).σ v = val v) ∧
  (∀ j ∈ D.t.old, (∀ p c, D.L.Shown D.t p c → (a j).cells p c = val (.inr (p, c))) ∧
    (∀ y ∈ (a j).seen, y.2 = y.1.on val + y.1.2) ∧ ∀ i ∈ D.t.old, (a i).out = (a j).out) ∧
  ∀ ρ ∈ D.t.to, (∀ p, ∃ F : Polynomial Fp, F.degree < G.t ρ ∧ F.eval 0 = (base D.L D.t p).on val ∧
    ∀ i ∈ G.on ρ, F.eval (node i) = (a i).given.1 p) ∧ ∀ l, ∃ F : Polynomial Fq, F.degree < G.t ρ ∧
      F.eval 0 = (∑ j ∈ D.t.old, (a j).lo.2.2 l : ℤ) ∧ ∀ i ∈ G.on ρ, F.eval (nodeq i) = (a i).given.2 l
/-- A program on the true values, with the toss `g` and the announced sums `y`. -/
def truly (val : Var → Fp) (g : Coin) (y : Party G → Fin 6 → Fp) : Rounds G α → Heard G → α × Heard G × List (Form × Fp)
  | .done b, h => (b, h, [])
  | .step toss say v k, h =>
    let h' : Heard G := ⟨if toss then g else h.g, if say then y else h.y, v.map fun f => f.on val + f.2⟩
    let r := truly val g y (k h') h'
    (r.1, r.2.1, v.zip h'.v ++ r.2.2)
section
variable (g : Coin) (signs : Signs) (x : Party G → FirstDraws G)
/-- The sums of the parties' random values. -/
def fresh (c : Spot) : Fp := ∑ j ∈ D.t.old, cell (D.phase (x j) c.1) c.2
/-- What party `i` holds from the dealing. -/
def handed (i : Party G) : Dealt := ∑ j ∈ D.t.old,
  D.dealing j (Sum.elim (fun c => cell (D.phase (x j) c.1) c.2) 0) (x j).loose (some i)
/-- The program on these values. -/
def ran : Option Results × Heard G × List (Form × Fp) := let val := D.L.exact (fresh D x); let g₀ := if D.t.to.isSome then g else 0
  truly val g (fun i => if i ∈ D.t.new then said g (handed D x i) else 0)
    (program D.L (fun p c => if D.L.Shown D.t p c then val (.inr (p, c)) else 0) g₀ signs) ⟨g₀, 0, []⟩
/-- A test of the program itself ends the run on true values. -/
def Halts : Prop := (ran D g signs x).1 = none
end
/-- The public signs of a run, from the parties' values `c` for the first three tosses. -/
def tossed (c : Party G → Fin 3 → Coins G) : Signs := (D.t.old.sort (· ≤ ·)).head?.elim 0 fun j => (c j 0).1.2
/-- Under an honest coordinator the tests on sums never fail, and a run in which nobody stops early is settled. -/
def Passes : Prop := ∀ (G : Setup) (D : Scene G) g (τ : Party G → Tape G) (c : Party G → Fin 3 → Coins G), Start D →
  (∀ j ∈ D.t.old, τ j ∈ (lawD false (taped j D.L.block)).support) →
  let run (skip : Set Test) := honestRun D g fun j => (τ j).replay D j skip (c j)
  run ∅ = run {.e1, .e2, .binds, .claims, .ko, .e6, .e7} ∧
  (∀ k ∈ (run .univ).support, Halts D g (tossed D c) (τ · |>.x) ∨ Settled D k) ∧
  ∀ k ∈ (run ∅).support, (∀ j ∈ D.t.old, (k j).isSome) → Settled D k

/-- A party stops at a test on its own masks with probability at most `4.1 · 10^-4`. This is the figure of a block, and it
is stated for both sets of constants. The model with no block has `1.97 · 10^-4`. -/
def Declines : Prop := ∀ (G : Setup) (t : Task G) L j (sc : Crs G → Tape G → Coins G → Scene G), G.Ok → t.Ok → L.Fits t →
  j ∈ t.old → (∀ s τ c, (sc s τ c).s = s ∧ (sc s τ c).t = t ∧ (sc s τ c).L = L ∧ (sc s τ c).c1 = c.1 ∧
    ∀ cu gm, (sc s { τ with x.cu := cu, x.gm := gm } c).lane = (sc s τ c).lane) →
  mean (lawH 0 crs) (fun s => mean (lawD false (taped j L.block)) fun τ => mean (PMF.uniformOfFintype (Coins G)) fun c =>
    if τ.Goes (sc s τ c) j (challenge c.2.2) then 0 else 1) ≤ 41 / 100000
/-- The probability that a test of the program itself ends an honest run. -/
def halting (g : Coin) : ℝ≥0∞ := mean (lawD false (family (drawn · D.L.block))) fun x =>
  mean (PMF.uniformOfFintype (Coins G)) fun c => if Halts D g c.1.2 x then 1 else 0
/-- **Correctness.** An honest run of `T` parties is settled, but with probability `T · 4.1 · 10^-4` and that of the
program's own tests. -/
def Completes : Prop := ∀ (G : Setup) (t : Task G) L n g, G.Ok → t.Ok → L.Fits t → Plain t L n → #t.old ≤ 128 ∧
  1 ≤ #t.old * (41 / 100000) + mean (lawH 0 crs) fun s => let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
    mean (honestRun D g fun j => do D.party j (← drawn j L.block)) (fun k => if Settled D k then 1 else 0) +
      halting D g
/-- The program `p`, whose first reply has its hidden cells replaced by `v` of the reply's common part. -/
def naming (v : Body G → Fin 728 → Cell → Fp) : PartyProg G α → PartyProg G α
  | .ret a => .ret a
  | .coin n k => .coin n fun i => naming v (k i)
  | .ask (.draw l) k => .ask (.draw l) fun z => naming v (k z)
  | .ask (.send m) k => .ask (.send m) fun r => k { r with held := v r.body }
/-- **Correctness with pads.** Each value modulo the modulus of Ko can be named as a pad. The bound of `Completes`, where
the pads are zero, holds also for pads that sum to zero modulo that modulus, as zero-shares do. A pad may depend on
the common part of the first reply. -/
def Padded : Prop := (∀ y : O, ∃ v, padOf v = pos QK y) ∧
  ∀ (G : Setup) (t : Task G) L n g (v : Party G → Body G → Fin 728 → Cell → Fp), G.Ok → t.Ok → L.Fits t → Plain t L n →
  (∀ b, pos QK (∑ j ∈ t.old, padOf (v j b)) = 0) →
  1 ≤ #t.old * (41 / 100000) + mean (lawH 0 crs) fun s => let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
    mean (honestRun D g fun j => .mk (naming (v j) (do D.party j (← drawn j L.block) : Steps G _).run))
      (fun k => if Settled D k then 1 else 0) + halting D g

/-- The probability that the steps `p` pass the final check while the account that the simulator reads is false. -/
def unsound (j : Party G) (p : Steps G (Kept G)) (h : Network G σ) (u : σ) : ℝ≥0∞ := mean (flows false h (logged p) u) fun r =>
  if ∃ kept ∈ r.1.1, ∃ y ∈ r.1.2, ∃ k ∈ y.2.2, D.Reads j y.1 y.2.1 k ∧ ¬ D.Sound y.1 y.2.1 y.2.2 kept then 1 else 0
/-- **Control.** Without the test `n`, some coordinator has a false value or parts that are too long accepted with probability at least `p`, at the
constants of a block. The proofs take a layout of one ciphertext, and the control on E2 uses projection 2. -/
def Needed (n : Test) (p : ℝ≥0∞) : Prop := ∃ (G : Setup) (D : Scene G) (j : Party G) (σ : Type) (h : Network G σ) (u : σ),
  D.L.block = true ∧ D.Ok j ∧ D.s.Binding ∧ p + long false D.s ≤ unsound D j (copy {n} D j) h u
/-- **Control** on the tests E3 and E4. -/
def RangesNeeded : Prop := ∀ (G : Setup) (j : Party G) b, let p := lawD false (taped j b)
  (∀ (l : Fin 3) (d : Fin 8), d ≠ 0 →
    Floods (9 * 2 ^ 152) (claimMargin b) (p.map fun τ => (τ.x.cu l d, co (nth τ.x.gm (12 + 8 * l + d)) 0))) ∧
  ∀ r, ∀ n < 16384, Floods (3 * 2 ^ 47) (17 * 2 ^ 15) (p.map fun τ => (co (τ.cu 0 r) n, co (τ.mask (.lk r)) n)) ∧
    Floods (3 * 2 ^ 47) (17 * 2 ^ 15) (p.map fun τ => (co (τ.cu 1 r) n, co (τ.noise (.ko r)) n))
/-- **Control** on a party's tests of its own values. -/
def OwnNeeded : Prop := ∀ (G : Setup) (j : Party G) b, let p := (lawD false (taped j b)).support
  (∃ τ ∈ p, ∀ D : Scene G, ¬ E2 b 1 (τ.pr D)) ∧ (∃ τ ∈ p, ∀ D : Scene G, projCap b < ∑ r, τ.pr D 0 r ^ 2) ∧
  ∃ τ ∈ p, ∀ (D : Scene G) c, τ.E4 (challenge c) ∧ ¬ Lines D j (τ.sent D j (challenge c)) (challenge c) (τ.pr D)

/-- For an adversary that starts no run the terms for runs vanish, so the bound can be small. -/
def Idle : Prop := ∀ (G : Setup) (F : Face G) (α : Type) H ρ (𝒜 : Adv F α) (U : Upper F) event,
  (∀ i s, (𝒜 i s).Calls (· matches .start ..) 0) → hide ρ 𝒜 U event H = ρ.nb * 2 ^ (-135 : ℝ) ∧
  ((∀ i s s', 𝒜 i s = 𝒜 i s') → plantTerm ρ 𝒜 U event H = G.n / 2 ^ 294 ∧
    (ρ.nb ≤ 2 ^ 64 → G.n ≤ 2 ^ 64 → ∀ x, 0 ≤ x → bound ρ 𝒜 U event H x ≤ 1 / 2 ^ 66 + 1.0012 * x))
end MoulinBlock.Engine.Witness
