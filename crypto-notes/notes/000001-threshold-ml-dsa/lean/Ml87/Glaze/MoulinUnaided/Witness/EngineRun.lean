import Ml87.Glaze.MoulinUnaided.Witness.EngineParty
-- A copy of `MoulinUnaided.Witness.EngineRun`, cut to what is used here, for programs of at most 21 rounds.
/-! # The engine under an honest coordinator, part 2: whole runs

The relays that `Game/Witness` runs read `sums`, `cells`, `common` and `held`. The rest serves the proofs that these relays pass. A program may have 21 rounds,
the most that an accepted request of `Game/Statement/Engine` takes. -/
open _root_.Common Shared.Circuit.Stock Moulin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α σ : Type}

variable (t : Engine.Task G) (L : Layout G)
/-- The sums of the lists, place by place. -/
def sums (S : Finset (Party G)) (v : Party G → List Fp) : List Fp :=
  List.ofFn fun i : Fin (S.sup fun j => (v j).length) => ∑ j ∈ S, (v j).getD i 0
/-- The cells that the coordinator reads from the messages of Multiply. -/
def cells (m : Party G → Body G) (p : Fin 192) : Cell → Fp := cell (products #t.old (∑ i ∈ t.old, (m i).ring (.x p)))
/-- The common part of the reply to the messages `m`. -/
def common (m : Party G → Body G) : Body G where
  ring := ∑ i ∈ t.old, (m i).ring
  pr := ∑ i ∈ t.old, (m i).pr
  cells p c := if L.Shown t p c then cells t m p c else 0
  vals := sums t.old (m · |>.vals)
  y := ∑ i ∈ t.new, (m i).y
/-- The hidden cells that go to party `j`. -/
def held (m : Party G → Body G) (j : Party G) (p : Fin 192) (c : Cell) : Fp :=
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
program has `n` rounds, at most 21. -/
structure Plain (n : ℕ) : Prop where
  clear : ∀ cells g, All (fun f => ∀ p c, L.Shown t p c → f.1 (.inr (p, c)) = 0) (L.run cells g)
  runs : n ≤ 21 ∧ ∀ cells g, Runs (L.run cells g) n
  hand : ¬ t.new ⊆ t.old → n = 2 ∧ ∀ cells g toss say v k, L.run cells g = .step toss say v k → ∀ (val : Var → Fp) l,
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
variable (g : Coin) (x : Party G → FirstDraws G)
/-- The sums of the parties' random values. -/
def fresh (c : Spot) : Fp := ∑ j ∈ D.t.old, cell (D.phase (x j) c.1) c.2
/-- What party `i` holds from the dealing. -/
def handed (i : Party G) : Dealt := ∑ j ∈ D.t.old,
  D.dealing j (Sum.elim (fun c => cell (D.phase (x j) c.1) c.2) 0) (x j).loose (some i)
/-- The program on these values. -/
def ran : Option Results × Heard G × List (Form × Fp) := let val := D.L.exact (fresh D x); let g₀ := if D.t.to.isSome then g else 0
  truly val g (fun i => if i ∈ D.t.new then said g (handed D x i) else 0)
    (program D.L (fun p c => if D.L.Shown D.t p c then val (.inr (p, c)) else 0) g₀) ⟨g₀, 0, []⟩
/-- A test of the program itself ends the run on true values. -/
def Halts : Prop := (ran D g x).1 = none
end
/-- The program `p`, whose first reply has its hidden cells replaced by `v` of the reply's common part. -/
def naming (v : Body G → Fin 192 → Cell → Fp) : PartyProg G α → PartyProg G α
  | .ret a => .ret a
  | .coin n k => .coin n fun i => naming v (k i)
  | .ask (.draw l) k => .ask (.draw l) fun z => naming v (k z)
  | .ask (.send m) k => .ask (.send m) fun r => k { r with held := v r.body }
end MoulinUnaided.Engine.Witness
