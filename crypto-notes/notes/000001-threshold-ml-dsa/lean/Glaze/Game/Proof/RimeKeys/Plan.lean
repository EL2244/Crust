import Glaze.Game.Statement.RimeKeysClaims
import Glaze.Game.Proof.Generated.PlantPlan
/-! # The hops from Rime's key generation to shifted keys

The *caller* holds the adversary, the log and `control₇`. The *machine* answers its calls. It notes what happened on each view of round 1, and it raises
`stop` when a call comes out of order. Its four levels lead from the parties' code to the simulator.

1. The parties' code, where a run keeps its piece in place of its samples.
2. The digest and the padded image of `j` are uniform, and its coin and opening are drawn when they open.
3. Matrix and pair keys are written when `j` opens its coin, and the pieces are drawn before the game.
4. All processes of a party under one key share one state. -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Generated.Plant (Hash₃ OnHash)
variable {Γ : Setting} {R : ℕ}

inductive Inner (Γ : Setting)
  | hash (z : Hash₃ Γ) | ora (z : Ora₇ Γ.ρ) | ask (c : Option (Party Γ.ρ)) (x : Ask₇ Γ) | act (i : Party Γ.ρ) (run : ℕ) (x : Op₇ Γ)
abbrev Inner.Ans : Inner Γ → Type | hash z => Hashes₃ Γ z | ora z => z.Ans | ask _ x => x.Ans | act _ _ x => x.Ans
abbrev Result (Γ : Setting) := Data Γ.ρ × Bytes × Sig
abbrev Caller (Γ : Setting) := Prog (Inner Γ) Inner.Ans (Result Γ)
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (j : Party Γ.ρ) (n : Numbers) (Qr : ℕ) (tests : ℕ → Pair → Prop) (runs : Party Γ.ρ → ℕ)

/-! ## The caller -/
abbrev Top (Γ : Setting) (tests : ℕ → Pair → Prop) := Log (scheme₇ Γ tests) × (Party Γ.ρ → ℕ → Option (Run Γ.ρ))
def ruling : (x : Move (scheme₇ Γ tests)) → Top Γ tests → Prog (Inner Γ) Inner.Ans (x.Reply × Top Γ tests)
  | .oracle (.inl z), g => (·, g) <$> call (R := Inner.Ans) (.hash z)
  | .oracle (.inr z), g => (·, g) <$> call (R := Inner.Ans) (.ora z)
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (some ·, g) <$> call (R := Inner.Ans) (.ask c x) else pure (none, g)
  | .step i run x, (w, st) => if i ∉ C ∧ (model₇ Γ tests True runs n.Qa n.Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then do
      let (y, r) ← (control₇ True i x (st i run)).via fun o => call (R := Inner.Ans) (.act i run o)
      let notes := match y with | .loaded x => [.key x.k.pk] | _ => []
      pure (some (y, notes), w.add (.step i run x y notes), update st i (update (st i) run r))
    else pure (none, w, st)
def caller (A : Adversary (scheme₇ Γ tests) (Result Γ)) : Caller Γ :=
  Prod.fst <$> (A ((), fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none, fun _ => none) else none)).serve (ruling C n Qr tests runs)
    (⟨(), C.toList.map .corrupt⟩, fun _ _ => none)
/-- The points that a call can add to the tables. -/
def cost : Inner Γ → ℕ
  | .ora _ | .ask _ (.key ..) | .act _ _ (.ora _) | .act _ _ .toss | .act _ _ (.open _) => 1
  | .act _ _ (.coin _) => 4
  | .act _ _ (.hide ..) => 3
  | .act _ _ (.load _) => Γ.ρ.N
  | _ => 0

/-! ## The machine -/
structure Mach (Γ : Setting) (R : ℕ) extends Lab Γ R where
  /-- The secrets of runs, the boxes, and the states under keys: of each process up to level 3, and of each party at level 4. -/
  (coin op : Party Γ.ρ × ℕ → B32 := 0) (piece : Party Γ.ρ × ℕ → Pair := 0) (boxes : Party Γ.ρ × Data Γ.ρ → Option Pair := fun _ => none)
  (states : Party Γ.ρ × Data Γ.ρ × ℕ → Option (scheme₃ Γ).State := fun _ => none) (merged : Party Γ.ρ × Data Γ.ρ → Option (scheme₃ Γ).State := fun _ => none)
  /-- The runs that each party started, the digests of their coins, and the run of a party that opened its coin on a view. -/
  (tosses : Party Γ.ρ → ℕ := 0) (sent : Party Γ.ρ × ℕ → Option Dig := fun _ => none) (owner : Entries Γ.ρ × Party Γ.ρ → Option ℕ := fun _ => none)
  /-- The coins that were fixed when the view got its number, and salt and matrix. -/
  (coins : Entries Γ.ρ → Party Γ.ρ → B32 := 0) (seed : Entries Γ.ρ → Dig × Rho × Mat := 0)
  /-- The entries of round 3, the view and the images that were read when `j` opened, and the parties that opened. -/
  (made : Entries Γ.ρ × Party Γ.ρ → Option (Trail Γ.ρ × Option (Dig × Image)) := fun _ => none)
  (echo : Entries Γ.ρ → Option (Trail Γ.ρ × (Party Γ.ρ → Image)) := fun _ => none) (shown : Set (Entries Γ.ρ × Party Γ.ρ) := ∅)
  (logs : Data Γ.ρ → List (Event (scheme₃ Γ)) := fun _ => []) (stop : Prop := False)
namespace Mach
variable (m : Mach Γ R)
def halt (P : Prop) : Mach Γ R := { m with stop := m.stop ∨ P }
def read (z : Ora₇ Γ.ρ) : OnHash Γ (z.Ans × Mach Γ R) :=
  (m.table z).elim ((fun v => (v, { m with table := update m.table z (some v) })) <$> sample z.law) fun v => pure (v, m)
def write (z : Ora₇ Γ.ρ) (v : z.Ans) : Mach Γ R := { m with table := update m.table z (some v) }
def ask (c : Option (Party Γ.ρ)) (x : Ask₇ Γ) : OnHash Γ (x.Ans × Mach Γ R) := (fun r => (r.1, { m with board := r.2 })) <$> board (· ∈ C) c x m.board
def log (x : Data Γ.ρ) : Log (scheme₃ Γ) := ⟨(x.k, 0), m.logs x⟩
/-- The call comes in order. -/
def Allows : Inner Γ → Prop
  | .hash _ | .ora _ => True
  | .ask c x => (∀ i ∈ c, i ∈ C) ∧ match x with | .coins x _ => m.board.Certified x → m.boxes (j, x) ≠ none | _ => True
  | .act i run x => i ∉ C ∧ match x with
    | .ora _ | .sign _ | .check .. => True
    | .toss => m.tosses i < runs i ∧ m.sent (i, run) = none
    | .coin v => m.sent (i, run) = some (v i).digest ∧ (∀ v', m.owner (v', i) ≠ some run) ∧ m.owner (v, i) = none ∧ (i = j → m.count < R)
    | .hide t _ _ => let v := t.step 1
        m.owner (v, i) = some run ∧ m.number v ≠ none ∧ m.made (v, i) = none ∧ t.length = 2 ∧ ∀ l, (t.step 2 l).bytes = m.coins v l
    | .open t => let v := t.step 1
        m.owner (v, i) = some run ∧ (v, i) ∉ m.shown ∧ t.length = 3 ∧ m.made (v, i) = some (t.take 2, some ((t.step 3 i).digest, (t.step 3 i).hidden))
    | .keep x => let v := x.first
        m.owner (v, i) = some run ∧ (v, i) ∈ m.shown ∧ m.seed v = (x.salt, x.a) ∧ image x.a.2 (m.piece (i, run)) = x.images i ∧
        (∀ x' : Data Γ.ρ, x'.first = v → m.boxes (i, x') = none) ∧ (i = j → ∀ e ∈ m.echo v, ∀ l ≠ j, x.images l = e.2 l)
    | .load x => m.board.Certified x ∧ m.boxes (i, x) ≠ none ∧ m.boxes (j, x) ≠ none
    | .session x y => (i, x, process run) ∈ m.loaded → (model₃ Γ n.Qa n.Qs Qr).allows (m.log x) i run y ∧
        (y.isLeft → (∀ t, ¬ (m.log x).Started i run t) ∧ y matches .inl (.sign _))
/-- What the machine notes before the call. -/
def before : Inner Γ → Mach Γ R
  | .act i _ (.open t) => if i = j then { m with echo := update m.echo (t.step 1) (some (t, fun l => if l = j then 0 else imageOf m.table t l)) } else m
  | _ => m
/-- What the machine notes after the call. -/
def after : (y : Inner Γ) → y.Ans → Mach Γ R
  | .act i run .toss, d => { m with tosses := update m.tosses i (m.tosses i + 1), sent := update m.sent (i, run) (some d) }
  | .act i run (.coin v), _ => { m with owner := update m.owner (v, i) (some run) }
  | .act i _ (.hide t _ _), h => { m with made := update m.made (t.step 1, i) (some (t, h)) }
  | .act i _ (.open t), _ => { m with shown := insert (t.step 1, i) m.shown }
  | .act i run (.load x), _ => { m with loaded := insert (i, x, process run) m.loaded }
  | .act i run (.session x y), o => o.elim m fun o => { m with
      logs := update m.logs x (.step i run y o [] :: m.logs x)
      holder := match y, o with
        | .inr (.pool1 id .., _), (.line _, _) => update m.holder (i, x, id) (some (process run)) | _, _ => m.holder }
  | _, _ => m
/-- The step goes to the shared state: it is a command, a request for a pool, or a step of a pool that the process holds. -/
def Passes (i : Party Γ.ρ) (run : ℕ) (x : Data Γ.ρ) : Command (types Γ) ⊕ (scheme₃ Γ).In → Prop
  | .inl _ | .inr (.pool1 .., _) => True
  | .inr (z, _) => m.holder (i, x, poolOf z) = some (process run)
/-- A step of a session on the state `z`. -/
def stepOn (i : Party Γ.ρ) (run : ℕ) (x : Data Γ.ρ) (y : Command (types Γ) ⊕ (scheme₃ Γ).In) (z : (scheme₃ Γ).State) :
    OnHash Γ ((((scheme₃ Γ).Out × List (Note (types Γ))) × (scheme₃ Γ).State) × Mach Γ R) :=
  ((scheme₃ Γ).step i run y () z).serve (fun | .inl y, m => (·, m) <$> call y | .inr y, m => m.ask C (some i) (.coins x y)) m
end Mach
/-- The points that are written are free. -/
def Clean (m : Mach Γ R) (v : Entries Γ.ρ) (coins : Party Γ.ρ → B32) (rho : Rho) (salt : Dig) : Prop :=
  m.table (.salt v coins) = none ∧ m.table (.matrix rho) = none ∧ ∀ a b, m.board.keys (salt, a, b) = none
/-- The view gets its number, where `c` is the coin of `j`. -/
def numbering (k : ℕ) (X : Fin R → Made Γ.ρ) (v : Entries Γ.ρ) (c : B32) (m : Mach Γ R) : OnHash Γ (Mach Γ R) :=
  if h : m.count < R then
    let r : Fin R := ⟨m.count, h⟩; let coins := coinsOf j m.table v c; let x := X r
    let m' := { m with count := m.count + 1, number := update m.number v (some r), coins := update m.coins v coins }
    if 3 ≤ k then (fun salt => { (m'.write (.salt v coins) (salt, x.1.1)).write (.matrix x.1.1) x.1.2 with board := { m.board with
        keys := fun z => if z.1 = salt ∧ z.2.1 ≤ z.2.2 then some (x.2.2 z.2.1 z.2.2) else m.board.keys z } }.halt (¬ Clean m v coins x.1.1 salt)) <$>
      sample (Common.unif Dig)
    else pure m'
  else pure m
/-- The answer to a call at level `k`. -/
def answer (k : ℕ) (X : Fin R → Made Γ.ρ) : (y : Inner Γ) → Mach Γ R → OnHash Γ (y.Ans × Mach Γ R)
  | .hash z, m => (·, m) <$> call z
  | .ora z, m | .act _ _ (.ora z), m => m.read z
  | .ask c x, m => m.ask C c x
  | .act i _ (.sign x), m => m.ask C (some i) (.sign x)
  | .act i _ (.check l x), m => m.ask C (some i) (.check l x)
  | .act i run .toss, m => if 2 ≤ k ∧ i = j then (·, m) <$> sample (Common.unif Dig) else do
    let c ← sample (Common.unif B32); { m with coin := update m.coin (i, run) c }.read (.coin i c)
  | .act i run (.coin v), m => if i = j then do
      let c ← if 2 ≤ k then sample (Common.unif B32) else pure (m.coin (i, run))
      (c, ·) <$> numbering j k X v c (if 2 ≤ k then m.write (.coin j c) (v j).digest else m)
    else pure (m.coin (i, run), m)
  | .act i run (.hide t salt A), m => do
    let v := t.step 1
    let (y, m) ← m.read (.salt v (m.coins v)); let (A', m) ← m.read (.matrix y.2)
    let m := { m with seed := update m.seed v (y.1, y.2, A') }.halt (salt ≠ y.1 ∨ A ≠ A')
    let p ← if 3 ≤ k then pure ((m.number v).bind fun r => (X r).2.1 i) else sample (samples.map (piece test))
    p.elim (pure (none, m)) fun p => let m := { m with piece := update m.piece (i, run) p }
      if 2 ≤ k ∧ i = j then (some ·, m) <$> sample (Common.unif (Dig × Image)) else do
        let op ← sample (Common.unif B32)
        (fun r => (some (r.1.1, image A p + r.1.2), r.2)) <$> { m with op := update m.op (i, run) op }.read (.pad t i op)
  | .act i run (.open t), m => if 2 ≤ k ∧ i = j then (fun op => (op, m.write (.pad (t.take 2) j op)
      ((t.step 3 j).digest, (t.step 3 j).hidden - image (m.seed (t.step 1)).2.2 (m.piece (i, run))))) <$> sample (Common.unif B32)
    else pure (m.op (i, run), m)
  | .act i run (.keep x), m => pure (True, { m with boxes := update m.boxes (i, x) (some (m.piece (i, run))) })
  | .act i run (.load x), m => do
    let (pair, m) ← (each (M := Prog (Party Γ.ρ) fun _ => B32) _ call).serve (fun l m => m.ask C (some i) (.key x.salt l)) m
    let z := some (x.start i ((m.boxes (i, x)).getD 0) pair); let y := (i, x, process run)
    pure (True, if 4 ≤ k then { m with merged := update m.merged (i, x) ((m.merged (i, x)).or z) } else { m with states := update m.states y ((m.states y).or z) })
  | .act i run (.session x y), m => let p := (i, x, process run)
    if 4 ≤ k then (if p ∈ m.loaded then m.merged (i, x) else none).elim (pure (none, m)) fun z => if m.Passes i run x y then
        (fun r => (some r.1.1.1, { r.2 with merged := update r.2.merged (i, x) (some r.1.2) })) <$> m.stepOn C i run x y z
      else pure (some (.inner .refused, none), m)
    else (m.states p).elim (pure (none, m)) fun z =>
      (fun r => (some r.1.1.1, { r.2 with states := update r.2.states p (some r.1.2) })) <$> m.stepOn C i run x y z
def machine (k : ℕ) (X : Fin R → Made Γ.ρ) (y : Inner Γ) (m : Mach Γ R) : OnHash Γ (y.Ans × Mach Γ R) :=
  (fun r => (r.1, r.2.after y r.1)) <$> answer test C j k X y ((m.halt (¬ m.Allows C j n Qr runs y)).before j y)
/-- The result names data that `j` kept, no approval came under them, and no call came out of order. -/
def Mach.Won (m : Mach Γ R) (x : Data Γ.ρ) (M : Bytes) : Prop := ¬ m.stop ∧ m.boxes (j, x) ≠ none ∧
  ∀ i run r, (m.log x).Started i run (.sign r) → r.share = holding x.k → r.msg ≠ M
variable (R) in
def chance (k : ℕ) (D : Caller Γ) : ℝ := (world₃ Γ).Pr do
  let X ← sample (draws test R)
  let ((x, M, σ), m) ← D.serve (machine test C j n Qr runs k X) ({} : Mach Γ R)
  pure ((← accepts (world₃ Γ).hash 55 x.k.pk M σ) ∧ m.Won j x M)

/-! ## The hops -/
/-- A claim for the game itself. -/
def Games (claim : ∀ (Γ : Setting) (_test : Pair → Prop) (_ : Finset (Party Γ.ρ)) (_ : Party Γ.ρ) (_ : Numbers) (_Qr : ℕ) (tests : ℕ → Pair → Prop)
    (_runs : Party Γ.ρ → ℕ) (_ : Adversary (scheme₇ Γ tests) (Result Γ)) (_Q : ℕ), Prop) : Prop :=
  ∀ Γ test C j n Qr tests runs A, Square Γ → OneProgram test tests → j ∉ C → Counted₇ n A → claim Γ test C j n Qr tests runs A (n.q + 2 ^ 5 * n.qM)
/-- From level `k` to the next, for all callers that cost at most `Q`. The loss reads the runs of `j`. -/
def Hop (k : ℕ) (loss : (R Q : ℝ) → ℝ) : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) j n Qr runs D (Q : ℕ),
  Square Γ → j ∉ C → Hybrid.Paid cost D Q →
  chance (runs j) test C j n Qr runs k D ≤ chance (runs j) test C j n Qr runs (k + 1) D + loss (runs j) Q
/-- What caller and simulator cost. -/
def Costs : Prop := Games fun _ test C j n Qr tests runs A Q =>
  Hybrid.Paid cost (caller C n Qr tests runs A) Q ∧ (planting test C j n Qr tests runs A).Calls n.q n.qM
/-- **One view.** Calls come in order, but for collisions, late preimages and a coin that repeats. -/
def Agrees : Prop := Games fun _ test C j n Qr tests runs A Q => Hybrid.Paid cost (caller C n Qr tests runs A) Q →
  generated C n Qr tests runs A ≤ chance (runs j) test C j n Qr runs 1 (caller C n Qr tests runs A) + ((∑ i, runs i : ℕ) * Q / 2 ^ 256 + 4 * Q ^ 2 / 2 ^ 512)
def Hides : Prop := Hop 1 fun R Q => 4 * R * Q / 2 ^ 256
def Writes : Prop := Hop 2 fun R Q => 3 * R * Q / 2 ^ 256
def Merges : Prop := Hop 3 fun _ _ => 0
/-- The last level is the simulator beside the game with many keys. -/
def Simulated : Prop := Games fun _ test C j n Qr tests runs A _ =>
  chance (runs j) test C j n Qr runs 4 (caller C n Qr tests runs A) ≤ offered test C j n Qr (planting test C j n Qr tests runs A)

theorem plants_of (h₀ : Costs) (h₁ : Agrees) (h₂ : Hides) (h₃ : Writes) (h₄ : Merges) (h₅ : Simulated) : Plants := by
  intro Γ test tests C j n Qr runs A sq one hj cnt
  obtain ⟨paid, calls⟩ := h₀ Γ test C j n Qr tests runs A sq one hj cnt
  refine ⟨?_, calls⟩
  have a₁ := h₁ Γ test C j n Qr tests runs A sq one hj cnt paid
  have a₂ := h₂ Γ test C j n Qr runs _ _ sq hj paid
  have a₃ := h₃ Γ test C j n Qr runs _ _ sq hj paid
  have a₄ := h₄ Γ test C j n Qr runs _ _ sq hj paid
  have a₅ := h₅ Γ test C j n Qr tests runs A sq one hj cnt
  have le : (runs j : ℝ) ≤ (∑ i, runs i : ℕ) := by exact_mod_cast single_le_sum (f := runs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  unfold generationLoss
  have pos : (0 : ℝ) ≤ ((n.q + 2 ^ 5 * n.qM : ℕ) : ℝ) / 2 ^ 256 := by positivity
  have e : ((n.q + 2 ^ 5 * n.qM : ℕ) : ℝ) = n.q + 2 ^ 5 * n.qM := by push_cast; ring
  rw [← e]
  simp only [mul_div_assoc, mul_assoc] at *
  nlinarith [mul_le_mul_of_nonneg_right le pos]

end Glaze.Game.RimeKeys.Plant
