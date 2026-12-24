import AllLive.Proof.Plan.Facts
/-! # The box of nonces: games on the simulator's interface, and the steps to the two lattice problems -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function Real
open Finset hiding image
open Rime (B Challenge Cells)
open Inner (Call Shown Caller Cover look points cellsAt steered)

/-- What is drawn at the start: the seed and matrix, all pieces, and whether the game is lost already. -/
structure Start (r : Row) where (a : Rho × Mat) (x : r.Party → Pair) (lost : Bool)
variable {r : Row}
def Start.t (k : Start r) : Vec 6 Fq := image k.a.2 (∑ i, k.x i)
def Start.pk (k : Start r) : PK := .of k.a k.t
def Start.shown (k : Start r) (C : Finset r.Party) : Shown r := (k.a, k.t, fun i => if i ∈ C then k.x i else 0)
/-- All pieces are dealt, and the game is lost if the dealer aborts. -/
def startDealt (r : Row) : PMF (Start r) := do
  let a ← unif (Rho × Mat); let x ← each r.N fun i => r.dealtLaw i 32
  pure ⟨a, fun i => (x i).getD 0, decide (∃ i, x i = none)⟩
/-- The pieces of `S` are drawn once. The game is lost if a piece fails, and with `guard` if the matrix is not good. -/
def startOnce (S : Finset r.Party) (guard : Bool) : PMF (Start r) := do
  let a ← unif (Rho × Mat); let x ← each r.N fun i => if i ∈ S then some <$> r.pieceLaw i else r.dealtLaw i 32
  pure ⟨a, fun i => (x i).getD 0, decide ((∃ i, ∀ y ∈ x i, ¬ r.Passes y) ∨ guard ∧ ¬ Good a.2)⟩
/-- If the game is not lost, the matrix is good and all pieces pass. -/
def Sound (σ : PMF (Start r)) : Prop := ∀ k ∈ σ.support, ¬ k.lost → Good k.a.2 ∧ ∀ i, r.Passes (k.x i)
abbrev BoxGame (r : Row) := Game (Shown r) (Call.Reply (r := r)) (Bytes × Sig)
/-- The hash, with the inputs of 48 bytes read from a table if there is one. -/
def base (g : Option Table) (y : Bytes) : P Out := match g with
  | some g => if y.length = 48 then pure (g fun i => y.getD i 0) else call y
  | none => call y
/-- The pick from eight values under a table. -/
def pickOn (g : Table) (t : Vec 6 Fq) (X : Cells) (o : Fin 8 → Out) : Option Pick :=
  (r.choose t X fun j => g.at (o j)).map fun j => ⟨take 48 (o j), g.at (o j)⟩
variable (C : Finset r.Party) (qs : ℕ)

/-! ## Games that hold the nonces -/
namespace Held
structure Content (r : Row) where
  (mu : Dig) (y : r.Party → Option (Fin r.K → Pair)) (picks : Option (Fin r.K → Option Pick)) (spoilt : Bool)
  (flags : r.Party → Option (Fin r.K → Bool)) (asked : r.Party → Option (Finset (Fin r.K)))
structure State (r : Row) where (k : Start r) (g : Option Table) (contents : List (Content r)) (set : Cover)
def Room (l : List (Content r)) (i : r.Party) : Prop := l.countP (fun c => (c.y i).isSome) < qs
def Content.Released (c : Content r) (k : Fin r.K) : Prop := ∀ i ∉ C, ∃ want ∈ c.asked i, k ∈ want
/-- The box with exact nonces and pads. If `fresh` holds, a completion draws the values at its points and sets them. -/
def answer (fresh : Bool) : (x : Call r) → State r → P (x.Reply × State r)
  | .f y, s => (·, s) <$> look (base s.g) s.set y
  | .start mu, s => pure ((), { s with contents := s.contents ++ [⟨mu, fun _ => none, none, false, fun _ => none, fun _ => none⟩] })
  | .bind m i off, s => match s.contents[m]? with
    | some c => if ¬ s.k.lost ∧ i ∉ C ∧ c.y i = none ∧ Room qs s.contents i then do
        let y ← sample (each r.K fun _ => nonceLaw r)
        let w (k : Fin r.K) := image s.k.a.2 (y k); let c := { c with y := update c.y i (some y) }
        if ¬ c.spoilt ∧ ∀ j ∉ C, (c.y j).isSome then do
          let X (k : Fin r.K) := cellsAt s.k.a.2 (off k) (w k)
          let o ← if fresh then sample (unif _) else each r.K fun k => each 8 fun j => base s.g (points c.mu (X k) j)
          let picks ← each r.K fun k => (fun cs => (r.choose s.k.t (X k) cs).map fun j => (⟨take 48 (o k j), cs j⟩ : Pick)) <$>
            Inner.challenges (base s.g) (o k)
          pure (some fun k => r.cell (w k), { s with
            contents := s.contents.set m { c with picks := some picks }
            set := if fresh then s.set.puts (fun k => points c.mu (X k)) o else s.set })
        else pure (some fun k => r.cell (w k), { s with contents := s.contents.set m c })
      else pure (none, s)
    | none => pure (none, s)
  | .flag m i streams, s => match s.contents[m]? with
    | some c => match c.y i, c.flags i with
      | some y, none => do
        let ch (k : Fin r.K) : Option Challenge := c.picks.elim (steered streams k) fun p => (p k).map (·.c)
        let u ← sample (testLaw r true)
        let f (k : Fin r.K) : Bool := (ch k).any fun ch => acceptAt r (s.k.x i) (y k) ch (u k)
        pure (some f, { s with contents := s.contents.set m { c with flags := update c.flags i (some f), spoilt := c.picks.isNone } })
      | _, _ => pure (none, s)
    | none => pure (none, s)
  | .respond m i want, s => pure <| match s.contents[m]? with
    | some c => if c.asked i = none ∧ ∃ f ∈ c.flags i, Wanted f want then
        let c := { c with asked := update c.asked i (some want) }
        (some fun k => if k ∈ want ∧ c.Released C k then (c.picks.bind (· k)).map fun p =>
            ∑ j ∈ Cᶜ, modq ((c.y j).elim 0 (· k) + shift p.c (s.k.x j)).1 else none,
          { s with contents := s.contents.set m c })
      else (none, s)
    | none => (none, s)
def ending (o : Bytes × Sig) (s : State r) : P Bool := do
  let ok ← accepts (look (base s.g) s.set) 55 s.k.pk o.1 o.2
  let mu ← digest (look (base s.g) s.set) s.k.pk o.1
  pure (decide (¬ s.k.lost ∧ ok ∧ ∀ c ∈ s.contents, c.picks.isSome → List.ofFn c.mu ≠ mu))
end Held
/-- If `table` holds, the answers at 48 bytes are drawn at the start. -/
def held (σ : PMF (Start r)) (table fresh : Bool) : BoxGame r :=
  .on (fun _ : Bytes => unif Out) (do
    let k ← sample σ; let g ← if table then some <$> sample (unif Table) else pure none
    pure (k.shown C, (⟨k, g, [], fun _ => none⟩ : Held.State r))) (Held.answer C qs fresh) Held.ending

/-! ## Games that hold the images -/
variable (S : Finset r.Party)
/-- The table, the pieces, and the simulator's state. -/
abbrev Both (r : Row) := (Table × (r.Party → Pair)) × Inner.State r
def Start.inner (k : Start r) : Inner.State r :=
  ⟨k.a.1, k.a.2, k.t, image k.a.2 (∑ i ∈ S, k.x i), ∑ i ∈ Cᶜ \ S, k.x i, k.lost, [], fun _ => none⟩
/-- `real` draws each value given those before it. `coins` has coins for accept bits and the target for sums, and `even`
has uniform images too. -/
inductive Level | real | coins | even deriving DecidableEq
def bit (l : Level) (A : Mat) (x : Pair) (c : Challenge) (w : Vec 6 Fq) : PMF Bool :=
  if l = .real then (onCoset A (nonceLaw r) w).bind (flagLaw r x c) else bias r
/-- A completion fixes picks and bits, and a sum is drawn when it is released. -/
def staging (l : Level) : (x : Call r) → Both r → P (x.Reply × Both r)
  | .bind m i off, (d, s) => match s.contents[m]? with
    | some c => if ¬ s.lost ∧ i ∉ C ∧ c.w i = none ∧ Inner.Room qs s.contents i then do
        let w ← sample (each r.K fun _ => if l = .even then unif _ else (nonceLaw r).map (image s.A))
        let c := { c with w := update c.w i (some w) }
        if ¬ c.spoilt ∧ ∀ j ∉ C, (c.w j).isSome then do
          let X (k : Fin r.K) := cellsAt s.A (off k) (w k)
          let o ← sample (unif (Fin r.K → Fin 8 → Out))
          let plan ← sample (each r.K fun k => (pickOn (r := r) d.1 s.t (X k) (o k)).elim (pure ⟨none, fun _ => false, none⟩) fun p =>
            (fun b => (⟨some p, b, none⟩ : Inner.Plan r)) <$> each r.N fun j =>
              if j ∈ C then pure true else bit (r := r) l s.A (d.2 j) p.c ((c.w j).elim 0 (· k)))
          pure (some fun k => r.cell (w k), d, { s with
            contents := s.contents.set m { c with plan := some plan }, set := s.set.puts (fun k => points c.mu (X k)) o })
        else pure (some fun k => r.cell (w k), d, { s with contents := s.contents.set m c })
      else pure (none, d, s)
    | none => pure (none, d, s)
  | .flag m i streams, (d, s) => match s.contents[m]? with
    | some c => if (c.w i).isSome ∧ c.flags i = none then
        (fun f => (some f, d, { s with contents := s.contents.set m { c with flags := update c.flags i (some f), spoilt := c.plan.isNone } }))
          <$> sample (match c.plan with
            | some p => pure fun k => (p k).pick.isSome && (p k).bits i
            | none => each r.K fun k => (steered streams k).elim (pure false) fun ch => bit (r := r) l s.A (d.2 i) ch ((c.w i).elim 0 (· k)))
      else pure (none, d, s)
    | none => pure (none, d, s)
  | .respond m i want, (d, s) => match s.contents[m]? with
    | some c => if c.asked i = none ∧ ∃ f ∈ c.flags i, Wanted f want then
        let c := { c with asked := update c.asked i (some want) }
        (fun z => (some z, d, { s with contents := s.contents.set m c })) <$> sample (each r.K fun k =>
          match c.plan.bind fun p => (p k).pick with
          | some p => if k ∈ want ∧ c.Released C k then
              let w (j : r.Party) := (c.w j).elim 0 (· k)
              some <$> if l = .real then realSum r C s.A p.c d.2 w else idealSum r C s.A p.c w s.star s.rest
            else pure none
          | none => pure none)
      else pure (none, d, s)
    | none => pure (none, d, s)
  | x, (d, s) => (fun y => (y.1, d, y.2)) <$> Inner.answer C qs (base (some d.1)) x s
/-- A game on this state. -/
def onBoth (σ : PMF (Start r)) (host : (x : Call r) → Both r → P (x.Reply × Both r)) : BoxGame r :=
  .on (fun _ : Bytes => unif Out) (do
    let k ← sample σ; let g ← sample (unif Table); pure (k.shown C, (((g, k.x), k.inner C S) : Both r))) host
    fun o s => Inner.ending (base (some s.1.1)) o s.2
def staged (σ : PMF (Start r)) (l : Level) : BoxGame r := onBoth C S σ (staging C qs l)
/-- The simulator with the table at 48 bytes drawn whole. -/
def looping : (x : Call r) → Both r → P (x.Reply × Both r) :=
  fun x s => (fun y => (y.1, s.1, y.2)) <$> Inner.answer C qs (base (some s.1.1)) x s.2
def looped (σ : PMF (Start r)) : BoxGame r := onBoth C S σ (looping C qs)
/-- The simulator under a uniform key. -/
def keyless : BoxGame r := .on (fun _ : Bytes => unif Out) (do
    let a ← sample (unif (Rho × Mat)); let star ← sample (unif (Vec 6 Fq))
    pure (Inner.begin C a star (← sample (r.othersLaw S)))) (Inner.answer C qs call) (Inner.ending call)

/-! ## The steps -/
/-- A claim on each row, corrupt set, hidden set, cap and caller. -/
def OnBox (P : (r : Row) → (C S : Finset r.Party) → (qs : ℕ) → Caller r → Prop) : Prop :=
  ∀ r C S qs B, r.Ok → #C < r.T → Disjoint S C → #S = r.h → P r C S qs B
/-- The table is drawn whole (modules Box/Whole). -/
def Wholes : Prop := OnBox fun _ C _ qs B => ∀ σ, (held C qs σ false false).chance B ≤ (held C qs σ true false).chance B
/-- The mass of a challenge input at the image of a nonce. -/
def inputMass : ℝ := es / 2 ^ 6096
/-- Challenge inputs are set afresh (modules Box/Fresh). -/
def Freshens : Prop := OnBox fun r C _ qs B => ∀ σ, Sound σ → ∀ v : Gains, v.Bounds Call.isOra B → let m := qs * r.K
  Near ((held C qs σ true false).chance B) ((held C qs σ true true).chance B)
    (v.freshX 1 (8 * m + 8) m inputMass) (v.freshE 1 (8 * m + 8) m inputMass)
/-- A nonce is read in three steps (modules Box/Late). -/
def Stages : Prop := OnBox fun _ C S qs B => ∀ σ, (held C qs σ true true).chance B ≤ (staged C qs S σ .real).chance B
/-- Accept bits are coins, and releases are free of the hidden pieces (modules Box/Reject). -/
def Rejects : Prop := OnBox fun r C S qs B => ∀ σ α (F : Figures r #Cᶜ α), Sound σ → 2 ≤ α →
  (staged C qs S σ .real).chance B ≤
    exp ((2 * qs * F.release + #Cᶜ * (qs * r.K) * F.bit) / α) * (staged C qs S σ .coins).chance B ^ (1 - 1 / α)
/-- Images are uniform (modules Box/Even). -/
def Evens : Prop := OnBox fun r C S qs B => ∀ σ, Sound σ →
  (staged C qs S σ .coins).chance B ≤ es ^ (r.N * (qs * r.K)) * (staged C qs S σ .even).chance B
/-- The chance that 2,700 trials fail. -/
def runsOut : ℝ := (1 - 0.688 / (8 * es)) ^ 2700
/-- Sums are drawn ahead, and then first, in the loop (modules Box/Loop). -/
def Loops : Prop := FilterRate → OnBox fun r C S qs B => ∀ σ, Sound σ → (staged C qs S σ .even).chance B ≤
  1 / 2 ^ 540 + (es ^ 2 / (1 - runsOut)) ^ (qs * r.K) * (looped C qs S σ).chance B
/-- MLWE (modules Box/Key). -/
def Keys : Prop := OnBox fun r C S qs B => ∀ guard, (looped C qs S (startOnce S guard)).chance B ≤ (keyless C qs S).chance B +
  World.rom.mlwe r.secretLaw fun a b => (Inner.toKey C qs S).run B (a, b)
/-- SelfTargetMSIS (modules Box/Target). -/
def Solves : Prop := OnBox fun _ C S qs B =>
  (keyless C qs S).chance B ≤ World.rom.stmsis65 fun a t => (Inner.toTarget C qs S).run B (a, t)
end AllLive.Proof
