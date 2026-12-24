import Gyre.Records.Proof.Defs
/-! # Game 4: the true parties on the simulator's oracle, and the three parts of Mimics -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
open scoped BigOperators
variable {p : Setup} {π : Primitives}

/-- The public and private tables, and the oracles of the ideal game. -/
abbrev Index (p : Setup) (π : Primitives) := (In p π ⊕ In p π) ⊕ Ask p
abbrev Index.Out : Index p π → Type := Two (Two In.Out In.Out) Ask.Reply
def Index.law : (x : Index p π) → PMF x.Out | .inl (.inl x) => x.law | .inl (.inr x) => x.law | .inr x => x.law
abbrev Deep (p : Setup) (π : Primitives) := Prog (Index p π) Index.Out
/-- The shadow holds the true state. `loose` lists the reads of the public table and of private pads, and `clash` marks a header that was named early. -/
structure Full (p : Setup) (π : Primitives) where
  (shadow : Shadow p π) (loose : List (In p π)) (clash : Prop) (gifts : ℕ → Party p → Vec 5 Fq)
def In.isPad : In p π → Bool | .pad .. => true | _ => false
/-- Runs code of the simulator that makes no move of the ideal game but `hash` and `pad`. -/
def deep {α : Type} (c : Sim p π α) (m : Full p π) : Deep p π (α × Full p π) :=
  (fun y => (y.1.1, { m with shadow := y.1.2, loose := y.2 })) <$> (c m.shadow).serve (fun
    | .inl (.hash x), l => (fun (r : Ext Fq) => (List.ofFn r, l)) <$> call (R := Index.Out) (.inr (.inl x))
    | .inl (.pad x), l => (fun (r : Fq) => ([r], l)) <$> call (R := Index.Out) (.inr (.inr x))
    | .inl _, l => pure ([], l)
    | .inr (.inl x), l => (·, x :: l) <$> call (R := Index.Out) (.inl (.inl x))
    | .inr (.inr x), l => (·, if x.isPad then x :: l else l) <$> call (R := Index.Out) (.inl (.inr x))) m.loose

variable (z : Seeds p.N π) (width : Batch p π → Script p π → ℕ) (keys : ℕ → Party p → Key) (ω : Coins p)
  (gifts : ℕ → Party p → Vec 5 Fq)
/-- An honest read. Streams of honest dealers and givers are true, and pads of a pair come from the ideal oracle. -/
def trueRead : (x : In p π) → Sim p π x.Out
  | .stream k sid i l => do
    let s ← get
    match (s.dealer sid i).filter fun y => y.2.1 l = k with
    | some (n, _) => inlay sid.rows (fun t => sid.1.com.at (trim sid.rows (dealt ω sid.1.com n) t) l - s.items n l t) <$> hidden (.stream k sid i l)
    | none => table (.stream k sid i l)
  | .pad k sid V G v i l => if i ∈ p.C ∨ l ∈ p.C then read z width True (.pad k sid V G v i l) else pairPad width k sid V G v i l
  | .give K ct sid V i j => (if i ∉ p.C ∧ secret z (sid.1.taker j) ct = some K then less (gifts ((sid.2 i).getD 0) j) else id) <$>
      read z width True (.give K ct sid V i j)
  | x => read z width True x
def trueRun {α : Type} (c : Code p π α) : Sim p π α := fun s => c.serve (fun
  | .inl x, s => (fun y => (y.1, { s with book := y.2 })) <$> service p.C True True z x s.book
  | .inr x, s => trueRead z width ω gifts x s) s
/-- The digests in the wires of an input. -/
def Wires.names (w : Wires p π) : Set Digest := {κ | ∃ l, ∃ a ∈ w l, a.kappa = κ}
/-- The first listed member after `i`. -/
def anchor (c : Committee p) (M : Members p) (i : Party p) : Party p := (seeded c M i).headD i
def Script.names (sid : Batch p π) (V : Script p π) : Set Digest :=
  {κ | ∃ i, ∃ h ∈ V.heads i, ∃ a ∈ h.wires (anchor sid.1.com sid.2 i), a.kappa = κ}
/-- The digests along a name, if it is short enough to translate. -/
def Label.names : Label p π → Set Digest
  | .born R r M V .. => V.names (.keygen R r, M)
  | .moved old R r M V => if π.slots ≤ old.depth then ∅ else old.names ∪ V.names (.reshare old R r, M)
def Job.names (x : Job p π) : Set Digest := x.name.elim ∅ Label.names
/-- The digests that an input holds in the place of a dealer's wire to the next member. -/
def In.names : In p π → Set Digest
  | .pad _ sid V .. | .coin sid V => sid.1.names ∪ V.names sid
  | .deal sid i w => sid.1.names ∪ {κ | ∃ a ∈ w (anchor sid.1.com sid.2 i), a.kappa = κ}
  | _ => ∅
def Full.mem (m : Full p π) : Mem p π := ⟨m.shadow.state, m.shadow.book, m.shadow.opened, 0, m.gifts⟩
variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def dealDeep (n : ℕ) (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK) (a b : Sigs p π) (m : Full p π) :
    Deep p π (Sent p π × Full p π) := do
  let j := x.party
  let (y, m') ← deep (do
    let coins ← StateT.lift (sample (unif (Party p → Key)))
    let some links ← run z (widthOf Γ H E) (checkList enc m.shadow.state.seeds n x M e a b coins) | pure none
    let some sid ← (batch (x.job, M)).run | pure none
    let γ ← idealG (sid, .inl (j, none))
    let u ← StateT.lift (sample (unif (Party p → Rows p Fq)))
    let κ ← each p.N fun l => hidden (.kappa (keys n l) (x.job, M) j l)
    let item := gaps (x.job, M) j u; let r := rowsOf sid; let com := x.job.com; let c := dealt ω com n
    let (y, x') ← run z (widthOf Γ H E) (publish enc x M e links (keys n) coins (fun t => com.at (trim r c t) j) κ item (fun _ => pure γ) fun γ => (header r c γ).sigma)
    modify fun s => { s with
      state := { s.state with procs := s.state.procs.set n x' }
      items := Function.update s.items n item
      known := Function.update s.known n fun l => if l ∈ p.C ∩ com.members then some fun t => com.at (trim r c t) l else none }
    pure (some (y, κ (anchor com M j)))) m
  pure (y.elim ({}, m') fun y => (y.1, { m' with clash := m'.clash ∨ ∃ x ∈ m.loose, y.2 ∈ x.names }))
/-- Registers what the simulator registers before a move. -/
def ahead (mv : Move p π) : Sim p π Unit := match mv with
  | .start _ job _ => (fun _ => ()) <$> (task job).run
  | .receive _ sid V .. => (fun _ => ()) <$> (do pure (← batch sid, ← view sid V) : OptionT (Sim p π) _).run
  | .test n D h _ _ => do
    let some x := (← get).state.procs[n]? | pure ()
    let some M := x.members | pure ()
    (fun _ => ()) <$> (view (x.job, M.1) ⟨D, h, []⟩).run
  | _ => pure ()
def hostDeep : (x : In p π ⊕ Move p π) → Full p π → Deep p π (Two In.Out (fun _ => Sent p π) x × Full p π)
  | .inl x, m => deep (read z (widthOf Γ H E) False x) m
  | .inr mv, m => match mv, m.shadow.state.procs[mv.proc]? with
    | .deal n M e a b, some x => dealDeep z keys ω enc Γ H E n x M e a b m
    | mv, _ => do
      let m := { m with gifts := noted Γ H E m.shadow.state m.gifts mv }
      let (o, m') ← deep (do
        ahead mv
        let (o, t) ← trueRun z (widthOf Γ H E) ω m.gifts (drive enc Γ H E (strict 3 m.mem mv) m.shadow.state)
        modify fun s => { s with state := t }
        pure o) m
      let n := mv.proc
      let points (l : Party p) : Rows p Fq := ((m'.shadow.state.procs[n]?).map fun x t =>
        x.job.com.at (trim ((x.members.map fun M => Batch.rows (x.job, M.1)).getD 0) (dealt ω x.job.com n) t) l).getD 0
      pure (o, if mv matches .disclose .. ∧ o.keys ≠ [] then { m' with
        shadow.opened := n :: m'.shadow.opened
        shadow.known := Function.update m'.shadow.known n fun l => some (points l) } else m')
/-- A header was named early, the entries number `q ^ 16` or more, two keys have one hash at one address, or a named hash found its key late. -/
def Full.Bad (m : Full p π) : Prop := m.clash ∨ q ^ 16 ≤ m.shadow.entries.length ∨ (∃ a ∈ m.shadow.hashed, ∃ b ∈ m.shadow.hashed, a.2 = b.2 ∧ a.1 ≠ b.1) ∨
  ∃ e ∈ m.shadow.entries, ∃ l ∉ p.C, ∃ w ∈ e.wires l, e.keys l = none ∧ ∃ k, (k, e.sid, e.i, l, w.kappa) ∈ m.shadow.hashed
def Full.start : Full p π := ⟨⟨⟨[], [], [], []⟩, .empty, [], fun _ _ => none, 0, [], []⟩, [], False, 0⟩
/-- The chance of an event in game 4, on link keys that differ. -/
def deepChance (𝒜 : Adversary p π) (φ : Label p π × Bytes × Sig → Full p π → Prop) : ℝ := Env.closed.Pr do
  let z ← seeds π
  let keys ← sample (unif (Fin p.procs → Party p → Key)); let ω ← sample (unif (Coins p))
  let y ← sample ((Env.random Index.law).law ((𝒜 z.public).serve (hostDeep z (nth keys) ω enc Γ H E) .start))
  pure (z.Apart ∧ φ y.1 y.2)

/-- The translation is one to one and stays, so the tables of game 3 may be read at translated places. -/
def Relabels (Γ : Suite) : Prop := Each fun _ _ enc H E 𝒜 NG N _ _ =>
  wins 3 enc Γ H E NG N 𝒜 ≤ deepChance enc Γ H E 𝒜 fun y m => Wins H E NG N y m.shadow.state ∨ m.Bad
def Rare (Γ : Suite) : Prop := Each fun p π enc H E 𝒜 _ _ Q a =>
  deepChance enc Γ H E 𝒜 (fun _ m => m.Bad) ≤ 8 * p.N ^ 2 * (π.slots + 2) * (Q + a + 1) ^ 2 / 2 ^ 512
/-- On equal tables, the simulator and the ideal game follow game 4. -/
def Follows (Γ : Suite) : Prop := Each fun _ _ enc H E 𝒜 NG N _ _ =>
  deepChance enc Γ H E 𝒜 (fun y m => Wins H E NG N y m.shadow.state ∧ ¬ m.Bad) ≤
    (World.plain H E).Pr (Reshare.game Γ H E NG N (simulator enc Γ H E 𝒜))
end Gyre.Records
