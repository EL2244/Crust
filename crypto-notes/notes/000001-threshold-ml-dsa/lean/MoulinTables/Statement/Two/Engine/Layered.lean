import MoulinTables.Statement.Two.Engine.Specified

/-! # Frazil on the engine as specified, in two rounds: pads, parts and draws from keys

The game of `Two/Engine/Specified`, where Commit and the steps after the message run on keys, as `Engine/Layered` has it for three rounds. Beside pads, the values `ρ`
are read from `F` under layer keys (section 7 of specs/frazil.md), and nobody names them. The hash of fresh bytes gives the seed of the noise and the draws of a garbler.

**Against the specification.** The departures of `Engine/Layered` stay. One answer stands for those under the labels for noise and for tables. A garbler reads `β`, `Δ'` and the keys
`k_g` from it and sends all rows, as in the proof. The specification reads only `Δ'` there, and takes `β` and `k_g` from the hashes of rows that it makes zero. That form is not
covered. The keys `k^b` are the lists of values that they hash. Time shows nothing of the draws of a garbler or of its tables.

**Cost.** The translator runs the adversary once. It calls its own oracles at most `#C` times for a message, and up to `4 #C N most` times for a collect. The claims have
content only where `pad`, `noise`, `short` and `draws` are cheap. No premise asks for this. The solvers of the set-up run this game, and `Engine/Solvers` counts their calls. -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened
open MoulinCores (bits Chal)
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {α : Type} (V : Build (F.setting C C'))

/-- The label of layer keys, the streams of pads with the way to read them, fresh bytes, the answers to them with a private seed and the draws of a garbler, and the streams under a
seed with the way to read noise. -/
structure Layers where
  label : V.S.Other
  Raw : Label p → Type
  [raw : ∀ l, Fintype (Raw l)] [raw' : ∀ l, Nonempty (Raw l)]
  pad : (l : Label p) → Raw l → l.Msg F.R
  (Fresh First Seed Streams : Type) [fresh : Fintype Fresh] [fresh' : Nonempty Fresh] [first : Fintype First] [first' : Nonempty First]
  [seed : Fintype Seed] [seed' : Nonempty Seed] [streams : Fintype Streams] [streams' : Nonempty Streams]
  (short : First → Seed) (draws : First → Wire.Own F.R) (noise : Streams → Shares → Pair)
attribute [instance] Layers.raw Layers.raw' Layers.fresh Layers.fresh' Layers.first Layers.first' Layers.seed Layers.seed' Layers.streams
  Layers.streams'
namespace Layers
variable {V} (L : Layers V)
/-- A layer key. -/
abbrev Secret := V.S.long.Out L.label
/-- Calls of `F` under a layer key, for pads and for the values `ρ`, of the hash on fresh bytes, and of the hash for the streams of a seed. -/
inductive Ask
  | pad (k : L.Secret) (l : Label p) (a : Sym2 p.Party) | part (k : L.Secret) (a : Name) (g l : p.Party) (b : Bool) | seed (x : L.Fresh) (j : p.Party) (a : Name)
  | stream (s : L.Seed)
variable {L} in
@[reducible] def Ask.Ans : L.Ask → Type | pad _ l _ => L.Raw l | part .. => F.R.K | seed .. => L.First | stream _ => L.Streams
def law : (z : L.Ask) → PMF z.Ans | .pad .. | .part .. | .seed .. | .stream _ => unif _
/-- A uniform pad. -/
def even : (l : Label p) → PMF (l.Msg F.R) | .commit _ | .list _ | .step _ => unif _
/-- Uniform streams give pads within `δ` of uniform, and so do seeds with draws. They give noise within `δ` of the sampler `ν`. -/
def Near (ν : Shares → PMF Pair) (δ : ℝ) : Prop :=
  (∀ l, statDist ((unif (L.Raw l)).map (L.pad l)) (even l) ≤ δ) ∧
    statDist ((unif L.First).map fun v => (L.short v, L.draws v)) (unif _) ≤ δ ∧ ∀ a, statDist ((unif L.Streams).map (L.noise · a)) (ν a) ≤ δ
/-- The layer keys of a party, toward each other one. -/
abbrev Ring := p.Party → Option L.Secret
/-- The keys of all parties that have read them. -/
abbrev Rings := p.Party → Option L.Ring
def Rings.at {L : Layers V} (k : L.Rings) (j : p.Party) : L.Ring := (k j).getD fun _ => none
/-- The name of a pair key. -/
def pair (j l : p.Party) : (F.setting C C').KeyName := .inr (.inl s(j, l))
/-- The pads of `j` under a label, where `ask` calls `F`. -/
def pads {Q : Type} {A : Q → Type} (ask : (z : L.Ask) → Prog Q A z.Ans) (k : L.Ring) (j : p.Party) (l : Label p) : Prog Q A (p.Party → l.Msg F.R) :=
  each p.N fun i => (k i).elim (pure 0) fun κ => L.pad l <$> ask (.pad κ l s(j, i))
/-- The values `ρ` of the attempt `a` between `j` and each other party, in both directions. All other entries are zero. -/
def parts {Q : Type} {A : Q → Type} (ask : (z : L.Ask) → Prog Q A z.Ans) (k : L.Ring) (j : p.Party) (a : Name) : Prog Q A (Pairs F.R) :=
  let both (κ : Option L.Secret) (g l : p.Party) : Prog Q A (Bool → F.R.K) := κ.elim (pure 0) fun κ => do
    let x : F.R.K ← ask (.part κ a g l false); let y : F.R.K ← ask (.part κ a g l true); pure fun b => if b then y else x
  do let out ← each p.N fun l => both (k l) j l; let back ← each p.N fun g => both (k g) g j
     pure fun g l => if g = j then out l else if l = j then back g else 0

/-! ## The game -/
/-- The calls of honest code, and those of the adversary, with their answers. -/
abbrev Call := V.Call ⊕ L.Ask
@[inherit_doc Call] abbrev Ans : L.Call → Type := Two (Outer.Ans V.O.Ans) Ask.Ans
@[inherit_doc Call] abbrev Post := V.Post ⊕ L.Ask
@[inherit_doc Call] abbrev Post.Ans : L.Post → Type := Two Build.Post.Ans Ask.Ans
def lift {β : Type} (x : V.Game β) : Prog L.Call L.Ans β := x.via fun z => call (R := L.Ans) (.inl z)
def ports : Ports F C C' L.Call L.Ans L.Post (p.Party → F.Mac) (Post.Ans L) := let E := keyedPorts V
  { store s l v y := L.lift (E.store s l v y), fix k := L.lift (E.fix k), draw j := L.lift (E.draw j), start j x := L.lift (E.start j x)
    result j n := L.lift (E.result j n), pass | .inl z => L.lift (E.pass z) | .inr z => call (R := L.Ans) (.inr z) }
def ask (z : L.Ask) : Code F L.Call L.Ans z.Ans := port (call (R := L.Ans) (.inr z))
/-- `Mine.send`, with pads toward all other senders and no named value. -/
def send (m : Mine F.R) (k : L.Ring) (j : p.Party) (chals : List Chal) (t : Aside F.R) (A : Mat) (y : Pair) (l : Label p) :
    Code F L.Call L.Ans (l.Msg F.R × Bare F.R) := do
  let pads ← L.pads L.ask k j l
  pure ((l.gather j fun O => m.term j chals A y l O + ∑ i ∈ O.erase j, signed j i (pads i), ← m.bare ∅ j chals t l) + (← m.streams j t l))
variable (N : ℕ)
/-- `turn`, with the layer keys of all parties beside the memory. No step reads the values that a collect names. -/
def turn (key : Key) (υ : F.Dg → F.Rounds) : (x : F.Turn C C' L.Post) → F.Home × L.Rings →
    Code F L.Call L.Ans (x.Reply (p.Party → F.Mac) (Post.Ans L) × F.Home × L.Rings)
  | .draw j, (s, k) => do
    let (g, s) ← Frame.turn N L.ports key υ (.draw j) s
    if g.isSome ∧ k j = none then
      let r : L.Ring ← each p.N fun l => port (L.lift (V.top (.stream j (pair j l) L.label)))
      pure (g, s, update k j (some r))
    else pure (g, s, k)
  | .commit j a, (s, k) => let B := s.desk.book
    if s.desk.Waits j a ∧ (a ∈ B.committed ∨ B.tries < N) then do
      let B := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
      let v : L.First ← L.ask (.seed (← sample (unif L.Fresh)) j a); let w ← L.ask (.stream (L.short v))
      let ρ ← L.parts L.ask (k.at j) j a
      let m := s.mine j; let t : Aside F.R := fun g => (ρ g, L.draws v)
      let u ← L.send m (k.at j) j [] t key.1.2 (L.noise w (m.shares j a)) (.commit a)
      pure (some ⟨.commit a, u⟩, { s with
        desk := { s.desk with book := B, committed := insert (j, a) s.desk.committed }
        mine := update s.mine j { m with keys := update m.keys a (m.bunch ∅ j t a) } }, k)
    else pure (none, s, k)
  | .late x, (s, k) => if Late x ∧ s.desk.Admits x then do
      let ((r, B), W) ← beside key (Book.step C C'.1 N x s.desk.book) { shifts := s.shifts }
      let (D, sends) := s.desk.note (fun _ => {}) B x r
      match sends with
      | some (j, l) => do
        let (chals, W) ← beside key (D.picks l) W
        (fun u => ((r, some ⟨l, u⟩), { s with desk := D, shifts := W.shifts }, k)) <$> L.send (s.mine j) (k.at j) j chals 0 key.1.2 0 l
      | none => pure ((r, none), { s with desk := D, shifts := W.shifts }, k)
    else pure ((x.refuse, none), s, k)
  | x, (s, k) => (fun r => (r.1, r.2, k)) <$> Frame.turn N L.ports key υ x s
/-- The moves of `Two/Engine/Specified` and calls of the new oracles, but for reads of hidden keys under the label of layer keys. -/
def Allows : F.Turn C C' L.Post → Prop
  | .fix _ | .read _ => False
  | .engine (.inl (.stream _ a x)) => x ≠ L.label ∨ a ∉ hiddenKeys {(F.setting C C').plus}
  | _ => True
/-- The adversary. -/
abbrev Player := Prog (Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x}) (Two (fun _ => Out) fun x => x.1.Reply (p.Party → F.Mac) (Post.Ans L))
/-- The game. No move names streams, and nobody reads the table `υ`. -/
def play (P : KeyShown → L.Player (Bytes × Sig)) : V.Game Prop := aside L.law <| aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let ((msg, σ), s, _) ← (P w).serve (σ := F.Home × L.Rings)
    (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => L.turn N key 0 x.1 s) ({ fixed := True }, fun _ => none)
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

/-! ## The translator -/
/-- The sender of the message that a call after Commit gives. -/
def sender : Two.Call p → Option p.Party | .list j _ | .step j .. => some j | _ => none
/-- **The adversary of `Two/Engine/Specified`.** It answers the new oracles itself. It has a party read its layer keys as in the game, keeps those toward corrupt parties, and
adds the pads under them to each message. It notes the name of each run, and names the values `ρ` with a corrupt end from these keys. -/
def unpadded (P : L.Player α) : KeyedPlayer V α :=
  let R₀ := Two (fun _ : Bytes => Out) fun x : {x : F.Turn C C' V.Post // x.Stays} => x.1.Reply (p.Party → F.Mac) Build.Post.Ans
  let R := Two R₀ (Ask.Ans (L := L))
  let out (x : F.Turn C C' V.Post) (h : x.Stays := by trivial) : Prog _ R (x.Reply (p.Party → F.Mac) Build.Post.Ans) := call (R := R) (.inl (.inr ⟨x, h⟩))
  let own (z : L.Ask) : Prog _ R z.Ans := call (R := R) (.inr z)
  let padded (k : L.Ring) (j : p.Party) : Option (Message F.R) → Prog _ R (Option (Message F.R))
    | some ⟨l, u⟩ => (fun pads => some ⟨l, u + (l.gather j fun O => ∑ i ∈ (O ∩ C).erase j, signed j i (pads i), 0)⟩) <$> L.pads own k j l
    | none => pure none
  aside L.law (Prod.fst <$> P.serve (σ := L.Rings × (p.Party → ℕ) × (p.Party → ℕ → Option F.Dg)) (fun
    | .inl z, k => (·, k) <$> call (R := R) (.inl (.inl z))
    | .inr ⟨.hash z, _⟩, k => (·, k) <$> out (.hash z)
    | .inr ⟨.key a b c, _⟩, k => (·, k) <$> out (.key a b c)
    | .inr ⟨.start j x, _⟩, (k, t, u) => (fun b : Option (F.Dg × (p.Party → F.Mac)) =>
        (b, k, t, match b, x with | some b, .inl _ => update u j (update (u j) (t j) (some b.1)) | _, _ => u)) <$> out (.start j x)
    | .inr ⟨.collect j n _, _⟩, (k, t, u) => do
      let ρ ← each F.most fun a => each p.N fun l => (u j n).elim (pure 0) fun rid => L.parts own (k.at l) l (F.name rid a)
      (·, k, t, u) <$> out (.collect j n fun a g l => if g ∈ C then ρ a l g l else ρ a g g l)
    | .inr ⟨.show j n i y, _⟩, k => (·, k) <$> out (.show j n i y)
    | .inr ⟨.engine (.inl z), _⟩, k => (·, k) <$> out (.engine z)
    | .inr ⟨.engine (.inr z), _⟩, k => (·, k) <$> own z
    | .inr ⟨.draw j, _⟩, (k, t, u) => do
      let g : Option F.Dg ← out (.draw j)
      let t := if g.isSome then update t j (t j + 1) else t
      if g.isSome ∧ k j = none then
        let r : L.Ring ← each p.N fun l => out (.engine (.stream j (pair j l) L.label))
        pure (g, update k j (some fun l => if l ∈ C then r l else none), t, u)
      else pure (g, k, t, u)
    | .inr ⟨.commit j a, _⟩, k => do pure (← padded (k.1.at j) j (← out (.commit j a)), k)
    | .inr ⟨.late x, _⟩, k => do
      let r : x.Reply × Option (Message F.R) ← out (.late x)
      (sender x).elim (pure (r, k)) fun j => (fun m => ((r.1, m), k)) <$> padded (k.1.at j) j r.2) (fun _ => none, 0, fun _ _ => none))

/-! ## Counts -/
/-- The counts of `KeyedCalls`, and at most `q` calls of the new oracles. -/
structure Calls (P : L.Player α) (c : Tally) (q : ℕ) : Prop where
  h : P.Calls Sum.isLeft c.h
  h' : P.Calls (fun | .inr ⟨.hash _, _⟩ => true | _ => false) c.h'
  raw : P.Calls (fun | .inr ⟨.engine (.inl (.hash _)), _⟩ => true | _ => false) c.raw
  fn : P.Calls (fun | .inr ⟨.engine (.inl (.fn _)), _⟩ => true | _ => false) c.fn
  steps : P.Calls (fun
    | .inr ⟨.draw _, _⟩ | .inr ⟨.start .., _⟩ | .inr ⟨.engine (.inl (.join ..)), _⟩ | .inr ⟨.engine (.inl (.reply ..)), _⟩
    | .inr ⟨.engine (.inl (.verdict ..)), _⟩ | .inr ⟨.engine (.inl (.stream ..)), _⟩ | .inr ⟨.engine (.inl (.clock ..)), _⟩ => true
    | _ => false) c.steps
  moves : P.Calls (fun | .inr ⟨.key .., _⟩ | .inr ⟨.commit .., _⟩ | .inr ⟨.show .., _⟩ | .inr ⟨.late _, _⟩ => true | _ => false) c.moves
  items : P.Calls (fun | .inr ⟨.start .., _⟩ | .inr ⟨.collect .., _⟩ | .inr ⟨.engine (.inl (.clock ..)), _⟩ => true | _ => false) c.items
  setup : ∀ o, P.Calls (fun | .inr ⟨.engine (.inl (.setup (.inl y))), _⟩ => V.O.mark o y | _ => false) (if o then c.e else c.d)
  own : P.Calls (fun | .inr ⟨.engine (.inr _), _⟩ => true | _ => false) q
/-- The price for `q` calls and `m` moves, each of which sends at most one message: a guessed layer key, guessed fresh bytes, a seed that is guessed or repeats, and values that are not
exactly uniform. -/
def cost (δ : ℝ) (q m : ℕ) : ℝ := q / Nat.card L.Secret + q / Nat.card L.Fresh + (q + m) * m / Nat.card L.Seed + (p.N + 1) * m * δ
end Layers
end Frame
open _root_.MoulinTables.Two.Run.Frame

/-- **From pads, parts and draws on keys to the ideal ones,** behind the layer of `Engine/Opened`. The first salt of a party costs `p.N` reads more. -/
def LayersToKeys : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (L : Layers V)
  (N : ℕ) (ν : Shares → PMF Pair) (δ : ℝ) (P : KeyShown → L.Player (Bytes × Sig)) (c : Tally) (q : ℕ), L.Near ν δ → (∀ w, L.Calls (P w) c q) →
  let behind (A : V.Game Prop) := late X.profile matching (opened V.T X.profile V.I matching V.O.opens V.O.simulator A)
  behind (L.play N P) ≤ behind (onKeysShown N ν fun w => L.unpadded (P w)) + L.cost δ q c.moves ∧
    ∀ w, KeyedCalls (L.unpadded (P w)) { c with steps := c.steps + p.N ^ 2 }
/-- **The joined bound,** from the set-up, the strings of batches and the messages on keys to key-only forgery, with noise from chains and the masked values of key
generation. -/
def JoinedOnLayers : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (L : Layers V)
  (N : ℕ) (d : Chains) (δ : ℝ) (P : KeyShown → L.Player (Bytes × Sig)) (z b) (c : Tally) (q : ℕ) (ε a : ℝ), Joined X z.k ε → V.Ok X.profile z b → ChainsFit d →
  p.dev = devs p.row.n d → L.Near (drawn p.row.n d) δ → N ≤ 2 ^ 65 → (∀ w, L.Calls (P w) c q) →
  let m := F.relayed c; let A := Wire.moving (roundings p.row.n) (feigning fun w => translate X (carried X (L.unpadded (P w)))); let G := L.play N P
  A.Calls c.h c.h' m ∧ V.chance X.profile G ≤ V.terms X.profile G c.d c.e + V.error X.profile z b c.raw c.fn (c.steps + p.N ^ 2) + L.cost δ q c.moves +
    factors p.N * (2 * (c.h' + m) * ε + p.row.floor N (c.h + 1088 * m) (49 * m) +
      2 ^ (0.21 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 1088 * m) (49 * m)) (bits a))
/-- **The same for the rules of a deployment,** under each corrupt set and each set `C⁺` that holds it. -/
def DeployedOnLayers : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (z : Specified.Sizes) (ε : ℝ) (d : Chains) (N : ℕ), D.Ok z.k ε →
  ChainsFit d → p.dev = devs p.row.n d → N ≤ 2 ^ 65 → ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → let X := D.rules C C'
  ∀ (V : Build (F.setting C C')) (L : Layers V) (δ : ℝ) (P : KeyShown → L.Player (Bytes × Sig)) (b : ℕ) (c : Tally) (q : ℕ) (a : ℝ), V.Ok X.profile z b →
  L.Near (drawn p.row.n d) δ → (∀ w, L.Calls (P w) c q) →
  let m := F.relayed c; let A := Wire.moving (roundings p.row.n) (feigning fun w => translate X (carried X (L.unpadded (P w)))); let G := L.play N P
  V.chance X.profile G ≤ V.terms X.profile G c.d c.e + V.error X.profile z b c.raw c.fn (c.steps + p.N ^ 2) + L.cost δ q c.moves +
    factors p.N * (2 * (c.h' + m) * ε + p.row.floor N (c.h + 1088 * m) (49 * m) +
      2 ^ (0.21 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 1088 * m) (49 * m)) (bits a))
/-- **The price in numbers,** for keys of 32 bytes, 48 fresh bytes and seeds of 64. -/
def LayeredNumbers : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (δ : ℝ) (q m : ℕ),
  p.N ≤ 25 → Nat.card L.Secret = 2 ^ 256 → Nat.card L.Fresh = 2 ^ 384 → Nat.card L.Seed = 2 ^ 512 → δ ≤ 1 / 2 ^ 260 → q ≤ 2 ^ 128 → m ≤ 2 ^ 128 →
  L.cost δ q m < bits 126

end MoulinTables.Two.Run
