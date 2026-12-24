import MoulinTables.Statement.Engine.Specified

/-! # Frazil on the engine as specified, in three rounds: pads and noise from keys

The game of `Engine/Specified`, where Commit and the steps after the message run on keys, as in sections 2, 5 and 6 of specs/frazil.md. A party reads its
*layer keys* from its pair keys, under a label of another step, when it draws its first salt. Each pad is read from `F` under a layer key, also toward corrupt parties.
The noise is read from the streams under a private seed, which is the hash of fresh bytes. `F` under layer keys and both hashes are random oracles, apart from all other oracles,
and the adversary calls them too. The adversary reads no hidden key under the label of layer keys.

**Against the specification.** A label holds the view in place of its digest, and a chain its keys, as in `Wire/Game`. One label stands for all uses and positions of a
round. At Commit each attempt has its own label and fresh bytes, where the specification has one stream and 48 bytes for the batch. A stream gives a value for each entry
and place, sent or not, at a position that depends on neither pair nor party. It has a fixed length, and `δ` pays for streams that run out of strings, where the specification reads on.
The own key of a party, which the private seed also hashes, is left out, so the claims take fresh bytes as uniform and say nothing on weak ones. The bound of
proofs/frazil.md, through its term for keys from proofs/serac-keys.md, pays one PRF term for each
layer key, where `F` is an oracle here. A call on the one stream of a batch stands for up to 128 calls here. The call for time is that of `Engine/Specified`. It shows nothing of
the pads under layer keys or of the streams under private seeds. The other limits of `Engine/Specified` stay.

**Cost.** The translator runs the adversary once, and calls its own oracles at most `#C` times for a message. The claims have content only where `pad` and `noise` are
cheap. No premise asks for this. The solvers of the set-up run this game, and `Engine/Solvers` counts their calls. -/
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened
open MoulinCores (bits Chal)
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {α : Type} (V : Build (F.setting C C'))

/-- The label of layer keys, the streams of pads with the way to read them, fresh bytes, private seeds, and the streams under a seed with the way to read noise. -/
structure Layers where
  label : V.S.Other
  Raw : Label p → Type
  [raw : ∀ l, Fintype (Raw l)] [raw' : ∀ l, Nonempty (Raw l)]
  pad : (l : Label p) → Raw l → l.Msg F.R
  (Fresh Seed Streams : Type) [fresh : Fintype Fresh] [fresh' : Nonempty Fresh] [seed : Fintype Seed] [seed' : Nonempty Seed]
  [streams : Fintype Streams] [streams' : Nonempty Streams]
  noise : Streams → Shares → Pair
attribute [instance] Layers.raw Layers.raw' Layers.fresh Layers.fresh' Layers.seed Layers.seed' Layers.streams Layers.streams'
namespace Layers
variable {V} (L : Layers V)
/-- A layer key. -/
abbrev Secret := V.S.long.Out L.label
/-- Calls of `F` under a layer key, on a label and a pair, of the hash for private seeds, and of the hash for their streams. -/
inductive Ask | pad (k : L.Secret) (l : Label p) (a : Sym2 p.Party) | seed (x : L.Fresh) (j : p.Party) (a : Name) | stream (s : L.Seed)
variable {L} in
@[reducible] def Ask.Ans : L.Ask → Type | pad _ l _ => L.Raw l | seed .. => L.Seed | stream _ => L.Streams
def law : (z : L.Ask) → PMF z.Ans | .pad .. | .seed .. | .stream _ => unif _
/-- A uniform pad. -/
def even : (l : Label p) → PMF (l.Msg F.R) | .commit _ | .list _ | .step _ => unif _
/-- Uniform streams give pads within `δ` of uniform, and noise within `δ` of the sampler `ν`. -/
def Near (ν : Shares → PMF Pair) (δ : ℝ) : Prop :=
  (∀ l, statDist ((unif (L.Raw l)).map (L.pad l)) (even l) ≤ δ) ∧ ∀ a, statDist ((unif L.Streams).map (L.noise · a)) (ν a) ≤ δ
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

/-! ## The game -/
/-- The calls of honest code, and those of the adversary, with their answers. -/
abbrev Call := V.Call ⊕ L.Ask
@[inherit_doc Call] abbrev Ans : L.Call → Type := Two (Outer.Ans V.O.Ans) Ask.Ans
@[inherit_doc Call] abbrev Post := V.Post ⊕ L.Ask
@[inherit_doc Call] abbrev Post.Ans : L.Post → Type := Two Build.Post.Ans Ask.Ans
def lift {β : Type} (x : V.Game β) : Prog L.Call L.Ans β := x.via fun z => call (R := L.Ans) (.inl z)
def ports : Ports F C C' L.Call L.Ans L.Post (p.Party → F.Mac) (Post.Ans L) := let E := keyedPorts V
  { store l v y := L.lift (E.store l v y), fix k := L.lift (E.fix k), draw j := L.lift (E.draw j), start j x := L.lift (E.start j x)
    result j n := L.lift (E.result j n), pass | .inl z => L.lift (E.pass z) | .inr z => call (R := L.Ans) (.inr z) }
def ask (z : L.Ask) : Code F L.Call L.Ans z.Ans := port (call (R := L.Ans) (.inr z))
/-- `Mine.send`, with pads toward all other senders. -/
def send (m : Mine F.R) (k : L.Ring) (j : p.Party) (chals : List Chal) (A : Mat) (y : Pair) (l : Label p) :
    Code F L.Call L.Ans (l.Msg F.R × (Fin 16 → Vec 5 Fq)) := do
  let pads ← L.pads L.ask k j l
  pure ((l.gather j fun O => m.term j chals A y l O + ∑ i ∈ O.erase j, signed j i (pads i), 0) + (← m.covers j chals l))
variable (N : ℕ)
/-- `turn`, with the layer keys of all parties beside the memory. -/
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
      let w ← L.ask (.stream (← L.ask (.seed (← sample (unif L.Fresh)) j a)))
      let u ← L.send (s.mine j) (k.at j) j [] key.1.2 (L.noise w ((s.mine j).shares j a)) (.commit a)
      pure (some ⟨.commit a, u⟩, { s with desk := { s.desk with book := B, committed := insert (j, a) s.desk.committed } }, k)
    else pure (none, s, k)
  | .late x, (s, k) => if Late x ∧ s.desk.Admits x then do
      let ((r, B), W) ← (Book.step C C'.1 N x s.desk.book).serve (σ := Vault p) (fun
        | .inl z, W => (·, W) <$> hashed z
        | .inr z, W => if Stays z then sample (Vault.answer key z W) else pure (blank z, W)) { shifts := s.shifts }
      let (D, sends) := s.desk.note (fun _ => {}) B x r
      let s := { s with desk := D, shifts := W.shifts }
      match sends with
      | some (j, l, chals) => (fun u => ((r, some ⟨l, u⟩), s, k)) <$> L.send (s.mine j) (k.at j) j chals key.1.2 0 l
      | none => pure ((r, none), s, k)
    else pure ((x.refuse, none), s, k)
  | x, (s, k) => (fun r => (r.1, r.2, k)) <$> Frame.turn N L.ports key υ x s
/-- The moves of `Engine/Specified` and calls of the new oracles, but for reads of hidden keys under the label of layer keys. -/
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
def sender : MoulinTables.Call p → Option p.Party | .list j _ | .step j .. => some j | _ => none
/-- **The adversary of `Engine/Specified`.** It answers the new oracles itself. It has a party read its layer keys as in the game, keeps those toward corrupt parties, and
adds the pads under them to each message. -/
def unpadded (P : L.Player α) : KeyedPlayer V α :=
  let R₀ := Two (fun _ : Bytes => Out) fun x : {x : F.Turn C C' V.Post // x.Stays} => x.1.Reply (p.Party → F.Mac) Build.Post.Ans
  let R := Two R₀ (Ask.Ans (L := L))
  let out (x : F.Turn C C' V.Post) (h : x.Stays := by trivial) : Prog _ R (x.Reply (p.Party → F.Mac) Build.Post.Ans) := call (R := R) (.inl (.inr ⟨x, h⟩))
  let own (z : L.Ask) : Prog _ R z.Ans := call (R := R) (.inr z)
  let padded (k : L.Ring) (j : p.Party) : Option (Message F.R) → Prog _ R (Option (Message F.R))
    | some ⟨l, u⟩ => (fun pads => some ⟨l, u + (l.gather j fun O => ∑ i ∈ (O ∩ C).erase j, signed j i (pads i), 0)⟩) <$> L.pads own k j l
    | none => pure none
  aside L.law (Prod.fst <$> P.serve (σ := L.Rings) (fun
    | .inl z, k => (·, k) <$> call (R := R) (.inl (.inl z))
    | .inr ⟨.hash z, _⟩, k => (·, k) <$> out (.hash z)
    | .inr ⟨.key a b, _⟩, k => (·, k) <$> out (.key a b)
    | .inr ⟨.start j x, _⟩, k => (·, k) <$> out (.start j x)
    | .inr ⟨.collect j n, _⟩, k => (·, k) <$> out (.collect j n)
    | .inr ⟨.show j n i y, _⟩, k => (·, k) <$> out (.show j n i y)
    | .inr ⟨.engine (.inl z), _⟩, k => (·, k) <$> out (.engine z)
    | .inr ⟨.engine (.inr z), _⟩, k => (·, k) <$> own z
    | .inr ⟨.draw j, _⟩, k => do
      let g : Option F.Dg ← out (.draw j)
      if g.isSome ∧ k j = none then
        let r : L.Ring ← each p.N fun l => out (.engine (.stream j (pair j l) L.label))
        pure (g, update k j (some fun l => if l ∈ C then r l else none))
      else pure (g, k)
    | .inr ⟨.commit j a, _⟩, k => do pure (← padded (k.at j) j (← out (.commit j a)), k)
    | .inr ⟨.late x, _⟩, k => do
      let r : x.Reply × Option (Message F.R) ← out (.late x)
      (sender x).elim (pure (r, k)) fun j => (fun m => ((r.1, m), k)) <$> padded (k.at j) j r.2) fun _ => none)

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
open _root_.MoulinTables.Run.Frame

/-- **From pads and noise on keys to the ideal ones,** behind the layer of `Engine/Opened`. The first salt of a party costs `p.N` reads more. -/
def LayersToKeys : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (L : Layers V)
  (N : ℕ) (ν : Shares → PMF Pair) (δ : ℝ) (P : KeyShown → L.Player (Bytes × Sig)) (c : Tally) (q : ℕ), L.Near ν δ → (∀ w, L.Calls (P w) c q) →
  let behind (A : V.Game Prop) := late X.profile matching (opened V.T X.profile V.I matching V.O.opens V.O.simulator A)
  behind (L.play N P) ≤ behind (onKeysShown N ν fun w => L.unpadded (P w)) + L.cost δ q c.moves ∧
    ∀ w, KeyedCalls (L.unpadded (P w)) { c with steps := c.steps + p.N ^ 2 }
/-- **The joined bound,** from the set-up, the strings of batches and the messages on keys to key-only forgery, with noise from chains and the masked values of key
generation. -/
def JoinedOnLayers : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (L : Layers V)
  (N : ℕ) (d : Chains) (δ : ℝ) (P : KeyShown → L.Player (Bytes × Sig)) (z b) (c : Tally) (q : ℕ) (ε a : ℝ), Joined X z.k ε → V.Ok X.profile z b → ChainsFit d →
  p.dev = devs 17 d → L.Near (drawn 17 d) δ → N ≤ 2 ^ 65 → (∀ w, L.Calls (P w) c q) →
  let m := F.relayed c; let A := Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (P w)))); let G := L.play N P
  A.Calls c.h c.h' m ∧ V.chance X.profile G ≤ V.terms X.profile G c.d c.e + V.error X.profile z b c.raw c.fn (c.steps + p.N ^ 2) + L.cost δ q c.moves +
    factors p.N * (2 * (c.h' + m) * ε + floor N (c.h + 544 * m) (33 * m) +
      2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 544 * m) (33 * m)) (bits a))
/-- **The same for the rules of a deployment,** under each corrupt set and each set `C⁺` that holds it. -/
def DeployedOnLayers : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (z : Specified.Sizes) (ε : ℝ) (d : Chains) (N : ℕ), D.Ok z.k ε →
  ChainsFit d → p.dev = devs 17 d → N ≤ 2 ^ 65 → ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → let X := D.rules C C'
  ∀ (V : Build (F.setting C C')) (L : Layers V) (δ : ℝ) (P : KeyShown → L.Player (Bytes × Sig)) (b : ℕ) (c : Tally) (q : ℕ) (a : ℝ), V.Ok X.profile z b →
  L.Near (drawn 17 d) δ → (∀ w, L.Calls (P w) c q) →
  let m := F.relayed c; let A := Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (P w)))); let G := L.play N P
  V.chance X.profile G ≤ V.terms X.profile G c.d c.e + V.error X.profile z b c.raw c.fn (c.steps + p.N ^ 2) + L.cost δ q c.moves +
    factors p.N * (2 * (c.h' + m) * ε + floor N (c.h + 544 * m) (33 * m) +
      2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 544 * m) (33 * m)) (bits a))
/-- **The price in numbers,** for keys of 32 bytes, 48 fresh bytes and seeds of 64. -/
def LayeredNumbers : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (δ : ℝ) (q m : ℕ),
  p.N ≤ 25 → Nat.card L.Secret = 2 ^ 256 → Nat.card L.Fresh = 2 ^ 384 → Nat.card L.Seed = 2 ^ 512 → δ ≤ 1 / 2 ^ 260 → q ≤ 2 ^ 128 → m ≤ 2 ^ 128 →
  L.cost δ q m < bits 126

end MoulinTables.Run
