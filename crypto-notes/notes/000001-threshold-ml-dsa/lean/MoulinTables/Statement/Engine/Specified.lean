import MoulinTables.Statement.Engine.Deployed
import MoulinTables.Statement.Engine.Opened

/-! # Frazil on the engine as specified, in three rounds

The game of `Engine/Game` on the engine of `SeedEngine/Specified`. Keys come from the set-up on a KEM or from a dealer. Salts are hashed from fresh bytes,
rounds are strings, coins are read from the answers of `H'`, and streams are pages under keys that `F` gives. Under seeds and keys for covers `F` is a random
oracle, as Lemma 4 of proofs/frazil.md asks. Under pair keys it is a fixed function with PRF terms, where that file takes an oracle. Nobody names streams, and
the pieces `υ_U` are read from them. The adversary also has the messages and looks of the set-up,
admissions, calls of `H'` and `F`, reads under labels of other steps, and the call for time. This call gives what `shown` gives of one stream under a label of the engine, while a batch
goes on. The claims hold for each `shown` that meets `Streaming.Timed`, such as the list of refused strings, and by default it shows nothing. The streams of pieces are among these streams. Time does
not show in key generation, in the set-up, in arithmetic or in any step after a pass, where the specification lets it show the refused strings of pads and of draws from private seeds. No term pays for this.

**Built into the game.** Four premises stand in the game itself, and no term pays for them. (1) Agreement on the set-up is ideal. The code between the levels keeps one state for all honest
holders and refuses a second name, where the specification leaves this to callers and their reports on a key. (2) The KEM keys of honest holders are authentic. (3) Looks hide the keys of the admitted set-up, and a
set-up whose keys have shown cannot be admitted. (4) Salts take uniform fresh bytes. By section 9 of specs/frazil.md, one honest party whose bytes for a salt repeat gives the key beside `f` cheaters.

**Against the specification.** All pieces lie under the name of the batch, where specs/frazil.md hashes this name once more. No term pays for this hash. So the label of a seed has
four keys of pages, for sources, masks, blinds and pieces. A party takes all pieces as outputs at its pass, where the specification reads some of them again. The
program, its schedule and its circuits are those of `Engine/Program`. One key has one circuit for each table, where a request of the specification picks deep or short
ones. A piece modulo `2^n` has `n` bits, where the specification takes the whole number if the check folds, so its profiles on one slot are no instance. One cap serves nonces, kits and coins, so its
128, 512 and 128 need plans and readers for 512 nonces. No witness has a batch over 128, and that the premises hold at 512 is a guess. Salts and requests do
not hold `kid`. A dealer makes the signing key, and the masked values of key generation are drawn apart from the seeds, where the specification runs key
generation as a batch on this set-up. Layer keys, own keys and private seeds are not in this game (see `Engine/Layered`). Pads, digests and chain values after a pass stay those of
`Wire/Game`. The limits of `Engine/Translator` and of `Specified.Statement.Whole` stay, but for seeds, pair keys in batches, keys for covers, the pieces `υ_U`, the set-up, one table of known
streams for all requests and the inexact draw of values. The limits on time stay in full. The form with AES is no instance. Hash, streams and set-up are given in types that name `C` and `C⁺`, also beside a deployment, so
no claim speaks of one build for all corrupt sets.

**Cost.** The translator runs the adversary once, behind the layer of `Engine/Opened`. Each call of `F` on a seed may cost a look at a name, and so the work that
`Engine/Translator` names for a read. It also lays out one stream of at most `b` pages. At the caps below the looks take about `2^166` steps at 17 of 25 with batches of 512, with no
work of an honest party, and at `b = 2^32` the streams hold `2^167` words. The translator first draws a whole table of streams, with entries for all `2^512` names, and the first state of the layer, which on a KEM holds one
encapsulation for each run and honest party (`Engine/Opened`). That the table can be read entry by entry is a remark, and no claim bounds the entries read. The claims have content only for a build whose
`read`, `shown`, `join`, `split` and `fill` are cheap and whose `read` is cheap to invert. No premise asks for this, and no witness shows a reader to be cheap.

**The figures below are not the whole bound.** They leave out the terms of the set-up (`Engine/Solvers`) and the end term, and either may be far larger. A guess of the challenge, with `z = 0` and no hint,
takes three calls of `H`. So at `2^128` calls some adversary within the counts wins with a chance over `2^-101`, by reading. The count in the terms charges each move and is about `2^153`.
The forger itself calls the hash at most `h + 1088 s` times for `s` signing moves (`Fine`), which is about `2^138` if all `2^128` other moves sign. No figure is given for the end term
at the work of the looks and the streams. `Witness/Engine/Remarks` checks the arithmetic. -/
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened
open MoulinCores (bits smoothFactor)
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {α : Type}
/-- The moves that stay. -/
def Turn.Stays {Z : Type} : F.Turn C C' Z → Prop | .fix _ | .read _ => False | _ => True
variable (V : Build (F.setting C C'))
/-- The calls of honest code. No stream is named. -/
def keyedPorts : Ports F C C' V.Call (Outer.Ans V.O.Ans) V.Post (p.Party → F.Mac) Build.Post.Ans where
  store l v y := V.top (.run (.store (.ring 16) l v y))
  fix _ := pure ()
  draw j := V.top (.draw j (V.beside j))
  start j x := V.top (.run (.start j x ()))
  result j n := V.top (.run (.result j n))
  pass z := call z.call
/-- The adversary. -/
abbrev KeyedPlayer := Prog (Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays}) (Two (fun _ => Out) fun x => x.1.Reply (p.Party → F.Mac) Build.Post.Ans)
variable {V}
/-- The adversary in the game of `Engine/Game`, after one idle move that lets parties start. -/
def entered (P : KeyedPlayer V α) : F.Player C C' V.Post (p.Party → F.Mac) Build.Post.Ans α :=
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') (p.Party → F.Mac) Build.Post.Ans))
  do ask (.inr (.fix (Classical.arbitrary _))); P.via fun | .inl z => ask (.inl z) | .inr x => ask (.inr x.1)
variable (X : F.Rules C C') (N : ℕ)
/-- The game, with exact noise. -/
def onKeys (P : KeyedPlayer V (Bytes × Sig)) : V.Game Prop := play N (keyedPorts V) (entered P)
/-- The game with a sampler and the masked values of key generation. -/
def onKeysShown (ν : Shares → PMF Pair) (P : KeyShown → KeyedPlayer V (Bytes × Sig)) : V.Game Prop := playShown ν N (keyedPorts V) fun w => entered (P w)

/-! ## The translator -/
/-- A move of the adversary of the functionality. -/
def toRuns (x : Bytes ⊕ F.Turn C C' (F.setting C C').Adv) := call (R := Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans (F.setting C C')))) x
/-- The calls of the layer as moves. It names the table `k`, and a look reads the pieces `υ_U`. Entries are empty, and no other call of honest code comes here. -/
def moves (k : (F.setting C C').Table) : (c : Opened.Late (F.setting C C')) → F.RunPlayer C C' c.Ans
  | .inl (.inl (.draw j)) => toRuns (.inr (.draw j))
  | .inl (.inl (.start j x _)) => toRuns (.inr (.start j x))
  | .inl (.inl (.store ..)) | .inl (.inl (.give ..)) => pure ()
  | .inl (.inl (.result ..)) | .inl (.inl (.peek ..)) => pure none
  | .inl (.inr z) => toRuns (.inr (.engine z))
  | .inr none => toRuns (.inr (.fix k))
  | .inr (some rid) => (fun υ : Option F.Rounds => withRounds (k.src rid) (υ.getD 0)) <$> toRuns (.inr (.read rid))
/-- **The adversary of the functionality.** It first draws a whole table and the first state of the layer. Salts, starts and the adversary's own calls go through the layer, and all other moves go on. -/
def carried (P : KeyedPlayer V α) : F.RunPlayer C C' α := do
  let k ← sample (unif (F.setting C C').Table); let u ← sample (first V.S V.O.simulator)
  let R := Two (Two (fun _ : Bytes => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (Own.Ans (Y := V.Y) (P := V.P))
  let out {β : Type} (x : F.RunPlayer C C' β) : Prog _ R β := x.via fun z => call (R := R) (.inl z)
  let layer (c : V.Call) (s : State V.S V.O.simulator) : Prog _ R (c.Ans V.O.Ans × State V.S V.O.simulator) :=
    (host V.T X.profile V.I matching V.O.opens V.O.simulator u.1 u.2.1 c s).via fun
      | .inl l => out (moves k l) | .inr z => call (R := R) (.inr z)
  aside Own.law (Prod.fst <$> P.serve (fun
    | .inl z, s => (·, s) <$> out (toRuns (.inl z))
    | .inr ⟨.hash z, _⟩, s => (·, s) <$> out (toRuns (.inr (.hash z)))
    | .inr ⟨.key a b, _⟩, s => (·, s) <$> out (toRuns (.inr (.key a b)))
    | .inr ⟨.collect j n, _⟩, s => (·, s) <$> out (toRuns (.inr (.collect j n)))
    | .inr ⟨.commit j a, _⟩, s => (·, s) <$> out (toRuns (.inr (.commit j a)))
    | .inr ⟨.show j n i y, _⟩, s => (·, s) <$> out (toRuns (.inr (.show j n i y)))
    | .inr ⟨.late x, _⟩, s => (·, s) <$> out (toRuns (.inr (.late x)))
    | .inr ⟨.draw j, _⟩, s => layer (.inl (.inr (.draw j (V.beside j)))) s
    | .inr ⟨.start j x, _⟩, s => layer (.inl (.inr (.run (.start j x ())))) s
    | .inr ⟨.engine z, _⟩, s => layer z.call s) u.2.2)

/-! ## Counts -/
/-- Steps are salts, starts, Joins, replies, Verdicts, reads under labels of other steps and calls for time. Other moves are the key, Commit, showings and the calls after Commit,
those of `H₊` among them. Moves on items are starts, collects and calls for time. A call for time is counted as one look at a name, though the start has laid out its stream. -/
structure KeyedCalls (P : KeyedPlayer V α) (c : Tally) : Prop where
  h : P.Calls Sum.isLeft c.h
  h' : P.Calls (fun | .inr ⟨.hash _, _⟩ => true | _ => false) c.h'
  raw : P.Calls (fun | .inr ⟨.engine (.hash _), _⟩ => true | _ => false) c.raw
  fn : P.Calls (fun | .inr ⟨.engine (.fn _), _⟩ => true | _ => false) c.fn
  steps : P.Calls (fun
    | .inr ⟨.draw _, _⟩ | .inr ⟨.start .., _⟩ | .inr ⟨.engine (.join ..), _⟩ | .inr ⟨.engine (.reply ..), _⟩ | .inr ⟨.engine (.verdict ..), _⟩
    | .inr ⟨.engine (.stream ..), _⟩ | .inr ⟨.engine (.clock ..), _⟩ => true
    | _ => false) c.steps
  moves : P.Calls (fun | .inr ⟨.key .., _⟩ | .inr ⟨.commit .., _⟩ | .inr ⟨.show .., _⟩ | .inr ⟨.late _, _⟩ => true | _ => false) c.moves
  items : P.Calls (fun | .inr ⟨.start .., _⟩ | .inr ⟨.collect .., _⟩ | .inr ⟨.engine (.clock ..), _⟩ => true | _ => false) c.items
  setup : ∀ o, P.Calls (fun | .inr ⟨.engine (.setup (.inl y)), _⟩ => V.O.mark o y | _ => false) (if o then c.e else c.d)
variable (F) in
/-- The calls of the game of `Wire/Game`. -/
def relayed (c : Tally) : ℕ := c.moves + F.most * (6 * c.items + 3 * c.fn)
end Frame
open _root_.MoulinTables.Run.Frame

/-- **From the set-up and the engine as specified to the functionality.** -/
def SpecifiedToRuns : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (N : ℕ)
  (P : KeyedPlayer V (Bytes × Sig)) (z b) (c : Tally) (ε : ℝ), Joined X z.k ε → V.Ok X.profile z b → KeyedCalls P c →
  V.chance X.profile (onKeys N P) ≤ onRuns N X (carried X P) + V.terms X.profile (onKeys N P) c.d c.e + V.error X.profile z b c.raw c.fn c.steps
/-- The two translators add no call of `H` or `Hash`. They make at most one call of the game for each other move, `6 most` for each move on items and `3 most` for
each call of `F`. -/
def SpecifiedCalls : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (α : Type)
  (P : KeyedPlayer V α) (c : Tally), KeyedCalls P c → (translate X (carried X P)).Calls c.h c.h' (F.relayed c)
/-- **The joined bound,** from the set-up, the strings of batches and the messages of Commit and signing to key-only forgery. -/
def UnforgeableAsSpecified : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C'))
  (N : ℕ) (P : KeyedPlayer V (Bytes × Sig)) (z b) (c : Tally) (ε a : ℝ), Joined X z.k ε → V.Ok X.profile z b → N ≤ 2 ^ 65 → KeyedCalls P c →
  let m := F.relayed c; let A := Wire.translate C C'.1 N (translate X (carried X P))
  let added := V.terms X.profile (onKeys N P) c.d c.e + V.error X.profile z b c.raw c.fn c.steps + 2 * (c.h' + m) * ε + floor N (c.h + 544 * m) (33 * m)
  V.chance X.profile (onKeys N P) ≤ added + smoothFactor ^ (3 * N) * Real.exp (N * Row.three.loss) * endTerm C C'.1 N A (c.h + 544 * m) (33 * m) ^ (1 - 1 / 256 : ℝ) ∧
    V.chance X.profile (onKeys N P) ≤ added + 2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N A (c.h + 544 * m) (33 * m)) (bits a)
/-- **The same with noise from chains and the masked values of key generation.** -/
def JoinedAsSpecified : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C'))
  (N : ℕ) (d : Chains) (P : KeyShown → KeyedPlayer V (Bytes × Sig)) (z b) (c : Tally) (ε a : ℝ), Joined X z.k ε → V.Ok X.profile z b → ChainsFit d → p.dev = devs 17 d →
  N ≤ 2 ^ 65 → (∀ w, KeyedCalls (P w) c) →
  let m := F.relayed c; let A := Wire.moving (roundings 17) (feigning fun w => translate X (carried X (P w))); let G := onKeysShown N (drawn 17 d) P
  A.Calls c.h c.h' m ∧ V.chance X.profile G ≤ V.terms X.profile G c.d c.e + V.error X.profile z b c.raw c.fn c.steps + factors p.N * (2 * (c.h' + m) * ε + floor N (c.h + 544 * m) (33 * m) +
    2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 544 * m) (33 * m)) (bits a))
/-- **The same for the rules of a deployment,** under each corrupt set and each set `C⁺` that holds it. -/
def DeployedAsSpecified : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (z : Specified.Sizes) (ε : ℝ) (d : Chains) (N : ℕ), D.Ok z.k ε →
  ChainsFit d → p.dev = devs 17 d → N ≤ 2 ^ 65 → ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → let X := D.rules C C'
  ∀ (V : Build (F.setting C C')) (P : KeyShown → KeyedPlayer V (Bytes × Sig)) (b : ℕ) (c : Tally) (a : ℝ), V.Ok X.profile z b → (∀ w, KeyedCalls (P w) c) →
  let m := F.relayed c; let A := Wire.moving (roundings 17) (feigning fun w => translate X (carried X (P w))); let G := onKeysShown N (drawn 17 d) P
  V.chance X.profile G ≤ V.terms X.profile G c.d c.e + V.error X.profile z b c.raw c.fn c.steps + factors p.N * (2 * (c.h' + m) * ε + floor N (c.h + 544 * m) (33 * m) +
    2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 544 * m) (33 * m)) (bits a))
/-- **The added terms in numbers.** Take the sizes of `Opened.Figures`, `ε ≤ 2^-256` and batches of at most 512. At `2^128` calls of each of `Hash`, `H'` and `F`, `2^128` other moves,
`2^100` steps and `2^100` moves on items, engine, guessed seeds and pages add under `2^-118` and the messages under `2^-116`. The forger in the end term makes the calls of the hash that `Fine`
counts, and as written takes `2^166` steps for its looks at names, beside streams that hold over `2^167` words at `2^32` pages, and its term may be far larger than these figures
and than the floor of `2^-94` at `2^65` attempts (see the head of this file).
The terms of the set-up are not in these figures. They hold one term for the KEM and one for the PRF for each run and holder, and may be the largest
(`Setup.Figures`). Their solvers run this whole game and draw `F` themselves. `Engine/Solvers` counts their calls for `onKeysShown`, and gives a figure for the terms of the set-up with no solver.
Calls for time count among the steps and among the moves on items. To see all time of a batch takes one call for each label whose key the adversary lacks, up to about `2^20` at 17 of 25. -/
def SpecifiedNumbers : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C'))
  (z : Specified.Sizes) (b : ℕ) (c : Tally) (ε : ℝ), Joined X z.k ε → ε ≤ bits 256 → p.N ≤ 25 → F.most ≤ 512 → Fintype.card F.Dg = 2 ^ 512 → Fintype.card V.Y.Fresh = 2 ^ 512 →
  Fintype.card V.S.Key = 2 ^ 256 → Fintype.card F.Mac = 2 ^ 256 → #F.family ≤ 2 ^ 16 → z.k = 2 ^ 256 → z.link = 0 → z.apart ≤ 1 → z.most ≤ 4 →
  V.Y.first.keys ≤ 2 → b ≤ 2 ^ 32 → z.δ ≤ 1 / 2 ^ 247 → z.η ≤ 1 / 2 ^ 260 → c.h' ≤ 2 ^ 128 → c.raw ≤ 2 ^ 128 → c.fn ≤ 2 ^ 128 → c.moves ≤ 2 ^ 128 →
  c.steps ≤ 2 ^ 100 → c.items ≤ 2 ^ 100 → V.error X.profile z b c.raw c.fn c.steps < bits 118 ∧ 2 * (c.h' + F.relayed c) * ε < bits 116
/-- **Refused strings under one seed,** for 512 items of each kind among 25 holders: values modulo `P` with 17 strings of eight bytes, and values modulo `q` with 33 strings. The figure also bounds what time shows. -/
def PieceFigure : Prop := (512 * (2 + 12 * 25) : ℝ) * (1 - (prime * ((2 ^ 64 - 1) / prime) : ℕ) / 2 ^ 64) ^ 17 +
  512 * 1280 * (1 - (Common.q : ℝ) / 2 ^ 23) ^ 33 < 1 / 2 ^ 249

end MoulinTables.Run
