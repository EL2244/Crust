import MoulinCores.Statement.Engine.Joined
import MoulinCores.Statement.Engine.Numbers
import SeedEngine.Specified.Statement.Whole

/-! # Serac on the engine as specified: set-up, keys, hash and strings

The honest signers of `Engine/Game` and `Engine/First/Game` now stand around the engine of `SeedEngine/Specified`. Its parties read streams under the
keys that a set-up has stored, hash their salts from fresh bytes, read coins from streams and take the reply to a round as one string. The set-up is
Algorithm 6 of specs/seed-engine.md on a KEM, or the dealer of its section 7. This file holds what both kinds of key share: the calls of the
adversary, the two real worlds, their prices, and the code that answers these calls beside the functionality.

The adversary sends the messages of the set-up and makes its looks, lets a party admit a stored run, calls `H'` in all raw forms, returns the strings
of rounds, and reads each key of an honest party under each label of another step. It also names what a salt hashes beside the fresh bytes, and asks what
time shows of the streams of a batch.

**Limits.**
* The engine is the specified one apart from the points that `Specified/Statement/Whole` lists and those that the sentence on `SeedEngine.Specified.whole` in
  `Specified/TOPS.txt` adds. The programs are those of `Engine/Programs`, and
  `Engine/Translator` lists where they differ from the programs of specs/serac.md. So the bound is not one for the signer as specified or built.
  No row of the specification's table is shown to be an instance. Six of its ten rows have one line, its three rows of the first kind fold with stars, 13 of 25
  beside 12 is a row of proofs/serac.md alone, and pools hold up to 1,024 kits where the witnesses have 128.
* The signing key comes from a dealer that is ideal, and so do the tag keys. The steps after the message keep their ideal pads, keys and labels.
* Nobody tests the fields of a request that name the key and the set-up, and one set-up serves one key.
* The limits at the heads of `Engine/Translator`, `Engine/Joined` and `Engine/First/Translator` stay, but for those on seeds, pair keys, keys for covers,
  their streams, the set-up and own lists, which `fill` lets a coordinator leave out. The bytes of the noise sampler are uniform and unseen. In the first kind each `σ_v`, own keys, hand pads, blinds, screens and
  factors stay ideal, also those that the specification reads from seeds of this set-up.
* All honest holders admit one name. The code between the levels refuses a second name and a name under which the adversary has read keys, and it hides
  the keys of the admitted set-up from looks. In the specification the name in each share and the reports to the dealer do this. KEM keys of honest
  holders are authentic and serve nothing else, and a dealer of the set-up is honest and has private and authentic links (`Setup/Statement/Engine`, `Kem`,
  `Specified/Statement/Dealer`).
* A supply is stated for one pair `C`, `C⁺`. `Engine/Provided` shows that one public provision serves all corrupt sets of at most `f` holders.
* Layouts must read their coins from the stream. The rules `split`, `fill` and `shown` are free, and the claims have content only if an honest string passes,
  if `shown` gives the refused strings, and if they, `read` and `F` are cheap. `Witness/Engine/Supply` meets all premises on one row of each kind, on one slot
  at degree 260, in the form with Keccak. This supply is not cheap: a seed has `3 · 2^40` pages under each name, and one step reads over `2^61` pages at 17 of 25.
  Its KEM is a toy whose public key is the secret key, so no instance on a KEM has small terms, and no supply with AES is written. Written runs
  sign in these worlds at one point, with no corrupt party, in the form with Keccak, on layouts that read no salt, in batches of one item and at zero tag keys
  (`Witness/Engine/Signs`). Beside a random `H` and key a guess also signs, so the runs are also stated for each `H` and each key that fit. On the rows the hashes
  of their set-up are constant and their streams repeat across batches, so by reading the bound is void there. No rate is shown, and their calls are not counted.
* A call for time serves one label and counts as a move. To see the time of a step takes one call for each hidden label that the step reads, so `m` may be
  many times the number of steps.
* The written adversary draws all pages (`2^640` entries in the witness) and all streams of hidden keys at its start, and on a KEM also a key pair for each party
  and a ciphertext for each run and honest party. It names tables under all names at an admission. No claim says that it or `translate` reads few entries.
  By reading, each use lies at a name in use and costs a sum over the seeds, so the tables could fill entry by entry. Running time is not counted.

**Against Theorem 3** of proofs/serac-keys.md, the bound now holds of `ε_keys` the terms for the KEM, the set-up, pair keys, keys for covers and one
hidden seed. It leaves out layer keys, the second hidden seed, own keys, private seeds of the noise, the hash of a dealer of the signing key, the stored
digest of the keys and further set-ups with signing keys. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open SeedEngine.Specified (Hashing Streaming Intake Form Top Down Joint Suffices Dealing)
open SeedEngine.Setup.Setting (Serves Gate Look Draw Hedging Derive)
namespace Frame
variable {p : Profile} (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f)
/-- The one hidden seed is that of `C⁺`. -/
def hidden : Finset (F.setting C C').Sets := {show (F.setting C C').Sets from C'}

/-- What the specification adds to a frame: the hash with its pages, streams under keys, the form of strings, the set-up, and the function under seeds
and keys for covers. -/
structure Supply where
  hash : Hashing (F.setting C C')
  streams : Streaming hash
  intake : Intake (F.setting C C')
  setup : Setup.Setting
  serves : Serves (F.setting C C') streams.short setup
  form : Form streams setup
  /-- What salts hash beside the fresh bytes until the adversary names it. -/
  beside : p.Party → setup.Dg → hash.Beside

namespace Supply
variable {F C C'} (K : F.Supply C C') (X : F.Rules C C') {B Q α : Type} {RB : B → Type} {A : Q → Type}
/-- The premises on the set-up and on reading: values from streams lie within `δ` of uniform, also beside what time shows, all streams of `H'` but a share `η` hold enough strings, and
a label has at most `most` keys of pages. -/
structure Ok (z : Specified.Sizes) : Prop where
  setup : K.setup.Ok
  link : z.link = 1
  reads : K.streams.long.Reads X.profile z.δ z.apart
  timed : K.streams.Timed X.profile z.δ z.apart
  enough : Suffices X.profile z.η
  most : ∀ l, (K.streams.reach l).keys ≤ z.most

instance : Fintype K.streams.long.Streams := Keying.instFintypeStreams _
instance : Nonempty K.streams.long.Streams := ⟨fun l => (Keying.some _ l).some⟩
instance : Nonempty K.streams.short.Fn := ⟨fun _ l => (Keying.some _ l).some⟩

/-! ## Calls -/
/-- What the salt of each party hashes beside the fresh bytes, given the name of the set-up. -/
abbrev Beside := p.Party → K.setup.Dg → K.hash.Beside
variable (B) in
/-- The calls that honest signers and the adversary make: those of set-up and engine, a draw of a salt, and the naming of what salts hash. -/
inductive Port | top (c : (B ⊕ K.setup.Look) ⊕ Top K.streams K.setup) | draw (j : p.Party) | beside (z : K.Beside)
variable {K} in
abbrev Port.Ans (RB : B → Type) : K.Port B → Type | top c => Two (Two RB Look.Ans) Top.Ans c | draw _ => Option F.Dg | beside _ => Unit
/-- A call of the engine. -/
def run (c : (F.setting C C').Call) : Prog (K.Port B) (Port.Ans RB) (Call.Ans _ c) := call (R := Port.Ans RB) (.top (.inr (.run c)))
/-- A salt hashes what was named last. -/
def salting : (c : K.Port B) → K.Beside → Joint K.streams K.setup B RB (c.Ans RB × K.Beside)
  | .top c, z => (·, z) <$> call c
  | .draw j, z => (·, z) <$> call (R := Two (Two RB Look.Ans) Top.Ans) (.inr (.draw j (z j)))
  | .beside z, _ => pure ((), z)
/-- A game that makes these calls, as an environment of set-up and engine. -/
def joint (G : Prog (K.Port B) (Port.Ans RB) α) : Joint K.streams K.setup B RB α :=
  Prod.fst <$> G.serve K.salting K.beside
variable (B) in
/-- The calls of the adversary. -/
inductive Post
  | setup (c : B ⊕ K.setup.Look) | admit (j : p.Party) (m : K.setup.Id) | stream (j : p.Party) (a : (F.setting C C').KeyName) (x : K.streams.Other)
  | hash (z : K.hash.Raw) | beside (z : K.Beside) | clock (j : p.Party) (n : ℕ) (u : (F.setting C C').Use)
  | join (j : p.Party) (n : ℕ) (y : F.Mac) | reply (j : p.Party) (n : ℕ) (e : F.Str) | verdict (j : p.Party) (n : ℕ) (y : (F.setting C C').Ver)
variable {K} in
def Post.port : K.Post B → K.Port B
  | setup c => .top (.inl c) | admit j m => .top (.inr (.admit j m)) | stream j a x => .top (.inr (.stream j a x)) | hash z => .top (.inr (.hash z))
  | beside z => .beside z | join j n y => .top (.inr (.run (.join j n y fun _ => ()))) | reply j n e => .top (.inr (.run (.reply j n e ())))
  | verdict j n y => .top (.inr (.run (.verdict j n y))) | clock j n u => .top (.inr (.clock j n u))
variable (B RB) in
/-- The ports of the honest signers. -/
def ports : Ports F C C' (K.Port B) (Port.Ans RB) (K.Post B) (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB where
  store i v y := K.run (.store (.short ⟨16, by omega⟩) i v y)
  draw j := call (R := Port.Ans RB) (.draw j)
  start j x w := K.run (.start j x w)
  result j n := K.run (.result j n)
  pass z := call z.port

/-! ## The real worlds and their prices

The seed of `C⁺` is the one hidden seed. The adversary makes `u` calls of `H'` and `m` moves that draw a salt, take a step, read a key or ask for time. Of these
`n` are starts and reads of keys, and parties take `b` requests. -/
open Setup.Setting (reorder hedged unhedged freshOpens freshSimulator wiredBound wiredTerms)
open Specified (above price dealtFresh dealtSimulator dealtTerms dealtCost)
variable (z : Specified.Sizes) (u m n b : ℕ)
/-- The price of the engine on keys, beside the terms of solvers. -/
def cost : ℝ := price K.hash X.profile z { hashes := 0, steps := m, salts := m, tests := m, names := b } u m + K.form.squares (F.hidden C C') n
section Kem
variable {W : K.setup.Wiring} (D : Hedging W)
/-- The messages of Algorithm 6, and the calls of its hashes for salts and coins. -/
abbrev Wired := Setup.Setting.Wire W ⊕ Derive D
@[inherit_doc Wired] abbrev Wired.Ans : K.Wired D → Type := Two Setup.Setting.Wire.Ans (Derive.Ans D)
variable (G : Prog (K.Port (K.Wired D)) (Port.Ans (Wired.Ans K D)) Prop)
/-- The game with the engine as specified, as an environment of the set-up on a KEM. -/
def overKem : Setup.Setting.Caller D Prop := (above K.serves X.profile K.intake K.form.fn (K.joint G)).via (reorder D)
/-- **The real world on a KEM.** -/
def onKem : ℝ := hedged D (K.overKem X D G)
/-- The terms for `F` under the hidden seed and the hidden keys for covers, and for the cipher. -/
def kemTerms : ℝ := |K.form.terms K.serves X.profile K.intake (freshOpens D) (freshSimulator D) (F.hidden C C') (K.joint G) n|
/-- All that lies between this world and the functionality, for `q` calls of the hash for pair keys and `q'` of the hashes for salts and coins. -/
def kemError (q q' : ℕ) : ℝ := wiredBound (unhedged D (K.overKem X D G)) q +
  (q' + Fintype.card K.setup.Id) * Fintype.card K.setup.Id / Fintype.card D.Fresh + K.cost X z u m n b + K.kemTerms X n D G
end Kem
section Dealer
variable (D : Dealing K.setup) (G : Prog (K.Port D.Post) (Port.Ans Dealing.Post.Ans) Prop)
/-- **The real world on keys from a dealer.** -/
def onDeal : ℝ := dealtFresh D (above K.serves X.profile K.intake K.form.fn (K.joint G))
/-- The terms for `F` under the keys of deals, pair keys, the hidden seed and the hidden keys for covers, and for the cipher. -/
def dealTerms (d : ℕ) : ℝ := dealtTerms D (above K.serves X.profile K.intake K.form.fn (K.joint G)) d +
  |K.form.terms K.serves X.profile K.intake Dealing.Post.opens (dealtSimulator D) (F.hidden C C') (K.joint G) n|
/-- All that lies between this world and the functionality, for `d` deals and `q` calls of the dealer's hashes. -/
def dealError (d q : ℕ) : ℝ := K.dealTerms X n D G d + dealtCost D d q + K.cost X z u m n b
end Dealer

/-! ## The answers beside the functionality -/
/-- One host below another. -/
def stacked {Q₁ Q₂ σ τ : Type} {A₁ : Q₁ → Type} {A₂ : Q₂ → Type} (k : (c : Q) → σ → Prog Q₁ A₁ (A c × σ)) (h : (c : Q₁) → τ → Prog Q₂ A₂ (A₁ c × τ))
    (c : Q) (s : σ × τ) : Prog Q₂ A₂ (A c × σ × τ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (k c s.1).serve h s.2
variable (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB)
/-- The ideal step of the set-up with its simulator `Z`, as in `Specified.beneath`. -/
def ideally : (c : (B ⊕ K.setup.Look) ⊕ Down K.streams K.setup) → Z.σ × K.setup.Func →
    Prog (K.streams.Act ⊕ K.setup.Draw) (Two Streaming.Act.Ans (Draw.Ans _)) (Two (Two RB Look.Ans) Down.Ans c × Z.σ × K.setup.Func)
  | .inl c, s => (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((Setup.Setting.front opens Z c s.1).serve Setup.Setting.step s.2).via fun w => .ask (.inr w) .ret
  | .inr (.fix n), s => .ask (.inr (.inl n)) fun hid => .ask (.inl (.fix
      (Setup.Setting.naming K.serves K.form.fn n ((s.2.named n).getD (Classical.arbitrary _)) hid))) fun _ => .ret ((), s)
  | .inr (.run c _), s => .ask (.inl (.run c)) fun a => .ret (a, s)
  | .inr (.draw i z), s => .ask (.inl (.draw i z)) fun a => .ret (a, s)
  | .inr (.stream _ _ a x), s => .ask (.inl (.read a x)) fun a => .ret (a, s)
  | .inr (.hash z), s => .ask (.inl (.hash z)) fun a => .ret (a, s)
  | .inr (.clock i n u _), s => .ask (.inl (.clock i n u)) fun a => .ret (a, s)
/-- The memory of this code: what salts hash, the admitted runs, the ideal step with its simulator and its values, and the simulator of the engine with
the answers of `H'`. -/
abbrev Memory := ((((K.Beside × Gate (F.setting C C') K.setup) × Z.σ × K.setup.Func) × ((w : K.setup.Draw) → Option w.Ans)) ×
  ((F.setting C C').Desk × (F.setting C C').Sim) × Option K.streams.short.Named) × ((w : K.hash.Other) → Option w.Ans)
/-- What this code draws at the start: the state of the simulator of the set-up, all pages, and the streams of hidden keys. -/
abbrev Lots := Z.σ × K.hash.Book × K.streams.long.Streams
def lots : PMF (K.Lots Z) := do pure (← Z.first, ← unif _, ← unif _)
def first (w : K.Lots Z) : K.Memory Z :=
  (((((K.beside, ⟨none, fun _ => none, fun _ => False⟩), w.1, Specified.blank _), fun _ => none), (⟨0, fun _ _ => none⟩,
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩), none), fun _ => none)
/-- One call goes through the code between the levels, the ideal step of the set-up and the simulator of the engine, down to the functionality. -/
def stack (w : K.Lots Z) : (c : K.Port B) → K.Memory Z → Prog (F.setting C C').Both (Both.Ans _) (c.Ans RB × K.Memory Z) :=
  stacked (stacked (stacked (stacked (stacked K.salting (Specified.gate K.serves)) (K.ideally opens Z)) (keeps (Draw.law _)))
    (Specified.simulator X.profile K.intake (F.hidden C C') (Classical.arbitrary _) X.matching w.2.1 w.2.2)) (keeps fun w : K.hash.Other => unif w.Ans)
/-- The calls of the functionality, as moves of an adversary beside it. Entries are empty and are dropped. The calls on which this code runs
store nothing and read no result. -/
def moves (draw : p.Party → Prog Q A (Option F.Dg)) (start : p.Party → F.Order ⊕ Bytes → Prog Q A (Option (F.Dg × ℕ)))
    (act : (c : (F.setting C C').Adv) → Prog Q A (Adv.Ans _ c)) : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c)
  | .inl (.draw j) => draw j | .inl (.start j x _) => start j x | .inr c => act c
  | .inl (.store ..) | .inl (.give ..) => pure () | .inl (.result ..) | .inl (.peek ..) => pure none

/-! ## Classes of calls -/
variable {K}
/-- Calls of `H'`. -/
def Post.hashes : K.Post B → Bool | hash _ => true | _ => false
/-- Steps of a batch, reads of keys and calls for time. -/
def Post.steps : K.Post B → Bool | stream .. | join .. | reply .. | verdict .. | clock .. => true | _ => false
/-- Reads of keys. -/
def Post.reads : K.Post B → Bool | stream .. => true | _ => false
/-- A class of messages and looks of the set-up. -/
def Post.sends (o : B ⊕ K.setup.Look → Bool) : K.Post B → Bool | setup c => o c | _ => false
end Supply
end Frame

open Frame.Supply Setup.Setting in
/-- **The errors at size,** for each game. Take a frame in bounds and the sizes and caps of `NumbersOnEngine`, with the `u` calls of `H'` and one more for each
move as the calls of the engine's hash, at most 32
parties in all set-ups, 64 fresh bytes, two keys for a first coin, three for a label, refused strings that cost `2^-129` in all and a share `2^-260` of streams that run
out. Take keys of 32 bytes, digests of 64, at most `2^64` runs or deals, `2^128` calls of the hash for pair keys, `2^128` in all of the hashes for salts and
coins or of a dealer's two hashes, and a KEM that fails with chance at most
`2^-174`. Beside the terms of solvers and finders and the squares of the blocks, each error is at most `2^-122`, with `2^-169` more for each run on a KEM. With
no block of a cipher, as in the form with Keccak, the squares are zero. The failures give `2^-105` at `2^64` runs. The floor of `2^-101` at `2^65` tests in
`joinedBound` stays.

**Terms.** On a KEM up to `2^69` terms each for the KEM and for pair keys remain. On a dealer the claim puts no cap on runs, and `2^64` deals to 17 honest holders
among 25 parties give over `2^72` terms for pair keys. **Work.** A search with work `2^128` gives `2^-59` over `2^69` terms, but this is not the work of the solvers. Each
solver runs all honest parties, and a party reads all pages or blocks of its seeds at each step. At `2^113` moves on 17 of 25 with three parts of `2^20` blocks the
count is over `2^154` blocks, and the same search gives over `2^-33`. This is a count and not forced work, since `2^62` requests allow only about `2^73` steps that read seeds. In the supply of `Witness/Engine/Supply` the count of `Specified.SetCalls` passes `2^174`, where it gives over
`2^-13`. The forger calls `H` up to `h + 2^128.8` times at `2^113` moves on 17 of 25 in two stages, with batches and pools of up to 128. The search leaves out
the lattice problem of ML-KEM-1024. At its estimate of 262.3 bits in gates, with a call or block as `2^18` gates, the terms of the KEM lie 11.7 bits higher, at
`2^-47.3`, over `2^-21.3` and over `2^-1.3`. These figures are by hand. **AES.** The squares count each start and each read at the longest stream.
At an assumed length of `2^20` blocks for each of three parts, each costs `2^-87.4`, and `2^62` batches with 25 honest starts cost over `2^-21`, where the
`2^-89` for each batch in section 6 of proofs/serac.md gives `2^-27`. The script behind this figure, code/calc/variants/moulin_cores_costs.py, counts about
`2^19` blocks of data for all parts together, and spare blocks add a factor that is not known. The squares can pass 1 under the caps. -/
def ErrorsAtSize : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C')
  (z : Specified.Sizes) (l u m n : ℕ), F.Ok → (F.setting C C').Sized l → l = 256 ∨ l = 260 → 2 ^ 256 ≤ residues F.short.check.Λ →
  2 ^ 256 ≤ residues F.long.check.Λ → Fintype.card K.setup.H ≤ 32 → z.k = Common.q ^ 11 → z.link = 1 → z.apart ≤ 1 → z.most ≤ 3 → z.η ≤ bits 260 →
  (F.setting C C').perStep * m * z.δ ≤ bits 129 → Capped X (u + m) m → Fintype.card K.hash.Fresh = 2 ^ 512 → K.hash.first.keys ≤ 2 →
  Fintype.card K.setup.K = 2 ^ 256 → Fintype.card K.setup.Dg = 2 ^ 512 →
  let squares := K.form.squares (F.hidden C C') n
  (∀ (W : K.setup.Wiring) (D : Hedging W) G (q q' : ℕ), Fintype.card K.setup.Id ≤ 2 ^ 64 → W.κ.failure ≤ bits 174 → Fintype.card D.Fresh = 2 ^ 512 →
    q ≤ 2 ^ 128 → q' ≤ 2 ^ 128 → K.kemError X z u m n (2 ^ 62) D G q q' ≤
      wiredTerms (unhedged D (K.overKem X D G)) + K.kemTerms X n D G + squares + bits 122 + Fintype.card K.setup.Id * bits 169) ∧
  (∀ (D : Dealing K.setup) G (d q : ℕ), Fintype.card D.Fresh = 2 ^ 512 → d ≤ 2 ^ 64 → q ≤ 2 ^ 128 →
    K.dealError X z u m n (2 ^ 62) D G d q ≤ K.dealTerms X n D G d + squares + bits 122) ∧
  (K.form.blocks = 0 → squares = 0)

end MoulinCores.Run
