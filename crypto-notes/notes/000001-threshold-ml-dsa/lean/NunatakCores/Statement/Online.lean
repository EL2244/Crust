import NunatakCores.Statement.Attempt
import Common.Ladder.Statement.Convolve
/-! # Nunatak on cores: the game over the functionality, and the theorem

The adversary calls the hash and the ideal steps of proofs/cores.md, section 1, for a key of the first kind. Each call stands
for the moment at which the functionality draws or shows a value. The record `Seen` holds all that is public, and `Seen.Allows` lists
the calls that it allows. These rules are what the proof reads of Lemma 1 on cores: an item is read once, by the newest attempt
that names it, and a spoiled item is never read. `Statement.Signers` puts the honest signers around this game.

The adversary sees or names more than in proofs/cores.md (section 1) and proofs/nunatak-cores.md (section 2).

* It names the values of all signers but the hidden one (`Statement.Attempt`).
* It names all its values for a new nonce when `g` shows, and `J`, `υ` and the late values of blocks when the attempt is settled.
* It opens the items of a settled attempt in any order, with no test between them, each under any challenge.
* A spoil may show single items. It also shows the bits `u`.

Three steps have no call. Check shows a function of shown values (`DitherShown`). An entry in a batch that is already spoiled
reads shown values and masks that never open, so the adversary can draw it. Steps 6 and 7 show nothing until all honest signers have
called on one view.

**Model.** One key from an ideal key generation, a uniform seed and matrix apart from the hash, a classical random oracle, and a win on
a message that is not signed. A message is signed once an attempt on it is settled, also if nothing is released. The functionality holds
the key and the items whole, and no share shows: this is no proof for a threshold, which the engine must give. Pads, tags, digests, private seeds and the engine are ideal, so `ε_pad` and the terms of Lemma 2 on cores
do not appear. The variants in section 4 of proofs/nunatak-cores.md, a refresh, copied state, adaptive corruption and quantum calls are left out.

**Against proofs/nunatak-cores.md.** The bound is that of section 3 there, with `n = h + 13 (m + 2)` for `Q_h` at `h` calls of the hash and `m` other calls. The
hops come in another order. First each attempt in turn moves to copies of its items (two terms, `detach`). Then all challenges
are written over the hash, and each attempt in turn is simulated (one term, `swap`). The simulator writes over a point with no test.
A spoil of an attempt's own batch shows its copies, which a simulator can draw with no key, so it is no part of `E_k` here.

**Cost.** Each reduction runs the adversary once. Calls of the hash are counted and running time is not. The reductions draw
uniform values and the profile's coins and compute its rules, so the claims have content only for a profile whose maps are cheap. A spoil of a void
attempt draws a void term, by a loop of about 5,500 uniform draws in the mean. -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly
variable (p : Profile)

/-- A batch and an index in it. Attempts and nonces have such names. -/
abbrev Name := ℕ × ℕ
/-- A block is named by the attempt for which it was made, and its slot. -/
abbrev Block := Name × p.Slot
inductive Item | nonce (n : Name) | block (b : Block p)
/-- What an attempt names: its nonce, and the birth of the block in each slot. -/
structure Plan where (nonce : Name) (born : p.Slot → Name)

/-- The calls of the ideal steps. -/
inductive Ask
  /-- Key generation shows `ρ`, `A` and `t`. -/
  | key
  /-- Step 2. A new nonce shows `g`. -/
  | nonce (n : Name) (v : p.Named) (rest : Vec 5 (ZMod 8)) | block (b : Block p) (v : p.Named)
  /-- Step 3, the entry of the hidden signer. It shows the cells `J_h`, or *void*. -/
  | enter (a : Name) (π : Plan p) (R : Vec 6 Fq)
  /-- Step 5. A spoil shows an item, or all items and the dither of an attempt that was entered. -/
  | showNonce (n : Name) | showBlock (b : Block p) | spoil (a : Name)
  /-- Steps 4 and 6, at the call that settles the attempt. It shows `w₁` and the challenge `c`, and the message is signed. -/
  | settle (a : Name) (msg : Bytes) (ρ : Round p)
  /-- Step 7 on a block and on the nonce, under a challenge `c*`. -/
  | low (a : Name) (b : p.Slot) (c : Chal) | resp (a : Name) (c : Chal)
  /-- The last step of the signers. -/
  | release (a : Name)
variable {p} in
abbrev Ask.Shows : Ask p → Type
  | key => Public | nonce .. => Vec 5 (ZMod 8) | block .. => Unit | enter .. => Option (Vec 6 ℕ)
  | showNonce _ => Nonce p | showBlock _ => Core p | spoil _ => Items p × High | settle .. => High × Chal
  | low .. => Vec 6 Fq | resp .. => Vec 5 Fq | release _ => Option (Vec 5 ℤ)
variable {p} in
/-- A call that the rules refuse gets `none`. -/
abbrev Ask.Reply (x : Ask p) : Type := Option x.Shows

/-! ## The record and its rules -/
/-- The state of an item: not yet made, named by no attempt, named last by `a`, read by `a` under `c`, shown alone, or shown with `a`. -/
inductive Hold | unborn | free | held (a : Name) | read (a : Name) (c : Chal) | shown | spoiled (a : Name)
/-- What is public of an attempt. -/
structure Try where
  /-- Attempts are numbered by their entries, from 0 on. -/
  number : Option ℕ := none
  plan : Plan p := ⟨0, 0⟩
  setting : Setting p := ⟨⟨default, 0, 0⟩, default, 0⟩
  own : Option (Vec 6 ℕ) := none
  round : Round p := ⟨0, 0, default⟩
  /-- The true challenge, from the settling on. -/
  chal : Option Chal := none
structure Seen where
  births : Name → Birth p := fun _ => ⟨default, 0, 0⟩
  named : Block p → p.Named := default
  hold : Item p → Hold := fun _ => .unborn
  tries : Name → Try p := fun _ => {}
  count : ℕ := 0
  signed : List Bytes := []

variable {p}
def Plan.block (π : Plan p) (b : p.Slot) : Block p := (π.born b, b)
def Plan.Names (π : Plan p) (y : Item p) : Prop := y = .nonce π.nonce ∨ ∃ b, y = .block (π.block b)
namespace Seen
variable (s : Seen p)
def setting (π : Plan p) (R : Vec 6 Fq) : Setting p := ⟨s.births π.nonce, fun b => s.named (π.block b), R⟩
/-- All items of the attempt are in the state `h`. -/
def All (a : Name) (h : Hold) : Prop := ∀ y, (s.tries a).plan.Names y → s.hold y = h
/-- A batch may name the item: it was made and nobody read it, and it is no block of a void attempt. -/
def Takes (y : Item p) : Prop := s.hold y = .free ∨ ∃ a, s.hold y = .held a ∧ ((s.tries a).own ≠ none ∨ ∃ n, y = .nonce n)
/-- The calls that the record allows, with at most `Q` attempts. -/
def Allows (Q : ℕ) : Ask p → Prop
  | .key => True
  | .nonce n .. => s.hold (.nonce n) = .unborn
  | .block b _ => s.hold (.block b) = .unborn
  | .enter a π _ => (s.tries a).number = none ∧ s.count < Q ∧ ∀ y, π.Names y → s.Takes y
  | .showNonce n => s.Takes (.nonce n)
  | .showBlock b => s.Takes (.block b)
  | .spoil a => (s.tries a).chal = none ∧ s.All a (.held a)
  | .settle a _ ρ => (s.tries a).own ≠ none ∧ (s.tries a).chal = none ∧ s.All a (.held a) ∧ p.OnGrid ρ.J
  | .low a b _ => (s.tries a).chal ≠ none ∧ s.hold (.block ((s.tries a).plan.block b)) = .held a
  | .resp a _ => (s.tries a).chal ≠ none ∧ s.hold (.nonce (s.tries a).plan.nonce) = .held a
  | .release a => ∃ c, (s.tries a).chal = some c ∧ s.All a (.read a c)
def mark (P : Item p → Prop) (h : Hold) : Seen p := { s with hold := fun y => if P y then h else s.hold y }
/-- The record after a call with its reply. -/
def note : (x : Ask p) → x.Shows → Seen p
  | .key, _ | .release _, _ => s
  | .nonce n v rest, g => { s.mark (· = .nonce n) .free with births := update s.births n ⟨v, rest, g⟩ }
  | .block b v, _ => { s.mark (· = .block b) .free with named := update s.named b v }
  | .enter a π R, own => { s.mark π.Names (.held a) with
      tries := update s.tries a { number := s.count, plan := π, setting := s.setting π R, own }, count := s.count + 1 }
  | .showNonce n, _ => s.mark (· = .nonce n) .shown
  | .showBlock b, _ => s.mark (· = .block b) .shown
  | .spoil a, _ => s.mark (s.tries a).plan.Names (.spoiled a)
  | .settle a msg ρ, r => { s with
      tries := update s.tries a { s.tries a with round := ρ, chal := r.2 }, signed := msg :: s.signed }
  | .low a b c, _ => s.mark (· = .block ((s.tries a).plan.block b)) (.read a c)
  | .resp a c, _ => s.mark (· = .nonce (s.tries a).plan.nonce) (.read a c)
/-- The event `E_k`, but for a spoil of attempt `k` itself: another call took an item of attempt `k`, or the attempt read one under a false challenge. -/
def Lost (k : ℕ) : Prop := ∃ a y, (s.tries a).number = some k ∧ (s.tries a).plan.Names y ∧
  s.hold y ≠ .held a ∧ s.hold y ≠ .spoiled a ∧ ∀ c, (s.tries a).chal = some c → s.hold y ≠ .read a c
end Seen

/-! ## The functionality -/
variable (p) in
/-- All secrets beside the key. Only reductions make copies. -/
structure Vault where
  nonces : Name → Nonce p := fun _ => ⟨0, default, 0⟩
  cores : Block p → Core p := fun _ => ⟨0, default⟩
  masks : Name → Pair := 0
  dithers : Name → High := 0
  copies : Name → Option (Items p) := fun _ => none
/-- The values on the places of one slot, and zeros elsewhere. -/
def onSlot (b : p.Slot) (v : Vec 6 Fq) : Vec 6 Fq := fun i => if p.slot i = b then v i else 0
namespace Vault
variable (V : Vault p)
def items (π : Plan p) : Items p := (V.nonces π.nonce, fun b => V.cores (π.block b))
/-- The values of attempt `a`: on its items, or on its copies of them. -/
def draw (s : Seen p) (a : Name) : Draw p := ⟨(V.copies a).getD (V.items (s.tries a).plan), V.masks a, V.dithers a⟩
/-- Keeps the masks and the dither of a draw. -/
def keep (a : Name) (x : Draw p) : Vault p := { V with masks := update V.masks a x.masks, dithers := update V.dithers a x.dither }
/-- Keeps the items of a draw as copies. -/
def copy (a : Name) (x : Draw p) : Vault p := { V.keep a x with copies := update V.copies a (some x.items) }
/-- Sets the items of a plan to those of a draw. -/
def plant (a : Name) (π : Plan p) (x : Draw p) : Vault p := { V.keep a x with
  nonces := update V.nonces π.nonce x.items.1, cores := fun y => if y = π.block y.2 then x.items.2 y.2 else V.cores y }
/-- An attempt on copies opens uniform values under a false challenge. -/
def opened {β : Type} [Fintype β] [Nonempty β] (s : Seen p) (a : Name) (c : Chal) (v : β) : PMF β :=
  if V.copies a ≠ none ∧ (s.tries a).chal ≠ some c then unif β else pure v
end Vault
variable (p) in
/-- How an attempt is entered. -/
abbrev Entry := Setting p → Name → Plan p → Vault p → PMF (Option (Vec 6 ℕ) × Vault p)
/-- The entry of the protocol. -/
def trueEntry (A : Mat) : Entry p := fun σ a π V => (fun x => (p.cells (x.term A σ.R), V.keep a x)) <$> onItems (V.items π)
/-- The answers under a key. The attempt with number `j` is entered by `entry j`. -/
def answer (key : Key) (entry : ℕ → Entry p) : (x : Ask p) → Seen p → Vault p → P (x.Shows × Vault p)
  | .key, _, V => pure (key.pub, V)
  | .nonce n v rest, _, V => (fun x => (x.arc v rest, { V with nonces := update V.nonces n x })) <$> sample (newNonce v)
  | .block b v, _, V => (fun x => ((), { V with cores := update V.cores b x })) <$> sample (newCore v)
  | .enter a π R, s, V => sample (entry s.count (s.setting π R) a π V)
  | .showNonce n, _, V => pure (V.nonces n, V)
  | .showBlock b, _, V => pure (V.cores b, V)
  | .spoil a, s, V => pure (((V.draw s a).items, V.dithers a), V)
  | .settle a msg ρ, s, V => do
    let mu ← digest call key.pub.pk msg; let w := (V.draw s a).top (s.tries a).setting ρ
    pure ((w, (← challengeOf call mu w).2), V)
  | .low a b c, s, V => (fun v => (onSlot b v, V)) <$> sample (V.opened s a c ((V.draw s a).low key.2 (s.tries a).round.J c))
  | .resp a c, s, V => (·, V) <$> sample (V.opened s a c ((V.draw s a).resp key.2 c))
  | .release a, s, V => let t := s.tries a; pure (((V.draw s a).outcome key.2 t.setting t.round (t.chal.getD 0)).2, V)

variable (p) in
/-- The adversary calls the hash and the ideal steps. -/
abbrev Adversary (α : Type) := Prog (Bytes ⊕ Ask p) (Two (fun _ => Out) Ask.Reply) α
variable (Q : ℕ)
def host (key : Key) (entry : ℕ → Entry p) : (x : Bytes ⊕ Ask p) → Seen p × Vault p →
    P (Two (fun _ => Out) Ask.Reply x × Seen p × Vault p)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => if s.1.Allows Q x then (fun r => (some r.1, s.1.note x r.1, r.2)) <$> answer key entry x s.1 s.2 else pure (none, s)
variable (A : Adversary p (Bytes × Sig))
/-- The adversary wins with a signature that the stock verifier accepts on a message that is not signed. Reductions also ask for an
event `E` of the record. -/
def play (key : Key) (entry : ℕ → Entry p) (E : Seen p → Prop) : P Prop := do
  let ((msg, σ), s, _) ← A.serve (host Q key entry) ({}, {})
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ msg ∉ s.signed ∧ E s)
/-- The game, with at most `Q` attempts. -/
def game : P Prop := do
  let key ← sample (ideal Stock.key)
  play Q A key (fun _ => trueEntry key.1.2) fun _ => True

/-! ## The two solvers that move an attempt to copies -/
/-- An entry on copies of the items, drawn afresh with the same `g`. -/
def copyEntry (A : Mat) : Entry p := fun σ a _ V => (fun x => (p.cells (x.term A σ.R), V.copy a x)) <$> (σ.fresh >>= onItems)
/-- An entry that draws `J_h` and sets `ξ'` from the sample `b`, on the items themselves or on copies. A void entry needs no sample. -/
def probeEntry (A : Mat) (copies : Bool) (b : Vec 6 Fq) : Entry p := fun σ a π V => do
  let own ← p.cells <$> unif (Vec 6 Fq)
  let x ← own.elim (σ.fresh >>= onItems) (σ.probe A · b)
  pure (own, if copies then V.copy a x else V.plant a π x)
/-- `ℬ₁` and, on copies, `ℬ₂`. It makes its own key, earlier attempts read copies, and it outputs 0 off `E_k`. -/
def detach (copies : Bool) (k : ℕ) : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  play Q A (a, s) (fun j => if j < k then copyEntry a.2 else if j = k then probeEntry a.2 copies b else trueEntry a.2) (·.Lost k)

/-! ## The simulator, and the solver that swaps failing views -/
variable (p) in
/-- The first view that fails Test among `n` uniform ones. The zero view, which fails, stands in if all pass. -/
def Profile.failing : ℕ → PMF View
  | 0 => pure 0
  | n + 1 => do let v ← unif View; if p.Test v then failing n else pure v
variable (p) in
/-- How a settled attempt gets its outcome: from its number, its record with the rounding, and its challenge. -/
abbrev Settle := ℕ → Try p → Chal → PMF Outcome
/-- The true outcome, drawn late. -/
def trueSettle (key : Key) : Settle p := fun _ t c =>
  (·.outcome key.2 t.setting t.round c) <$> t.setting.real key.1.2 (t.own.getD 0)
/-- The simulated outcome, which reads `t` and no item. -/
def simSettle (k : Public) : Settle p := fun _ t c => do
  let y ← t.setting.pass k.1.2 k.2 (t.own.getD 0) t.round c
  if p.Test y.1 then pure (y.1, some y.2) else (·, none) <$> p.failing 300
/-- The view on the sample `b` if it fails Test, and else a fresh failing view. -/
def probeSettle (key : Key) (b : Vec 6 Fq) : Settle p := fun _ t c => do
  let v ← (·.view key.2 t.setting t.round c) <$> t.setting.probe key.1.2 (t.own.getD 0) b
  if p.Test v then (·, none) <$> p.failing 299 else pure (v, none)
/-- The answers that read the record and the outcomes alone. A settling draws the value `o` that the hash shall take at `μ ‖ w₁`. -/
def program (settle : Settle p) (k : Public) : (x : Ask p) → Seen p → (Name → Outcome) →
    Prog Seed (fun _ => Out) ((x.Shows × Writes) × (Name → Outcome))
  | .key, _, O => pure ((k, []), O)
  | .nonce .., _, O => (fun g => ((g, []), O)) <$> sample (unif _)
  | .block .., _, O => pure (((), []), O)
  | .enter .., _, O => (fun d => ((p.cells d, []), O)) <$> sample (unif _)
  | .showNonce n, s, O => (fun x => ((x, []), O)) <$> sample (s.births n).again
  | .showBlock b, s, O => (fun x => ((x, []), O)) <$> sample (newCore (s.named b))
  | .spoil a, s, O => (fun x => (((x.items, x.dither), []), O)) <$>
      sample (p.fill (s.tries a).own >>= (s.tries a).setting.behind k.1.2)
  | .settle a msg ρ, s, O => do
    let o ← sample (unif Out); let c := sampleInBall (← call fun i => o (i.castLE (by norm_num)))
    let y ← sample (settle ((s.tries a).number.getD 0) { s.tries a with round := ρ } c)
    pure (((y.1.1, c), [(msg, [(y.1.1, o)])]), update O a y)
  | .low a b c, s, O => (fun v => ((onSlot b v, []), O)) <$>
      sample (if (s.tries a).chal = some c then pure (O a).1.2.1 else unif _)
  | .resp a c, s, O => (fun v => ((v, []), O)) <$> sample (if (s.tries a).chal = some c then pure (O a).1.2.2 else unif _)
  | .release a, _, O => pure (((O a).2, []), O)
/-- These answers under the rules, as the simulator of a signer of `Common/KeyOnly` whose own steps refuse. -/
abbrev programmed (settle : Public → Settle p) : Signer where
  Call := Ask p
  Reply := Ask.Reply
  State := Unit
  Side := Unit
  Sim := Seen p × (Name → Outcome)
  key := pure 0
  start := ()
  step _ _ s := pure (none, s)
  valid _ := True
  simStart := ({}, fun _ => (0, none))
  sim k x s := if s.1.Allows Q x then (fun r => ((some r.1.1, r.1.2), s.1.note x r.1.1, r.2)) <$> program (settle k) k x s.1 s.2
    else pure ((none, []), s)
/-- The key-only forger. It runs the adversary once beside the simulator. -/
def forger (k : Public) : P (Bytes × Sig) := toNma (programmed Q simSettle) A k
/-- `ℬ₀`. It makes its own key and writes all challenges over the hash. Earlier attempts are simulated, and later ones are true. -/
def swap (k : ℕ) : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key; let key : Key := (a, s)
  let F := programmed Q fun pub j => if j < k then simSettle pub j else if j = k then probeSettle key b j else trueSettle key j
  let ((msg, σ), _, log, T) ← A.serve (simHost F key.pub) (F.simStart, [], fun _ => none)
  pure ((← accepts (read T) 55 key.pub.pk msg σ) ∧ msg ∉ log)

/-! ## The claims -/
variable {Q A} in
/-- The adversary makes at most `h` calls of the hash and `m` other calls. -/
def Adversary.Calls {α : Type} (A : Adversary p α) (h m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧ Law.Calls Sum.isRight A m
/-- The bracket of the theorem. Advantages carry a sign, and each of the `3 Q` terms of Mask is at most its absolute value. -/
def bound (h m : ℕ) : ℝ :=
  let n : ℝ := h + 13 * (m + 2); let mask := World.rom.mlwe p.mask
  World.rom.nma65 true (forger Q A) + ∑ k ∈ range Q, (mask (detach Q A false k) - mask (detach Q A true k) + mask (swap Q A k)) +
    Q * n / 2 ^ 4604 + Q / 2 ^ 299 + n ^ 2 / 2 ^ 513 + 1 / 2 ^ 512
/-- **The theorem, for one key.** -/
def Unforgeable : Prop := ∀ (p : Profile) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ), p.Ok → A.Calls h m →
  Pr (game Q A) ≤ bound Q A h m
/-- **The bound in numbers,** at up to `2^67` attempts, `2^128` calls of the hash and `2^100` other calls. -/
def InNumbers : Prop := ∀ (p : Profile) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (ε : ℝ), p.Ok → A.Calls h m →
  Q ≤ 2 ^ 67 → h ≤ 2 ^ 128 → m ≤ 2 ^ 100 →
  (∀ k < Q, (∀ copies, |World.rom.mlwe p.mask (detach Q A copies k)| ≤ ε) ∧ World.rom.mlwe p.mask (swap Q A k) ≤ ε) →
  Pr (game Q A) ≤ World.rom.nma65 true (forger Q A) + 3 * Q * ε + 1 / 2 ^ 231
/-- **Rung 2.** Each term of Mask is a term of ML-DSA-65's own MLWE instance, for the solver that adds a uniform `e` to its sample. -/
def OwnInstance : Prop := ∀ (p : Profile) (D : World.rom.Distinguisher (Vec 6 Fq)),
  World.rom.mlwe p.mask D = World.rom.mlwe65 (Ladder.widenM ((0, ·) <$> p.error) D)
/-- **Lemma 3 in the game.** On a uniform sample the two solvers accept with one chance, whichever items the attempt reads. -/
def Detached : Prop := ∀ (p : Profile) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (k : ℕ) (a : Rho × Mat), p.Ok →
  Pr (sample (unif _) >>= detach Q A false k a) = Pr (sample (unif _) >>= detach Q A true k a)
/-- The forger and the three solvers call the hash for the adversary, at most four times for each other call, and four times at the end. -/
def Costs : Prop := ∀ (p : Profile) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ), A.Calls h m →
  let Few {α : Type} (B : P α) := Law.Calls (fun _ => true) B (h + 4 * m + 4)
  (∀ k, Few (forger Q A k)) ∧ ∀ k a b, (∀ copies, Few (detach Q A copies k a b)) ∧ Few (swap Q A k a b)
end NunatakCores
