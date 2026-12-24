import NunatakCores.Plain.Statement.Attempt
import NunatakCores.Statement.Online
import Common.Ladder.Statement.Convolve
/-! # Cores with the hash left alone: the game over the functionality, and Theorem 1

The adversary calls the ideal steps of `F_exact` (proofs/nunatak-plain-cores.md, section 1). Each call stands for the moment at which
the functionality draws or shows a value. The record `Seen` holds all that is public, and `Seen.Allows` lists the calls that it allows. These
rules are what the proof reads of Lemma 1 on cores, as in `NunatakCores.Statement.Online`: an item is read once, by the newest attempt
that names it, and a spoiled item is never read. A release needs the true challenge and shows a value on a pass of Test alone, where step 9 of `F_exact` has no
test. `Plain.Statement.Signers` puts the honest signers around this game, and proves that these rules never refuse them.

The adversary sees or names more than in proofs/nunatak-plain-cores.md.

* It names the sums of the masks and dithers of all signers but the hidden one, in their ranges, and the late values of blocks, when the
  attempt is settled.
* A nonce whose `g` shows before any `D°` that reads it is drawn when `g` shows, and all values for it are named then. The other order has
  two calls: `early` draws the nonce, and `arc` shows `g` after `D°`. Such a nonce may also pass to another attempt before `g` shows.
* It opens the items of a settled attempt in any order, with no test between them, each under any challenge.
* A spoil may show single items.

Three steps have no call. Check shows whether reported values are the true ones, which have shown. `D°` of an attempt, or `g` of a nonce, in a batch that is already spoiled
reads shown values and masks that the spoil shows, so the adversary can draw it. Steps 6, 7 and 9 show nothing until all honest signers
have called on one view.

**Model.** One key from an ideal key generation, any fixed functions in place of `H` and ExpandA, and a win on a message that is not
signed. A message is signed once an attempt on it is settled, also if nothing is released. The functionality holds the key, the items and
the masks whole, no share shows, and it keeps the values that the adversary names in their ranges. So this is no proof for a threshold, which
the engine must give with its `2f + 1` preparers. Pads, tags and digests are ideal too. Masks at helpers, wide masks, the strong form, the rate
of passes, copied state, adaptive corruption and quantum adversaries are left out.

**Against proofs/nunatak-plain-cores.md.** The bound is that of Theorem 1 there, with `7/4` for `κ₀/2`. `Q` counts the attempts whose `D°` shows. The hops come in another order.
First each attempt in turn moves to copies of its items (two terms, `detach`). Then all draws of an attempt wait until it is settled or
spoiled, and `wrap` turns the adversary into a forger of the shared lemma's game, which gives the forger of the stock signer and the third
term. If `g` shows after `D°` on copies, it is read off the copy, and the original is drawn again with this `g`.

**How to read the terms.** As in `Wrapped`: the term for the matrix and the terms of Mask are premises on ExpandA, the stock game shows
`t₀`, and the instance to quote has `L ≥ 814`. Each reduction runs the adversary once and programs nothing. The coin of the
forger takes about `L` simulated stock passes an attempt. Running time is not counted, and the claims have content only for a profile with few
slots whose coins, rules and further test are cheap. On rung 2 (`OwnInstance`) the factor `3 Q` is a loss, of 65.6 bits at `Q = 2^64`. -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly Common.Regularity
open scoped BigOperators
variable (p : Profile)

/-- The calls of the ideal steps. -/
inductive Ask
  /-- Step 2. A new nonce shows `g` at once, or it is drawn early and shows `g` later. -/
  | nonce (n : Name) (first late : p.Named) (U : Vec 5 ℤ) | early (n : Name) (first : p.Named)
  | arc (n : Name) (late : p.Named) (U : Vec 5 ℤ) | block (b : Block p) (v : p.Named)
  /-- Step 3 shows `D°`. -/
  | enter (a : Name) (π : Plan p)
  /-- Step 5. A spoil shows an item, or all items, masks and the dither of an attempt whose `D°` has shown. -/
  | showNonce (n : Name) | showBlock (b : Block p) | spoil (a : Name)
  /-- Steps 4 and 6, at the call that settles the attempt. It shows `w₁` and the challenge `c`, and the message is signed. -/
  | settle (a : Name) (msg : Bytes) (ν : Known p)
  /-- Step 7 on a block and on the nonce, under a challenge `c*`. -/
  | low (a : Name) (b : p.Slot) (c : Chal) | resp (a : Name) (c : Chal)
  /-- Step 9. -/
  | release (a : Name)
variable {p} in
abbrev Ask.Shows : Ask p → Type
  | nonce .. | arc .. => Vec 5 (ZMod 8) | early .. | block .. => Unit | enter .. | low .. => Vec 6 Fq
  | showNonce _ => Nonce p | showBlock _ => Core p | spoil _ => Draw p | settle .. => High × Chal
  | resp .. => Vec 5 Fq | release _ => Option (Vec 5 ℤ)
variable {p} in
/-- A call that the rules refuse gets `none`. -/
abbrev Ask.Reply (x : Ask p) : Type := Option x.Shows

/-! ## The record and its rules -/
/-- What is public of an attempt. -/
structure Try where
  /-- Attempts are numbered by the time at which `D°` shows, from 0 on. -/
  number : Option ℕ := none
  plan : Plan p := ⟨0, 0⟩
  own : Vec 6 Fq := 0
  known : Known p := ⟨0, 0, 0, default⟩
  /-- The true challenge, from the settling on. -/
  chal : Option Chal := none
structure Seen where
  births : Name → Born p := fun _ => ⟨default, none⟩
  named : Block p → p.Named := default
  hold : Item p → Hold := fun _ => .unborn
  tries : Name → Try p := fun _ => {}
  count : ℕ := 0
  signed : List Bytes := []

variable {p} (w : Widths)
namespace Seen
variable (s : Seen p)
def start (π : Plan p) : Start p := ⟨s.births π.nonce, fun b => s.named (π.block b)⟩
/-- The scene of attempt `a`, if the adversary names `ν`. -/
def scene (A : Mat) (a : Name) (ν : Known p) : Scene p :=
  let t := s.tries a; let B := s.births t.plan.nonce; let arc := B.arc.getD ⟨default, 0, 0⟩
  ⟨B.first, arc, fun b => s.named (t.plan.block b), ν, t.own + shift w A arc ν⟩
/-- All items of the attempt are in the state `h`. -/
def All (a : Name) (h : Hold) : Prop := ∀ y, (s.tries a).plan.Names y → s.hold y = h
/-- A batch may name the item: it was made, and nobody read it. -/
def Takes (y : Item p) : Prop := s.hold y = .free ∨ ∃ a, s.hold y = .held a
/-- The attempt that named the nonce last. -/
def holder (n : Name) : Name := match s.hold (.nonce n) with | .held a => a | _ => 0
/-- The calls that the record allows, with at most `Q` attempts. -/
def Allows (Q : ℕ) : Ask p → Prop
  | .nonce n _ _ U => s.hold (.nonce n) = .unborn ∧ w.Others 7 U
  | .early n _ => s.hold (.nonce n) = .unborn
  | .arc n _ U => (∃ a, s.hold (.nonce n) = .held a) ∧ (s.births n).arc = none ∧ w.Others 7 U
  | .block b _ => s.hold (.block b) = .unborn
  | .enter a π => (s.tries a).number = none ∧ s.count < Q ∧ ∀ y, π.Names y → s.Takes y
  | .showNonce n => s.Takes (.nonce n)
  | .showBlock b => s.Takes (.block b)
  | .spoil a => (s.tries a).chal = none ∧ s.All a (.held a)
  | .settle a _ ν => (s.tries a).chal = none ∧ s.All a (.held a) ∧ (s.births (s.tries a).plan.nonce).arc ≠ none ∧ ν.Valid w
  | .low a b _ => (s.tries a).chal ≠ none ∧ s.hold (.block ((s.tries a).plan.block b)) = .held a
  | .resp a _ => (s.tries a).chal ≠ none ∧ s.hold (.nonce (s.tries a).plan.nonce) = .held a
  | .release a => ∃ c, (s.tries a).chal = some c ∧ s.All a (.read a c)
def mark (P : Item p → Prop) (h : Hold) : Seen p := { s with hold := fun y => if P y then h else s.hold y }
/-- The record after a call with its reply. -/
def note : (x : Ask p) → x.Shows → Seen p
  | .release _, _ => s
  | .nonce n first late U, g => { s.mark (· = .nonce n) .free with births := update s.births n ⟨first, some ⟨late, U, g⟩⟩ }
  | .early n first, _ => { s.mark (· = .nonce n) .free with births := update s.births n ⟨first, none⟩ }
  | .arc n late U, g => { s with births := update s.births n ⟨(s.births n).first, some ⟨late, U, g⟩⟩ }
  | .block b v, _ => { s.mark (· = .block b) .free with named := update s.named b v }
  | .enter a π, own => { s.mark π.Names (.held a) with
      tries := update s.tries a { number := s.count, plan := π, own }, count := s.count + 1 }
  | .showNonce n, _ => s.mark (· = .nonce n) .shown
  | .showBlock b, _ => s.mark (· = .block b) .shown
  | .spoil a, _ => s.mark (s.tries a).plan.Names (.spoiled a)
  | .settle a msg ν, r => { s with
      tries := update s.tries a { s.tries a with known := ν, chal := r.2 }, signed := msg :: s.signed }
  | .low a b c, _ => s.mark (· = .block ((s.tries a).plan.block b)) (.read a c)
  | .resp a c, _ => s.mark (· = .nonce (s.tries a).plan.nonce) (.read a c)
/-- The event `E_k`: another call took an item of attempt `k`, or the attempt read one under a false challenge. -/
def Lost (k : ℕ) : Prop := ∃ a y, (s.tries a).number = some k ∧ (s.tries a).plan.Names y ∧
  s.hold y ≠ .held a ∧ s.hold y ≠ .spoiled a ∧ ∀ c, (s.tries a).chal = some c → s.hold y ≠ .read a c
/-- The values of attempt `a`: on its items, or on its copies of them. -/
def draw (V : Vault p) (a : Name) : Draw p := ⟨(V.copies a).getD (V.items (s.tries a).plan), V.masks a, V.dithers a⟩
/-- An attempt on copies opens uniform values under a false challenge. -/
def opened {β : Type} [Fintype β] [Nonempty β] (V : Vault p) (a : Name) (c : Chal) (v : β) : PMF β :=
  if V.copies a ≠ none ∧ (s.tries a).chal ≠ some c then unif β else pure v
end Seen

/-! ## The functionality -/
variable (p) in
/-- How `D°` of an attempt is drawn. -/
abbrev Entry := Start p → Name → Plan p → Vault p → PMF (Vec 6 Fq × Vault p)
def trueEntry (A : Mat) : Entry p := fun _ a π V => (fun x => (x.term A 0, V.keep a x)) <$> onItems w (V.items π)
variable (H : Bytes → Out)
/-- `μ`. -/
def muOf (pk : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ msg))
/-- The answers under a key. The attempt with number `j` is entered by `entry j`. Only reductions make copies. -/
def answer (key : Key) (entry : ℕ → Entry p) : (x : Ask p) → Seen p → Vault p → PMF (x.Shows × Vault p)
  | .nonce n first late U, _, V => (fun x => (arcOf x late U, { V with nonces := update V.nonces n x })) <$> newNonce first
  | .early n first, _, V => (fun x => ((), { V with nonces := update V.nonces n x })) <$> newNonce first
  | .arc n late U, s, V => let g := arcOf (s.draw V (s.holder n)).items.1 late U
    if V.copies (s.holder n) = none then pure (g, V)
    else (fun x => (g, { V with nonces := update V.nonces n x })) <$> Born.again ⟨(s.births n).first, some ⟨late, U, g⟩⟩
  | .block b v, _, V => (fun x => ((), { V with cores := update V.cores b x })) <$> newCore v
  | .enter a π, s, V => entry s.count (s.start π) a π V
  | .showNonce n, _, V => pure (V.nonces n, V)
  | .showBlock b, _, V => pure (V.cores b, V)
  | .spoil a, s, V => pure (s.draw V a, V)
  | .settle a msg ν, s, V => let w₁ := (s.scene w key.1.2 a ν).top (s.draw V a)
    pure ((w₁, Wrapped.chal H (muOf H key.pub.pk msg) w₁), V)
  | .low a b c, s, V => (fun v => (onSlot b v, V)) <$>
      s.opened V a c ((s.scene w key.1.2 a (s.tries a).known).low (s.draw V a) key.2 c)
  | .resp a c, s, V => (·, V) <$> s.opened V a c ((s.draw V a).resp key.2 c)
  | .release a, s, V => let κ := s.scene w key.1.2 a (s.tries a).known; let c := (s.tries a).chal.getD 0; let x := s.draw V a
    pure (if κ.Test w key.pub.2 c (κ.view x key.2 c) then some x.release else none, V)

variable (p) in
/-- The adversary is given `ρ`, `A` and `t`, and calls the ideal steps. It computes the hash itself. -/
abbrev Adversary := Public → Prog (Ask p) Ask.Reply (Bytes × Sig)
variable (expandA : Rho → Mat) (Q : ℕ) (A : Adversary p)
def host (key : Key) (entry : ℕ → Entry p) (x : Ask p) (s : Seen p × Vault p) : PMF (x.Reply × Seen p × Vault p) :=
  if s.1.Allows w Q x then (fun r => (some r.1, s.1.note x r.1, r.2)) <$> answer w H key entry x s.1 s.2 else pure (none, s)
/-- The adversary wins with a signature that the stock verifier accepts on a message that is not signed. Reductions also ask for an
event `E` of the record. -/
def play (key : Key) (entry : ℕ → Entry p) (E : Seen p → Prop) : (World.plain H expandA).Prog Prop := do
  let ((msg, σ), s, _) ← (A key.pub).serve (fun x s => sample (host w H Q key entry x s)) ({}, {})
  pure ((← accepts (World.plain H expandA).hash 55 key.pub.pk msg σ) ∧ msg ∉ s.signed ∧ E s)
/-- The game, with at most `Q` attempts. -/
def game : (World.plain H expandA).Prog Prop := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  play w H expandA Q A (a, s) (fun _ => trueEntry w a.2) fun _ => True

/-! ## The two solvers that move an attempt to copies -/
/-- An entry on copies of the items, drawn afresh from what is public of them. -/
def copyEntry (A : Mat) : Entry p := fun σ a _ V => (fun x => (x.term A 0, V.copy a x)) <$> (σ.fresh >>= onItems w)
/-- An entry that draws `D°` and sets `ξ'` from the sample `b`, on the items themselves or on copies. -/
def probeEntry (A : Mat) (copies : Bool) (b : Vec 6 Fq) : Entry p := fun σ a π V => do
  let own ← unif (Vec 6 Fq); let x ← σ.probe A own b
  pure (own, if copies then V.copy a x else V.plant a π x)
/-- It makes its own key, earlier attempts read copies, and it outputs 0 off `E_k`. -/
def detach (copies : Bool) (k : ℕ) : (World.plain H expandA).Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  play w H expandA Q A (a, s) (fun j => if j < k then copyEntry w a.2 else if j = k then probeEntry a.2 copies b else trueEntry w a.2)
    (·.Lost k)

/-! ## The forger of the shared lemma's game -/
variable (p) in
/-- Code that calls the parties of the shared lemma. -/
abbrev Caller := Prog (Empty ⊕ (prep p w).Ask) (Two (fun _ => Unit) Wrapped.Prep.Ask.Reply)
def ask (x : (prep p w).Ask) : Caller p w x.Reply := call (R := Two (fun _ => Unit) Wrapped.Prep.Ask.Reply) (.inr x)
/-- The answers that read the record, the outcomes so far and their number. A settling starts one attempt of the shared lemma and opens it. -/
def front (k : Public) : (x : Ask p) → Seen p → (Name → Outcome) × ℕ → Caller p w (x.Shows × (Name → Outcome) × ℕ)
  | .nonce .., _, O | .arc .., _, O => (·, O) <$> sample (unif _)
  | .early .., _, O | .block .., _, O => pure ((), O)
  | .enter .., _, O => (·, O) <$> sample (unif _)
  | .showNonce n, s, O => (·, O) <$> sample (s.births n).again
  | .showBlock b, s, O => (·, O) <$> sample (newCore (s.named b))
  | .spoil a, s, O => (·, O) <$> sample ((s.start (s.tries a).plan).behind w k.1.2 (s.tries a).own)
  | .settle a msg ν, s, O => do
    let _ ← ask w (.nonce (s.scene w k.1.2 a ν))
    let v := (← ask w (.attempt O.2 () msg)).getD 0; let rel := (← ask w (.reveal O.2)).bind (·.2)
    pure ((v.1, Wrapped.chal H (muOf H k.pk msg) v.1), update O.1 a (v, rel), O.2 + 1)
  | .low a b c, s, O => (fun v => (onSlot b v, O)) <$> sample (if (s.tries a).chal = some c then pure (O.1 a).1.2.1 else unif _)
  | .resp a c, s, O => (·, O) <$> sample (if (s.tries a).chal = some c then pure (O.1 a).1.2.2 else unif _)
  | .release a, _, O => pure ((O.1 a).2, O)
/-- The adversary under the rules, beside these answers. -/
def wrap : (prep p w).Forger H expandA := fun k => Prod.fst <$> (A k).serve (σ := Seen p × (Name → Outcome) × ℕ) (fun x s =>
  if s.1.Allows w Q x then (fun r => (some r.1, s.1.note x r.1, r.2)) <$> front w H k x s.1 s.2 else pure (none, s))
  ({}, fun _ => (0, none), 0)

/-! ## The claims -/
/-- The bracket of Theorem 1. Advantages carry a sign, and each of the `3 Q` terms of Mask is at most its absolute value. -/
def bound (L : ℕ) : ℝ :=
  let W := World.plain H expandA; let B := wrap w H expandA Q A; let mask := W.mlwe w.mask
  W.euf65 true L ((prep p w).toStock H expandA L B) + ∑ k ∈ range Q, (mask (detach w H expandA Q A false k) -
    mask (detach w H expandA Q A true k) + mask ((prep p w).test H expandA L B k)) +
    Q * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + Q / 2 ^ 299
/-- **Theorem 1, for one key,** under each function in place of the hash and of ExpandA. -/
def Unforgeable : Prop := ∀ (p : Profile) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q L : ℕ) (A : Adversary p),
  Ok p w → 6 ≤ L → (World.plain H expandA).Pr (game w H expandA Q A) ≤ bound w H expandA Q A L
/-- **The bound in numbers,** at up to `2^64` attempts, from a bound `ε` on each term of Mask and a bound `δ` on the term for the matrix. Both
are premises on ExpandA. Over uniform matrices `δ = 2^-394` holds (`Gyre.Online.small'`). -/
def InNumbers : Prop := ∀ (p : Profile) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q L : ℕ) (A : Adversary p) (ε δ : ℝ),
  let W := World.plain H expandA; let B := wrap w H expandA Q A
  Ok p w → 6 ≤ L → Q ≤ 2 ^ 64 → (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) ≤ δ →
  (∀ k < Q, (∀ copies, |W.mlwe w.mask (detach w H expandA Q A copies k)| ≤ ε) ∧ W.mlwe w.mask ((prep p w).test H expandA L B k) ≤ ε) →
  W.Pr (game w H expandA Q A) ≤ W.euf65 true L ((prep p w).toStock H expandA L B) + 3 * Q * ε + Q * δ + 1 / 2 ^ 235
/-- **Rung 2.** If 9 divides `W I` and `W' I'`, each term of Mask is a term of ML-DSA-65's own MLWE instance, for the solver that adds the rest
of the masks to its sample. -/
def OwnInstance : Prop := ∀ (w : Widths) (n n' : ℕ) (W : World) (D : W.Distinguisher (Vec 6 Fq)),
  w.W * w.I = 9 * (n + 1) → w.W' * w.I' = 9 * (n' + 1) → W.mlwe w.mask D = W.mlwe65 (Ladder.widenM (beyond n n') D)
/-- **Lemma 4 in the game.** On a uniform sample the two solvers accept with one chance, whichever items the attempt reads. -/
def Detached : Prop := ∀ (p : Profile) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) (A : Adversary p) (k : ℕ)
  (a : Rho × Mat), let W := World.plain H expandA
  W.Pr (sample (unif _) >>= detach w H expandA Q A false k a) = W.Pr (sample (unif _) >>= detach w H expandA Q A true k a)
/-- The forger of the stock signer asks for at most `Q` signatures. -/
def Asks : Prop := ∀ (p : Profile) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q L : ℕ) (A : Adversary p) pk,
  ((prep p w).toStock H expandA L (wrap w H expandA Q A) pk).Calls Sum.isRight Q
end NunatakCores.Plain
