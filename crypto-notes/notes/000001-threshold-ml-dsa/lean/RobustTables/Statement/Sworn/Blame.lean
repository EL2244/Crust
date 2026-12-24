import RobustTables.Statement.Sworn.Game
import RobustTables.Statement.Progress

/-! # Robust Frazil with accounts, signatures and pair keys: blame and progress

The coordinator of `Coordinator` runs against the holders of `Sworn/Game`. Its orders for accounts and for (D3) are now carried out by messages. It forms each summary from the
parts that it holds, counts a prover as late if the chain stops or the signature fails, sends summary and signature to all holders, and takes `2f + 1` values that fit. In (D3)
it tests both signatures, and takes the pair key and the mask from `2f + 1` points that fit. The cheaters answer anything or nothing in each of these rounds.

**Departures.** A holder that is silent or whose value is off, in step 4 or in the second half of (D3), is noted in a list of its own and stays active. The claim asks that this list holds cheaters alone. All holders are asked, the prover among them. A claim on items that are not named
gets no verdict. Neither does a claim with no quorum, and timely answers of the honest holders always form one. The cheaters hold their keys for claims from the start, and these
keys come from honest key generation. They name the known streams before the points of the key. A noted holder causes no event. The coordinator of
proofs/frazil-robust.md names a holder whose value is off (proofs/exact-robust.md), and it may count a silent one as late or, at the request for points of a
key, leave it as it is. So the bound on events leaves these moments out.
A quorum is chosen among the sets that fit, in place of a decoding. The digest of a
statement is answered only once its items are named. The departures of `Sworn/Game` bind here too. The model is otherwise that of `Progress`, with batches and the run for `u` ideal, and
`Sworn/Foul` has the count of attempts that are not clean.

**Reach.** The counts are those of the coordinator, its clerks and the cheaters together. With one dispute a summary, the bound is over 0.4 at `m = 2^120` and empty from
`h' + 52 m = 2^127` on, since tags have 128 bits. It reads `h' + (35 + 17 most) m` in general, and `2^64` steps at `m = 2^84` give about `2^-37`. The limits that `Sworn/Game`
states on summaries and parts hold here too. The claim gives no chance or count of signatures. The terms for forgeries come from `SwornSim` and price secrecy: the coordinator tests only
signatures that their owners' side has handed in, so they price no framing. `Signs` asks its chance for each key and text. A signer with no coins that can fail meets it only at `δ ≥ 1`, so for ML-DSA the hedged
form or a signer with no cap is meant, and no figure for its `δ` is proved. No witness puts the
whole bound under 1, and none signs, clears a prover, ends (D3) or names a cheater in a run of the network. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting)
open Adaptive.Records (Scheme)
open scoped ENNReal
namespace Firm.Ledger
variable {p : Profile} {X : Firm p} (Y : X.Ledger) (C : Finset p.Party)

/-! ## The cheaters -/
/-- One value for each ring. -/
abbrev Vals := (c : Ring) → Y.carrier c
/-- The calls of the cheaters: those of `Progress`, the further oracles, their pair keys, and keys for claims. -/
inductive Peep | peep (x : X.Peep) | ask (z : Y.More C) | pairs | keys | secret (j : p.Party)
variable {Y C} in
abbrev Peep.Reply : Y.Peep C → Type
  | peep x => Option x.Reply | ask z => z.Val | pairs => Sym2 p.Party → X.R.K | keys => p.Party → Y.Γ.PK | secret _ => Option Y.Γ.SK
/-- What the cheaters are asked: the words of `Progress`, known streams, and their messages in accounts and in (D3), after they have seen the honest ones. -/
inductive Word
  | word (w : X.Word) | fix
  | prove (S : Finset p.Party) (c : p.Party → X.Fore ⊕ X.Aft) (seen : p.Party → Option (List (Y.accounting C).Part × Y.Γ.Sig))
  | answer (s : Y.Summary C) (σ : Y.Γ.Sig) (seen : p.Party → Option Y.Vals)
  | sign (d : X.Dispute) (other : p.Party → p.Party) (seen : p.Party → Option Y.Γ.Sig)
  | point (j l : p.Party) (d : X.Dispute) (σ σ' : Y.Γ.Sig) (seen : p.Party → Option (X.R.K × X.Both))
variable {Y C} in
abbrev Word.Reply : Y.Word C → Type
  | word w => w.Reply | fix => X.Side × Y.Streams C | prove .. => p.Party → Option (List (Y.accounting C).Part × Y.Γ.Sig)
  | answer .. => p.Party → Option Y.Vals | sign .. => p.Party → Option Y.Γ.Sig | point .. => p.Party → Option (X.R.K × X.Both)
structure Cheats where
  σ : Type
  start : σ
  act : (w : Y.Word C) → σ → Prog (Bytes ⊕ Y.Peep C) (Two (fun _ => Out) Peep.Reply) (w.Reply × σ)
/-- Beside the record of `Progress`: the named points, the signatures on sketches, the keys of opened pairs, and the holders that were silent or off. -/
structure Net (σ : Type) extends X.Net σ where
  front : X.Front := {}
  (signed : p.Party → Option Y.Γ.Sig := fun _ => none) (opened : Sym2 p.Party → X.R.K := 0)
  off : Finset p.Party := ∅

/-! ## The network -/
variable {Y C}
def does (x : Y.Deed C) : Y.Player C x.Reply := call (R := Two (fun _ => Out) (Deed.Reply (Y := Y) (C := C))) (.inr x)
/-- Code of `Progress`, with its moves passed on. It ends with nothing at a move that is gone. -/
def passed {α : Type} : X.Player α → Y.Player C (Option α)
  | .ret a => pure (some a)
  | .draw μ k => .draw μ fun b => passed (k b)
  | .ask (.inl z) k => .ask (.inl z) fun r => passed (k r)
  | .ask (.inr x) k => .ask (.inr (.move x)) fun r : Option x.Reply => r.elim (pure none) fun r => passed (k r)
/-- The digest of a statement, and so its chain, is answered only once the items that it reads are made and named. -/
def peep (N : X.Front × Set Item) : (x : Bytes ⊕ Y.Peep C) → X.Asked → Y.Player C (Two (fun _ => Out) Peep.Reply x × X.Asked)
  | .inl z, T => (·, T) <$> call (R := Two (fun _ => Out) (Deed.Reply (Y := Y) (C := C))) (.inl z)
  | .inr (.peep x), T => (fun r => (r.map (·.1), (r.map (·.2)).getD T)) <$> passed (Firm.peep N.2 (.inr x) T)
  | .inr (.ask (.name j c)), T => (·, T) <$> if Y.Stands N.1 (sourcesOf c) then does (.ask (.name j c)) else pure (Classical.arbitrary _)
  | .inr (.ask z), T => (·, T) <$> does (.ask z)
  | .inr .pairs, T => (·, T) <$> does .pairs
  | .inr .keys, T => (·, T) <$> does .keys
  | .inr (.secret j), T => (·, T) <$> does (.secret j)
variable (Z : Y.Cheats C)
def tell (w : Y.Word C) (N : Y.Net Z.σ) : Y.Player C (w.Reply × Y.Net Z.σ) :=
  (fun r => (r.1.1, { N with own := r.1.2, asked := r.2 })) <$> (Z.act w N.own).serve (peep (N.front, N.fixed)) N.asked
/-- The answers of all holders in `S`: honest ones by `h`, and corrupt ones by the word `w`. -/
def gather {β : Type} (S : Finset p.Party) (h : p.Party → Y.Player C (Option β)) (w : (p.Party → Option β) → Y.Player C ((p.Party → Option β) × Y.Net Z.σ)) :
    Y.Player C ((p.Party → Option β) × Y.Net Z.σ) := do
  let a ← each p.N fun j => if j ∈ S \ C then h j else pure none
  let (b, N) ← w a
  pure (fun j => if j ∈ S ∩ C then b j else a j, N)
/-- A set of `2f + 1` or more holders that have answered and meet `Fit`. -/
def quorum {β : Type} (a : p.Party → Option β) (Fit : Finset p.Party → Prop) : Finset p.Party :=
  if h : ∃ T : Finset p.Party, 2 * p.f + 1 ≤ #T ∧ (∀ l ∈ T, a l ≠ none) ∧ Fit T then h.choose else ∅
/-- Step 3 at the coordinator, step 4 and the verdict on prover `j`, from its parts and signature. -/
def verdict (j : p.Party) (c : X.Fore ⊕ X.Aft) (m : List (Y.accounting C).Part × Y.Γ.Sig) (N : Y.Net Z.σ) : Y.Player C (Option Prop × Y.Net Z.σ) :=
  if ¬ Y.Stands N.front (sourcesOf c) then pure (none, N) else do
  let G := (Y.accounting C).toChecks
  let S : Y.Statement ← (·.getD fun c => plain c []) <$> passed (statement (fun z => Firm.play (.ask z)) (fun z => Firm.play (.late (.ask z))) N.front j c)
  let st : Y.Dg ← does (.ask (.name j c))
  let t ← Checks.talk (G := G) S (fun r g e => does (.ask (.step r g e))) (fun t => pure (m.1.getD t.length 0)) (Checks.depth (G := G) S + 2) st []
  t.elim (pure (none, N)) fun t => do
    let s : Y.Summary C := ⟨j, sourcesOf c, st, S, t, fun _ => [], fun _ => (0, 0)⟩
    let sm : Y.Sm ← does (.ask (.summary s)); let k : p.Party → Y.Γ.PK ← does .keys
    if Y.Γ.checks (k j) (Y.code (.summary j sm)) m.2 then do
      let (a, N) ← gather Z univ (fun l => does (.answer l s m.2)) fun a => tell Z (.answer s m.2 a) N
      let y l := (a l).getD 0
      let T := quorum a fun T => ∀ c, Fits (Y.points c) T (y · c)
      let at' (l : p.Party) (c : Ring) := valueAt (Y.points c) ((Y.points c).x l) T (y · c)
      pure (if T = ∅ then none else some (∀ c, at' j c = 0), { N with off := N.off ∪ {l ∈ (univ : Finset p.Party) | a l = none ∨ y l ≠ at' l} })
    else pure (none, N)
def hashing (z : Bytes) : Y.Player C Out := call (R := Two (fun _ => Out) (Deed.Reply (Y := Y) (C := C))) (.inl z)
/-- A call of `Signers`. -/
def signers (x : Call p) : Y.Player C x.Reply := (fun r => (r.map (·.1)).getD x.refuse) <$> passed (Firm.signers x)
def aloud (x : Call p) (N : Y.Net Z.σ) : Y.Player C (x.Reply × Y.Net Z.σ) := do let r ← signers x; pure (r, (← tell Z (.word (.hear x r)) N).2)
def naming (y : Option Item) (N : Y.Net Z.σ) : Y.Player C (X.R.Slot × Y.Net Z.σ) := do
  let (m, N) ← tell Z (.word (.name y)) N; let _ ← does (.move (.name y m.1 m.2))
  pure (m.1.slot, { N with fixed := N.fixed ∪ {x | y = some x}, front := N.front.note Set.univ (trimmed (.name y m.1 m.2)) })
def making : Item → Y.Net Z.σ → Y.Player C (Y.Net Z.σ)
  | .attempt a, N => do let (c, N) ← tell Z (.word (.cover a)) N; Prod.snd <$> aloud Z (.nonce a c) N
  | .kit κ, N => do let (c, N) ← tell Z (.word (.pool κ)) N; Prod.snd <$> aloud Z (.kit κ c) N
  | .coin n, N => Prod.snd <$> aloud Z (.coin n) N
/-- The record after a round with the answers `a`. -/
def noted {σ : Type} : (r : X.Round) → (p.Party → Option r.Answer) → Y.Net σ → Y.Net σ
  | .lock b, a, N => { N with roots := update N.roots b (a, N.asked) }
  | _, _, N => N
/-- The network and the clerks of the coordinator carry out an order. -/
def network : (x : Bytes ⊕ X.Order) → Y.Net Z.σ → Y.Player C (Two (fun _ => Out) Order.Reply x × Y.Net Z.σ)
  | .inl z, N => (·, N) <$> hashing z
  | .inr .key, N => do
    let (k, N) ← aloud Z .key N
    C.toList.forM fun j => (fun _ => ()) <$> does (.secret j)
    let (s, N) ← tell Z .fix N; does (.fix s.1 s.2); pure (k, (← naming Z none N).2)
  | .inr (.plus κ l i), N => (·, N) <$> signers (.plus κ l i)
  | .inr (.early z), N => (fun r : Option z.Val => (r.getD (Ahead.law (fun _ => pure 0) (.inl z)).support_nonempty.some, N)) <$> does (.move (.ask z))
  | .inr (.late z), N => (fun r : Option z.Val => (r.getD (After.law (.inl z)).support_nonempty.some, N)) <$> does (.move (.late (.ask z)))
  | .inr (.hash z), N => (fun r : Option z.Val => (r.getD (Table.law (.hash z)).support_nonempty.some, N)) <$> does (.move (.late (.hash z)))
  | .inr (.make b), N => (X.items b).foldlM (fun s y => do
      let (t, N) ← naming Z (some y) (← making Z y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) (fun _ => default, N)
  | .inr (.settle b K), N => do
    let (r, N) ← tell Z (.word (.settle b K)) N
    if ∃ y ∈ r, y.1 ∈ X.crew b ∩ C then do let _ ← does (.move (.spoil b)); pure (r, N) else pure (none, N)
  -- (D3), first half. An end with no valid signature on the sketch that it sent is late.
  | .inr (.round S (.sign d ψ other)), N => do
    let (σ, N) ← gather Z S (fun j => does (.sign j (other j) d (d.dl j) (ψ j))) fun a => tell Z (.sign d other a) N
    let k : p.Party → Y.Γ.PK ← does .keys
    let D : p.Party → Y.Dg ← each p.N fun j => does (.ask (.sketch s(j, other j) d))
    pure (fun j => if ∃ s ∈ σ j, Y.Γ.checks (k j) (Y.code (.sketch j (D j) (ψ j (other j)))) s then some () else none, { N with signed := σ })
  | .inr (.round S r), N => do
    let (a, N) ← gather Z S (fun j => Option.join <$> passed (r.honest j)) fun a => tell Z (.word (.round S r a)) N
    pure (a, noted r a N)
  | .inr (.notice S x), N => do (S \ C).toList.forM fun j => (fun _ => ()) <$> passed (x.honest j); tell Z (.word (.notice S x)) N
  | .inr (.account S c), N => do
    let (m, N) ← gather Z S (fun j => (·.bind fun y => y.2.map (y.1.map (·.1), ·)) <$> does (.prove j (c j))) fun a => tell Z (.prove S c a) N
    S.toList.foldlM (fun s j => (m j).elim (pure s) fun m => (fun r => (update s.1 j r.1, r.2)) <$> verdict Z j (c j) m s.2) (fun _ => none, N)
  -- (D3), second half.
  | .inr (.pair j l d ψ ψ'), N => do
    let σ := (N.signed j).getD default; let σ' := (N.signed l).getD default
    let (a, N) ← gather Z univ (fun g => does (.point g j l d ψ ψ' σ σ')) fun a => tell Z (.point j l d σ σ' a) N
    let y g := (a g).getD 0
    let T := quorum a fun T => Fits X.R.ptsK T (fun g => (y g).1) ∧ Fits X.R.ptsK T (fun g => (y g).2.1) ∧ Fits X.R.ptsL T fun g => (y g).2.2
    let at' (x : X.R.K) (x' : X.R.L) : X.R.K × X.Both :=
      (valueAt X.R.ptsK x T fun g => (y g).1, valueAt X.R.ptsK x T fun g => (y g).2.1, valueAt X.R.ptsL x' T fun g => (y g).2.2)
    pure (if T = ∅ then none else some (at' 0 0).2, { N with
      opened := update N.opened s(j, l) (at' 0 0).1, off := N.off ∪ {g ∈ (univ : Finset p.Party) | a g = none ∨ y g ≠ at' (X.R.ptsK.x g) (X.R.ptsL.x g)} })
  | .inr (.pads l e), N => (fun π : l.Msg X.R => (some π, N)) <$> does (.ask (.pad l e (N.opened e)))
/-- The coordinator and the cheaters together. -/
def together (Q : ℕ) (next : Books p → Turn p) (n : ℕ) : Y.Player C (Books p × Y.Net Z.σ) := (coordinator X Q next n).serve (network Z) { own := Z.start }
/-- The run is not sound, or an honest holder is noted as silent or off. -/
def fails (C C' : Finset p.Party) (H : Bytes → Out) (key : Key) (next : Books p → Turn p) {σ : Type} : X.Look (Books p × Y.Net σ) := fun r F W V => do
  let m ← honestly C' key F V (r.1.given.map (·.attempt))
  pure (¬ (Sound C next H key r.1 r.2.toNet (F, { toCore := W }, V) m ∧ r.2.off ⊆ C))
/-- For each key and text, the signer gives up or its signature fails with a chance of at most `δ`. -/
def Signs (Γ : Scheme) (δ : ℝ) : Prop := 0 ≤ δ ∧ ∀ k ∈ Γ.keygen.support, ∀ m, (Γ.sign k.2 m).toOuterMeasure {o | ¬ ∃ σ ∈ o, Γ.checks k.1 m σ} ≤ .ofReal δ
/-- The chance that a call of the hash frees a false account of a corrupt prover (`14/k` for each ring), or stops the account of an honest one at a node (`15/k`). -/
def fooled (Y : X.Ledger) : ℝ := ∑ c : Ring, 15 / (residues (Y.carrier c) : ℝ)
end Firm.Ledger
open Firm Firm.Ledger

/-- **Theorem 4 (a) to (c) and the first bound of (d), with accounts, signatures and (D3) as messages.** Beside the term of `Progress` it pays the price of `SwornSim`, collisions of digests
once more, for each call the chance of a lucky coin in an account, and for each move the chance that a signature fails. Each forger asks for at most `m` signatures. -/
def SwornProgress : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Z : Y.Cheats C) (Q : ℕ) (ε δ : ℝ) (H : Bytes → Out)
  (ν : Shares → PMF Pair) (key : Key) (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε → Y.Ok C → Signs Y.Γ δ → (together Z Q next n).Calls h h' m →
  let G := tested C' Q key (together Z Q next n) (fails C C' H key next); let E := Y.oraclesBy C (fun z => pure (H z)) ν
  (Y.Γ.beside p.N False E).Pr G ≤ ∑ j, (Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) + h' * ε + 2 * (h' + (Y.deep + 3) * m) ^ 2 / Fintype.card Y.Dg +
    2 * (h' + m) ^ 2 / Fintype.card Y.Sm + (h' + (Y.deep + 3) * m) * Y.fooled + m * δ + X.slip ε (h' + m) ((Y.most + 2) * m) ∧
  ∀ j k, Law.Calls Sum.isRight (Scheme.forger G j k) m

end RobustTables
