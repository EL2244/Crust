import RobustTables.Statement.Coordinator
import RobustTables.Statement.Claims

/-! # Robust Frazil: progress

**Model** (Theorem 4 of proofs/frazil-robust.md). One coordinator is honest. Links are authentic and timely from the start: the honest holders run the code of
`Parties`, take requests from this coordinator alone, answer each of them and approve each message. The corrupt holders see all requests and all honest answers
of a round before they answer, and answer anything or nothing. They name their pieces and the points of `C⁺`, may call all public oracles, and read their own keys.
The coins of the coordinator stay hidden until it sends them.

**The ideal tools.** The cheaters may end a batch or the run for `u` with an event on one of them, which is what Lemma B (c) of proofs/exact-robust.md gives. An account
clears a prover only if its rows are zero on its true points. An honest prover that is not cleared stays silent. A corrupt prover may also fail its account. (D3) shows the
true pads and mask. So the terms of the engine, of tallies, of
accounts and of signatures are not priced.

**Departures.** A call for a tag or for the weights of a dispute is answered only once the items of its view are made and named, since the digest of such a view cannot
be formed earlier. The cheaters name the keys of honest members of `C⁺` here, which they do not in proofs/frazil-robust.md. The keys of an attempt show only after its points are named,
which stands for the 32 bytes of the coordinator in the name of a batch. Panel sizes and widths do not change with the number of preparers, so a profile that serves with `f`
left out has `T₁, T₂ ≤ 2f + 1` in calm too. Short names, under which a batch can be lost with no event, are left out. So is the end of a batch or list with no
event where the coordinator of specs/frazil-robust.md cannot form the rows that test one account or carry on the search in a dead batch. Timers never end,
late parties do not return (`Counts` has the queue), and the cheaters know the rule for the next step. It reads the books alone, also for the message of a list,
and the cheaters name no message. No claim
here gives a chance or a count of signatures. `Rate` counts passes of the verdict and `Verified` signatures but for the count of hints, in this run with `H` as a random oracle. The claims here are on blame and on sound ends, and they also hold for profiles that almost never sign, such as one with no digit.
`ServesOn` and `BatchesGoOn` say when work can go on after an event.

The claims hold for each function in place of `H`, each key, each sampler and each rule for the next step. The counts are those of the coordinator and the cheaters
together. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits Valid)
open scoped ENNReal
namespace Firm
variable {p : Profile} (X : Firm p)

/-! ## The cheaters -/
/-- The calls of the cheaters beside `H`. -/
inductive Peep
  | early (z : X.Early) | keys (a : Name) | shown (y : Item) | hash (z : Wire.Hash X.R) | late (z : X.Late) | masks (d : X.Dispute)
  | pads (l : Label p) (e : Sym2 p.Party) | probe (v : View p) (i : Fin 16) (j : p.Party) (k : X.Keyed) | plus (κ : Toss) (l : Listing p) (i : ℕ)
variable {X} in
abbrev Peep.Reply : X.Peep → Type
  | early z => z.Val | keys _ => X.Keys | shown y => Option (Hidden y) | hash z => z.Val | late z => z.Val | masks _ => Sym2 p.Party → X.Both
  | pads l _ => Option (l.Msg X.R) | probe .. => Prop | plus .. => Plus
/-- What the cheaters are asked and hear: points to name, their pieces of `r` and of `r̂`, a public reply, whether they end a batch, their answers in a round, a notice,
whether they stay silent in an account, fail it (`false`) or are judged, and the second half of (D3). -/
inductive Word
  | name (y : Option Item) | cover (a : Name) | pool (κ : Name) | hear (x : Call p) (r : x.Reply) | settle (b : Name) (K : Option (Finset Name))
  | round (S : Finset p.Party) (r : X.Round) (seen : p.Party → Option r.Answer) | notice (S : Finset p.Party) (x : X.Notice)
  | account (S : Finset p.Party) (c : p.Party → X.Fore ⊕ X.Aft) (seen : p.Party → Option Prop) | pair (j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both)
variable {X} in
abbrev Word.Reply : X.Word → Type
  | name _ => Named X.R × (p.Party → X.Keys) | cover _ => Fin p.seeds → Fin 256 → Short | pool _ => Fin p.seeds → Fp | hear .. | notice .. | pair .. => Unit
  | settle .. => Option (p.Party × Bool) | round _ r _ => p.Party → Option r.Answer | account .. => p.Party → Option Bool
/-- The cheaters: any code with a memory. -/
structure Cheats where
  σ : Type
  start : σ
  act : (w : X.Word) → σ → Prog (Bytes ⊕ X.Peep) (Two (fun _ => Out) Peep.Reply) (w.Reply × σ)
/-- The calls of the cheaters on the oracles ahead of the message, with their answers. -/
abbrev Asked := (z : X.Early) → Option z.Val
/-- The record of the network: the memory of the cheaters, the items that are made, the calls of the cheaters, and for each batch the roots with the calls up to them. -/
structure Net (σ : Type) where
  own : σ
  fixed : Set Item := ∅
  asked : X.Asked := fun _ => none
  roots : Name → (p.Party → Option Dig) × X.Asked := fun _ => (fun _ => none, fun _ => none)

/-! ## The network -/
variable {X}
def play (x : X.Move) : X.Player x.Reply := call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inr x)
/-- A call of `Signers`, which names no point. -/
def signers (x : Call p) : X.Player (x.Reply × Option (Message X.R × Tags)) := play (.late (.call x fun _ => {}))
/-- The ideal account. -/
def judged (j : p.Party) : X.Fore ⊕ X.Aft → X.Player Prop | .inl y => play (.judge j y) | .inr y => play (.late (.judge j y))
def peep (fixed : Set Item) : (x : Bytes ⊕ X.Peep) → X.Asked → X.Player (Two (fun _ => Out) Peep.Reply x × X.Asked) :=
  let Made (v : View p) := ∀ y ∈ .coin v.list.coin :: v.list.items, y ∈ fixed
  fun
  | .inl z, T => (·, T) <$> call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inl z)
  | .inr (.early z), T => (fun y : z.Val => (y, update T z (some y))) <$> play (.ask z)
  | .inr (.keys a), T => (·, T) <$> if .attempt a ∈ fixed then play (.keys a) else pure 0
  | .inr (.shown y), T => (·, T) <$> play (.shown y)
  | .inr (.hash z), T => (·, T) <$> play (.late (.hash z))
  | .inr (.late (.tag v i j k)), T => (·, T) <$> if Made v then play (.late (.ask (.tag v i j k))) else pure 0
  | .inr (.late (.weights d)), T => (·, T) <$> if Made d.view then play (.late (.ask (.weights d))) else pure 0
  | .inr (.late z), T => (·, T) <$> play (.late (.ask z))
  | .inr (.masks d), T => (·, T) <$> play (.late (.masks d))
  | .inr (.pads l e), T => (·, T) <$> play (.late (.pads l e))
  | .inr (.probe v i j k), T => (·, T) <$> play (.late (.probe v i j k))
  | .inr (.plus κ l i), T => (fun r => (r.1, T)) <$> signers (.plus κ l i)
/-- The answers for a list of attempts as one function, if none is missing. -/
def joined {β : Type} (d : β) (l : List (Name × Option β)) : Option (Name → β) :=
  if ∀ x ∈ l, x.2 ≠ none then some fun a => ((l.find? (·.1 = a)).bind (·.2)).getD d else none
/-- The answer of an honest party. An end signs in (D3) if the row that it is told holds values that it has sent. -/
def Round.honest (j : p.Party) : (r : X.Round) → X.Player (Option r.Answer)
  | .lock b => play (.lock j b)
  | .opens b K => do
    play (.pass j b K)
    let c ← ((X.attempts b).filter (· ∉ K)).mapM fun a => do
      play (.hold j (.attempt a)); (fun y : Option (Option (Salt × Sent)) => (a, y.map (·.getD 0))) <$> play (.commit j a)
    let o ← ((X.leaves b j).filter (· ∈ K)).mapM fun a => (a, ·) <$> play (.audit j a)
    pure (do pure (← joined 0 c, ← joined (0, default) o))
  | .sums K s => joined 0 <$> K.toList.mapM fun a => (a, ·) <$> play (.sums j a s)
  | .single a => play (.single j a)
  | .list l => (fun r => r.2.bind fun | (⟨.list _, u⟩, _) => some u.1 | _ => none) <$> signers (.list j l)
  | .step n toss D more => (fun r => r.2.bind fun | (⟨.step _, u⟩, t) => some (u, t) | _ => none) <$> signers (.step j n toss D more)
  | .dispute n h dl ch => Option.map Prod.snd <$> play (.late (.dispute j n h dl (ch j)))
  | .sign d ψ other => do
    let t ← judged j (.inr (.row d (d.dl j) (ψ j))); let t' : Prop ← play (.late (.sign j d.view.list.coin (other j)))
    pure (if t ∧ t' then some () else none)
  | .lanes n i k s => play (.late (.lanes j n i (k j) s))
  | .places n i k => play (.late (.places j n i (k j)))
def Notice.honest (j : p.Party) : X.Notice → X.Player Unit
  | .ready b => do play (.ready j b); (X.items b).forM fun | .attempt _ => pure () | y => play (.hold j y)
  | .take a w => (fun _ => ()) <$> signers (.take j a w)
  | .show n i k => (fun _ => ()) <$> play (.late (.show j n i (k j)))
  | .close n => (fun _ => ()) <$> signers (.close j n)
variable (C : Finset p.Party) (Z : X.Cheats)
def tell (w : X.Word) (N : X.Net Z.σ) : X.Player (w.Reply × X.Net Z.σ) :=
  (fun r => (r.1.1, { N with own := r.1.2, asked := r.2 })) <$> (Z.act w N.own).serve (peep N.fixed) N.asked
/-- A call whose reply the cheaters hear. -/
def aloud (x : Call p) (N : X.Net Z.σ) : X.Player (x.Reply × X.Net Z.σ) := do let r ← signers x; pure (r.1, (← tell Z (.hear x r.1) N).2)
/-- The cheaters name the points of `C⁺`. It gives the slot. -/
def naming (y : Option Item) (N : X.Net Z.σ) : X.Player (X.R.Slot × X.Net Z.σ) := do
  let (m, N) ← tell Z (.name y) N; play (.name y m.1 m.2); pure (m.1.slot, { N with fixed := N.fixed ∪ {x | y = some x} })
def making : Item → X.Net Z.σ → X.Player (X.Net Z.σ)
  | .attempt a, N => do let (c, N) ← tell Z (.cover a) N; Prod.snd <$> aloud Z (.nonce a c) N
  | .kit κ, N => do let (c, N) ← tell Z (.pool κ) N; Prod.snd <$> aloud Z (.kit κ c) N
  | .coin n, N => Prod.snd <$> aloud Z (.coin n) N
/-- The network carries out an order. -/
def network : (x : Bytes ⊕ X.Order) → X.Net Z.σ → X.Player (Two (fun _ => Out) Order.Reply x × X.Net Z.σ)
  | .inl z, N => (·, N) <$> call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inl z)
  | .inr .key, N => do let (k, N) ← aloud Z .key N; pure (k, (← naming Z none N).2)
  | .inr (.plus κ l i), N => (fun r => (r.1, N)) <$> signers (.plus κ l i)
  | .inr (.early z), N => (·, N) <$> play (.ask z)
  | .inr (.late z), N => (·, N) <$> play (.late (.ask z))
  | .inr (.hash z), N => (·, N) <$> play (.late (.hash z))
  | .inr (.make b), N => (X.items b).foldlM (fun s y => do
      let (t, N) ← naming Z (some y) (← making Z y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) (fun _ => default, N)
  | .inr (.settle b K), N => do
    let (r, N) ← tell Z (.settle b K) N
    if ∃ y ∈ r, y.1 ∈ X.crew b ∩ C then do play (.spoil b); pure (r, N) else pure (none, N)
  | .inr (.round S r), N => do
    let h : p.Party → Option r.Answer ← each p.N fun j => if j ∈ S \ C then r.honest j else pure none
    let (c, N) ← tell Z (.round S r h) N
    let a j := if j ∈ C then c j else h j
    pure (a, match r, a with | .lock b, a => { N with roots := update N.roots b (a, N.asked) } | _, _ => N)
  | .inr (.notice S x), N => do (S \ C).toList.forM fun j => x.honest j; tell Z (.notice S x) N
  | .inr (.account S c), N => do
    let h : p.Party → Option Prop ← each p.N fun j => if j ∈ S \ C then (fun t : Prop => if t then some True else none) <$> judged j (c j) else pure none
    let (w, N) ← tell Z (.account S c h) N
    (·, N) <$> each p.N fun j => if j ∈ S ∩ C then (w j).elim (pure none) fun b => if b then some <$> judged j (c j) else pure (some False) else pure (h j)
  | .inr (.pair j l d ψ ψ'), N => do let r ← play (.late (.pair j l d ψ ψ')); pure (r, (← tell Z (.pair j l d ψ ψ') N).2)
  | .inr (.pads l e), N => (·, N) <$> play (.late (.pads l e))
/-- The coordinator and the cheaters together, as one player against the honest holders. -/
def together (Q : ℕ) (next : Books p → Turn p) (n : ℕ) : X.Player (Books p × X.Net Z.σ) := (coordinator X Q next n).serve (network C Z) { own := Z.start }

/-! ## What a run must meet -/
section Truth
variable (H : Bytes → Out) (key : Key) (V : Vault p) (l : Listing p) (e : Name → Vec 5 Fq)
/-- On true values position `i` has a pick, and its verdict is a refusal. -/
def Refused (i : ℕ) : Prop := ∃ x y j, Picked H key V l i x y j ∧ ¬ V.Passes key x (chalAt H key l x y j)
/-- On true values position `i` is the first that passes, and `σ` is the signature of an honest run on the sum `e` and the commitment in the list. -/
def First (i : ℕ) (σ : Sig) : Prop := (∀ k < i, Refused H key V l k) ∧
  ∃ x y j, Picked H key V l i x y j ∧ V.Passes key x (chalAt H key l x y j) ∧ σ = sigAt H key V l x y j (e x.attempt, 0)
/-- The list has run as an honest one, or gave a valid signature, or ended with an event on cheaters among its signers. -/
def Ending.Sound : Ending p → Prop
  | .signed i _ σ => Valid H key.pub.pk l.msg σ ∧ ∃ σ', First H key V l e i σ'
  | .missed i _ => ∃ σ, First H key V l e i σ ∧ ¬ Valid H key.pub.pk l.msg σ
  | .refused => ∀ k < l.positions.length, Refused H key V l k
  | .unpicked r i => (∀ k < r, Refused H key V l k) ∧ r ≤ i ∧ ∃ x ∈ l.positions[i]?, ∃ y ∈ V.shift l i, firstRank (chalAt H key l x y) = none
  | .stalled => False
  | .event x made => x.all.Nonempty ∧ x.all ⊆ l.signers ∩ C ∧ ∀ y ∈ made, First H key V l e y.1 y.2
end Truth
variable (C' : Finset p.Party)
/-- The Commits that honest code forms for all members, for each attempt in the list `l`. -/
def honestly (key : Key) (F : X.Front) (V : Vault p) (l : List Name) : X.Whole (Name → p.Party → Sent) :=
  l.foldlM (fun g a => update g a <$> each p.N fun j => do remake early key.1.2 a j (← truth C' F V a j)) 0
/-- When the roots stood, the leaf of each corrupt member was a known call on the Commit `m` of honest code, under a root that was a known call. -/
def Clean {σ : Type} (N : X.Net σ) (a : Name) (m : p.Party → Sent) : Prop := let b := X.batch (.attempt a); let T := (N.roots b).2
  ∀ j ∈ members a ∩ C, ∃ leaves salt d r, (N.roots b).1 j = some r ∧ T (.root b j leaves) = some r ∧ leaves.length = (X.leaves b j).length ∧
    (a, d) ∈ (X.leaves b j).zip leaves ∧ T (.leaf a j salt (m j)) = some d
/-- The attempts that batches have given for lists. -/
def Books.given (B : Books p) : List Stock := B.batches.flatMap fun y => y.2.elim (fun _ => []) id
/-- Parts (a) to (c), and the first bound of (d). -/
structure Sound {σ : Type} (next : Books p → Turn p) (H : Bytes → Out) (key : Key) (B : Books p) (N : X.Net σ) (s : X.State) (m : Name → p.Party → Sent) : Prop where
  /-- (a) No honest party is named or late. -/
  blame : B.named ∪ B.late ⊆ C
  /-- (b) A batch ends with an event on cheaters among its preparers, or its items join the stock. All stock is free at all its honest preparers. -/
  batches : (∀ b e, (b, .inl e) ∈ B.batches → e.all.Nonempty ∧ e.all ⊆ X.crew b ∩ C) ∧
    (∀ y ∈ B.attempts, ∀ j ∈ X.makers (.attempt y.attempt) \ C,
      s.2.1.desk.book.mark j (.attempt y.attempt) = some .free ∧ s.2.1.desk.book.took j y.attempt = y.w) ∧
    ∀ y ∈ B.kits.map Item.kit ++ B.coins.map Item.coin, ∀ j ∈ X.makers y \ C, s.2.1.desk.book.mark j y = some .free
  joined : ∀ b x, (b, .inr x) ∈ B.batches → ∃ K : Finset Name, x.map (·.attempt) = (X.attempts b).filter (· ∉ K) ∧ ∃ B', next B' = .batch b #K
  /-- (c) Each list is sound and holds attempts as a batch gave them, and `e` and `w*` of a clean attempt are those of honest code. -/
  lists : ∀ y ∈ B.lists, y.2.2.Sound C H key s.2.2 y.1 y.2.1
  listed : ∀ y ∈ B.lists, ∀ x ∈ y.1.positions, (⟨x.attempt, y.2.1 x.attempt, x.commit⟩ : Stock) ∈ B.given
  clean : ∀ y ∈ B.given, Clean C N y.attempt (m y.attempt) → y = X.stocked key.1.2 y.attempt (m y.attempt)
  /-- (d) There are at most `f` events. -/
  events : B.events ≤ p.f
/-- The end of a run, with the Commits of honest code. -/
def ends (Q : ℕ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) (next : Books p → Turn p) (n : ℕ) :
    PMF ((Books p × X.Net Z.σ) × X.State × (Name → p.Party → Sent)) := fixed (V := fun _ => Out) H (closed ν do
  let (r, s) ← played C C' Q key (together C Z Q next n)
  pure (r, s, ← honestly C' key s.1 s.2.2 (r.1.given.map (·.attempt))))
/-- The terms: second preimages of tags, keys that show too early, weights of disputes and the bytes of the coordinator, (Z1), and collisions of leaves and roots.
The bound is empty from `h' = 2^127` on. The term `2^-63` of Theorem 4 in proofs/frazil-robust.md stands in `luck`, since a false claim that passes names nobody. -/
def slip (X : Firm p) (ε : ℝ) (h' m : ℕ) : ℝ :=
  (h' + 17 * m) * bits 127 + (10 * h' + 38 * m) * ε + p.f * h' / Fintype.card X.F + (h' + 1) ^ 2 * bits 510
/-- The chance that one false claim in (A1) passes (A2). -/
def luck (X : Firm p) (ε : ℝ) : ℝ := bits 64 + 1 / Fintype.card X.F + ε
/-- The part of `slip` that is paid for each attempt under the cap: weights of audits that are read too early, and collisions of leaves and roots. -/
def levy (ε : ℝ) (h' m : ℕ) : ℝ := (h' + m) * ε + (h' + 1) ^ 2 * bits 511
end Firm
open Firm

/-- **Theorem 4 (a) to (c) and the first bound of (d), over the ideal tools.** -/
def Progress : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε → (together C Z Q next n).Calls h h' m →
  (ends C Z C' Q H ν key next n).toOuterMeasure {r | ¬ Sound C next H key r.1.1 r.1.2 r.2.1 r.2.2} ≤ .ofReal (X.slip ε h' m)
/-- **Few attempts that are not clean are given for lists** (the first part of Theorem 4 (e)). Let each batch have at most `β` attempts and audit `a ≥ 1` of its `b`, with
`b - a ≤ ρ a`. The mean number is then at most about `f ρ`, while `L (h' + 17 m)` is far under `2^127`, for the most attempts `L = min Q (β n)` that `n` steps give
under the cap `Q`. Each further attempt that the cap allows costs `levy` alone. The theorem in proofs/frazil-robust.md counts releases,
and its factor `p_t` is not claimed here. -/
def FewFoul : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε ρ : ℝ) (β : ℕ) (H : Bytes → Out) (ν : Shares → PMF Pair)
  (key : Key) (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε → (together C Z Q next n).Calls h h' m → X.luck ε < 1 → 0 ≤ ρ →
  (∀ B b a, next B = .batch b a → let n := (X.attempts b).length; n ≤ β ∧ (n = 0 ∨ 1 ≤ a) ∧ (n - a : ℝ) ≤ ρ * a) →
  mean (ends C Z C' Q H ν key next n) (fun r => (r.1.1.given.countP fun y => decide (¬ Clean C r.1.2 y.attempt (r.2.2 y.attempt)) : ℕ)) ≤
    .ofReal (p.f * (ρ + β * X.luck ε) / (1 - X.luck ε) + (min Q (β * n) : ℕ) * X.slip ε h' m + (Q - β * n : ℕ) * levy ε h' m)
/-- **Stock serves on.** Items that all honest holders have prepared can be listed while only cheaters are named or late. -/
def ServesOn : Prop := ∀ (p : Profile) (X : Firm p) (C : Finset p.Party) (ε : ℝ) (Q : ℕ) (B : Books p) (x : Stock) (κ n : Name) (msg : Bytes),
  X.Ok ε → #C ≤ p.f → B.named ∪ B.late ⊆ C → (∀ y ∈ [Item.attempt x.attempt, .kit κ, .coin n], univ \ C ⊆ X.makers y) →
  x ∈ B.attempts → κ ∈ B.kits → n ∈ B.coins → ∃ S, B.Admits X Q (.list ⟨S, msg, n, [⟨x.attempt, x.w, κ⟩]⟩ [1])
/-- **Batches go on.** Let `P` be any property of batches, such as a least number of attempts, kits and coins. If each set of `T` or more holders prepares endless batches with `P` and at
most `β` attempts, and the cap allows one more, then such a batch among all active holders is admitted while only cheaters are named or late. -/
def BatchesGoOn : Prop := ∀ (p : Profile) (X : Firm p) (C : Finset p.Party) (ε : ℝ) (Q β : ℕ) (B : Books p) (P : Name → Prop), X.Ok ε → #C ≤ p.f →
  B.named ∪ B.late ⊆ C → (∀ S : Finset p.Party, p.T ≤ #S → {b | X.crew b = S ∧ (X.attempts b).length ≤ β ∧ P b}.Infinite) → B.tries + β ≤ Q →
  ∃ b, P b ∧ X.crew b = B.active ∧ ∀ size ≤ (X.attempts b).length, B.Admits X Q (.batch b size)
/-- **Honest Commits give the sums and the commitment that `MoulinTables.Completes` reads.** -/
def CleanForms : Prop := ∀ (p : Profile) (X : Firm p) (ε : ℝ) (C' : Finset p.Party) (A : Mat) (a : Name) (m : Named X.R) (μ : Vec 5 Fq)
  (y : p.Party → Pair) (π : Sym2 p.Party → Vec 5 Fq × Vec 6 Fq), X.Ok ε → #C' = p.f →
  let x := X.stocked A a fun j => X.cut (X.commitTerms A a j (m.atZero C' μ j) (y j) fun l => π s(j, l))
  x.e = modq (∑ j ∈ p.wide a 0, (y j).1) - μ ∧
    ∃ d : List (Vec 6 Fq), d.length = p.T₂ ∧ d.sum = modq (∑ j ∈ p.narrow a 0, (y j).2) + A.app μ ∧ x.w = committed X.digits A x.e d

end RobustTables
