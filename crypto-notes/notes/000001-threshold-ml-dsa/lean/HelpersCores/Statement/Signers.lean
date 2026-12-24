import HelpersCores.Statement.Locks
import NunatakCores.Plain.Statement.Signers
/-! # Outside helpers on cores: honest signers, and steps 2, 3 (for covers) and 5 of Theorem 1

This file follows proofs/stored-value-cores.md, whose sections and steps the comments cite. [PC] is proofs/nunatak-plain-cores.md, with its Lean in
`NunatakCores/Plain`. The adversary plays the corrupt helpers and holders, the coordinator and the network.
The batch is the functionality of [PC] with no rule (`NunatakCores.Plain.keeper`), which holds the key too and here also shows `V`. One helper of `R` is hidden, and the
adversary names the sums of the masks and dithers of the others in their ranges. The number `T` in the widths stands for `h + 1`, and no claim ties it to parties. The parties
are the holders, a *crew* is a list `S`, and `hidden` only names an honest member. The premise `Parties.Ok` has at most `f` holders corrupt from the start and lists of `T ≥ f + 1`. The *book* holds the memory of the honest signers and the record of who has sent what.

**What is covered.** Vouch, Take, steps 1 to 4, close, drop and restart move the marks as in sections 3 and 4. The locks of honest signers have keys (`Statement.Locks`), and
the release shows `8 m̂ + u` with no test once each honest cover is bare. The reduction `relay` is exact. It forms `V` from items that the game of [PC] shows one by one, so the
change of the event `L_k` in step 5 lies within the event `Lost` there. A message is *signed* once all honest signers of a list have taken step 1 on it in one attempt, also if nothing is
released. It is any string in the place of `M'`: approvals and the format of `M'` are left out, and one message may be signed many times.

**What is ideal or granted.** No helper, share, point, row, stream, pad, subkey, seed or MAC occurs, and the proofs read one honest signer in each list alone. **So this is no
proof for either threshold,** on helpers or on holders. Key generation, names, salts and digests are ideal, and steps 1, 4 and 6 of the proof are granted: that rows and
messages show sums alone and hide the lock keys, lists of signers, one `R` and one `u` for the life of a nonce, places, indices, the ranges of told values (by types), the true
`D` and `J` in the signer's step 4, and `kid` (each key has a book of its own). `Statement.Values` has parts of step 4 of the proof for one attempt. `δ_sym` and the calls of `G` at seeds and subkeys
are not in the bound, and `Q_g` counts calls at covers alone. The engine, the strong form, the rate of signatures, copied state, adaptive corruption and quantum calls are left out.

**The adversary gets more than in proofs/stored-value-cores.md.** A batch goes on once all honest signers have vouched, and it is passed once one honest helper
has passed. Helpers test no carried
item. The first bits on a block give the whole block. A refusal changes nothing, but at Take and in step 4. `Q` counts the attempts whose `D` shows.

**Moves of that file with no call.** A sum shows at a call of the adversary. On one `d₂` the sums `ψ` and `ψ'` show whole, and `V` follows (`Identity`). The locks of a corrupt
owner open on one `d₃` and follow from its keys and the true values (`Sums`), so from then on these values show whole, with no test on marks. A false `D` only closes the
attempt. The coordinator's last step is the adversary's own. Requests and the order of `D°` and `g` are as in `NunatakCores.Plain.Statement.Signers`.

**Cost and terms.** `around` and `anyKey` run the adversary once, `anyKey` draws `K` keys, and `relay` makes one call for each item to form `V`. Time is not counted. The claims have
content where a crew is its list written out, slots are few, coins, rules and the further test are cheap, and Mask is hard (9 divides `W I` and `W' I'`, see
`OwnInstance` in `NunatakCores/Plain/Statement/Online`). As there, the premises hold the clause `16 R' + 15 T ≥ 188`, the stock game shows `t₀`, `P` caps its
passes (quote `P ≥ 814`), the terms of Mask and for the matrix are
premises on ExpandA, and `Asks` counts the signatures. On rung 2 the factor `3 Q K` is a loss, of `65.6 + log₂ K` bits at `Q = 2^64`, and the priced widths
(rung 3) leave no bit for `K`, by the estimate of [PC]. -/
noncomputable section
namespace HelpersCores
open Classical Finset Function Common Common.KeyOnly Common.Regularity
open Nunatak.Protocol (ModPair)
open NunatakCores (Profile Parties Name Item Plan Items Request Told View Chal Vault Core)
open NunatakCores.Plain (Widths Scene Ask Seen Act Adversary Ok keeper newKey muOf game bound vault)
open scoped BigOperators

section Public
variable {p : Profile} (κ : Scene p)
/-- `V = x - 2 A ξ - p` for `x = ξ' + 16 D`. -/
def stored (A : Mat) (X : Items p) : Vec 6 Fq :=
  (fun i => (X.2 (p.slot i)).xi i) + 16 • κ.D - 2 • A.app X.1.xi - StagedHelpers.offset A κ.arc.g
/-- `⌊J/2^b₂⌋` modulo 16. -/
def turns : High := fun i => ((round (2 ^ p.r₂ * (16 * (κ.D i).val : ℚ) / q) / 2 ^ p.r₂ : ℤ) : ZMod 16)
/-- What the locks read of `(w₁, ψ', ψ)`. -/
def value (t : Vec 6 Fq) (c : Chal) (v : View) : Value := ((v.2.2, v.2.1 + 16 • scale c t), v.1 - turns κ)
end Public

variable (p : Profile) (Γ : Parties) (L : Locks)
/-- The book of [PC], whose fields `opens` and `sent` stay empty, with the records of this form. -/
structure Book extends NunatakCores.Plain.Book p Γ where
  /-- The batches that an honest helper has passed. -/
  passed : Set ℕ := ∅
  /-- What `d₂` fixes: the message and `w₁*`, with `c*`. -/
  replies : Name → Γ.Party → Option Told := fun _ _ => none
  /-- The items that a signer has spent for an attempt, and the signers that have taken step 3. -/
  (spentFor : Name → Γ.Party → Set (Item p) := fun _ _ => ∅) (third : Name → Set Γ.Party := fun _ => ∅)
  /-- `(ψ*, ψ'*)` of a step 4 that passed Test. -/
  answers : Name → Γ.Party → Option ModPair := fun _ _ => none
  /-- The items whose sums have shown, the attempts whose `V` has shown, and the signers whose cover is bare. -/
  (opened : Name → Set (Item p) := fun _ => ∅) (bared : Set Name := ∅) (uncovered : Name → Set Γ.Party := fun _ => ∅)

/-- The moves in a batch. An index names an attempt of this batch. -/
inductive Move
  /-- An act of [PC] that stays as it is: a step of the functionality, step 1 (`top`), a timeout (`fail`) or `close`. -/
  | same (x : Act p Γ)
  | vouch (j : Γ.Party) | pass | take (j : Γ.Party) | spoil
  | reply (i : ℕ) (j : Γ.Party) (w : High) | bits (i : ℕ) (j : Γ.Party) (b : p.Slot) | third (i : ℕ) (j : Γ.Party)
  | fourth (i : ℕ) (j : Γ.Party) (v : ModPair)
  /-- The sums on a block and on the nonce, `V`, the sums of the locks for `j`, its cover, and the release. -/
  | low (i : ℕ) (b : p.Slot) | resp (i : ℕ) | stored (i : ℕ) | locks (i : ℕ) (j : Γ.Party) | uncover (i : ℕ) (j : Γ.Party) | release (i : ℕ)
variable {p Γ} in
def Stays : Act p Γ → Prop
  | .nonce .. | .early .. | .arc .. | .block .. | .enter _ | .round .. | .showNonce _ | .showBlock _ | .showAttempt _ | .top .. | .fail _ | .close .. => True
  | _ => False
variable {p Γ} in
abbrev Move.Shows : Move p Γ → Type
  | same x => x.Shows | low .. | stored _ => Vec 6 Fq | resp _ => Vec 5 Fq | locks .. => Option L.Tag | uncover .. => Prop
  | release _ => Option (Vec 5 ℤ) | _ => Unit
/-- The calls of the adversary. `cover` is a call of `G` at the cover of `j` in attempt `a`. -/
inductive Call
  | propose (r : Request p Γ) | move (n : ℕ) (x : Move p Γ) | drop (j : Γ.Party) (y : Item p) | restart (j : Γ.Party)
  | cover (a : Name) (j : Γ.Party) (γ : L.Tag)
variable {p Γ L} in
/-- A refused move gets `none`. -/
abbrev Call.Reply : Call p Γ L → Type | move _ x => Option (x.Shows L) | _ => Unit
variable {p Γ L} in
def Call.isCover : Call p Γ L → Bool | cover .. => true | _ => false
/-- The cell of a signer in an attempt. -/
abbrev Spot := Name × Γ.Party
/-- What the book calls: a step of [PC], `V` of the items of a plan, or a lock. -/
inductive Need | old (x : Ask p) | stored (π : Plan p) (κ : Scene p) | lock (y : Spot Γ × Op L)
variable {p Γ L}
abbrev Need.Reply : Need p Γ L → Type | old x => x.Reply | stored .. => Vec 6 Fq | lock y => Named y
variable (p Γ L) in
abbrev Code := Prog (Need p Γ L) Need.Reply
def need (x : Need p Γ L) : Code p Γ L x.Reply := call x

namespace Book
variable (w : Widths) (H : Bytes → Out) (Q : ℕ) (B : Book p Γ)
/-- A change in the book of [PC]. -/
def base (f : NunatakCores.Plain.Book p Γ → NunatakCores.Plain.Book p Γ) : Book p Γ := { B with toBook := f B.toBook }
/-- Code of [PC] on its book. -/
def lift {β : Type} (c : Prog (Ask p) Ask.Reply (β × NunatakCores.Plain.Book p Γ)) : Code p Γ L (β × Book p Γ) :=
  (fun r => (r.1, { B with toBook := r.2 })) <$> c.via fun y => need (.old y)
/-- Signer `j` holds the item for the crew `c`, free or bound to an attempt. -/
def Holds (j : Γ.Party) (c : Γ.Crew) (y : Item p) : Prop :=
  (B.kept j y = some .free ∨ ∃ a, B.kept j y = some (.bound a)) ∧ B.requests[y.batch]?.map (·.crew) = some c
/-- The vouch closes each attempt to which a carried item is bound, and locks the carried items. -/
def vouch (n : ℕ) (r : Request p Γ) (j : Γ.Party) : Book p Γ := B.base fun B =>
  let Ends (a : Name) := ∃ y, r.Carries y ∧ B.kept j y = some (.bound a)
  let B := { B.mark j (fun y => ∃ a, Ends a ∧ B.kept j y = some (.bound a)) .free with
    phase := update B.phase j fun a => if Ends a then none else B.phase j a }
  (B.mark j r.Carries (.locked n)).setStatus j n .joined
/-- Each item that meets `P` is bound to attempt `a`, or spent for it. -/
def Usable (j : Γ.Party) (a : Name) (P : Item p → Prop) : Prop := ∀ y, P y → B.kept j y = some (.bound a) ∨ y ∈ B.spentFor a j
/-- Signer `j` marks these items spent for `a`. -/
def spend (j : Γ.Party) (a : Name) (P : Item p → Prop) : Book p Γ :=
  { B.base (·.mark j (fun y => P y ∧ B.kept j y = some (.bound a)) .spent) with
    spentFor := update B.spentFor a (update (B.spentFor a) j (B.spentFor a j ∪ {y | P y})) }
/-- The value of `f` on `S`, if it has one value there. -/
def common {β : Type} (S : Finset Γ.Party) (f : Γ.Party → Option β) : Option β :=
  if h : ∃ v, ∀ l ∈ S, f l = some v then some h.choose else none

/-- One move in batch `n`, which has the request `r`, under the public key `k`. -/
def move (k : Public) (n : ℕ) (r : Request p Γ) (x : Move p Γ) : Code p Γ L (Option (x.Shows L) × Book p Γ) :=
  let S := Γ.honest r.crew
  let On := ∀ j ∈ S, B.status j n ≠ .idle
  let when {β : Type} (P : Prop) (f : Code p Γ L (Option β × Book p Γ)) := if P then f else pure (none, B)
  let just {β : Type} (b : β) (B' : Book p Γ) : Code p Γ L (Option β × Book p Γ) := pure (some b, B')
  -- The sum on the item `y` shows once on one `d₂`, if all honest signers have spent it for the attempt, or have answered step 4 on one `d₃`.
  let sum {β : Type} (i : ℕ) (y : Item p) (ask : Chal → Code p Γ L (Option β)) (add : View → β → View) :=
    let a := (n, i)
    (common S (B.replies a)).elim (pure (none, B)) fun v => when (((∀ l ∈ S, y ∈ B.spentFor a l) ∨ common S (B.answers a) ≠ none) ∧ y ∉ B.opened a) <|
      (·.elim (none, B) fun o => (some o, { B with
        truth := update B.truth a (add (B.truth a) o), opened := update B.opened a (insert y (B.opened a)) })) <$> ask v.chal
  match x with
  | .same x => when (Stays x) (B.lift (B.toBook.act w H Q k n r x))
  | .vouch j => when (j ∈ S ∧ B.status j n = .idle ∧ (∀ i i' y, r.Names n i y → r.Names n i' y → i = i') ∧ ∀ y, r.Carries y → B.Holds j r.crew y)
      (just () (B.vouch n r j))
  | .pass => when (On ∧ n ∉ B.spoiled ∧ (∀ y, r.New n y → y ∈ B.made) ∧ ∀ i < r.size, B.rounds (n, i) ≠ none)
      (just () { B with passed := insert n B.passed })
  -- Take. With no verdict it drops the items of the batch.
  | .take j => if n ∈ B.passed then when (B.status j n = .joined) (just () (B.base (·.pass n r j))) else B.lift (B.toBook.act w H Q k n r (.fail j))
  | .spoil => when (On ∧ n ∉ B.passed) (just () { B with spoiled := insert n B.spoiled })
  -- Step 2. The phase `before 0` lasts from the reply to the close.
  | .reply i j w₁ => match B.phase j (n, i) with
    | some (.topped, v) => let v := { v with top := w₁, chal := Wrapped.chal H (muOf H k.pk v.msg) w₁ }
      just () { B.base (·.setPhase j (n, i) (some (.before 0, v))) with
        replies := update B.replies (n, i) (update (B.replies (n, i)) j (some v)) }
    | _ => pure (none, B)
  | .bits i j b => match B.phase j (n, i) with
    | some (.before _, _) => let P := (· = Item.block ((r.plan n i).block b))
      when (B.Usable j (n, i) P) (just () (B.spend j (n, i) P))
    | _ => pure (none, B)
  | .third i j => match B.phase j (n, i) with
    | some (.before _, _) => when (B.Usable j (n, i) (r.Names n i))
      (just () { B.spend j (n, i) (r.Names n i) with third := update B.third (n, i) (insert j (B.third (n, i))) })
    | _ => pure (none, B)
  -- Step 4 closes the attempt in all cases.
  | .fourth i j u => match B.phase j (n, i), B.rounds (n, i) with
    | some (.before _, v), some κ => let B' := B.base (·.close j (n, i))
      just () (if j ∈ B.third (n, i) ∧ κ.Test w k.2 v.chal (v.top, u.2, u.1) then
        { B' with answers := update B.answers (n, i) (update (B.answers (n, i)) j (some u)) } else B')
    | _, _ => pure (none, B)
  | .low i b => sum i (.block ((r.plan n i).block b)) (fun c => need (.old (.low (n, i) b c))) fun t ψ' => (t.1, t.2.1 + ψ', t.2.2)
  | .resp i => sum i (.nonce (r.plan n i).nonce) (fun c => need (.old (.resp (n, i) c))) fun t ψ => (t.1, t.2.1, ψ)
  -- All subkeys have left, on different `d₂`.
  | .stored i => (B.rounds (n, i)).elim (pure (none, B)) fun κ =>
      when ((∀ l ∈ S, l ∈ B.third (n, i)) ∧ common S (B.replies (n, i)) = none ∧ (n, i) ∉ B.bared) <|
        (fun v => (some v, { B with bared := insert (n, i) B.bared })) <$> need (.stored (r.plan n i) κ)
  -- On one `d₃` the call waits until `ψ` and `ψ'` have shown, which the adversary can ask for first.
  | .locks i j => let a := (n, i)
    when (j ∈ S ∧ ∀ l ∈ S, B.answers a l ≠ none) <| match common S (B.replies a), common S (B.answers a), B.rounds a with
      | some v, some u, some κ => when (∀ y, r.Names n i y → y ∈ B.opened a) <| (fun o => (some o, B)) <$>
          need (.lock ((a, j), .sums (some (value κ k.2 v.chal (B.truth a), value κ k.2 v.chal (v.top, u.2, u.1)))))
      | _, _, _ => (fun o => (some o, B)) <$> need (.lock ((a, j), .sums none))
  | .uncover i j => let a := (n, i)
    (fun o : Prop => (some o, if o then { B with uncovered := update B.uncovered a (insert j (B.uncovered a)) } else B)) <$> need (.lock ((a, j), .bare))
  | .release i => when (∀ l ∈ S, l ∈ B.uncovered (n, i)) ((·, B) <$> need (.old (.release (n, i))))

/-- One call of the adversary. -/
def step (k : Public) : (x : Call p Γ L) → Book p Γ → Code p Γ L (x.Reply × Book p Γ)
  | .propose r, B => B.lift (NunatakCores.Plain.Book.step w H Q k (.propose r) B.toBook)
  | .drop j y, B => B.lift (NunatakCores.Plain.Book.step w H Q k (.drop j y) B.toBook)
  | .restart j, B => B.lift (NunatakCores.Plain.Book.step w H Q k (.restart j) B.toBook)
  | .move n x, B => B.requests[n]?.elim (pure (none, B)) fun r => B.move w H Q k n r x
  | .cover a j γ, B => (·, B) <$> need (.lock ((a, j), .cover γ))
end Book

/-! ## The game -/
variable (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) {K : ℕ}
variable (p Γ) in
/-- The book, the record and the secrets of one key. -/
abbrev KeyState := Book p Γ × Seen p × Vault p
/-- The functionality with no rule. Calls on locks pass on. -/
def functionality (key : Key) : (y : Need p Γ L) → Seen p × Vault p → Prog (Spot Γ × Op L) Named (y.Reply × Seen p × Vault p)
  | .old x, t => sample (keeper w H key x t)
  | .stored π κ, t => pure (stored κ key.1.2 (t.2.items π), t.1.mark π.Names .shown, t.2)
  | .lock y, t => (·, t) <$> call y
/-- One call under one key. -/
def whole (key : Key) (x : Call p Γ L) (s : KeyState p Γ) : Prog (Spot Γ × Op L) Named (x.Reply × KeyState p Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step w H Q key.pub x s.1).serve (functionality w H key) s.2
variable (p Γ L K) in
/-- The adversary is given `K` public keys. It names one of them in each call, and the key of its forgery. -/
abbrev AnyNetwork := (Fin K → Public) → Prog (Fin K × Call p Γ L) (fun x => x.2.Reply) (Fin K × Bytes × Sig)
/-- The same under the key at place `k`. -/
def under (k : Fin K) (key : Key) (x : Call p Γ L) (s : KeyState p Γ) : Prog ((Fin K × Spot Γ) × Op L) Named (x.Reply × KeyState p Γ) :=
  (whole w H Q key x s).via fun y : Spot Γ × Op L => call (R := Named) ((k, y.1), y.2)
/-- The game with `K` runs of key generation under one profile and one corrupt set, in which `D` shows for at most `Q` attempts under each key. -/
def play (A : AnyNetwork p Γ L K) : Prog ((Fin K × Spot Γ) × Op L) Named Prop := do
  let key ← sample (each K fun _ => newKey expandA)
  let ((k, msg, σ), st) ← (A fun k => (key k).pub).serve (σ := Fin K → KeyState p Γ)
    (fun x st => (fun r => (r.1, update st x.1 r.2)) <$> under w H Q x.1 (key x.1) x.2 (st x.1)) fun _ => ({}, {}, {})
  pure ((← accepts (fun x => pure (H x)) 55 (key k).pub.pk msg σ) ∧ msg ∉ (st k).1.signed)
/-- The chance of a win, where each holder has lock keys of its own under each key. -/
def wins (A : AnyNetwork p Γ L K) : ℝ := (realLocks L fun i : Fin K × Spot Γ => (i.1, i.2.2)).Pr (play w H expandA Q A)

/-! ## The reduction -/
variable (Γ L) in
abbrev Cells := Spot Γ → Cell L
variable (p Γ L) in
/-- An adversary against one key. -/
abbrev Network := Public → Prog (Call p Γ L) Call.Reply (Bytes × Sig)
/-- One call under one key, with the locks that have no key. -/
def alone {Q' : Type} {R' : Q' → Type} (key : Key) (x : Call p Γ L) (s : KeyState p Γ × Cells Γ L) : Prog Q' R' (x.Reply × KeyState p Γ × Cells Γ L) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (whole w H Q key x s.1).serve (fun y c => sample (onCells (fun _ => Cell.ideal) y c)) s.2
/-- The game for one key, with these locks. -/
def signing (A : Network p Γ L) : (World.plain H expandA).Prog Prop := do
  let key ← sample (newKey expandA)
  let ((msg, σ), s) ← (A key.pub).serve (alone w H Q key) (({}, {}, {}), fun _ => {})
  pure ((← accepts (World.plain H expandA).hash 55 key.pub.pk msg σ) ∧ msg ∉ s.1.1.signed)
/-- It guesses a place for its key, and runs the other keys itself. -/
def anyKey [NeZero K] (A : AnyNetwork p Γ L K) : Network p Γ L := fun pub => do
  let k ← sample (unif (Fin K)); let key ← sample (each K fun _ => newKey expandA)
  (·.1.2) <$> (A (update (fun j => (key j).pub) k pub)).serve (σ := Fin K → KeyState p Γ × Cells Γ L) (fun x st =>
    if x.1 = k then (·, st) <$> call x.2 else (fun r => (r.1, update st x.1 r.2)) <$> alone w H Q (key x.1) x.2 (st x.1))
    fun _ => (({}, {}, {}), fun _ => {})
/-- The calls of the book as calls in the game of [PC]. For `V` it has the nonce and the blocks shown. -/
def relay (A : Mat) : (y : Need p Γ L) → Cells Γ L → Prog (Ask p) Ask.Reply (y.Reply × Cells Γ L)
  | .old x, c => (·, c) <$> call x
  | .stored π κ, c => do
    let x ← vault (.showNonce π.nonce); let y : p.Slot → Option (Core p) ← each p.slots fun b => vault (.showBlock (π.block b))
    pure (stored κ A (x.getD ⟨0, default, 0⟩, fun b => (y b).getD ⟨0, default⟩), c)
  | .lock y, c => sample (onCells (fun _ => Cell.ideal) y c)
/-- The adversary with the book around it, as an adversary in the game of [PC]. It runs the adversary once. -/
def around (A : Network p Γ L) : Adversary p := fun k => Prod.fst <$> (A k).serve (σ := Book p Γ × Cells Γ L)
  (fun x s => (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step w H Q k x s.1).serve (relay k.1.2) s.2) ({}, fun _ => {})

/-! ## The claims -/
/-- At most `Q_g` calls at covers, over all keys. -/
def AnyNetwork.Covers (A : AnyNetwork p Γ L K) (Qg : ℕ) : Prop := ∀ pk, (A pk).Calls (·.2.isCover) Qg
/-- **One reader, and attempts** (steps 2 and 5). With the locks that have no key, the adversary wins as often as it does in the game of [PC] under its rules. -/
def OneReader : Prop := ∀ (p : Profile) (Γ : Parties) (L : Locks) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ)
  (A : Network p Γ L), Γ.Ok → let W := World.plain H expandA
  W.Pr (signing w H expandA Q A) = W.Pr (game w H expandA Q (around w H Q A))
/-- **The bracket of Theorem 1 and its term at covers,** for `K = n_key` keys and each function in place of the hash and of ExpandA. `bound` is the bracket, with `7/4` for `κ₀/2`. -/
def Unforgeable : Prop := ∀ (p : Profile) (Γ : Parties) (L : Locks) (ε : ℝ) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q P K Qg : ℕ)
  [NeZero K] (A : AnyNetwork p Γ L K), Ok p w → Γ.Ok → L.Ok ε → A.Covers Qg → 6 ≤ P →
  wins w H expandA Q A ≤ K * bound w H expandA Q (around w H Q (anyKey w H expandA Q A)) P + Qg * ε
/-- **In numbers.** At `ε = q^-11` the last term is at most `Q_g/(q^11 - Q_g)`, the form that proofs/stored-value-cores.md prints for all calls of `G`. At
`2^64` attempts a key and `2^128` calls at
covers, let `η` bound each term of Mask and `δ` the term for the matrix, both premises on ExpandA. -/
def InNumbers : Prop := ∀ (p : Profile) (Γ : Parties) (L : Locks) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q P K Qg : ℕ)
  [NeZero K] (A : AnyNetwork p Γ L K) (η δ : ℝ), Ok p w → Γ.Ok → L.Ok (1 / q ^ 11) → A.Covers Qg → 6 ≤ P →
  let W := World.plain H expandA; let A' := around w H Q (anyKey w H expandA Q A); let B := NunatakCores.Plain.wrap w H expandA Q A'
  let prep := NunatakCores.Plain.prep p w
  (Qg < q ^ 11 → wins w H expandA Q A ≤ K * bound w H expandA Q A' P + Qg / (q ^ 11 - Qg)) ∧
  (Q ≤ 2 ^ 64 → Qg ≤ 2 ^ 128 → (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) ≤ δ →
    (∀ k < Q, (∀ copies, |W.mlwe w.mask (NunatakCores.Plain.detach w H expandA Q A' copies k)| ≤ η) ∧ W.mlwe w.mask (prep.test H expandA P B k) ≤ η) →
    wins w H expandA Q A ≤ K * (W.euf65 true P (prep.toStock H expandA P B) + 3 * Q * η + Q * δ + 1 / 2 ^ 235) + 1 / 2 ^ 124)
end HelpersCores
