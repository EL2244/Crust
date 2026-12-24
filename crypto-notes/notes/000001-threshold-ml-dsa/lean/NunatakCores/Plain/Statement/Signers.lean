import NunatakCores.Plain.Statement.Online
import NunatakCores.Statement.Signers
/-! # Cores with the hash left alone: honest signers, and Theorem 1 for them

The adversary plays the corrupt set `C`, the coordinator and the network. Each of its calls names one act of an honest signer or of the
functionality. The *book* holds the memory of the honest signers and the record of who has called what. It holds no secret, and `act` is
the code that reads it. Its tests are the rules (I1) to (I5) and steps 1, 5, 6, 7 and 8 of proofs/cores.md, section 1, step 9 of `F_exact`, and
steps 1 to 4 of proofs/nunatak-plain-cores.md, section 3. Parties, requests and the signers' states are those of
`NunatakCores.Statement.Signers`. In this game the functionality tests no rule of `Plain.Statement.Online`, and step 9 shows `8 m + u` with
no test. `OneReader` says that these rules and this test never refuse an honest signer's call.

**What is ideal.** The functionality holds the key, all items and all masks whole, and the game shows no share, point or tag key. That they
stay hidden from `f` holders, and that the cheaters' masks and dithers lie in their ranges, is the task of the engine, which needs `2f + 1`
preparers and is no part of these claims. So the claims hold for each corrupt set of at most `f < T` parties, which leaves one honest signer in each crew of `T`.
No claim asks for `2f + 1` parties, so this is no proof for a threshold. The
adversary names the masks and dithers of all signers but the hidden one. The step from the values of all signers outside `C⁺` to one hidden
signer is Lemma 1 of proofs/nunatak-forms-steps.md, with no loss. It is taken as given here, and no claim proves it for this form. The number
`T` in the widths is the number of signers whose values the ranges must hold, and no claim ties it to the parties. A message is signed once an
attempt on it is settled, also if nothing is released.

**Cost.** `around` and `anyKey` run the adversary once, and `anyKey` draws `K` keys. An act takes time quadratic in the length of its request, for
few slots, crews with short names and a cheap map `signers`. Time is not counted. On rung 2 the factor `3 Q K` is a loss.

The game leaves out tests that only hold the adversary back.

* Helpers are left out. A batch goes on once its honest signers have joined.
* A join does not compare the `g` of a carried nonce, a pass does not compare `g*` or `D*`, and the signers test with the true `D`.
* Each message that is handed to Top counts as approved.
* A signer makes the four tests and the further test at its last step, where proofs/nunatak-plain-cores.md (section 3) closes earlier. On *false* the act is refused, and
  nothing closes or drops unless the adversary asks.
* A second or early message is refused and closes nothing, where (I4) closes the attempt.
* To join on an item that is bound to an attempt, the adversary first has the signer close that attempt.
* The coordinator's last step is the adversary's own.

Some moves of `F_exact` (proofs/nunatak-plain-cores.md, section 1), and of the steps and rules that it keeps from proofs/cores.md, section 1, have no call here.
A request names a crew, new items by their index and a carried block in its own slot, and a reply
holds one value for each place. `D°` shows once the items of the attempt are drawn, and not in a batch that is spoiled
(`Plain.Statement.Online`). Each key has a book of its own, which builds in the test on `kid`. -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly

variable (p : Profile) (Γ : Parties)
/-- The memory of the honest signers, and the record of the functionality. -/
structure Book where
  /-- A batch is named by its place in this list. This stands for the label with its fresh salts. -/
  requests : List (Request p Γ) := []
  status : Γ.Party → ℕ → Status := fun _ _ => .idle
  kept : Γ.Party → Item p → Option Kept := fun _ _ => none
  /-- `none` for an attempt that is closed, or not yet ready. -/
  phase : Γ.Party → Name → Option (Phase × Told) := fun _ _ => none
  /-- Items that were drawn, items that a spoil showed, and spoiled batches. -/
  (made shown : Set (Item p) := ∅) (spoiled : Set ℕ := ∅)
  /-- `D°` of an attempt, and what stands for a nonce once `g` has shown. -/
  (entered : Name → Option (Vec 6 Fq) := fun _ => none) (arcs : Name → Option (Arc p) := fun _ => none)
  /-- The named values with `D`. The signers' tests read `D` alone. -/
  rounds : Name → Option (Scene p) := fun _ => none
  tops : Name → Γ.Party → Option Bytes := fun _ _ => none
  opens : Name → ℕ → Γ.Party → Option Told := fun _ _ _ => none
  sent : Name → Set Γ.Party := fun _ => ∅
  /-- The true values `(w₁, ψ', ψ)` as far as they have shown. -/
  truth : Name → View := 0
  signed : List Bytes := []
  tries : ℕ := 0

/-- The acts in batch `n`. An index names an attempt of this batch. `hear`, `tell` and `finish` hand a signer the coordinator's replies,
true or false. -/
inductive Act
  | join (j : Γ.Party) | pass (j : Γ.Party) | fail (j : Γ.Party)
  | nonce (i : ℕ) (first late : p.Named) (U : Vec 5 ℤ) | early (i : ℕ) (first : p.Named) | arc (i : ℕ) (late : p.Named) (U : Vec 5 ℤ)
  | block (i : ℕ) (b : p.Slot) (v : p.Named) | enter (i : ℕ) | round (i : ℕ) (ν : Known p)
  | spoil | showNonce (m : Name) | showBlock (b : Block p) | showAttempt (i : ℕ)
  | top (i : ℕ) (j : Γ.Party) (msg : Bytes) | hear (i : ℕ) (j : Γ.Party) (w : High)
  | openBlock (i : ℕ) (j : Γ.Party) (b : p.Slot) | tell (i : ℕ) (j : Γ.Party) (ψ' : Vec 6 Fq)
  | openNonce (i : ℕ) (j : Γ.Party) | finish (i : ℕ) (j : Γ.Party) (ψ : Vec 5 Fq) | close (i : ℕ) (j : Γ.Party)
variable {p Γ} in
/-- What an act shows. Steps after the message show a value once all honest signers have called on one view. -/
abbrev Act.Shows : Act p Γ → Type
  | nonce .. | arc .. => Vec 5 (ZMod 8) | enter .. => Vec 6 Fq | showNonce _ => Nonce p | showBlock _ => Core p
  | showAttempt _ => Draw p | top .. => Option High | openBlock .. => Option (Vec 6 Fq) | openNonce .. => Option (Vec 5 Fq)
  | finish .. => Option (Vec 5 ℤ) | _ => Unit
/-- The calls of the adversary. -/
inductive Call
  | propose (r : Request p Γ) | act (n : ℕ) (x : Act p Γ) | drop (j : Γ.Party) (y : Item p) | restart (j : Γ.Party)
variable {p Γ} in
/-- A refused act gets `none`. -/
abbrev Call.Reply : Call p Γ → Type | act _ x => Option x.Shows | _ => Unit

variable {p Γ}
def vault (x : Ask p) : Prog (Ask p) Ask.Reply x.Reply := call x
namespace Book
variable (w : Widths) (H : Bytes → Out) (Q : ℕ) (B : Book p Γ)
/-- Signer `j` holds the item as free, under the crew `c`. -/
def Free (j : Γ.Party) (c : Γ.Crew) (y : Item p) : Prop := B.kept j y = some .free ∧ B.requests[y.batch]?.map (·.crew) = some c
/-- Sets the state of the items that meet `P`. -/
def mark (j : Γ.Party) (P : Item p → Prop) (k : Kept) : Book p Γ :=
  { B with kept := update B.kept j fun y => if P y then some k else B.kept j y }
def setStatus (j : Γ.Party) (n : ℕ) (s : Status) : Book p Γ := { B with status := update B.status j (update (B.status j) n s) }
def setPhase (j : Γ.Party) (a : Name) (s : Option (Phase × Told)) : Book p Γ :=
  { B with phase := update B.phase j (update (B.phase j) a s) }
/-- Closes an attempt, and frees the items that are still bound to it. -/
def close (j : Γ.Party) (a : Name) : Book p Γ := (B.mark j (B.kept j · = some (.bound a)) .free).setPhase j a none
/-- *Pass* at `j`. An attempt is whole if its carried items are still locked to this batch. Its items are then bound and it is ready.
Other new items, and other items that are still locked to this batch, are free. -/
def pass (n : ℕ) (r : Request p Γ) (j : Γ.Party) : Book p Γ :=
  let Held (y : Item p) := r.New n y ∨ B.kept j y = some (.locked n)
  let Whole (i : ℕ) := i < r.size ∧ ∀ y, r.Names n i y → Held y
  { B.setStatus j n .passed with
    kept := update B.kept j fun y => if h : ∃ i, Whole i ∧ r.Names n i y then some (.bound (n, h.choose))
      else if Held y then some .free else B.kept j y
    phase := update B.phase j fun a => if a.1 = n ∧ Whole a.2 then some (.ready, { msg := [] }) else B.phase j a }
/-- Signer `j` marks the item spent and calls step 7 for stage `s` on its view. -/
def calls (j : Γ.Party) (a : Name) (s : ℕ) (v : Told) (y : Item p) : Book p Γ :=
  { (B.mark j (· = y) .spent).setPhase j a (some (.after s, v)) with
    opens := update B.opens a (update (B.opens a) s (update (B.opens a s) j (some v))) }

/-- One act in batch `n`, which has the request `r`, under the public key `k`. -/
def act (k : Public) (n : ℕ) (r : Request p Γ) (x : Act p Γ) : Prog (Ask p) Ask.Reply (Option x.Shows × Book p Γ) :=
  let S := Γ.honest r.crew
  let On := ∀ j ∈ S, B.status j n ≠ .idle
  let Apart (y : Item p) := (r.New n y ∨ r.Carries y) ∧ y ∈ B.made ∧ y ∉ B.shown ∧ ∀ i, r.Names n i y → B.entered (n, i) = none
  let when {β : Type} (P : Prop) (f : Prog (Ask p) Ask.Reply (Option β × Book p Γ)) := if P then f else pure (none, B)
  let just {β : Type} (b : β) (B' : Book p Γ) : Prog (Ask p) Ask.Reply (Option β × Book p Γ) := pure (some b, B')
  let ask {β : Type} (y : Ask p) (f : y.Shows → β × Book p Γ) : Prog (Ask p) Ask.Reply (Option β × Book p Γ) :=
    (·.elim (none, B) fun o => (some (f o).1, (f o).2)) <$> vault y
  match x with
  -- (I2): each item is named once, and each carried one is free under this crew.
  | .join j => when (j ∈ S ∧ B.status j n = .idle ∧ (∀ i i' y, r.Names n i y → r.Names n i' y → i = i') ∧
      ∀ y, r.Carries y → B.Free j r.crew y) (just () ((B.mark j r.Carries (.locked n)).setStatus j n .joined))
  | .fail j => when (B.status j n = .joined) (just () ((B.mark j (B.kept j · = some (.locked n)) .dropped).setStatus j n .failed))
  | .pass j => when (B.status j n = .joined ∧ On ∧ n ∉ B.spoiled ∧ (∀ y, r.New n y → y ∈ B.made) ∧ ∀ i < r.size, B.rounds (n, i) ≠ none)
      (just () (B.pass n r j))
  | .nonce i v v' U => when (On ∧ r.New n (.nonce (n, i)) ∧ .nonce (n, i) ∉ B.made ∧ w.Others 7 U) (ask (.nonce (n, i) v v' U) fun g =>
      (g, { B with made := insert (.nonce (n, i)) B.made, arcs := update B.arcs (n, i) (some ⟨v', U, g⟩) }))
  | .early i v => when (On ∧ r.New n (.nonce (n, i)) ∧ .nonce (n, i) ∉ B.made)
      (ask (.early (n, i) v) (·, { B with made := insert (.nonce (n, i)) B.made, arcs := update B.arcs (n, i) none }))
  | .arc i v U => let m := (r.plan n i).nonce
    when (B.entered (n, i) ≠ none ∧ .nonce m ∉ B.shown ∧ B.arcs m = none ∧ w.Others 7 U)
      (ask (.arc m v U) fun g => (g, { B with arcs := update B.arcs m (some ⟨v, U, g⟩) }))
  | .block i b v => when (On ∧ r.New n (.block ((n, i), b)) ∧ .block ((n, i), b) ∉ B.made)
      (ask (.block ((n, i), b) v) (·, { B with made := insert (.block ((n, i), b)) B.made }))
  | .enter i => when (On ∧ n ∉ B.spoiled ∧ i < r.size ∧ B.entered (n, i) = none ∧ B.tries < Q ∧ ∀ y, r.Names n i y → y ∈ B.made)
      (ask (.enter (n, i) (r.plan n i)) fun own =>
        (own, { B with entered := update B.entered (n, i) (some own), tries := B.tries + 1 }))
  | .round i ν => match B.entered (n, i), B.arcs (r.plan n i).nonce with
    | some own, some a => when (B.rounds (n, i) = none ∧ ν.Valid w)
      (just () { B with rounds := update B.rounds (n, i) (some ⟨default, a, default, ν, own + shift w k.1.2 a ν⟩) })
    | _, _ => pure (none, B)
  | .spoil => when (On ∧ ∀ j, B.status j n ≠ .passed) (just () { B with spoiled := insert n B.spoiled })
  | .showNonce m => when (n ∈ B.spoiled ∧ Apart (.nonce m)) (ask (.showNonce m) (·, { B with shown := insert (.nonce m) B.shown }))
  | .showBlock b => when (n ∈ B.spoiled ∧ Apart (.block b)) (ask (.showBlock b) (·, { B with shown := insert (.block b) B.shown }))
  | .showAttempt i => when (n ∈ B.spoiled ∧ B.entered (n, i) ≠ none ∧ ∀ y, r.Names n i y → y ∉ B.shown)
      (ask (.spoil (n, i)) (·, { B with shown := B.shown ∪ {y | r.Names n i y} }))
  -- Step 1. The call of the last honest signer on one message settles the attempt.
  | .top i j msg => match B.phase j (n, i), B.rounds (n, i) with
    | some (.ready, _), some κ =>
      let tops := update (B.tops (n, i)) j (some msg)
      let B := { B.setPhase j (n, i) (some (.topped, { msg })) with tops := update B.tops (n, i) tops }
      if ∀ l ∈ S, tops l = some msg then ask (.settle (n, i) msg κ.known) fun o =>
        (some o.1, { B with truth := update B.truth (n, i) (o.1, 0, 0), signed := msg :: B.signed })
      else just none B
    | _, _ => pure (none, B)
  | .hear i j w₁ => match B.phase j (n, i) with
    | some (.topped, v) =>
      just () (B.setPhase j (n, i) (some (.before 0, { v with top := w₁, chal := Wrapped.chal H (muOf H k.pk v.msg) w₁ })))
    | _ => pure (none, B)
  -- Step 2, with (I3).
  | .openBlock i j b => match B.phase j (n, i) with
    | some (.before s, v) => let y := Item.block ((r.plan n i).block b)
      when (s = b ∧ B.kept j y = some (.bound (n, i))) <|
        let B := B.calls j (n, i) s v y; let t := B.truth (n, i)
        if ∀ l ∈ S, B.opens (n, i) s l = some v then ask (.low (n, i) b v.chal) fun ψ' =>
          (some ψ', { B with truth := update B.truth (n, i) (t.1, t.2.1 + ψ', t.2.2) })
        else just none B
    | _ => pure (none, B)
  | .tell i j ψ' => match B.phase j (n, i) with
    | some (.after s, v) => when (s < p.slots) <| just () <|
      B.setPhase j (n, i) (some (.before (s + 1), { v with low := fun l => if p.slot l = s then ψ' l else v.low l }))
    | _ => pure (none, B)
  -- Step 3.
  | .openNonce i j => match B.phase j (n, i) with
    | some (.before s, v) => let y := Item.nonce (r.plan n i).nonce
      when (s = p.slots ∧ B.kept j y = some (.bound (n, i))) <|
        let B := B.calls j (n, i) s v y; let t := B.truth (n, i)
        if ∀ l ∈ S, B.opens (n, i) s l = some v then ask (.resp (n, i) v.chal) fun ψ =>
          (some ψ, { B with truth := update B.truth (n, i) (t.1, t.2.1, ψ) })
        else just none B
    | _ => pure (none, B)
  -- Step 4 on *true*, which needs one view and true values. On *false* the adversary calls `close`.
  | .finish i j ψ => match B.phase j (n, i), B.rounds (n, i) with
    | some (.after s, v), some κ => when (s = p.slots ∧ (∀ l ∈ S, B.opens (n, i) s l = some v) ∧ (v.top, v.low, ψ) = B.truth (n, i)) <|
      if κ.Test w k.2 v.chal (v.top, v.low, ψ) then
        let B := { B.close j (n, i) with sent := update B.sent (n, i) (insert j (B.sent (n, i))) }
        if ∀ l ∈ S, l ∈ B.sent (n, i) then ask (.release (n, i)) (·, B) else just none B
      else just none (B.close j (n, i))
    | _, _ => pure (none, B)
  | .close i j => just () (B.close j (n, i))

/-- One call of the adversary. -/
def step (k : Public) : (x : Call p Γ) → Book p Γ → Prog (Ask p) Ask.Reply (x.Reply × Book p Γ)
  | .propose r, B => pure ((), { B with requests := B.requests ++ [r] })
  | .act n x, B => match B.requests[n]? with
    | some r => B.act w H Q k n r x
    | none => pure (none, B)
  -- (I1): a drop closes the attempt to which the item is bound.
  | .drop j y, B => pure ((), match B.kept j y with
    | some (.bound a) => (B.close j a).mark j (· = y) .dropped
    | some _ => B.mark j (· = y) .dropped
    | none => B)
  -- (I5): a restart drops all items and attempts, and fails the batches that are under way.
  | .restart j, B => pure ((), { B with
      kept := update B.kept j fun _ => none, phase := update B.phase j fun _ => none
      status := update B.status j fun n => if B.status j n = .joined then .failed else B.status j n })
end Book

/-! ## The game -/
variable (p Γ) in
/-- The adversary is given `ρ`, `A` and `t`, and calls the signers. -/
abbrev Network := Public → Prog (Call p Γ) Call.Reply (Bytes × Sig)
variable (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ)
/-- The adversary with the honest signers around it, as an adversary of the game under the rules. -/
def around (A : Network p Γ) : Adversary p := fun k => Prod.fst <$> (A k).serve (Book.step w H Q k) {}
/-- The functionality with no rule. Its last step shows `8 m + u` with no test. -/
def keeper (key : Key) : (x : Ask p) → Seen p × Vault p → PMF (x.Reply × Seen p × Vault p)
  | .release a, s => pure (some (some (s.1.draw s.2 a).release), s)
  | x, s => (fun r => (some r.1, s.1.note x r.1, r.2)) <$> answer w H key (fun _ => trueEntry w key.1.2) x s.1 s.2
variable (p Γ) in
/-- The book, the record and the secrets of one key. -/
abbrev KeyState := Book p Γ × Seen p × Vault p
/-- One call under one key. -/
def whole {Q' : Type} {R' : Q' → Type} (key : Key) (x : Call p Γ) (s : KeyState p Γ) : Prog Q' R' (x.Reply × KeyState p Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step w H Q key.pub x s.1).serve (fun y t => sample (keeper w H key y t)) s.2
/-- A key from an ideal key generation. -/
def newKey : PMF Key := do let rho ← unif Rho; pure ((rho, expandA rho), ← Stock.key)
/-- The game of section 4 for one key, in which `D°` shows for at most `Q` attempts. -/
def signing (A : Network p Γ) : (World.plain H expandA).Prog Prop := do
  let key ← sample (newKey expandA)
  let ((msg, σ), s) ← (A key.pub).serve (whole w H Q key) ({}, {}, {})
  pure ((← accepts (World.plain H expandA).hash 55 key.pub.pk msg σ) ∧ msg ∉ s.1.signed)

/-! ## Many keys -/
variable (p Γ) in
/-- The adversary is given `K` public keys. It names one of them in each call, and the key of its forgery. -/
abbrev AnyNetwork (K : ℕ) := (Fin K → Public) → Prog (Fin K × Call p Γ) (fun x => x.2.Reply) (Fin K × Bytes × Sig)
variable {K : ℕ}
/-- The game with `K` runs of key generation under one profile and one corrupt set. A run that the adversary stops is one of them. -/
def signingMany (A : AnyNetwork p Γ K) : (World.plain H expandA).Prog Prop := do
  let key ← sample (each K fun _ => newKey expandA)
  let ((k, msg, σ), st) ← (A fun k => (key k).pub).serve (σ := Fin K → KeyState p Γ)
    (fun x st => (fun r => (r.1, update st x.1 r.2)) <$> whole w H Q (key x.1) x.2 (st x.1)) fun _ => ({}, {}, {})
  pure ((← accepts (World.plain H expandA).hash 55 (key k).pub.pk msg σ) ∧ msg ∉ (st k).1.signed)
/-- The adversary against one key. It guesses a place for this key, and runs the other keys itself. -/
def anyKey [NeZero K] (A : AnyNetwork p Γ K) : Network p Γ := fun pub => do
  let k ← sample (unif (Fin K)); let key ← sample (each K fun _ => newKey expandA)
  (·.1.2) <$> (A (update (fun j => (key j).pub) k pub)).serve (σ := Fin K → KeyState p Γ) (fun x st =>
    if x.1 = k then (·, st) <$> call x.2 else (fun r => (r.1, update st x.1 r.2)) <$> whole w H Q (key x.1) x.2 (st x.1))
    fun _ => ({}, {}, {})

/-! ## The claims -/
/-- **One reader** (Lemma 1 on cores, and the first paragraph of the proof of Theorem 1). The adversary with the signers around it wins the game
under the rules as often. -/
def OneReader : Prop := ∀ (p : Profile) (Γ : Parties) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) (A : Network p Γ),
  Γ.Ok → let W := World.plain H expandA
  W.Pr (signing w H expandA Q A) = W.Pr (game w H expandA Q (around w H Q A))
/-- **Theorem 1,** for `K = n_key` keys, under each function in place of the hash and of ExpandA. The forger and the solvers are those of
`bound`, around the adversary against one key. -/
def SignersUnforgeable : Prop := ∀ (p : Profile) (Γ : Parties) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q L K : ℕ) [NeZero K]
  (A : AnyNetwork p Γ K), Ok p w → Γ.Ok → 6 ≤ L → (World.plain H expandA).Pr (signingMany w H expandA Q A) ≤
    K * bound w H expandA Q (around w H Q (anyKey w H expandA Q A)) L
end NunatakCores.Plain
