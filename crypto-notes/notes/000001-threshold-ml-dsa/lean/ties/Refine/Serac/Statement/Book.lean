import Refine.Serac.Statement.Party
import Refine.Serac.Statement.Terms
import Fips204.Statement.Model
/-! # The steps of a signer in the book of the model

The book of MoulinCores holds the memory of the honest signers, and OneReader and Unforgeable speak of its code. Here a holder's
memory is read in the book at this holder j. Join, Pass, Fail, drops and the entries of signing are matched by written lists of calls that
the book accepts, and that keep the reading. Each message after the message is matched by the act top, open or release on the same view, and
Answer by a release on record. The book may hold more than memory does, so a dropped item needs no call unless it closes an attempt. Rounds
of batches, inputs, deposits, the desk of the second kind and what j holds as a helper are not matched. The hash is SHAKE256, and the replies of the vault are arbitrary. No game and no bound is claimed. -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open _root_.MoulinCores.Wire.First (Desk)
open Refine.NunatakCores (block atCore Ident Stand)
open serac.party (Party Approval)
open Common (Bytes)
open Fips204 (real toVec)

/-- The numbers of batches by their last digests, the crews by their signers, and the pool that each batch of nonces names. -/
structure Naming (π : MoulinCores.Profile) where (batch : Bytes → ℕ) (crew : ℕ → π.Crew) (pool : ℕ → ℕ)
variable {π : MoulinCores.Profile} (η : Naming π) (sh : key.Share) (j : π.Party) (C : Finset π.Party) (N : Counts)
/-- π has the stages and windows of the key, j is its holder and is honest, and no two digests have one number. -/
structure Fits : Prop where
  share : FitShare sh
  holder : j.val = sh.me.val ∧ j ∉ C
  batch : Function.Injective η.batch
  crew : ∀ S, Chosen sh.group.profile S → ∀ l, l ∈ π.signers (η.crew S) ↔ S.testBit l.val
  last : π.last + 1 = stages sh.group.profile ∧ ∀ b, π.stage b ≤ π.last
  stage : ∀ l, π.stage (π.slot l) = l.val / block sh.group.profile.cores
  window : ∀ l, ((π.below l : ℤ), (π.above l : ℤ)) = (atCore sh.group.profile.cores l.val).block

/-! ## Runs of the book -/
/-- P holds at each end of the code, under SHAKE256 and all replies of the vault. -/
def Always {α : Type} (P : α → Prop) : Code π α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Always P (k b)
  | .ask (.inl x) k => Always P (k (real.out x))
  | .ask (.inr _) k => ∀ r, Always P (k r)
def Accepted : (x : Call π) → x.Reply → Prop | .act .., r => r.isSome | _, _ => True
/-- The book accepts these calls in turn, and P holds after them. -/
def Takes : List (Call π) → Book π → (Book π → Prop) → Prop
  | [], B, P => P B
  | x :: l, B, P => Always (fun r => Accepted x r.1 ∧ Takes l r.2 P) (Book.step C N x B)

/-! ## Names, requests and views -/
/-- The name of an attempt, nonce or kit, and of the attempt for which a block was made. -/
def nameOf (x : Ident) : Name := (η.batch x.1, x.2)
def birth (x : Ident) : Name := (η.batch x.1, x.2 / stages sh.group.profile)
/-- An item of a stage stands for all blocks of this stage. -/
def Stands (h : Kept) (y : Item π) : Prop := match h.item with
  | .Block x => ∃ b, π.stage b = x.stage.val ∧ y = .block (birth η sh h.id, b)
  | .Nonce .. => y = .nonce (nameOf η h.id)
def request (o : order.Order) : Request π where
  program := match o.task with | .Attempts .. => .attempts | .Nonces .. => .nonces | .Kits _ => .kits
  crew := η.crew o.signers.val
  size := countOf o.task
  nonce i := nameOf η (((named o)[i]!)[0]!.getD default)
  carried i b := ((named o)[i]!)[1 + π.stage b]!.map (birth η sh)
/-- The stages whose replies were taken, the phase of an attempt before its release, and its view under the formatted message M. -/
def told (x : Flying) : ℕ := min (stages sh.group.profile) (if x.waits then x.sent - 1 else x.sent)
def phase (x : Flying) : Phase :=
  if x.waits then (if x.sent = 0 then .topped else .after (x.sent - 1))
  else if x.sent < stages sh.group.profile then .before x.sent else .releasing
def view (M : Bytes) (x : Flying) : MoulinCores.View where
  msg := M
  top l := (toVec x.view.w1 l : ℤ)
  chal := chal x.view.c
  low l := if l.val / block sh.group.profile.cores < told sh x then (lowPart sh.group.profile x.view l.val : ℕ) else 0
  kit := x.kit.elim 0 fun κ => nameOf η κ.1
  mask := (x.view.d : ℕ)
/-- h and μ are the digest and the representative of M. -/
def Approves (M h μ : Bytes) : Prop := h = digest "serac/message" M ∧ μ = real.h (bytes sh.group.tr.val ++ M) 64

/-! ## The reading -/
section
variable {φ : Type} (ρ : φ → Flying) (m : Memory φ) (w : Option (ℕ × order.Order)) (B : Book π)
/-- j has passed the batch with the last digest g, which ran this program for the signers S. -/
def Born (g : Bytes) (a : Program) (S : ℕ) : Prop :=
  B.status j (η.batch g) = .passed ∧ ∃ r ∈ B.requests[η.batch g]?, r.program = a ∧ r.crew = η.crew S
/-- x names a nonce (part 0) or the blocks of a stage. -/
def Named (x : Ident) (part S : ℕ) : Prop :=
  if part = 0 then Born η j B x.1 .nonces S else Born η j B x.1 .attempts S ∧ x.2 % stages sh.group.profile + 1 = part
/-- The state of an item. After Open the book has closed the attempt, while the signer still owes Answer. -/
def hold : Stand → Hold
  | .free => .free
  | .locked => .locked (w.elim 0 (·.1))
  | .bound x => if ∃ a ∈ m.attempts, a.key = x ∧ ∃ f ∈ a.flight, stages sh.group.profile < (ρ f).sent then .free else .bound (nameOf η x)
def Flies (a : Name) (x : Flying) : Prop :=
  x.sent < lastStep sh.group.profile ∧ x.view.low.length = 1536 ∧ ∃ M, Approves sh M x.message x.view.mu ∧
    if stages sh.group.profile < x.sent then B.releases a j = some (view η sh M x) else B.phase j a = some (phase sh x, view η sh M x)
structure Open (a : Opened φ) : Prop where
  born : Born η j B a.key.1 .attempts a.signers
  names : a.names.length = 1 + stages sh.group.profile ∧ ∀ part, ∀ x ∈ a.names[part]?, Named η sh j B x part a.signers
  request : ∀ r ∈ B.requests[η.batch a.key.1]?, r.nonce a.key.2 = nameOf η a.names[0]! ∧
    ∀ b, r.blockAt (η.batch a.key.1) a.key.2 b = (birth η sh a.names[1 + π.stage b]!, b)
  phase : match a.flight with
    | none => B.phase j (nameOf η a.key) = some (.ready, { msg := [] })
    | some f => Flies η sh j B (nameOf η a.key) (ρ f)
/-- In the first kind, the batch n of nonces names a pool. -/
def Pooled (n : ℕ) (pool : Option (Array U8 64#usize)) : Prop :=
  sh.group.profile.kind = .First → ∃ g ∈ pool, η.pool n = η.batch (bytes g.val)
/-- j has joined batch n on the order o as a signer, and all named items are locked. -/
structure Working (n : ℕ) (o : order.Order) : Prop where
  joined : B.requests[n]? = some (request η sh o) ∧ B.status j n = .joined
  locked : ∀ y, (request η sh o).Carries y → B.held j y = some (.locked n)
  named : ∀ x ∈ owed (named o) o.signers.val j.val, Named η sh j B x.1 x.2 o.signers.val ∧ ∀ h ∈ m.items, h.id = x.1 → h.state = .locked
  pool : ∀ c pool, o.task = .Nonces c pool → Pooled η sh n pool
/-- The book holds at j all that the memory m holds, with the batch in work w and its number. -/
structure InBook : Prop where
  key : B.keyed ∧ ∃ k ∈ B.key, k.pk.encode = bytes sh.group.pk.val
  apart : m.Apart
  bound : ∀ h ∈ m.items, ∀ x, h.state = .bound x → x ∈ m.keys ∧ (signersOf h.item).testBit j.val
  locked : ∀ h ∈ m.items, h.state = .locked → ∃ x ∈ w, h.id ∈ carried x.2 ∧ signersOf h.item = x.2.signers.val
  items : ∀ h ∈ m.items, (signersOf h.item).testBit j.val → Named η sh j B h.id (partOf h.item) (signersOf h.item) ∧
    (∀ y, Stands η sh h y → B.held j y = some (hold η sh ρ m w h.state)) ∧ ∀ y pool, h.item = .Nonce y pool → Pooled η sh (η.batch h.id.1) pool
  kits : ∀ x ∈ m.kits, Born η j B x.1.1 .kits x.2.signers.val ∧ B.held j (.kit (nameOf η x.1)) = some .free
  pools : ∀ x ∈ m.pools, x.2.1.testBit j.val → Born η j B x.1 .kits x.2.1
  attempts : ∀ a ∈ m.attempts, Open η sh j ρ B a
  work : ∀ x ∈ w, Ordered sh.group.profile x.2 ∧ Chosen sh.group.profile x.2.signers.val ∧
    (x.2.signers.val.testBit j.val → Working η sh j m B x.1 x.2)
end

/-! ## The lists of calls -/
/-- Close, for each attempt of m that m' lacks. -/
def closes {φ : Type} (m m' : Memory φ) : List (Call π) :=
  (m.keys.filter (· ∉ m'.keys)).map fun x => .act (η.batch x.1) (.close x.2 j)
/-- A call in the batch in work, if j is one of its signers. -/
def asSigner (o : order.Order) (l : List (Call π)) : List (Call π) := if o.signers.val.testBit j.val then l else []
open Signing in
/-- The calls for the entry b with the outcome o. -/
def entryCalls (M : Bytes) (σ : State) (b : Bytes) (o : Outcome) : List (Call π) :=
  if o.2.failed then [.restart j] else
  match o.1, (σ.mem.attempt ((b.drop 1).take 8) (b.getD 9 0).val).bind (σ.mem.attempts[·]?) with
  | .ok _, some a =>
    let act := Call.act (η.batch a.key.1)
    match (b.getD 0 0).val, a.flight, (o.2.mem.attempts.find? (·.key = a.key)).bind (·.flight) with
    | 0, _, _ => [act (.top a.key.2 j M)]
    | 1, some x, some x' => let v := view η sh M x'
      if x.sent = 0 then [act (.hear a.key.2 j v.top)] else if x.sent ≤ stages sh.group.profile then [act (.tell a.key.2 j v.low v.mask)] else []
    | 2, some x, x' =>
      if x.sent < stages sh.group.profile then [act (.open a.key.2 j (x'.elim 0 fun y => (view η sh M y).kit))]
      else if x.sent = stages sh.group.profile then [act (.release a.key.2 j)] else closes η j σ.mem o.2.mem
    | _, _, _ => closes η j σ.mem o.2.mem
  | _, _ => closes η j σ.mem o.2.mem
open Signing in
/-- The calls for a list of entries. -/
def allCalls (P : Party) (A : Approval) (secrets : ℕ → Bytes → ℕ → Secrets) (M : Bytes) : ℕ → State → Bytes → List (Call π)
  | _, _, [] => []
  | 0, σ, _ => closes η j σ.mem σ.mem.closeFlights
  | n + 1, σ, b => match entry P A secrets σ b with
    | some (.ok x, σ') => entryCalls η sh j M σ b (.ok x, σ') ++ allCalls P A secrets M n σ' (b.drop (10 + x.1))
    | some (.error e, σ') => entryCalls η sh j M σ b (.error e, σ') ++ closes η j σ'.mem σ'.mem.closeFlights
    | none => []

/-- What the functionality has done before a pass of batch n: all honest signers have joined, the batch is not spoiled, the new items are
drawn, the attempts are rounded, and the points of nonces are named. The engine answers for these. -/
def Due (B : Book π) (n : ℕ) (r : Request π) (points : ℕ → Split π) : Prop :=
  let H := π.signers r.crew \ C
  (∀ l ∈ H, B.status l n ≠ .idle) ∧ n ∉ B.spoiled ∧ (∀ y, r.New n y → y ∈ B.made) ∧
  (r.program = .attempts → ∀ i < r.size, (n, i) ∈ B.rounded) ∧ (r.program = .nonces → ∀ i < r.size, ∑ l ∈ H, (points i).unit l = 1)
/-- The last digest g is new to memory, and has the number n at a signer. -/
def New {φ : Type} (m : Memory φ) (g : Bytes) (n : ℕ) (o : order.Order) : Prop :=
  g.length = 64 ∧ (∀ x ∈ m.names ++ m.keys ++ m.kits.map (·.1), x.1 ≠ g) ∧ (∀ x ∈ m.pools, x.1 ≠ g) ∧
  (o.signers.val.testBit j.val → η.batch g = n)
/-- The call makes j act, other than by the act enter, which changes nothing that InBook reads. -/
def Moves : Call π → Prop
  | .act _ (.join l) | .act _ (.pass l _) | .act _ (.fail l) | .act _ (.top _ l _) | .act _ (.hear _ l _) | .act _ (.open _ l _)
  | .act _ (.tell _ l ..) | .act _ (.release _ l) | .act _ (.close _ l) | .drop l _ | .restart l => l = j
  | _ => False

/-! ## Claims -/
/-- **The profiles and views are those of Terms.** Each profile there fits under each numbering, with its crews. Once all stages are told, the
view holds what the signer was shown, with the public parts of J'. -/
def Joined : Prop := ∀ π sh, let p := sh.group.profile
  (∀ (j : π.Party) C ν pool S, FitShare sh → Terms.Models p π → Chosen p S → j.val = sh.me.val → j ∉ C → Function.Injective ν →
    ∃ crew, Fits ⟨ν, crew, pool⟩ sh j C ∧ ∀ S, Chosen p S → Terms.Crew p (crew S) S) ∧
  ∀ (η : Naming π) M x, Row p → told sh x = stages p → x.view.d < wideP → x.view.w1 = (afterTop p x.view x.view.top).w1 →
    Terms.Views x.view (fun i => (x.view.difference[i.val]! / 2 ^ (kept p - 4) : ℕ))
      (fun i => (16 * ((q - 1) / 2 ^ kept p) * x.view.difference[i.val]! : ℕ)) (view η sh M x)

/-- **The start, the other parties and the two readings of flights.** -/
def Keeps : Prop := ∀ π (η : Naming π) sh j C N (B : Book π),
  (∀ φ (ρ : φ → Flying), (B.keyed → (∃ k ∈ B.key, k.pk.encode = bytes sh.group.pk.val) → InBook η sh j ρ {} none B) ∧
    ∀ m w x, InBook η sh j ρ m w B → ¬ Moves j x → Always (fun r => InBook η sh j ρ m w r.2) (Book.step C N x B)) ∧
  ∀ p w, InBook η sh j flying (memory id p) w B ↔ InBook η sh j id (memory flying p) w B

/-- **Withdraw, the drops before a salt, Fail and Discard.** -/
def Drops : Prop := ∀ π (η : Naming π) sh j C N (B : Book π) φ (ρ : φ → Flying) m w, Fits η sh j C → InBook η sh j ρ m w B →
  Takes C N (closes η j m m.closeFlights) B (InBook η sh j ρ m.closeFlights w) ∧
  (∀ x, Takes C N (closes η j m (m.dropNamed x)) B (InBook η sh j ρ (m.dropNamed x) w)) ∧
  (∀ x ∈ w, Takes C N (asSigner j x.2 [.act x.1 (.fail j)]) B (InBook η sh j ρ m.fail none)) ∧
  Takes C N [.restart j] B (InBook η sh j ρ {} none)

/-- **Join.** The book has the request under a number at which j is idle. In the first kind the desk admits the call. -/
def Joins : Prop := ∀ π (η : Naming π) (P : Party) j C N (B : Book π) b s q o places n, let m := memory id P.pool
  Fits η P.share j C → InBook η P.share j flying m none B → admitted P b = .ok (s, q, o, places) →
  (o.signers.val.testBit j.val → B.requests[n]? = some (request η P.share o) ∧ B.status j n = .idle ∧
    ∀ c pool, o.task = .Nonces c pool → Pooled η P.share n pool) →
  Takes C N (closes η j m (m.lock places) ++ asSigner j o [.act n (.join j)]) B (InBook η P.share j flying (m.lock places) (some (n, o))) ∧
  ∀ R (W : Desk (p := π) R), W.book = B → W.pool = η.pool → P.share.group.profile.kind = .First → o.signers.val.testBit j.val →
    W.Admits N (.act n (.join j))

/-- **Pass.** The model has no void attempt, so the book closes the attempts that memory does not open. -/
def Passes : Prop := ∀ π (η : Naming π) (P : Party) j C N (B : Book π) n o points, let m := memory id P.pool
  let pass := Call.act n (.pass j points)
  Fits η P.share j C → InBook η P.share j flying m (some (n, o)) B → (o.signers.val.testBit j.val → Due C B n (request η P.share o) points) →
  (∀ τ all made, o.task = .Attempts τ all → New η j m (bytes made.digest.val) n o → FitMade P.share.group.profile j.val o made →
    let m' := m.pass (named o) o.signers.val made
    Takes C N (asSigner j o (pass :: ((List.range (named o).length).filter fun k => (bytes made.digest.val, k) ∉ m'.keys).map fun k =>
      .act n (.close k j)))
      B (InBook η P.share j flying m' none)) ∧
  (∀ c pool g l y, o.task = .Nonces c pool → New η j m g n o → FitNonces P.share.group.profile j.val o l →
    holdNonces P o.signers.val pool g l = some y → Takes C N (asSigner j o [pass]) B (InBook η P.share j flying y.2 none)) ∧
  ∀ c g l β y, o.task = .Kits c → New η j m g n o → FitKits P.share.group.profile o l β →
    holdKits P o.signers.val g l β = some y → Takes C N (asSigner j o [pass]) B (InBook η P.share j flying y.2 none)

/-- **Signing,** under an approval of M. An entry and a list of entries are matched by their calls. Answer is sent on a view that the book
has released, and closes the attempt. In the first kind the desk admits each call but release, which waits for its own record of Check. -/
def Signs : Prop := ∀ π (η : Naming π) (P : Party) (A : Approval) secrets M j C N (B : Book π) w,
  Fits η P.share j C → Approves P.share M (bytes A.message.val) (bytes A.mu.val) →
  (∀ σ b o, σ.failed = false → InBook η P.share j id σ.mem w B → Signing.entry P A secrets σ b = some o →
    Takes C N (entryCalls η P.share j M σ b o) B (InBook η P.share j id o.2.mem (if o.2.failed then none else w)) ∧
    (∀ R (W : Desk (p := π) R), W.book = B → W.pool = η.pool → P.share.group.profile.kind = .First →
      ∀ x ∈ entryCalls η P.share j M σ b o, (∀ n i, x ≠ .act n (.release i j)) → W.Admits N x) ∧
    ∀ i, ∀ a ∈ σ.mem.attempts[i]?, ∀ x ∈ a.flight, ∀ y σ', stages P.share.group.profile < x.sent →
      Signing.advance P secrets σ i a x b = some (.ok y, σ') →
      (∃ M', B.releases (nameOf η a.key) j = some (view η P.share M' x)) ∧ a.key ∉ σ'.mem.keys) ∧
  ∀ b x σ, InBook η P.share j id (memory flying P.pool) w B → Signing.signs P A secrets b = some (x, σ) →
    let start : Signing.State := ⟨memory flying P.pool, P.used.2.val, false⟩
    Takes C N (if A.key = (P.share.group.kid, P.share.group.tr) then allCalls η P.share j P A secrets M 256 start b
      else closes η j start.mem σ.mem) B (InBook η P.share j id σ.mem (if σ.failed then none else w))

end Refine.Serac.Model
