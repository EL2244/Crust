import Graupel.Adaptive.Statement.Centre
import Graupel.Statement.Release.Layers
/-! # Graupel under adaptive corruption: one ideal signer that keeps the unlock strings

Below the layers that turn the parties' messages into sums, a caller talks to one ideal signer, as in the static
reductions (Reductions.IdealSigner). Oracle calls, requests for blocks and the opening of w follow the static rules and
run the static code. The last round differs, since a signer may be corrupted after it. The signer draws one unlock
string for each honest signer and gives z under the sum of their masks (seal). It shows the string of a signer that is
corrupted later, while one other string stays unshown (string). It gives the centre of the lock at each place, with no
last draw, so that the caller can go on drawing the parties' parts of the noise (lock).

The file also gives the layers that play this signer for the problems on the table, the generator and the lock, and the
layer that puts it on the static simulator. The flag rel chooses the count: the messages on which w was opened (false),
or the messages whose lock opened (true). -/
noncomputable section
namespace Graupel.Falls.Signer
export Graupel.Proof.Sign (Name Fine Open Close Held Tries Code Caps Holder Top Mid Inner Label Fixed Batch Public Given Cover
  Marks Plant Rowed Output raised)
export Graupel.Proof.Two.Sign (Engine holder holders)
export Graupel.Release (Freed)
open Classical Finset Function Common Graupel.Lock Graupel.Adaptive Graupel.Proof
open Common (Layer Nothing)
variable {Q Z β γ ρ σ κ : Type} {R : Q → Type} {V : Z → Type}

/-- The centres at all places of the lock, on the grid 1/(2^bits P) modulo 1. -/
abbrev Centres (C : Caps) := LockPlace → Centre.Fine (2 ^ C.bits)
/-- The calls of the last round: z under the masks of the signers H, the string of one of them, and the lock at the
reported value l', with the strings of the signers H of the set S. -/
inductive Round
  | seal (τ : Name) (H : Finset Party) | string (τ : Name) (j : Party) | lock (τ : Name) (l' : Fin P4) (S H : Finset Party)
/-- The masked z, a string or the centres, and none if the request is refused. -/
abbrev Round.Reply (C : Caps) : Round → Type | .seal .. => Option Fine | string .. => Option Key | lock .. => Option (Centres C)
/-- A caller calls an oracle, asks for blocks, opens w, or makes a call of the last round. -/
inductive Call (Z γ : Type) | ora (z : Z) | more (x : γ) | moment (x : Open) | round (x : Round)
/-- An oracle's answer, or the reply to a request, which is none if the request is refused. -/
abbrev Call.Reply (C : Caps) (V : Z → Type) (ρ : Type) : Call Z γ → Type
  | ora z => V z | more _ => Option ρ | moment _ => Option (Vec 6 Fq × Option (Fin P4)) | round x => x.Reply C
/-- Marks the calls of oracles. -/
def Call.isOra : Call Z γ → Bool | ora _ => true | _ => false
/-- The code of the last round: the oracle of the masks on z, and the centres of the lock for an attempt. -/
structure Last (C : Caps) (R : Q → Type) where
  (hide : Name → Party → Key → Prog Q R Fine) (centres : Name → Held → Fin P4 → Prog Q R (Centres C))
/-- For each attempt, the signers with their strings, the strings shown so far, and whether the lock was given. The
record lists the values μ of the attempts whose lock opened. -/
structure Strings where
  (sealed : Name → Option (Finset Party × (Party → Key))) (shown : Name → Finset Party) (locked : Name → Bool) (record : Freed)
/-- No string is drawn. -/
def Strings.start : Strings := ⟨fun _ => none, fun _ => ∅, fun _ => false, .start⟩
/-- The lock opens: the reported value is v, and the accept bit at its range is true. -/
def Opens (h : Held) (l' : Fin P4) : Prop := h.2.1.delta l' = 0 ∧ h.2.1.rejected l' = 0
/-- The encodings of the strings sd of the signers H, as multiples of 2^-11 on the grid. -/
def encoded (C : Caps) (S H : Finset Party) (sd : Party → Key) : Centres C :=
  fun π => ((∑ j ∈ H, encodeString S j (sd j) π) * (2 ^ (C.bits - 11) * P) : ℕ)
variable (C : Caps) (c : Code R V β γ ρ σ) (e : Last C R) (pk : PK)
/-- The rules of the last round, which read the stage of each attempt. After a pick, seal is answered once, for a set H
that is not empty. A string is shown if another signer of H has an unshown string. The lock is given once, after seal,
for a part of H. Other calls are refused and change nothing. -/
def Last.serve {C : Caps} (e : Last C R) (stage : Name → Stage (Vec 5 Fq)) : (x : Round) → Strings → Prog Q R (x.Reply C × Strings)
  | .seal τ H, s => match stage τ, s.sealed τ with
    | .ready _ _ z, none => if H.Nonempty then do
        let sd ← sample (unif (Party → Key))
        let m ← each 128 fun j => if j ∈ H then e.hide τ j (sd j) else pure 0
        pure (some (raised z + ∑ j, m j), { s with sealed := update s.sealed τ (some (H, sd)) })
      else pure (none, s)
    | _, _ => pure (none, s)
  | .string τ j, s => match s.sealed τ with
    | some (H, sd) => if j ∈ H ∧ ∃ k ∈ H.erase j, k ∉ s.shown τ then
        pure (some (sd j), { s with shown := update s.shown τ (insert j (s.shown τ)) }) else pure (none, s)
    | none => pure (none, s)
  | .lock τ l' S H', s => match stage τ, s.sealed τ with
    | .ready n a z, some (H, sd) => if ¬ s.locked τ ∧ H' ⊆ H then
        (fun Y => (some (Y + encoded C S H' sd), { s with
          locked := update s.locked τ true
          record := if Opens (n, a, z) l' then { s.record with freed := s.record.mu τ :: s.record.freed } else s.record })) <$>
          e.centres τ (n, a, z) l'
      else pure (none, s)
    | _, _ => pure (none, s)
/-- The rules. The first three calls go to the static rules, and an opening notes its μ in the record. -/
def serve : (x : Call Z γ) → (Tries β × σ) × Strings → Prog Q R (x.Reply C V ρ × (Tries β × σ) × Strings)
  | .ora z, s => (fun r => (r.1, r.2, s.2)) <$> c.serve C pk (.ora z) s.1
  | .more x, s => (fun r => (r.1, r.2, s.2)) <$> c.serve C pk (.more x) s.1
  | .moment x, s => (fun r => (r.1, r.2, { s.2 with record := s.2.record.next (Z := Z) (γ := γ) s.1.1 r.2.1 (.use (.moment x)) })) <$>
      c.serve C pk (.use (.moment x)) s.1
  | .round x, s => (fun r => (r.1, s.1, r.2)) <$> e.serve s.1.1.stage x s.2
/-- The caller has forged: verification accepts, and the μ of the message is not on the list that rel chooses. -/
def forges (rel : Bool) (o : Output) (s : (Tries β × σ) × Strings) : Prog Q R Bool :=
  c.forges pk o (if rel then { s.1.1 with mus := s.2.record.freed } else s.1.1, s.1.2)
/-- The state of code that reads data κ fixed at the start, such as the key. -/
abbrev State (κ β σ : Type) := κ × (Tries β × σ) × Strings
/-- The rules for such code. -/
def hosting (code : κ → Code R V β γ ρ σ) (last : κ → Last C R) (key : κ → PK) (x : Call Z γ) (s : State κ β σ) :
    Prog Q R (x.Reply C V ρ × State κ β σ) := (fun r => (r.1, s.1, r.2)) <$> serve C (code s.1) (last s.1) (key s.1) x s.2
variable (E : Engine)
/-- A request for all places of the lock. -/
abbrev whole (l' : Fin P4) : Centre.Request := ⟨l', 64 * 256, le_rfl⟩
/-- The real last round, on the lock secrets D. It reads the five matrices that l' names, and gives the mask plus a real
error at each place. -/
def real (up : (z : Inner) → Prog Q R z.Ans) (D : Fin 5 → LockSecret) : Last C R where
  hide τ j sd := up (.inl (.hide τ j sd))
  centres τ h l' := do
    let a ← each 5 fun j => up (.inr ⟨(τ, h.1), lockTag j l'⟩)
    sample (Centre.masked (Sign.setup C E) (whole l') (Lock.mask a D (h.2.1.delta l') (h.2.1.rejected l')))
/-- The replies with all oracles, once the table is gone, and on fresh blocks. -/
abbrev Reply : Call Top Batch → Type := Call.Reply C (Sign.Top.Ans E) Dig
abbrev MidReply : Call Mid Batch → Type := Call.Reply C Sign.Mid.Ans Dig
abbrev InReply : Call Inner (Fin 8) → Type := Call.Reply C Sign.Inner.Ans Unit
variable (rel : Bool)

/-! ## The layers on the table and on the generator -/
/-- The static layer tabled with these rules: it plays the signer on the table that rows gives, with all oracles as
private ones, and returns whether the caller forged. -/
def tabled (rows : Holder → Prog Q R (Rowed E)) : Layer (Public E) (Reply C E) Output Unit R Bool where
  σ := State (Plant E × Holder × GeneratorSeed) E.Block Unit
  Z := Top
  V := Sign.Top.Ans E
  ν := Sign.Top.dist E
  first _ := do
    let (rho, seed, A) ← sample (unif (Key × Key × Mat)); let k ← sample (holder E rho A)
    let r ← (rows k).via fun x => call (Sum.inl x)
    pure (⟨rho, k.T, seed, r.2.1.2, r.2.2.2⟩, (⟨rho, seed, A, r.2.1.1, r.2.2.1⟩, k, r.1), (.start, ()), .start)
  host := hosting C (Sign.planted C E) (fun k => real C E (fun z => call (Sum.inr (Sum.inl (Sum.inl z)))) k.2.1.D) (·.2.1.pk)
  last o s := forges (Sign.planted C E s.1) s.1.2.1.pk rel o s.2
/-- The static layer toCore for these calls: it shows its caller a uniform table, answers the oracles that expand seeds,
and sends each other call below unchanged. -/
def toCore : Layer (Public E) (Reply C E) Output Given (MidReply C) Output where
  σ := Plant E
  Z := Fixed
  V := Sign.Fixed.Ans E
  ν := Sign.Fixed.dist E
  first i := (fun x : Key × (E.main.R × E.main.R) × E.sub.R × E.sub.R =>
    (⟨i.1, i.2.2, x.1, x.2.1.2, x.2.2.2⟩, ⟨i.1, x.1, i.2.1, x.2.1.1, x.2.2.1⟩)) <$> sample (unif _)
  host
    | .ora (.inl z), P => .ask (.inl (.ora z)) fun v => .ret (v, P)
    | .ora (.inr z), P => (·, P) <$> P.read (fun z => call (Sum.inr z)) z
    | .more x, P => .ask (.inl (.more x)) fun v => .ret (v, P)
    | .moment x, P => .ask (.inl (.moment x)) fun v => .ret (v, P)
    | .round x, P => .ask (.inl (.round x)) fun v => .ret (v, P)
  last o _ := pure o
/-- The solver of the generator: the static layer toBlocks with these rules. It takes each block with its streams from
one call to the problem. -/
def toBlocks : Layer Given (MidReply C) Output Unit (fun _ : Unit => Streams × E.Block) Bool where
  σ := State (Holder × GeneratorSeed) E.Block Marks
  Z := Mid
  V := Sign.Mid.Ans
  ν := Sign.Mid.dist
  first _ := do
    let k ← sample (holders E); let K ← sample (unif GeneratorSeed)
    pure (k.given, (k, K), (.start, fun _ => none), .start)
  host := hosting C (Sign.marking C E fun _ => call ()) (fun k => real C E (fun z => call (Sum.inr (Sum.inl z))) k.1.D) (·.1.pk)
  last o s := forges (Sign.marking C E (R := fun _ : Unit => Streams × E.Block) (fun _ => call ()) s.1) s.1.1.pk rel o s.2
/-- The static layer toInner for these calls: it answers the oracles that give blocks, so that the code below draws fresh
blocks. It sends a request for blocks below as their number alone, and on a grant it draws the piece, the coin, the identifiers and the streams itself. Each
other call goes below unchanged. -/
def toInner : Layer Given (MidReply C) Output Given (InReply C) Output where
  σ := Marks
  Z := Label
  V := Sign.Label.Ans
  ν := Sign.Label.dist
  first i := pure (i, fun _ => none)
  host
    | .ora (.inl z), T => .ask (.inl (.ora z)) fun v => .ret (v, T)
    | .ora (.inr z), T => (·, T) <$> T.read (fun z => call (Sum.inr z)) z
    | .more x, T => .ask (.inl (.more x.nb)) fun
      | some _ => (fun r => (some r.1, r.2.2)) <$> Sign.rewrite ((·, ()) <$> sample (unif Streams)) x T
      | none => .ret (none, T)
    | .moment x, T => .ask (.inl (.moment x)) fun v => .ret (v, T)
    | .round x, T => .ask (.inl (.round x)) fun v => .ret (v, T)
  last o _ := pure o

/-! ## The layer over the games on the lock's centre -/
/-- The replies of these games, with no private oracle. -/
abbrev CentreReply := Two (Centre.Call.Reply (Sign.setup C E)) Nothing
/-- An oracle call, sent to the game below. -/
def below (z : Inner) : Prog _ (CentreReply C E) z.Ans := call (Sum.inl (Centre.Call.oracle (S := Sign.setup C E) z))
/-- The static code locking over the games on the centre: an opening with a message asks the game for the 16 values and the pick. The
static reply to a lock is not read. -/
def picking (k : Holder) : Code (CentreReply C E) Sign.Inner.Ans E.Block (Fin 8) Unit Cover where
  ora := Sign.reading (below C E)
  hash := Sign.read (below C E)
  more := Sign.fresh C E
  split x b := Common.image k.pk.A <$> sample (Sign.dither E x b)
  opens x mu b set := .ask (.inl (.challenge x.τ (set, b, x.k, k.s, k.γ))) fun r =>
    Sign.written E (below C E) k x mu b set (r.getD (0, none)).1 (r.getD (0, none)).2
  closes _ _ := pure 0
/-- The last round over these games, which give the centres. -/
def requesting : Last C (CentreReply C E) where
  hide τ j sd := below C E (.inl (.hide τ j sd))
  centres τ _ l' := (fun y : Option (Centres C) => y.getD 0) <$> call (Sum.inl (Centre.Call.lock τ (whole l')))
/-- The layer plays the signer on fresh blocks with s and Γ, and asks the game below for the centres. -/
def toLock : Layer Given (InReply C) Output Unit (Centre.Call.Reply (Sign.setup C E)) Bool where
  σ := State Holder E.Block Cover
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := (fun k => (k.given, k, (.start, fun _ => none), .start)) <$> sample (holders E)
  host := hosting C (picking C E) (fun _ => requesting C E) (·.pk)
  last o s := forges (picking C E s.1) s.1.pk rel o s.2

/-! ## The layer over the static simulator -/
/-- A symbol lies nearer to 0 than to 2^10, modulo 2^11. -/
def Near0 (y : Symbol) : Prop := y.val < 2 ^ 9 ∨ 3 * 2 ^ 9 < y.val
/-- The static request for the lock: the first 256 places carry the bits of the string as multiples of 1/2, and 1,024
more places carry 0. -/
def asking (τ : Name) (l' : Fin P4) : Close :=
  ⟨τ, 0, l', 1, 1280, fun sd π => if h : π.val < 256 then (if (sd ⟨π / 8, by omega⟩).val.testBit (π % 8) then 1 / 2 else 0) else 0,
    one_pos, by norm_num⟩
/-- The string that the symbols carry, if the last 1,024 symbols lie near 0. -/
def decoded (y : Fin 1280 → Symbol) : Option Key := if ∀ π : Fin 1280, 256 ≤ π.val → Near0 (y π) then
  some fun i => .ofNat 256 (∑ b : Fin 8, if Near0 (y ⟨8 * i + b, by omega⟩) then 0 else 2 ^ b.val) else none
/-- For each attempt: whether a challenge was picked, the signers with the reply to seal, the strings that are fixed with
their masks, the strings shown by a call string, whether the lock was given, and 2^8 z once the lock has opened. -/
structure Late where
  (picked : Name → Bool) (sealed : Name → Option (Finset Party × Fine)) (fixed : Name → Party → Option (Key × Fine))
  (shown : Name → Finset Party) (locked : Name → Bool) (z : Name → Fine)
/-- Fixes the string of j, unless it is fixed. The mask is uniform, but for the last signer of H, whose mask makes the
masks add up to the reply Z less 2^8 z. -/
def Late.fix (s : Late) (τ : Name) (H : Finset Party) (Z : Fine) (j : Party) : PMF Late :=
  if (s.fixed τ j).isSome then pure s else (unif Key).bind fun sd =>
    (if ∀ k ∈ H.erase j, (s.fixed τ k).isSome then pure (Z - s.z τ - ∑ k ∈ H.erase j, ((s.fixed τ k).getD 0).2) else unif Fine).map
      fun m => { s with fixed := update s.fixed τ (update (s.fixed τ) j (some (sd, m))) }
/-- **Strings are drawn when they are shown.** The layer stands on the static rules and never shows z under a shut lock.
It answers seal by a uniform vector. It draws a string and its mask when the string is shown, and from then on it
answers the oracle of masks at that point itself. At a call lock it asks below for a lock of its own form (asking). If
the symbols decode, it takes the lock as opened: it removes the mask below, keeps 2^8 z, fixes the strings of the named signers,
and gives real errors plus their encodings. Otherwise it gives uniform centres. An oracle call costs at most one call
below, and each other step at most one message and one oracle call. -/
def late : Layer Given (InReply C) Output Given Sign.InReply Output where
  σ := Late
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, ⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩)
  host
    | .ora (.inl (.hide τ j sd)), s => match s.fixed τ j with
      | some (sd', m) => if sd = sd' then .ret (m, s) else .ask (.inl (.ora (.inl (.hide τ j sd)))) fun v => .ret (v, s)
      | none => .ask (.inl (.ora (.inl (.hide τ j sd)))) fun v => .ret (v, s)
    | .ora z, s => .ask (.inl (.ora z)) fun v => .ret (v, s)
    | .more x, s => .ask (.inl (.more x)) fun v => .ret (v, s)
    | .moment x, s => .ask (.inl (.use (.moment x))) fun v =>
        .ret (v, if (v.bind (·.2)).isSome then { s with picked := update s.picked x.τ true } else s)
    | .round (.seal τ H), s => if s.picked τ ∧ s.sealed τ = none ∧ H.Nonempty then
        .draw (unif Fine) fun Z => .ret (some Z, { s with sealed := update s.sealed τ (some (H, Z)) }) else .ret (none, s)
    | .round (.string τ j), s => match s.sealed τ with
      | some (H, Z) => if j ∈ H ∧ ∃ k ∈ H.erase j, k ∉ s.shown τ then .draw (s.fix τ H Z j) fun s' =>
          .ret ((s'.fixed τ j).map (·.1), { s' with shown := update s.shown τ (insert j (s.shown τ)) }) else .ret (none, s)
      | none => .ret (none, s)
    | .round (.lock τ l' S H'), s => match s.sealed τ with
      | some (H, Z) => if ¬ s.locked τ ∧ H' ⊆ H then .ask (.inl (.use (.lock (asking τ l')))) fun y =>
          let s := { s with locked := update s.locked τ true }
          match y.bind fun y => (decoded y.1).map (·, y.2) with
          | none => .draw (unif (Centres C)) fun Y => .ret (some Y, s)
          | some (sd, masked) => .ask (.inl (.ora (.inl (.hide τ 0 sd)))) fun m =>
            .draw (H'.sort.foldlM (fun s j => Late.fix s τ H Z j) { s with z := update s.z τ (masked - m) }) fun s' =>
              .draw (Centre.masked (Sign.setup C E) (whole l') 0) fun Y =>
                .ret (some (Y + encoded C S H' fun j => ((s'.fixed τ j).getD 0).1), s')
        else .ret (none, s)
      | none => .ret (none, s)
  last o _ := pure o
end Graupel.Falls.Signer
