import Graupel.Adaptive.Statement.Coins
import Graupel.Adaptive.Whole.Statement.Signer
/-! # Graupel under adaptive corruption: sums over the signers that are honest at the time

Once pads are taken away, an attempt shows four sums over its honest signers: w, the share of v, the masked z and the
lock. A corruption shows the party's share of the opening key, and from then on its coins. The file gives the requests,
the rules under which they are answered (Code.serve), and the layer toSign, which answers them by calls to one ideal
signer. The layer holds no key. It draws a share when its party is corrupted, and it draws the party's part of each
earlier sum by one link of a chain (Statement.Simulator), with bytes that give this part (Statement.Coins). -/
noncomputable section
namespace Graupel.Falls.Sums
export Graupel.Proof.Sign (Name Top Batch Public Output raised)
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open Common (Layer)
variable {Z Y σ : Type} {R : Z → Type}

/-- A point at which a party reads coins: the party, the batch's string, the use and the context. -/
structure Place where (j : Party) (string : Seed) (u : Use) (x : Context)
/-- The coins at a point. -/
abbrev Place.Ans (z : Place) : Type := z.u.Coins
/-- They are uniform. -/
def Place.law (z : Place) : PMF z.Ans := PrfInput.dist (.coins z.j z.string z.u z.x)
/-- The five kinds of noisy values: the two parts of the nonce, v, the lock and z. -/
inductive Kind | wide | narrow | value | lock | response
/-- The number of values, the modulus, the noise and the use of coins. -/
abbrev Kind.n : Kind → ℕ | wide | response => 5 * 256 | narrow => 6 * 256 | value => 1 | lock => 64 * 256
def Kind.m : Kind → ℕ | wide | narrow => q | value => 2 ^ 8 * P4 | lock => 2 ^ 11 | response => 2 ^ 8 * q
def Kind.noise : Kind → Noise | wide => .wide | narrow => .narrow | lock => .lock | value | response => .flood
abbrev Kind.use : Kind → Use
  | wide => .wideNoise | narrow => .narrowNoise | value => .valueNoise | lock => .lockNoise | response => .responseNoise
/-- The bytes of all values, as the coins of this use. -/
def Kind.coins : (k : Kind) → (Fin k.n → NoiseBytes) ≃ k.use.Coins
  | wide | narrow | value | lock | response => .refl _
/-- A vector of sums of the kind k: the signers, each signer's string, the context, and the values modulo Q that signer j
scales for its share v. -/
structure Family (k : Kind) where
  (S : Finset Party) (who : Party → Seed) (x : Context) (part : Party → RQ → Fin k.n → ZQ)
/-- Where signer j reads the bytes of its noise. -/
abbrev Family.place {k : Kind} (y : Family k) (j : Party) : Place := ⟨j, y.who j, k.use, y.x⟩

/-- A request for the sum of the shares of w in the attempt τ, on block number no, for the signers S with their strings
and the message m. The caller names what is added to the sum before the rounding (uo) and after it (sh). -/
structure Moment where (τ : Name) (no : ℕ) (S : Finset Party) (who : Party → Seed) (m : Bytes) (uo : Vec 6 Fq) (sh : Rounded)
/-- The requests: an oracle call, the coin of a new batch, the four sums, a corruption, and the coins of a corrupted
party. j is the party whose build forms the ciphertexts, x the context of the noise, and keys that of each unlock string. -/
inductive Call
  | ora (z : Top) | more (pre : Bytes) (nb : Fin 8) | moment (x : Moment) | tell (τ : Name) (j : Party) (x : Context)
  | seal (τ : Name) (x : Context) (keys : Party → Context) | lock (τ : Name) (j : Party) (l' : Fin P4) (x : Context)
  | fall (i : Party) | look (z : Place)
/-- The replies, where none is a refusal. -/
abbrev Call.Reply : Call → Type
  | ora z => z.Ans engine | more .. => Option Digest | moment _ => Option (Vec 6 Fq) | tell .. => Option ValueShare
  | .seal .. => Option ResponseShare | lock .. => Option LockShare | fall _ => Option RQ | look z => Option z.Ans
/-- What an attempt keeps once a challenge is picked: its first request, μ, the block's streams, the commitment hash, the
challenge, and a value y of the code. -/
structure Kept (Y : Type) where (x : Moment) (mu : Bytes) (α : Streams) (name : Seed) (c : Challenge) (y : Y)
/-- The streams of all blocks, the positions in use, the attempts that were opened, what they keep, which later sums were
given, the corrupted parties, the points whose coins went into a sum, and the values μ of opened messages. -/
structure Tries (Y : Type) where
  (blocks : List Streams) (used : List (ℕ × Fin 7)) (opened : Name → Bool) (kept : Name → Option (Kept Y)) (told : Name → Bool)
  (sealed : Name → Option (Party → Context)) (locked : Name → Bool) (fallen : Finset Party) (taken : List Place) (mus : List Bytes)
/-- The empty state. -/
def Tries.start : Tries Y := ⟨[], [], fun _ => false, fun _ => none, fun _ => false, fun _ => none, fun _ => false, ∅, [], []⟩
/-- The parts in which the games and the layer differ. H is the set of honest signers, and σ is the code's own state. -/
structure Code (R : Z → Type) (Y σ : Type) where
  (up : (z : Top) → Prog Z R (z.Ans engine)) (piece : Batch → Prog Z R Digest)
  (shown : Moment → Family .wide → Family .narrow → Streams → (H : Finset Party) → σ → Prog Z R (Vec 6 Fq × Y × σ))
  (told : Kept Y → Family .value → Party → (H : Finset Party) → σ → Prog Z R (ValueShare × σ))
  (sealed : Kept Y → Family .response → (Party → Context) → (H : Finset Party) → σ → Prog Z R (ResponseShare × σ))
  (locked : Kept Y → Family .lock → Party → Fin P4 → (Fin 5 → LockMatrix) → (Party → Context) → (H : Finset Party) → σ →
    Prog Z R (LockShare × σ))
  (fall : Party → σ → Prog Z R (RQ × σ)) (look : (z : Place) → σ → Prog Z R z.Ans)

/-! ## The values that a signer scales -/
variable (E : Evaluator) (T : Table)
/-- Party j with the share v, as far as phaseShare and lockValues read it. -/
def holding (j : Party) (v : RQ) : Secrets := ⟨j, 0, 0, T, 0, v, 0⟩
/-- The party's share of the nonce of attempt a in the block b. -/
def nonceShare (S : Finset Party) (b : E.Block) (a : Attempt) (j : Party) (v : RQ) :=
  readNonce a.position fun g => phaseShare (holding T j v) S (E.ctNonce b g)
/-- The two parts of the nonce. -/
def Moment.wide (x : Moment) (b : E.Block) : Family .wide :=
  ⟨x.S, x.who, ⟨x.τ.1, x.τ.2, 0⟩, fun j v i => nonceShare E T x.S b x.τ.2 j v (i.castAdd _)⟩
def Moment.narrow (x : Moment) (b : E.Block) : Family .narrow :=
  ⟨x.S, x.who, ⟨x.τ.1, x.τ.2, 0⟩, fun j v i => nonceShare E T x.S b x.τ.2 j v (i.natAdd _)⟩
variable (h : Kept Y)
/-- The share of v, on the ciphertext that the build of party j₀ forms. -/
def Kept.value (j₀ : Party) (x : Context) : Family .value := ⟨h.x.S, h.x.who, x, fun j v _ =>
  coefficients (phaseShare (holding T j v) h.x.S (E.valueAt j₀ T (E.eval T h.α) (Attempt.position h.x.τ.2) h.c)) 0⟩
/-- The share of c s₁. -/
def Kept.response (x : Context) : Family .response := ⟨h.x.S, h.x.who, x, fun j v i =>
  coefficients (phaseShare (holding T j v) h.x.S (T.ctResponse h.c)) (i.castLE (by decide))⟩
/-- The share of the lock on the products of the build of j₀, and 0 at the places that are not in use. -/
def Kept.lock (j₀ : Party) (l' : Fin P4) (B : Fin 5 → LockMatrix) (x : Context) : Family .lock := ⟨h.x.S, h.x.who, x,
  fun j v π => if π.val < lockPlaces #h.x.S then lockValues (holding T j v) h.x.S B (fun k =>
    E.switch j₀ T k (E.lockInput j₀ T (E.eval T h.α) (Attempt.position h.x.τ.2) h.c l' k)) π else 0⟩
/-- Where signer j reads its unlock string. -/
abbrev Kept.string (keys : Party → Context) (j : Party) : Place := ⟨j, h.x.who j, .unlock, keys j⟩

/-! ## The rules -/
/-- Marks the points f j of the signers H as taken, if none of them is. -/
def Tries.take (t : Tries Y) (H : Finset Party) (f : List (Party → Place)) : Option (Tries Y) :=
  let l := f.flatMap fun g => H.toList.map g
  if ∀ z ∈ l, z ∉ t.taken then some { t with taken := l ++ t.taken } else none
/-- The rules, for the threshold n. A batch within the cap gets a coin, and its streams are stored. The sum for w needs a
new attempt, an unused position, room under the cap, n or more signers and a block that passes. Then μ is listed and the
challenge is picked from the rounded w. Each later sum comes once, after a pick, and the lock comes after z. No coins
enter two sums. At most n - 1 parties are corrupted, and only their coins are shown. A refusal changes nothing. -/
def Code.serve (c : Code R Y σ) (n : ℕ) : (x : Call) → Tries Y × σ → Prog Z R (x.Reply × Tries Y × σ)
  | .ora z, s => (·, s) <$> c.up z
  | .more pre nb, (t, s) => if t.blocks.length + nb < caps.blocks then do
      let u ← c.piece ⟨pre, [], nb⟩; let tau ← c.up (.inl (.inr (.tau (pre ++ List.ofFn u ++ []))))
      (fun b => (some tau, { t with blocks := t.blocks ++ List.ofFn b }, s)) <$> Up.streams c.up tau nb
    else pure (none, t, s)
  | .moment x, (t, s) => match t.blocks[x.no]? with
    | some α => let b := E.eval T α; let k := Attempt.position x.τ.2; let H := x.S \ t.fallen
      match t.take H [(x.wide E T b).place, (x.narrow E T b).place] with
      | some t' => if ¬ t.opened x.τ ∧ (x.no, k) ∉ t.used ∧ t.used.length < caps.tries ∧ n ≤ #x.S ∧ E.passes b then do
          let r ← c.shown x (x.wide E T b) (x.narrow E T b) α H s
          let mu ← digest (Up.hashing c.up) T.pk x.m; let o ← Up.steer c.up T.A mu (roundTo 14 (r.1 + x.uo) + x.sh)
          pure (some r.1, { t' with
            used := (x.no, k) :: t.used, opened := update t.opened x.τ true, mus := mu :: t.mus
            kept := update t.kept x.τ (o.map fun o => ⟨x, mu, α, o.1, o.2, r.2.1⟩) }, r.2.2)
        else pure (none, t, s)
      | none => pure (none, t, s)
    | none => pure (none, t, s)
  | .tell τ j x, (t, s) => match t.kept τ with
    | some h => let H := h.x.S \ t.fallen
      match t.take H [(h.value E T j x).place] with
      | some t' => if ¬ t.told τ then (fun r => (some r.1, { t' with told := update t.told τ true }, r.2)) <$>
          c.told h (h.value E T j x) j H s else pure (none, t, s)
      | none => pure (none, t, s)
    | none => pure (none, t, s)
  | .seal τ x keys, (t, s) => match t.kept τ, t.sealed τ with
    | some h, none => let H := h.x.S \ t.fallen
      match t.take H [(h.response T x).place, h.string keys] with
      | some t' => (fun r => (some r.1, { t' with sealed := update t.sealed τ (some keys) }, r.2)) <$>
          c.sealed h (h.response T x) keys H s
      | none => pure (none, t, s)
    | _, _ => pure (none, t, s)
  | .lock τ j l' x, (t, s) => match t.kept τ, t.sealed τ with
    | some h, some keys => let H := h.x.S \ t.fallen
      match t.take H [(h.lock E T j l' 0 x).place] with
      | some t' => if ¬ t.locked τ then do
          let B ← Up.multipliers c.up τ h.name l'
          (fun r => (some r.1, { t' with locked := update t.locked τ true }, r.2)) <$> c.locked h (h.lock E T j l' B x) j l' B keys H s
        else pure (none, t, s)
      | none => pure (none, t, s)
    | _, _ => pure (none, t, s)
  | .fall i, (t, s) => if i ∉ t.fallen ∧ #t.fallen + 1 < n then
      (fun r => (some r.1, { t with fallen := insert i t.fallen }, r.2)) <$> c.fall i s else pure (none, t, s)
  | .look z, (t, s) => if z.j ∈ t.fallen then (fun v => (some v, t, s)) <$> c.look z s else pure (none, t, s)

/-! ## Chains -/
/-- The width of a party's noise, and of the part of a sum's noise that stays hidden: the ideal signer's own draw in the
nonce, and the error of the lock's samples. -/
def Kind.width (k : Kind) : ℝ := (kind k.noise).deviation
def Kind.hidden : Kind → ℝ | wide => 7884 | narrow => 1314 | lock => 2 ^ 11 * 1.5 / 769 | value | response => 0
/-- A vector of sums that was given: its honest signers, the remainders e of their roundings, and the noise n that is
left among them. -/
structure Chain where (k : Kind) (y : Family k) (H : Finset Party) (e : Party → Fin k.n → ℤ) (n : Fin k.n → ℝ)
/-- The shares of corrupted parties, the chains, the coins that were explained, and the attempt of each point whose
unlock string the signer below holds. -/
structure Held where
  (share : Party → Option RQ) (chains : List Chain) (written : Tab Place.Ans) (string : Place → Option Name)
variable {k : Kind}
/-- Draws the remainders, and gives what is known of each centre: the remainders of the honest signers less the parts of
the corrupted ones, scaled to the modulus. -/
def Held.known (s : Held) (y : Family k) (H : Finset Party) : PMF ((Party → Fin k.n → ℤ) × (Fin k.n → ℝ)) :=
  (each 128 fun _ => each k.n fun _ => roundCoin k.noise.bits).map fun e => (e, fun i =>
    ∑ j ∈ H, (e j i : ℝ) / 2 ^ k.noise.bits - ∑ j ∈ y.S, (s.share j).elim 0 fun v => (k.m * ((y.part j v i).val / Q) : ℝ))
/-- Draws the sums around the centres c, less the hidden part, and starts their chain. -/
def Held.draw (s : Held) (y : Family k) (H : Finset Party) (e : Party → Fin k.n → ℤ) (c : Fin k.n → ℝ) :
    PMF ((Fin k.n → ℤ) × Held) := (each k.n fun i => gauss (left k.width k.hidden #H) (c i)).map fun r =>
  (r, { s with chains := ⟨k, y, H, e, fun i => r i - c i⟩ :: s.chains })
/-- One link for party j with the share v: its draw in each sum, around its centre, and bytes that give this draw. -/
def Chain.link (a : Chain) (j : Party) (v : RQ) : PMF ((Fin a.k.n → NoiseBytes) × Chain) :=
  let k := a.k; let C i := E.scaled k.noise.bits k.m (a.y.part j v i); let c i : ℝ := ((C i + a.e j i : ℤ) : ℝ) / 2 ^ k.noise.bits
  (each k.n fun i => gauss (k.width * left k.width k.hidden (#a.H - 1) / left k.width k.hidden #a.H) (c i + a.n i * k.width ^ 2 / left k.width k.hidden #a.H ^ 2)).bind
    fun r => (each k.n fun i => bytesFor k.noise (2 ^ k.noise.bits * r i - C i - a.e j i)).map fun u =>
      (u, { a with H := a.H.erase j, n := fun i => a.n i - (r i - c i) })
/-- The links in all chains in which j has a part, with the bytes written at its points. -/
def links (j : Party) (v : RQ) : List Chain → Tab Place.Ans → PMF (List Chain × Tab Place.Ans)
  | [], W => .pure ([], W)
  | a :: l, W => if j ∈ a.H ∧ 2 ≤ #a.H then (a.link E j v).bind fun r =>
      (links j v l (update W (a.y.place j) (some (a.k.coins r.1)))).map fun s => (r.2 :: s.1, s.2)
    else (links j v l W).map fun s => (a :: s.1, s.2)

/-! ## The layer -/
/-- Programs that call the ideal signer and a private oracle on the points of coins. -/
abbrev Below := Prog (Signer.Call Top Batch ⊕ Place) (Two (Signer.Reply caps engine) Place.Ans)
/-- One call to the ideal signer. -/
def below (x : Signer.Call Top Batch) : Below (Signer.Reply caps engine x) := call (Sum.inl x)
/-- The code of toSign. It keeps v and its own part of the nonce. A refusal from below is read as 0. -/
def calling : Code (Two (Signer.Reply caps engine) Place.Ans) (Option (Fin P4) × Vec 5 Fq) Held where
  up z := below (.ora z)
  piece x := (·.getD 0) <$> below (.more x)
  shown x wide narrow _ H s := do
    let (e, o) ← sample (s.known wide H); let (e', o') ← sample (s.known narrow H)
    let (y, s) ← sample (s.draw wide H e 0); let (y', s) ← sample (s.draw narrow H e' 0)
    let own := Common.image T.A (y, y')
    let r ← below (.moment ⟨x.τ, x.no, Attempt.position x.τ.2, some x.m, (7884, 1314), ⟨le_rfl, le_rfl⟩,
      (-o, -o'), x.uo + own, x.sh, ⟨0, by decide⟩⟩)
    pure ((r.getD (0, none)).1 + own, ((r.getD (0, none)).2, modq y), s)
  told h y _ H s := do
    let (e, o) ← sample (s.known y H); let (r, s) ← sample (s.draw y H e o)
    pure ((2 ^ 8 * (h.y.1.getD 0).val : ℕ) + (r 0 : ValueShare), s)
  sealed h y keys H s := do
    let (e, o) ← sample (s.known y H); let (r, s) ← sample (s.draw y H e o)
    let z ← below (.round (.seal h.x.τ H))
    pure (z.getD 0 + raised h.y.2 + Up.fine r,
      { s with string := fun z => if z.j ∈ H ∧ z = h.string keys z.j then some h.x.τ else s.string z })
  locked h y _ l' _ _ H s := do
    let (e, o) ← sample (s.known y H)
    let Y ← below (.round (.lock h.x.τ l' h.x.S H)); let V ← sample (each _ fun _ : LockPlace => lockError (2 ^ caps.bits))
    let (r, s) ← sample (s.draw y H e fun π => if π.val < lockPlaces #h.x.S then Centre.centre _ (Y.getD 0 π) (o π) else o π + V π)
    pure (fun π => if π.val < lockPlaces #h.x.S then (r π : ZMod (2 ^ 11)) else 0, s)
  fall i s := do
    let v ← sample (unif RQ); let r ← sample (links E i v s.chains s.written)
    pure (v, { s with share := update s.share i (some v), chains := r.1, written := r.2 })
  look z s := (s.written z).elim (match z, s.string z with
    | ⟨j, _, .unlock, _⟩, some τ => (·.getD 0) <$> below (.round (.string τ j))
    | z, _ => call (Sum.inr z)) pure
/-- **From sums to one ideal signer.** The layer reads A and the uniform halves of the table by three oracle calls, and
answers by calling under the rules for the threshold n. For w it draws all of the summed noise but one part itself, and the signer
below draws the part of widths 7,884 and 1,314 around the nonce. For v and z it draws all noise. For the lock it draws
around the centres that the signer gives. At a corruption it draws the share, runs one link of each chain, and keeps
the bytes. Coins that entered no sum come from its own oracle. An oracle call costs one call below, and each other step
at most 35 oracle calls and one message. -/
def toSign (n : ℕ) : Layer (Public engine) Call.Reply Output (Public engine) (Signer.Reply caps engine) Output where
  σ := Table × Tries (Option (Fin P4) × Vec 5 Fq) × Held
  Z := Place
  V := Place.Ans
  ν := Place.law
  first i := do
    let A ← below (.ora (.inr (.a i.rho))); let a ← below (.ora (.inr (.main i.seed))); let a' ← below (.ora (.inr (.sub i.seed)))
    pure (i, Table.above ⟨i, A, a, a'⟩, .start, ⟨fun _ => none, [], fun _ => none, fun _ => none⟩)
  host x s := (fun r => (r.1, s.1, r.2)) <$> (calling E s.1).serve E s.1 n x s.2
  last o _ := pure o
end Graupel.Falls.Sums
