import Graupel.Adaptive.Keys.Statement.Signer
import Graupel.Moves.Statement.Dealing
/-! # Graupel under adaptive corruption across resharing: sums over the signers that are honest at the time

The requests and rules of Adaptive/Whole/Statement/Sums for many committees, with the requests on runs of resharing beside
them. The layer toSign answers them by calls to one ideal signer for all committees. It holds no key. It keeps shares of 0,
which it deals and moves by the simulator of Dealing, and it shows such a share at a corruption. It draws the party's part
of each earlier sum by one link of a chain, with bytes that give this part. -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
export Graupel.Falls.Sums (Kind holding nonceShare)
export Graupel.Proof.Sign (Name Top Batch Public Output raised)
open Classical Finset Function Common Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (Staged)
open Graupel.Tamper (Near)
open Common (Layer)
variable {Z Y σ : Type} {R : Z → Type} {L : Line}

/-- A point at which a party reads coins: the committee, the party, the batch's string, the use and the context. -/
structure Place (L : Line) where (c : L.Place) (j : Party) (string : Seed) (u : Use) (x : Context)
/-- The coins at a point. -/
abbrev Place.Ans (z : Place L) : Type := z.u.Coins
/-- They are uniform. -/
def Place.law (z : Place L) : PMF z.Ans := PrfInput.dist (.coins z.j z.string z.u z.x)
/-- A vector of sums of the kind k: the committee, the signers, each signer's string, the context, and the values modulo Q that signer j
scales for its share v. -/
structure Family (L : Line) (k : Kind) where
  (c : L.Place) (S : Finset Party) (who : Party → Seed) (x : Context) (part : Party → RQ → Fin k.n → ZQ)
/-- Where signer j reads the bytes of its noise. -/
abbrev Family.place {k : Kind} (y : Family L k) (j : Party) : Place L := ⟨y.c, j, y.who j, k.use, y.x⟩

/-- A request for the sum of the shares of w in the attempt τ, on block number no, for the signers S of committee c with their
strings and the message m. The caller names what is added to the sum before the rounding (uo) and after it (sh). -/
structure Moment (L : Line) where
  (c : L.Place) (τ : Name) (no : ℕ) (S : Finset Party) (who : Party → Seed) (m : Bytes) (uo : Vec 6 Fq) (sh : Rounded)
/-- The requests: an oracle call, the coin of a new batch, the four sums, a corruption, the coins of a corrupted
party, and a request on a run of resharing. j is the party whose build forms the ciphertexts, x the context of the noise, and keys that of each unlock string. -/
inductive Call (L : Line)
  | ora (z : Top) | more (pre : Bytes) (nb : Fin 8) | moment (x : Moment L) | tell (τ : Name) (j : Party) (x : Context)
  | seal (τ : Name) (x : Context) (keys : Party → Context) | lock (τ : Name) (j : Party) (l' : Fin P4) (x : Context)
  | fall (s : Seat L) | look (z : Place L) | deal (y : Deal.Call L)
/-- The replies, where none is a refusal. -/
abbrev Call.Reply : Call L → Type
  | ora z => z.Ans engine | more .. => Option Digest | moment _ => Option (Vec 6 Fq) | tell .. => Option ValueShare
  | .seal .. => Option ResponseShare | lock .. => Option LockShare | fall _ => Option RQ | look z => Option z.Ans | deal y => y.Reply
/-- What an attempt keeps once a challenge is picked: its first request, μ, the block's streams, the commitment hash, the
challenge, and a value y of the code. -/
structure Kept (L : Line) (Y : Type) where (x : Moment L) (mu : Bytes) (α : Streams) (name : Seed) (c : Challenge) (y : Y)
/-- The streams of all blocks, the positions in use, the attempts that were opened, what they keep, which later sums were
given, the record of resharing with the corrupted parties, the points whose coins went into a sum, and the values μ of opened messages. -/
structure Tries (L : Line) (Y : Type) where
  (blocks : List Streams) (used : List (ℕ × Fin 7)) (opened : Name → Bool) (kept : Name → Option (Kept L Y)) (told : Name → Bool)
  (sealed : Name → Option (Party → Context)) (locked : Name → Bool) (deal : Deal.Record L) (taken : List (Place L)) (mus : List Bytes)
/-- The empty state. -/
def Tries.start : Tries L Y := ⟨[], [], fun _ => false, fun _ => none, fun _ => false, fun _ => none, fun _ => false, .start, [], []⟩
/-- The parts in which the games and the layer differ. H is the set of honest signers, and σ is the code's own state. -/
structure Code (R : Z → Type) (L : Line) (Y σ : Type) where
  (up : (z : Top) → Prog Z R (z.Ans engine)) (piece : Batch → Prog Z R Digest)
  (shown : Moment L → Family L .wide → Family L .narrow → Streams → (H : Finset Party) → σ → Prog Z R (Vec 6 Fq × Y × σ))
  (told : Kept L Y → Family L .value → Party → (H : Finset Party) → σ → Prog Z R (ValueShare × σ))
  (sealed : Kept L Y → Family L .response → (Party → Context) → (H : Finset Party) → σ → Prog Z R (ResponseShare × σ))
  (locked : Kept L Y → Family L .lock → Party → Fin P4 → (Fin 5 → LockMatrix) → (Party → Context) → (H : Finset Party) → σ →
    Prog Z R (LockShare × σ))
  (fall : Deal.Record L → Seat L → σ → Prog Z R (RQ × σ)) (look : (z : Place L) → σ → Prog Z R z.Ans)
  (deal : (y : Deal.Call L) → Deal.Record L × σ → Prog Z R (y.Reply × Deal.Record L × σ))

/-! ## The values that a signer scales -/
variable (E : Evaluator) (T : Table)
/-- The two parts of the nonce. -/
def Moment.wide (x : Moment L) (b : E.Block) : Family L .wide :=
  ⟨x.c, x.S, x.who, ⟨x.τ.1, x.τ.2, 0⟩, fun j v i => nonceShare E T x.S b x.τ.2 j v (i.castAdd _)⟩
def Moment.narrow (x : Moment L) (b : E.Block) : Family L .narrow :=
  ⟨x.c, x.S, x.who, ⟨x.τ.1, x.τ.2, 0⟩, fun j v i => nonceShare E T x.S b x.τ.2 j v (i.natAdd _)⟩
variable (h : Kept L Y)
/-- The share of v, on the ciphertext that the build of party j₀ forms. -/
def Kept.value (j₀ : Party) (x : Context) : Family L .value := ⟨h.x.c, h.x.S, h.x.who, x, fun j v _ =>
  coefficients (phaseShare (holding T j v) h.x.S (E.valueAt j₀ T (E.eval T h.α) (Attempt.position h.x.τ.2) h.c)) 0⟩
/-- The share of c s₁. -/
def Kept.response (x : Context) : Family L .response := ⟨h.x.c, h.x.S, h.x.who, x, fun j v i =>
  coefficients (phaseShare (holding T j v) h.x.S (T.ctResponse h.c)) (i.castLE (by decide))⟩
/-- The share of the lock on the products of the build of j₀, and 0 at the places that are not in use. -/
def Kept.lock (j₀ : Party) (l' : Fin P4) (B : Fin 5 → LockMatrix) (x : Context) : Family L .lock := ⟨h.x.c, h.x.S, h.x.who, x,
  fun j v π => if π.val < lockPlaces #h.x.S then lockValues (holding T j v) h.x.S B (fun k =>
    E.switch j₀ T k (E.lockInput j₀ T (E.eval T h.α) (Attempt.position h.x.τ.2) h.c l' k)) π else 0⟩
/-- Where signer j reads its unlock string. -/
abbrev Kept.string (keys : Party → Context) (j : Party) : Place L := ⟨h.x.c, j, h.x.who j, .unlock, keys j⟩

/-! ## The rules -/
/-- Marks the points f j of the signers H as taken, if none of them is. -/
def Tries.take (t : Tries L Y) (H : Finset Party) (f : List (Party → Place L)) : Option (Tries L Y) :=
  let l := f.flatMap fun g => H.toList.map g
  if ∀ z ∈ l, z ∉ t.taken then some { t with taken := l ++ t.taken } else none
/-- The rules. A batch within the cap gets a coin, and its streams are stored. The sum for w needs a
new attempt, an unused position, room under the cap, t or more signers of its committee, a block that passes, and honest
signers that hold a share. Then μ is listed and the challenge is picked from the rounded w. Each later sum comes once, after a pick, and the lock comes after z. No coins
enter two sums. At most t - 1 parties of a committee are corrupted, and only their coins are shown. A refusal changes nothing. -/
def Code.serve (c : Code R L Y σ) : (x : Call L) → Tries L Y × σ → Prog Z R (x.Reply × Tries L Y × σ)
  | .ora z, s => (·, s) <$> c.up z
  | .more pre nb, (t, s) => if t.blocks.length + nb < caps.blocks then do
      let u ← c.piece ⟨pre, [], nb⟩; let tau ← c.up (.inl (.inr (.tau (pre ++ List.ofFn u ++ []))))
      (fun b => (some tau, { t with blocks := t.blocks ++ List.ofFn b }, s)) <$> Up.streams c.up tau nb
    else pure (none, t, s)
  | .moment x, (t, s) => match t.blocks[x.no]? with
    | some α => let b := E.eval T α; let k := Attempt.position x.τ.2; let H := x.S \ t.deal.fallen x.c
      match t.take H [(x.wide E T b).place, (x.narrow E T b).place] with
      | some t' => if ¬ t.opened x.τ ∧ (x.no, k) ∉ t.used ∧ t.used.length < caps.tries ∧ L.t x.c ≤ #x.S ∧ E.passes b ∧
            ∀ j ∈ H, t.deal.held (x.c, j) then do
          let r ← c.shown x (x.wide E T b) (x.narrow E T b) α H s
          let mu ← digest (Up.hashing c.up) T.pk x.m; let o ← Up.steer c.up T.A mu (roundTo 14 (r.1 + x.uo) + x.sh)
          pure (some r.1, { t' with
            used := (x.no, k) :: t.used, opened := update t.opened x.τ true, mus := mu :: t.mus
            kept := update t.kept x.τ (o.map fun o => ⟨x, mu, α, o.1, o.2, r.2.1⟩) }, r.2.2)
        else pure (none, t, s)
      | none => pure (none, t, s)
    | none => pure (none, t, s)
  | .tell τ j x, (t, s) => match t.kept τ with
    | some h => let H := h.x.S \ t.deal.fallen h.x.c
      match t.take H [(h.value E T j x).place] with
      | some t' => if ¬ t.told τ then (fun r => (some r.1, { t' with told := update t.told τ true }, r.2)) <$>
          c.told h (h.value E T j x) j H s else pure (none, t, s)
      | none => pure (none, t, s)
    | none => pure (none, t, s)
  | .seal τ x keys, (t, s) => match t.kept τ, t.sealed τ with
    | some h, none => let H := h.x.S \ t.deal.fallen h.x.c
      match t.take H [(h.response T x).place, h.string keys] with
      | some t' => (fun r => (some r.1, { t' with sealed := update t.sealed τ (some keys) }, r.2)) <$>
          c.sealed h (h.response T x) keys H s
      | none => pure (none, t, s)
    | _, _ => pure (none, t, s)
  | .lock τ j l' x, (t, s) => match t.kept τ, t.sealed τ with
    | some h, some keys => let H := h.x.S \ t.deal.fallen h.x.c
      match t.take H [(h.lock E T j l' 0 x).place] with
      | some t' => if ¬ t.locked τ then do
          let B ← Up.multipliers c.up τ h.name l'
          (fun r => (some r.1, { t' with locked := update t.locked τ true }, r.2)) <$> c.locked h (h.lock E T j l' B x) j l' B keys H s
        else pure (none, t, s)
      | none => pure (none, t, s)
    | _, _ => pure (none, t, s)
  | .fall m, (t, s) => if t.deal.Falls m then
      (fun r => (some r.1, { t with deal := t.deal.fall m }, r.2)) <$> c.fall t.deal m s else pure (none, t, s)
  | .look z, (t, s) => if z.j ∈ t.deal.fallen z.c then (fun v => (some v, t, s)) <$> c.look z s else pure (none, t, s)
  | .deal y, (t, s) => (fun r => (r.1, { t with deal := r.2.1 }, r.2.2)) <$> c.deal y (t.deal, s)

/-! ## Chains -/
/-- A vector of sums that was given: its honest signers, the remainders e of their roundings, and the noise n that is
left among them. -/
structure Chain (L : Line) where (k : Kind) (y : Family L k) (H : Finset Party) (e : Party → Fin k.n → ℤ) (n : Fin k.n → ℝ)
/-- The values of resharing, whose shares are those of the secret 0, the chains, the coins that were explained, and the
attempt of each point whose unlock string the signer below holds. -/
structure Held (L : Line) where
  (stock : Deal.Stock L) (chains : List (Chain L)) (written : Tab (Place.Ans (L := L))) (string : Place L → Option Name)
variable {k : Kind}
/-- Draws the remainders, and gives what is known of each centre: the remainders of the honest signers, and what their
parts add to the phase under the secret 0, scaled to the modulus. -/
def Held.known (s : Held L) (y : Family L k) (H : Finset Party) : PMF ((Party → Fin k.n → ℤ) × (Fin k.n → ℝ)) :=
  (each 128 fun _ => each k.n fun _ => roundCoin k.noise.bits).map fun e => (e, fun i => ∑ j ∈ H, (e j i : ℝ) / 2 ^ k.noise.bits +
    k.m * ((∑ j ∈ H, y.part j (s.stock.share (y.c, j)) i - ∑ j ∈ y.S, y.part j 0 i).val / Q))
/-- Draws the sums around the centres c, less the hidden part, and starts their chain. -/
def Held.draw (s : Held L) (y : Family L k) (H : Finset Party) (e : Party → Fin k.n → ℤ) (c : Fin k.n → ℝ) :
    PMF ((Fin k.n → ℤ) × Held L) := (each k.n fun i => gauss (left k.width k.hidden #H) (c i)).map fun r =>
  (r, { s with chains := ⟨k, y, H, e, fun i => r i - c i⟩ :: s.chains })
/-- One link for party j with the share v: its draw in each sum, around its centre, and bytes that give this draw. -/
def Chain.link (a : Chain L) (j : Party) (v : RQ) : PMF ((Fin a.k.n → NoiseBytes) × Chain L) :=
  let k := a.k; let C i := E.scaled k.noise.bits k.m (a.y.part j v i); let c i : ℝ := ((C i + a.e j i : ℤ) : ℝ) / 2 ^ k.noise.bits
  (each k.n fun i => gauss (k.width * left k.width k.hidden (#a.H - 1) / left k.width k.hidden #a.H)
      (c i + a.n i * k.width ^ 2 / left k.width k.hidden #a.H ^ 2)).bind
    fun r => (each k.n fun i => bytesFor k.noise (2 ^ k.noise.bits * r i - C i - a.e j i)).map fun u =>
      (u, { a with H := a.H.erase j, n := fun i => a.n i - (r i - c i) })
/-- The links in all chains in which the machine m has a part, with the bytes written at its points. -/
def links (m : Seat L) (v : RQ) : List (Chain L) → Tab (Place.Ans (L := L)) → PMF (List (Chain L) × Tab (Place.Ans (L := L)))
  | [], W => .pure ([], W)
  | a :: l, W => if a.y.c = m.1 ∧ m.2 ∈ a.H ∧ 2 ≤ #a.H then (a.link E m.2 v).bind fun r =>
      (links m v l (update W (a.y.place m.2) (some (a.k.coins r.1)))).map fun s => (r.2 :: s.1, s.2)
    else (links m v l W).map fun s => (a :: s.1, s.2)

/-! ## The layer -/
/-- The private oracles: the points of coins, and the tables of resharing. -/
abbrev Own (L : Line) := Place L ⊕ Deal.Cell L
abbrev Own.Ans : Own L → Type := Two Place.Ans Deal.Cell.Ans
/-- Programs that call the ideal signer and these oracles. -/
abbrev Below (L : Line) := Prog (Signer.Call Top Batch ⊕ Own L) (Two (Signer.Reply caps engine) Own.Ans)
/-- One call to the ideal signer, and a call of each private oracle. -/
def below (x : Signer.Call Top Batch) : Below L (Signer.Reply caps engine x) := call (Sum.inl x)
def coins (z : Place L) : Below L z.Ans := call (Sum.inr (Sum.inl z))
def cell (z : Deal.Cell L) : Below L z.Ans := call (Sum.inr (Sum.inr z))
set_option exponentiation.threshold 500 in
/-- The code of toSign. It keeps v and its own part of the nonce. A refusal from below is read as 0. -/
def calling : Code (Two (Signer.Reply caps engine) (Own.Ans (L := L))) L (Option (Fin P4) × Vec 5 Fq) (Held L) where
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
  fall r m s := do
    let v := s.stock.share m; let c ← sample (links E m v s.chains s.written); let u ← s.stock.fall T cell r m
    pure (v, { s with stock := u, chains := c.1, written := c.2 })
  look z s := (s.written z).elim (match z, s.string z with
    | ⟨_, j, _, .unlock, _⟩, some τ => (·.getD 0) <$> below (.round (.string τ j))
    | z, _ => coins z) pure
  deal y s := (fun r => (r.1, r.2.1, { s.2 with stock := r.2.2 })) <$>
    Deal.serve T cell (some fun _ => sample Deal.flooding) y (s.1, s.2.stock)
instance (x : Deal.Call L) : Nonempty x.Reply := by cases x <;> infer_instance
instance (x : Call L) : Nonempty x.Reply := by cases x <;> infer_instance
/-- Marks the requests that are answered before the change. -/
def Call.isEarly : Call L → Bool | .ora _ | .fall _ => true | _ => false
variable (L) in
/-- **From sums to one ideal signer.** The layer reads A and the uniform halves of the table by three oracle calls, deals
shares of 0, and answers by calling under the rules. At the change it adds the named vectors to these shares, and it sends
the moves of the generator's seed and of Γ below. -/
def toSign (S : Source) : Layer (Public engine) (Staged (Call.Reply (L := L)) Change S.Choice) Output (Public engine) (After.Signing S) Output :=
  let host (x : Call L) (s : Table × Tries L (Option (Fin P4) × Vec 5 Fq) × Held L) : Below L (x.Reply × _) :=
    (fun r => (r.1, s.1, r.2)) <$> (calling E s.1).serve E s.1 x s.2
  After.through (laws Place.law Deal.Cell.law) host id none (fun i => do
      let A ← below (.ora (.inr (.a i.rho))); let a ← below (.ora (.inr (.main i.seed))); let a' ← below (.ora (.inr (.sub i.seed)))
      let c ← sample (unif (Fin (L.t 0 - 1) → RQ))
      pure (i, Table.above ⟨i, A, a, a'⟩, .start, ⟨.start 0 c, [], fun _ => none, fun _ => none⟩))
    (fun x s => if x.isEarly then host x s else pure (Tamper.any x, s)) (fun b s => (fill b s.1, s.2)) (·.shift)
    fun d s => (d.table s.1, { s.2.1 with deal := s.2.1.deal.dealt }, { s.2.2 with stock := s.2.2.stock.changed d.shares })
end Graupel.Reshare.Moves.Sums
