import Ogive.Statement.Oracles
/-! # The keeper of a party: pools, blocks, marks and lists

Sections 8 and 9 of specs/ogive.md, which both forms share. A request names a pool by pid and a list by d₁. A keeper stores no nonce, pad value or
coin: a step reads them again from the streams, which gives the same values. An attempt is free while the table free holds it, listed while a list
holds it, and else spent. Blocks and stages have room for 64 entries, and an exact length means that the entries past it are zero. Messages are the
formatted strings M' of FIPS 204. Each step runs whole, and the caps of the specification on what a keeper holds are left out, since an adversary can
refuse for them. -/
noncomputable section
namespace Ogive
open Classical Finset Function Common
variable {f : Form} {Γ : Setting} {α X Y : Type}

/-- A kept pool: its set, the party's place, the second toss (pid among two pairs), the number of attempts, the counter next, and what the form adds. -/
structure Pool (f : Form) (Γ : Setting) (X : Type) where (S : Seats f Γ) (p : Fin f.places) (toss : Hash) (J next : ℕ) (more : X)
inductive Block (f : Form) (Γ : Setting)
  | committed (K : ℕ) | opened (K : ℕ) (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (ct : Hash)
/-- An attempt: its pool and index, the toss of its pool, its opened sum and the content of its block. -/
structure Attempt where (pid : Hash) (j : ℕ) (toss : Hash) (w : Vec 6 Fq) (ct : Hash)
/-- An open list: the pool that it names, μ, its attempts in order, and what the form adds. -/
structure Listed (Y : Type) where (pid : Hash) (mu : Bytes) (places : List Attempt) (more : Y)
structure Keeper (f : Form) (Γ : Setting) (X Y : Type) where
  (seen : List Hash) (pools : Hash → Option (Pool f Γ X)) (blocks : Hash × ℕ → Option (Block f Γ)) (free : Hash × ℕ → Option Attempt)
  (lists : Hash → Option (Listed Y))
namespace Keeper
def empty : Keeper f Γ X Y := ⟨[], fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
variable (k : Keeper f Γ X Y)
/-- Keeps a pool, unless a pool of this name was kept before. -/
def keep (pid : Hash) (P : Pool f Γ X) : Keeper f Γ X Y :=
  if pid ∈ k.seen then k else { k with seen := pid :: k.seen, pools := update k.pools pid (some P) }
/-- Ends a pool, with its blocks, its free attempts and each list that names it or holds one of its attempts. -/
def drop (pid : Hash) : Keeper f Γ X Y := { k with
  pools := update k.pools pid none, blocks := fun x => if x.1 = pid then none else k.blocks x,
  free := fun x => if x.1 = pid then none else k.free x,
  lists := fun d => (k.lists d).filter fun l => l.pid ≠ pid ∧ ∀ x ∈ l.places, x.pid ≠ pid }
def setPool (pid : Hash) (P : Pool f Γ X) : Keeper f Γ X Y := { k with pools := update k.pools pid (some P) }
def setBlock (x : Hash × ℕ) (b : Option (Block f Γ)) : Keeper f Γ X Y := { k with blocks := update k.blocks x b }
def setList (d : Hash) (l : Option (Listed Y)) : Keeper f Γ X Y := { k with lists := update k.lists d l }
/-- Marks attempts as free. -/
def release (l : List Attempt) : Keeper f Γ X Y := { k with free := fun x => (l.find? fun a => (a.pid, a.j) = x) <|> k.free x }
end Keeper

/-! ## Steps that may refuse -/
abbrev Step (f : Form) (Γ : Setting) := OptionT (Code f Γ)
def up (p : Code f Γ α) : Step f Γ α := OptionT.lift p
section
variable {M : Type → Type 1} [Monad M]
def need (o : Option α) : OptionT M α := OptionT.mk (pure o)
def test (p : Prop) : OptionT M Unit := need (if p then some () else none)
/-- Runs a step. If it refuses, nothing is sent and the state is s. -/
def orElse {σ : Type} (s : σ) (step : OptionT M (α × σ)) : M (Option α × σ) := (·.elim (none, s) fun r => (some r.1, r.2)) <$> step.run
end
/-- The value x at the indices below n, and zero above. -/
def below [Zero α] {m : ℕ} (n : ℕ) (x : Fin m → α) : Fin m → α := fun t => if t.val < n then x t else 0

/-! ## Blocks -/
section Blocks
variable (A : Mat) (i : Γ.Party) (k : Keeper f Γ X Y) (pid : Hash)
/-- The nonce of the group g for an attempt, or none if its draw fails. -/
def nonce (S : Seats f Γ) (toss : Hash) (j : ℕ) (g : Fin f.groups) : Code f Γ (Option Pair) :=
  Γ.D.nonce A <$> stream pid S g (.nonce toss j)
/-- The value of this nonce, or none if its draw fails or, among three signers, the draw of its noise. -/
def drawn (S : Seats f Γ) (toss : Hash) (j : ℕ) (g : Fin f.groups) : Step f Γ Γ.ρ.Value := do
  let y ← OptionT.mk (nonce A pid S toss j g)
  if f = .three then discard (OptionT.mk (stream pid S g (.noise toss j)))
  pure (Γ.ρ.value (image A y))
def sdOf (a K : ℕ) : Code f Γ Salt := do F (.tag i (← H (.token pid a K i)))
/-- The first K pads, if none of them ran out. -/
def padsOf (K : ℕ) (x : Pads Γ) : Option (Fin 64 → Γ.ρ.Half) :=
  if ∀ t : Fin 64, t.val < K → (x t).isSome then some (below K fun t => (x t).getD 0) else none
/-- Commit, with (B0). If the pads run out the step aborts, and a failed draw ends the pool. -/
def commit (a K : ℕ) : Code f Γ (Option (Hash × (Fin 64 → Γ.ρ.Half)) × Keeper f Γ X Y) :=
  ((k.pools pid).filter fun P => 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ a ∧ a + K ≤ P.J).elim (pure (none, k)) fun P => do
    let k := k.setPool pid { P with next := a + K }
    let x ← H (.commit pid a K i (← sdOf i pid a K))
    (padsOf K x.2).elim (pure (none, k)) fun pad => do
      let v ← OptionT.run <| each 64 fun t => each f.groups fun g =>
        if t.val < K ∧ f.Holds P.p g then drawn A pid P.S P.toss (a + t) g else pure 0
      pure (v.elim (none, k.drop pid) fun v =>
        (some (x.1, below K fun t => Γ.ρ.part f (v t) P.p + pad t), k.setBlock (pid, a) (some (.committed K))))
/-- Open, with (B1). The reply is sd under the gates of all partners, and the party's own gate for each partner. -/
def «open» (a K : ℕ) (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap) :
    Code f Γ (Option (Salt × (Fin f.places → Salt)) × Keeper f Γ X Y) := orElse (k.setBlock (pid, a) none) do
  let P ← need (k.pools pid)
  let sd ← up (sdOf i pid a K)
  test (k.blocks (pid, a) = some (.committed K) ∧ sum = below K sum ∧ cm P.p = (← up (H (.commit pid a K i sd))).1)
  let ct ← up (H (.content pid P.S a K cm sum))
  let theirs ← up <| each f.places fun l => if f.Partners P.p l then F (.gate (P.S l) i ct) else pure 0
  let own ← up <| each f.places fun l => if f.Partners P.p l then F (.gate i (P.S l) ct) else pure 0
  pure ((sd + ∑ l, theirs l, own), k.setBlock (pid, a) (some (.opened K cm sum ct)))
/-- Take, with (B2). It sends nothing, and the reply says whether it passed. -/
def takeBlock (a K : ℕ) (sd : Fin f.places → Salt) : Code f Γ (Option Unit × Keeper f Γ X Y) := orElse (k.setBlock (pid, a) none) do
  let P ← need (k.pools pid)
  match k.blocks (pid, a) with
  | some (.opened K' cm sum ct) => do
    test (K' = K)
    let pad ← each f.places fun l => do let x ← up (H (.commit pid a K (P.S l) (sd l))); test (x.1 = cm l); need (padsOf K x.2)
    let w (t : Fin 64) := Γ.ρ.opened (sum t - f.add fun l => pad l t)
    pure ((), (k.setBlock (pid, a) none).release (((List.finRange 64).filter (·.val < K)).map fun t : Fin 64 => ⟨pid, a + t, P.toss, w t, ct⟩))
  | _ => failure
end Blocks

/-! ## Lists -/
/-- A List request: the pool, its set, the approvers, the number of slots, the attempts by pool and index, and the message. -/
structure Ask (f : Form) (Γ : Setting) where
  (pid : Hash) (S : Seats f Γ) (approvers : Finset Γ.Party) (w : ℕ) (places : List (Hash × ℕ)) (msg : Bytes)
/-- The test on the number of slots. -/
def Form.Slots : Form → ℕ → Prop | .pairs true, w => 1 ≤ w ∧ w ≤ 8 | _, w => w = 0
/-- List, with (L1) and (L2), up to the marks. The request is the approval (L3). ready is what the form adds to (L1), and start is the first value
of what it adds to a list. A refused List changes nothing. -/
def list (pk : PK) (k : Keeper f Γ X Y) (r : Ask f Γ) (ready : X → Prop) (start : Hash → Y) :
    Step f Γ (Hash × Pool f Γ X × Keeper f Γ X Y) := do
  let P ← need (k.pools r.pid)
  test (1 ≤ r.places.length ∧ r.places.length ≤ 64 ∧ r.S = P.S ∧ r.approvers ⊆ univ.image P.S ∧ #r.approvers = Γ.T ∧ f.Slots r.w ∧ ready P.more)
  let l ← need (r.places.mapM k.free)
  test (r.places.Nodup ∧ ∀ x ∈ r.places, ∃ P' ∈ k.pools x.1, P'.S = P.S)
  let mu ← up (digest fips pk r.msg)
  let d₁ ← up (H (.list r.pid P.S r.approvers r.w mu (l.map fun x => (x.j, x.ct))))
  test (k.lists d₁ = none)
  pure (d₁, P, { k.setList d₁ (some ⟨r.pid, mu, l, start d₁⟩) with free := fun x => if x ∈ r.places then none else k.free x })
/-- The half of the party at the place l for the group g. -/
def halfOf (pid : Hash) (S : Seats f Γ) (d₁ : Hash) (g : Fin f.groups) (l : Fin f.places) : Code f Γ Key := stream pid S g (.half d₁ (S l))
/-- The sum of both halves of a group. -/
def halves (pid : Hash) (S : Seats f Γ) (d₁ : Hash) (g : Fin f.groups) : Code f Γ Key :=
  (∑ l, · l) <$> each f.places fun l => if f.Holds l g then halfOf pid S d₁ g l else pure 0
/-- Pick, for the place n of a list. -/
def pick (A : Mat) (t : Vec 6 Fq) (d₁ : Hash) (l : Listed Y) (coin : Fin f.groups → Key) (n : ℕ) : Step f Γ (Attempt × Pick) := do
  let x ← need l.places[n]?
  let y ← OptionT.mk (H (.shift coin d₁ n))
  pure (x, ← OptionT.mk (Γ.ρ.steer f fips A t l.mu x.w y))
/-- The places with a pick among the n places from start on, each with its number in the list. -/
def picks (A : Mat) (t : Vec 6 Fq) (d₁ : Hash) (l : Listed Y) (coin : Fin f.groups → Key) (start n : ℕ) :
    Code f Γ (List (ℕ × Attempt × Pick)) :=
  List.reduceOption <$> (List.range' start n).mapM fun m => Option.map (m, ·) <$> (pick A t d₁ l coin m).run

/-! ## The win -/
/-- A List that an honest party answered. -/
structure Entry (f : Form) (Γ : Setting) where (i : Γ.Party) (d₁ : Hash) (r : Ask f Γ)
/-- A list opens when all honest parties of its set have answered its List. No opened list holds the message. -/
def Unopened (log : List (Entry f Γ)) (msg : Bytes) : Prop :=
  ¬ ∃ e ∈ log, e.r.msg = msg ∧ ∀ l, e.r.S l ≠ Γ.u → (⟨e.r.S l, e.d₁, e.r⟩ : Entry f Γ) ∈ log
/-- Fewer than T parties are corrupt or approved the message. -/
def Unapproved (log : List (Entry f Γ)) (msg : Bytes) : Prop :=
  #{i | i = Γ.u ∨ ∃ e ∈ log, e.i = i ∧ e.r.msg = msg ∧ i ∈ e.r.approvers} < Γ.T
/-- A formatted message and a decoded signature. -/
abbrev Forgery := Bytes × Sig
/-- What a win asks of the forged message. -/
abbrev Goal (f : Form) (Γ : Setting) := List (Entry f Γ) → Bytes → Prop
/-- The stock verifier accepts, and the message is new. -/
def wins (new : Goal f Γ) (pk : PK) (log : List (Entry f Γ)) (o : Forgery) : Code f Γ Bool :=
  (fun ok => decide (ok ∧ new log o.1)) <$> accepts fips 55 pk o.1 o.2
/-- The adversary makes at most q calls of oracles and at most n other moves. -/
def Counted {Q : Type} {R : Ora f Γ ⊕ Q → Type} (𝒜 : Rho × Mat → Prog (Ora f Γ ⊕ Q) R Forgery) (q n : ℕ) : Prop :=
  (∀ a, Law.Calls Sum.isLeft (𝒜 a) q) ∧ Sends Sum.isLeft 𝒜 n
/-- Q_h: the adversary's calls, and 2^13 calls for each other move and for the verdict. So it also counts tests and showings. -/
def hashes (q n : ℕ) : ℕ := q + 2 ^ 13 * (n + 1)
end Ogive
