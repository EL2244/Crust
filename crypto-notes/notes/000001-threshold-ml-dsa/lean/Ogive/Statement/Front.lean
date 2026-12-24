import Ogive.Statement.Core
import Ogive.Statement.Keeper
/-! # The front for two pairs: its table, and its steps on blocks and lists (the front for three signers takes failLaw alone from here)

A front turns an adversary of a game into a caller of the core (in proofs/ogive.md, Games 1 and 6 for three signers, and 1 and 5 for two pairs). It passes calls of the
hash of FIPS 204 down, and keeps a table
for all other oracles. It runs the parties' own code on this table wherever no hidden nonce, count or verdict is read. A party of a hidden group sends uniform
strings at Commit. When a content is complete, the front reads the pads of the other places from its table, asks the core for the values of the
hidden nonces, and writes the pads that fit. When a list opens, it places the live attempts in order and writes their shifts. -/
noncomputable section
namespace Ogive.Front
open Classical Finset Function Common
variable {f : Form} {Γ : Setting} {M : Core.Model Γ.ρ} {α X Y : Type}

/-- The table, whether the draws of a hidden group fail, what a Commit sent, who sent Open on which content, the number of tosses, the number of an
attempt in the core, and the attempts of complete and extractable contents. -/
structure Shadow (f : Form) (Γ : Setting) where
  (table : (z : Side f Γ) → Option z.Ans) (fails : Hash × ℕ × Fin f.groups → Option Bool)
  (sent : Γ.Party × Hash × ℕ → Option (Hash × (Fin 64 → Γ.ρ.Half))) (opens : List (Γ.Party × Hash)) (tosses : ℕ)
  (number : Hash × ℕ → Option ℕ) (ready : List (Hash × ℕ))
def Shadow.start : Shadow f Γ := ⟨fun _ => none, fun _ => none, fun _ => none, [], 0, fun _ => none, []⟩
abbrev Below (M : Core.Model Γ.ρ) := Prog (Core.Call M) Core.Call.Reply
abbrev Code (f : Form) (M : Core.Model Γ.ρ) := StateT (Shadow f Γ) (Below M)
def core (c : Core.Call M) : Code f M c.Reply := (call c : Below M _)
def draw (p : PMF α) : Code f M α := (sample p : Below M _)
def write (x : Point f Γ) (v : x.Ans) : Code f M Unit := modify fun s => { s with table := update s.table (.inl x) (some v) }
/-- The answer to a call of honest code. A value of the table is drawn at the first call. -/
def look : (z : Ora f Γ) → Code f M z.Ans
  | .inl y => core (.hash y)
  | .inr z => do ((← get).table z).elim (do let v ← draw z.law; modify fun s => { s with table := update s.table z (some v) }; pure v) pure
/-- Runs honest code. -/
def run (p : Ogive.Code f Γ α) : Code f M α := p.serve look
/-- Tosses the attempt x in the core, and notes its number. -/
def toss (k : M.Kind) (x : Hash × ℕ) : Code f M (Option M.Known) := do
  let r ← core (.toss k)
  if r.isSome then modify fun s => { s with tosses := s.tosses + 1, number := update s.number x (some s.tosses) }
  pure r

variable (A : Mat) (hid : Seats f Γ → Fin f.groups → Prop)
/-- The place lies in a hidden group. -/
def Inner (S : Seats f Γ) (p : Fin f.places) : Prop := ∃ g, hid S g ∧ f.Holds p g
/-- Whether the draw of a nonce fails or, among three signers, that of its noise. This reads no secret. -/
def failLaw (f : Form) (Γ : Setting) (A : Mat) : PMF Bool := do
  pure ((Γ.D.nonce A (← Γ.D.coins)).isNone ∨ f = .three ∧ (← Γ.D.noise).isNone)
def fails (x : Hash × ℕ × Fin f.groups) : Code f M Bool := do
  ((← get).fails x).elim (do let b ← draw (failLaw f Γ A); modify fun s => { s with fails := update s.fails x (some b) }; pure b) pure
variable (i : Γ.Party) (k : Keeper f Γ X Y) (pid : Hash)
/-- Commit at a place of a hidden group. -/
def commit (a K : ℕ) : Code f M (Option (Hash × (Fin 64 → Γ.ρ.Half)) × Keeper f Γ X Y) :=
  ((k.pools pid).filter fun P => 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ a ∧ a + K ≤ P.J).elim (pure (none, k)) fun P => do
    let k := k.setPool pid { P with next := a + K }
    let x ← draw (commitLaw Γ)
    (padsOf K x.2).elim (pure (none, k)) fun parts => do
      let bad ← each 64 fun t => each f.groups fun g => if t.val < K ∧ f.Holds P.p g then
        (if hid P.S g then fails A (pid, a + t, g) else Option.isNone <$> run (drawn A pid P.S P.toss (a + t) g).run) else pure false
      if ∃ t g, bad t g then pure (none, k.drop pid) else do
        modify fun s => { s with sent := update s.sent (i, pid, a) (some (x.1, parts)) }
        pure (some (x.1, parts), k.setBlock (pid, a) (some (.committed K)))
/-- The completion of a content. first is run for each attempt before the core is asked, and slot names the number under which the core lists a hidden
group. -/
def complete (P : Pool f Γ X) (a K : ℕ) (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (first : Hash × ℕ → Code f M Unit)
    (slot : Fin f.groups → Fin 3) : Code f M Unit := do
  let s ← get
  let Found (l : Fin f.places) (pad : Fin 64 → Γ.ρ.Half) : Prop :=
    ∃ sd x, s.table (.inl (.commit pid a K (P.S l) sd)) = some (cm l, x) ∧ padsOf K x = some pad
  let strings (l : Fin f.places) : Fin 64 → Γ.ρ.Half :=
    if Inner hid P.S l then (s.sent (P.S l, pid, a)).elim 0 (·.2) else if h : ∃ pad, Found l pad then h.choose else 0
  let v ← each 64 fun t => if t.val < K then do
      first (pid, a + t)
      let v ← core (.complete (((← get).number (pid, a + t)).getD 0) (sum t - f.add fun l => strings l t))
      each f.groups fun g => if hid P.S g then pure (v.getD 0 (slot g)) else (·.getD 0) <$> run (drawn A pid P.S P.toss (a + t) g).run
    else pure 0
  discard <| each f.places fun l => if Inner hid P.S l then do
      let rest ← draw (commitLaw Γ)
      write (.commit pid a K (P.S l) (← run (sdOf (P.S l) pid a K)))
        (cm l, fun t => if t.val < K then some (strings l t - Γ.ρ.part f (v t) l) else rest.2 t)
    else pure ()
  if ∀ l, ¬ Inner hid P.S l → ∃ pad, Found l pad then modify fun s => { s with ready := (List.range K).map (pid, a + ·) ++ s.ready }
/-- Open at a place of a hidden group. The last one on a content completes it. -/
def «open» (a K : ℕ) (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (first : Hash × ℕ → Code f M Unit) (slot : Fin f.groups → Fin 3) :
    Code f M (Option (Salt × (Fin f.places → Salt)) × Keeper f Γ X Y) := orElse (k.setBlock (pid, a) none) do
  let P ← need (k.pools pid)
  test (k.blocks (pid, a) = some (.committed K) ∧ sum = below K sum ∧ some (cm P.p) = ((← get).sent (i, pid, a)).map (·.1))
  OptionT.lift do
    let ct ← run (H (.content pid P.S a K cm sum))
    let theirs ← run (each f.places fun l => if f.Partners P.p l then F (.gate (P.S l) i ct) else pure 0)
    let own ← run (each f.places fun l => if f.Partners P.p l then F (.gate i (P.S l) ct) else pure 0)
    modify fun s => { s with opens := (i, ct) :: s.opens }
    if ∀ l, Inner hid P.S l → (P.S l, ct) ∈ (← get).opens then complete A hid pid P a K cm sum first slot
    pure (((← run (sdOf i pid a K)) + ∑ l, theirs l, own), k.setBlock (pid, a) (some (.opened K cm sum ct)))
/-- The opening of a list. It places the attempts in order up to the first pass, and writes their shifts under the true coin. also says whether
the known side passes too. The result lists the verdicts of the core at the live places, and is none if an attempt cannot be placed. -/
def place (d₁ : Hash) (mu : Bytes) (coin : Fin f.groups → Key) (also : Attempt → Pick → Code f M Bool) :
    List Attempt → ℕ → OptionT (Code f M) (List Bool)
  | [], _ => pure []
  | x :: l, n => do
    let s ← OptionT.lift get
    test ((x.pid, x.j) ∈ s.ready)
    let (u, p, b) ← OptionT.mk (core (.place (← need (s.number (x.pid, x.j))) mu))
    OptionT.lift (write (.shift coin d₁ n) u)
    if b ∧ (← OptionT.lift (p.elim (pure false) (also x))) then pure [b] else (b :: ·) <$> place d₁ mu coin also l (n + 1)
/-- All honest parties of the set have answered List on d₁. -/
def AllListed (log : List (Entry f Γ)) (S : Seats f Γ) (d₁ : Hash) : Prop := ∀ l, S l ≠ Γ.u → ∃ e ∈ log, e.i = S l ∧ e.d₁ = d₁
end Ogive.Front
