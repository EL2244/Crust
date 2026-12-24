import Ogive.Proof.Plan.PairsHosts
/-! # Two pairs: the front, with a name for each draw that a table or the core keeps -/
noncomputable section
namespace Ogive.Pairs.Sym.Named
open Classical Finset Function Common Common.Hop
open Ogive.Front (Shadow Inner AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α : Type}
abbrev Below (slots : Bool) (Γ : Setting) := Prog (Low slots Γ) Low.Reply
abbrev Code (slots : Bool) (Γ : Setting) := StateT (Shadow (.pairs slots) Γ) (Below slots Γ)
abbrev Keeper (slots : Bool) (Γ : Setting) := Pairs.Keeper slots Γ
def low (c : Low slots Γ) : Code slots Γ c.Reply := (Common.call c : Below slots Γ _)
def draw (p : PMF α) : Code slots Γ α := (sample p : Below slots Γ _)
def write (x : Point slots Γ) (v : x.Ans) : Code slots Γ Unit := modify fun s => { s with table := update s.table (.inl x) (some v) }
def look : (z : Ora slots Γ) → Code slots Γ z.Ans
  | .inl y => low (.hash y)
  | .inr z => do ((← get).table z).elim (do let v ← low (.cell (.base (.inr z))); modify fun s => { s with table := update s.table z (some v) }; pure v) pure
def run (p : Pairs.Code slots Γ α) : Code slots Γ α := p.serve look
def toss (x : Hash × ℕ) : Code slots Γ (Option Unit) := do
  let r ← low .toss
  if r.isSome then modify fun s => { s with tosses := s.tosses + 1, number := update s.number x (some s.tosses) }
  pure r
def fails (S : Seats slots Γ) (x : Hash × ℕ × Fin 2) : Code slots Γ Bool := do
  ((← get).fails x).elim (do let b ← low (.cell (.fail x.1 S x.2.1)); modify fun s => { s with fails := update s.fails x (some b) }; pure b) pure
section Steps
variable (A : Mat) (t : Vec 6 Fq) (i : Γ.Party) (pid : Hash) (live : Option (List Bool)) (k : Keeper slots Γ)
def commit₀ (a K : ℕ) : Code slots Γ (Option (Hash × (Fin 64 → Γ.ρ.Half)) × Keeper slots Γ) :=
  ((k.pools pid).filter fun P => 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ a ∧ a + K ≤ P.J).elim (pure (none, k)) fun P => do
    let k := k.setPool pid { P with next := a + K }
    let x ← low (.cell (.first pid P.S P.p a K))
    (padsOf K x.2).elim (pure (none, k)) fun parts => do
      let bad ← each 64 fun t => each (Form.pairs slots).groups fun g => if t.val < K ∧ (Form.pairs slots).Holds P.p g then
        (if Hid P.S g then fails P.S (pid, a + t, g) else Option.isNone <$> run (drawn A pid P.S P.toss (a + t) g).run) else pure false
      if ∃ t g, bad t g then pure (none, k.drop pid) else do
        modify fun s => { s with sent := update s.sent (i, pid, a) (some (x.1, parts)) }
        pure (some (x.1, parts), k.setBlock (pid, a) (some (.committed K)))
def complete (P : Pool slots Γ) (a K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) : Code slots Γ Unit := do
  let s ← get
  let v ← each 64 fun t => if t.val < K then do
      discard (toss (pid, a + t))
      let v ← low (.complete pid P.S (a + t) (((← get).number (pid, a + t)).getD 0) (sum t - (Form.pairs slots).add fun l => strings pid P.S s a K cm l t))
      each (Form.pairs slots).groups fun g => if Hid P.S g then pure (v.getD 0 0) else (·.getD 0) <$> run (drawn A pid P.S P.toss (a + t) g).run
    else pure 0
  discard <| each (Form.pairs slots).places fun l => if Inner (f := .pairs slots) Hid P.S l then do
      let rest ← low (.cell (.rest pid P.S l a K))
      write (.commit pid a K (P.S l) (← run (sdOf (P.S l) pid a K)))
        (cm l, fun t => if t.val < K then some (strings pid P.S s a K cm l t - Γ.ρ.part (.pairs slots) (v t) l) else rest.2 t)
    else pure ()
  if ∀ l, ¬ Inner (f := .pairs slots) Hid P.S l → ∃ pad, Found (P.S l) pid s a K (cm l) pad then
    modify fun s => { s with ready := (List.range K).map (pid, a + ·) ++ s.ready }
def open₀ (a K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) : Code slots Γ (Option (Salt × (Fin 4 → Salt)) × Keeper slots Γ) :=
  orElse (k.setBlock (pid, a) none) do
    let P ← need (k.pools pid)
    test (k.blocks (pid, a) = some (.committed K) ∧ sum = below K sum ∧ some (cm P.p) = ((← get).sent (i, pid, a)).map (·.1))
    OptionT.lift do
      let ct ← run (H (.content pid P.S a K cm sum))
      let theirs ← run (each (Form.pairs slots).places fun l => if (Form.pairs slots).Partners P.p l then F (.gate (P.S l) i ct) else pure 0)
      let own ← run (each (Form.pairs slots).places fun l => if (Form.pairs slots).Partners P.p l then F (.gate i (P.S l) ct) else pure 0)
      modify fun s => { s with opens := (i, ct) :: s.opens }
      if ∀ l, Inner (f := .pairs slots) Hid P.S l → (P.S l, ct) ∈ (← get).opens then complete A pid P a K cm sum
      pure (((← run (sdOf i pid a K)) + ∑ l, theirs l, own), k.setBlock (pid, a) (some (.opened K cm sum ct)))
def place (S : Seats slots Γ) (d₁ : Hash) (mu : Bytes) (coin : Fin 2 → Key) (also : Attempt → Pick → Code slots Γ Bool) :
    List Attempt → ℕ → OptionT (Code slots Γ) (List Bool)
  | [], _ => pure []
  | x :: l, n => do
    let s ← OptionT.lift get
    test ((x.pid, x.j) ∈ s.ready)
    let (u, p, b) ← OptionT.mk (low (.place x.pid S x.j pid d₁ (coin (hidden Γ + 1)) n (← need (s.number (x.pid, x.j))) mu))
    OptionT.lift (write (.shift coin d₁ n) u)
    if b ∧ (← OptionT.lift (p.elim (pure false) (also x))) then pure [b] else (b :: ·) <$> place S d₁ mu coin also l (n + 1)
def commit (a K : ℕ) : Code slots Γ (Option (Hash × (Fin 64 → Γ.ρ.Half) × Key) × Keeper slots Γ) := do
  let (r, k) ← commit₀ A i pid k a K
  match r, k.pools pid with
  | some r, some P => run do pure (some (r.1, r.2, (← link pid P.S (mateOf P.p)) + (← F (.link i (P.S (mateOf P.p)) pid))), k)
  | _, _ => pure (none, k)
def «open» (a K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (x : Key) :
    Code slots Γ (Option (Salt × (Fin 4 → Salt)) × Keeper slots Γ) :=
  ((k.pools pid).filter fun P => P.more.string.getD x = x).elim (pure (none, k.setBlock (pid, a) none)) fun P =>
    (fun r => (r.1, if r.1.isSome then r.2.setPool pid { P with more.string := some x } else r.2)) <$> open₀ A i pid k a K cm sum
def released (x : Attempt) : Code slots Γ (Vec 5 ℤ) := do (·.getD 0) <$> low (.release (((← get).number (x.pid, x.j)).getD 0))
def flags (d₁ : Hash) (start n : ℕ) (coin : Option (Fin 2 → Key)) :
    Code slots Γ (Option (Option (Key × Key) × Bodies) × Keeper slots Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid); let x := P.more.string.getD 0; let live ← need live
  test (start = l.more.chain.elim 0 (·.done) ∧ 1 ≤ n ∧ start + n ≤ l.places.length ∧ (slots → n = l.places.length))
  let (first, c) ← OptionT.mk (run (enter l.pid P.S P.p x d₁ l.more.chain coin).run)
  OptionT.lift do
    let places ← run (picks A t d₁ l c.coin start n)
    let real ← run (each 2 (coinOf l.pid P.S d₁))
    let alive := places.filter fun y => c.coin = real ∧ y.1 < live.length
    let z ← each 64 fun m => l.places[m.val]?.elim (pure 0) fun x => if live[m.val]? = some true then released x else pure 0
    let fill ← if l.more.w = 0 then pure 0 else
      (fun y => (below places.length y.1, below places.length y.2.1, below l.more.w y.2.2)) <$> draw (unif Bodies)
    let (out, c) ← run (bodies l.pid P.S P.p x l.more.w (fun y => pure (live.getD y.1 false, if h : y.1 < 64 then z ⟨y.1, h⟩ else 0)) alive 0 0 fill c)
    let u ← draw (unif (Word × (Fin 64 → Key)))
    let dead (m : Fin 64) : Prop := alive.length ≤ m ∧ m < places.length
    pure ((first, fun m => if dead m then u.1 m else out.1 m, fun m => if dead m then u.2 m else out.2.1 m, out.2.2),
      k.setList d₁ (some { l with more.chain := some { c with done := start + n } }))
def «call» (d₁ : Hash) (n : ℕ) (value : Key) : Code slots Γ (Option (Option Resp) × Keeper slots Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid); let y ← need (l.more.chain.bind (·.kept n))
  test (y.sent ∧ value = y.shown ∧ y.flag)
  let z ← OptionT.lift (released y.x)
  pure (if slots then none else some (partOf P.p z), (k.setList d₁ none).release (l.places.drop (n + 1)))
end Steps
def stepAt (σ : Front.State slots Γ) (i : Γ.Party) (step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)) :
    Code slots Γ (α × Front.State slots Γ) := (fun r => (r.1, { σ with keepers := update σ.keepers i r.2 })) <$> step (σ.keepers i)
def plain (a : Rho × Mat) (m : Move slots Γ) (σ : Front.State slots Γ) : Code slots Γ (m.Reply × Front.State slots Γ) :=
  (fun r => (r.1, { σ with toState := r.2 })) <$> run (Pairs.answer a none m σ.toState)
def answer (a : Rho × Mat) : (m : Move slots Γ) → Front.State slots Γ → Code slots Γ (m.Reply × Front.State slots Γ)
  | .deal rest, σ => if σ.dealt then pure (none, σ) else
      (fun star => (star, { σ with dealt := true, key := star.map fun _ _ => rest, star := star.getD 0 })) <$> low (.deal rest)
  | .commit i pid b K, σ => if InB i then stepAt σ i fun k => commit a.2 i pid k b K else plain a (.commit i pid b K) σ
  | .open i pid b K cm sum link, σ => if InB i then
        if #(σ.attempts ∪ block pid b K) ≤ Γ.Qa then
          (fun r => (r.1, if r.1.isSome then { r.2 with attempts := σ.attempts ∪ block pid b K } else r.2)) <$>
            stepAt σ i fun k => «open» a.2 i pid k b K cm sum link
        else pure (none, σ)
      else plain a (.open i pid b K cm sum link) σ
  | .list i r, σ => orElse σ do
    let s ← need σ.key; let t := σ.star + image a.2 (s 0)
    let (reply, d₁, k) ← OptionT.mk (run (list (σ.keepers i) (.of a t) r).run)
    OptionT.lift do
      let log := ⟨i, d₁, r⟩ :: σ.log
      let live ← if AllListed log r.S d₁ then (k.lists d₁).elim (pure none) fun l => do
          (place r.pid r.S d₁ l.mu (← run (each 2 (coinOf r.pid r.S d₁)))
            (fun x p => (·.1) <$> run (tested r.S a.2 s (hidden Γ + 1) x p.c)) l.places 0).run
        else pure none
      pure (reply, { σ with keepers := update σ.keepers i k, log := log, live := update σ.live d₁ live })
  | .flags i d₁ start n coin, σ => σ.key.elim (pure (none, σ)) fun s => let t := σ.star + image a.2 (s 0)
    stepAt σ i fun k => if InB i then flags a.2 t (σ.live d₁) k d₁ start n coin else run (Pairs.flags a.2 t s k d₁ start n coin)
  | .call i d₁ n value, σ => σ.key.elim (pure (none, σ)) fun s =>
    stepAt σ i fun k => if InB i then «call» k d₁ n value else run (Pairs.call a.2 s k d₁ n value)
  | m, σ => plain a m σ
abbrev All (slots : Bool) (Γ : Setting) := Front.State slots Γ × Shadow (.pairs slots) Γ
def reply (a : Rho × Mat) : (x : Ora slots Γ ⊕ Move slots Γ) → All slots Γ → Below slots Γ (Reply slots Γ x × All slots Γ)
  | .inl z, (σ, s) => (fun y => (y.1, σ, y.2)) <$> run z.answer s
  | .inr m, (σ, s) => (fun y => (y.1.1, y.1.2, y.2)) <$> answer a m σ s
variable (a : Rho × Mat) (s : Pair)
/-- The verdict of the core, if no named cell stood for two draws. -/
def verdict (o : Forgery) (σ : Deep slots Γ) : OnCells slots Γ Bool := σ.1.key.elim (pure false) fun r => do
  let pk : PK := .of a (image a.2 s + image a.2 r); let hash (y : Bytes) : OnCells slots Γ Out := cell (.base (.inl y))
  pure (decide ((← accepts hash 55 pk o.1 o.2) ∧ (← digest hash pk o.1) ∉ σ.1.placed ∧ (model slots Γ).check r s ∧ σ.2.Nodup))
def game : Game Unit (Reply slots Γ) Forgery :=
  .on (Cell.law a.2) (pure ((), ((⟨.start, 0, fun _ => none⟩, .start) : All slots Γ), ((⟨none, [], []⟩, []) : Deep slots Γ)))
    (fun x σ => (fun r => (r.1.1, r.1.2, r.2)) <$> (reply a x σ.1).serve (host a.2 s) σ.2) fun o σ => verdict a s o σ.2
end Ogive.Pairs.Sym.Named
