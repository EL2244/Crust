import Ogive.Statement.Front
import Ogive.Statement.Pairs.Game
/-! # Two pairs: the core and the front

The core holds the group B whose team lacks u, and its verdict is the flag of B. The front runs the other group on real values. For a party of B it runs the
chain on the flags and responses of the core at live places, if the coin is true, and it sends uniform strings for all other places. -/
noncomputable section
namespace Ogive.Pairs
open Classical Finset Function Common Real
variable {slots : Bool} {Γ : Setting}

/-! ## The core -/
/-- The rejection constant M of the row. -/
def M (ρ : Row) : ℝ := exp (ρ.lnMZ / (64 * ρ.V))
variable (slots Γ) in
def model : Core.Model Γ.ρ where
  f := .pairs slots
  Rest := Pair
  Kind := Unit
  Known := Unit
  cap := Γ.Qa
  trials := 2 ^ 12
  rest r := r
  check r s := Γ.ρ.Checked r ∧ Γ.ρ.Checked s
  known := pure ()
  hidden _ := {0}
  lead _ := 0
  shift := Γ.D.shift
  mix _ _ _ v := (Γ.ρ.bracket (half 768 false (v 0)), Γ.ρ.bracket (half 768 true (v 0)))
  rate _ _ _ _ _ := 1 / M Γ.ρ
  centre _ _ _ := 0
/-- The laws of the core, from the laws of a piece and a nonce. The verdict is Accept on uniform coins. -/
def laws (piece : PMF (Option Pair)) (nonce : Mat → PMF Pair) : Core.Laws (model slots Γ) :=
  ⟨piece, nonce, fun _ _ s _ _ c y => Γ.ρ.accept s c (y 0) <$> unif _⟩
variable (slots Γ) in
/-- With the samplers, and with exact draws. -/
def sampled : Core.Laws (model slots Γ) := laws Γ.D.piece Γ.D.nonceLaw
variable (slots Γ) in
def exact : Core.Laws (model slots Γ) := laws (some <$> Γ.ρ.dist.exact) Γ.ρ.exactNonce

/-! ## The front -/
namespace Front
open Ogive.Front
/-- The game's state, where the key holds the known piece at both groups. star is the image of the hidden piece, and live holds the flags of B at the live places
of an opened list. -/
structure State (slots : Bool) (Γ : Setting) extends Pairs.State slots Γ where (star : Vec 6 Fq) (live : Hash → Option (List Bool))
abbrev Code (slots : Bool) (Γ : Setting) := Ogive.Front.Code (.pairs slots) (model slots Γ)
def State.at {α : Type} (σ : State slots Γ) (i : Γ.Party) (step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)) :
    Code slots Γ (α × State slots Γ) := (fun r => (r.1, { σ with keepers := update σ.keepers i r.2 })) <$> step (σ.keepers i)
def Hid (_ : Seats slots Γ) (g : Fin 2) : Prop := g = hidden Γ
/-- The party lies in the team of B. -/
def InB (i : Γ.Party) : Prop := i ∈ Γ.team ↔ Γ.u ∉ Γ.team
variable (A : Mat) (t : Vec 6 Fq) (i : Γ.Party) (pid : Hash) (live : Option (List Bool)) (k : Keeper slots Γ)
def commit (a K : ℕ) : Code slots Γ (Option (Hash × (Fin 64 → Γ.ρ.Half) × Key) × Keeper slots Γ) := do
  let (r, k) ← Ogive.Front.commit A Hid i k pid a K
  match r, k.pools pid with
  | some r, some P => run do pure (some (r.1, r.2, (← link pid P.S (mateOf P.p)) + (← F (.link i (P.S (mateOf P.p)) pid))), k)
  | _, _ => pure (none, k)
/-- Open. An attempt is tossed in the core when its content is complete. -/
def «open» (a K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (x : Key) :
    Code slots Γ (Option (Salt × (Fin 4 → Salt)) × Keeper slots Γ) :=
  ((k.pools pid).filter fun P => P.more.string.getD x = x).elim (pure (none, k.setBlock (pid, a) none)) fun P =>
    (fun r => (r.1, if r.1.isSome then r.2.setPool pid { P with more.string := some x } else r.2)) <$>
      Ogive.Front.open A Hid i k pid a K cm sum (fun y => discard (Ogive.Front.toss (M := model slots Γ) () y)) fun _ => 0
/-- The response that the core releases for an attempt, or zero. -/
def released (x : Attempt) : Code slots Γ (Vec 5 ℤ) := do (·.getD 0) <$> core (.release (((← get).number (x.pid, x.j)).getD 0))
/-- Flags at a party of B, where live lists the flags at the live places. The fill is a fresh draw. -/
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
/-- Call at a party of B. Only live places are kept. -/
def «call» (d₁ : Hash) (n : ℕ) (value : Key) : Code slots Γ (Option (Option Resp) × Keeper slots Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid); let y ← need (l.more.chain.bind (·.kept n))
  test (y.sent ∧ value = y.shown ∧ y.flag)
  let z ← OptionT.lift (released y.x)
  pure (if slots then none else some (partOf P.p z), (k.setList d₁ none).release (l.places.drop (n + 1)))
/-- Runs a move of the game that reads neither the hidden piece nor t. -/
def plain (a : Rho × Mat) (m : Move slots Γ) (σ : State slots Γ) : Code slots Γ (m.Reply × State slots Γ) :=
  (fun r => (r.1, { σ with toState := r.2 })) <$> run (Pairs.answer a none m σ.toState)
def answer (a : Rho × Mat) : (m : Move slots Γ) → State slots Γ → Code slots Γ (m.Reply × State slots Γ)
  | .deal rest, σ => if σ.dealt then pure (none, σ) else
      (fun star => (star, { σ with dealt := true, key := star.map fun _ _ => rest, star := star.getD 0 })) <$> core (.deal rest)
  | .commit i pid b K, σ => if InB i then σ.at i fun k => commit a.2 i pid k b K else plain a (.commit i pid b K) σ
  | .open i pid b K cm sum link, σ => if InB i then
        if #(σ.attempts ∪ block pid b K) ≤ Γ.Qa then
          (fun r => (r.1, if r.1.isSome then { r.2 with attempts := σ.attempts ∪ block pid b K } else r.2)) <$>
            σ.at i fun k => «open» a.2 i pid k b K cm sum link
        else pure (none, σ)
      else plain a (.open i pid b K cm sum link) σ
  | .list i r, σ => orElse σ do
    let s ← need σ.key; let t := σ.star + image a.2 (s 0)
    let (reply, d₁, k) ← OptionT.mk (run (list (σ.keepers i) (.of a t) r).run)
    OptionT.lift do
      let log := ⟨i, d₁, r⟩ :: σ.log
      let live ← if AllListed log r.S d₁ then (k.lists d₁).elim (pure none) fun l => do
          (place d₁ l.mu (← run (each 2 (coinOf r.pid r.S d₁)))
            (fun x p => (·.1) <$> run (tested r.S a.2 s (hidden Γ + 1) x p.c)) l.places 0).run
        else pure none
      pure (reply, { σ with keepers := update σ.keepers i k, log := log, live := update σ.live d₁ live })
  | .flags i d₁ start n coin, σ => σ.key.elim (pure (none, σ)) fun s => let t := σ.star + image a.2 (s 0)
    σ.at i fun k => if InB i then flags a.2 t (σ.live d₁) k d₁ start n coin else run (Pairs.flags a.2 t s k d₁ start n coin)
  | .call i d₁ n value, σ => σ.key.elim (pure (none, σ)) fun s =>
    σ.at i fun k => if InB i then «call» k d₁ n value else run (Pairs.call a.2 s k d₁ n value)
  | m, σ => plain a m σ
end Front
/-- **The front.** It passes the forgery on. -/
def front (𝒜 : Adversary slots Γ) : Core.Caller (model slots Γ) := fun a => Prod.fst <$> (𝒜 a).serve
  (fun | .inl z, (σ, s) => (fun y => (y.1, σ, y.2)) <$> Ogive.Front.run (M := model slots Γ) z.answer s
       | .inr m, (σ, s) => (fun y => (y.1.1, y.1.2, y.2)) <$> Front.answer a m σ s)
  ((⟨.start, 0, fun _ => none⟩ : Front.State slots Γ), Ogive.Front.Shadow.start)
end Ogive.Pairs
