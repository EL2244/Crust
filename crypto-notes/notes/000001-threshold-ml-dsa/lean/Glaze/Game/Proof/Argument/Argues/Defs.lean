import Glaze.Game.Statement.Extract
import Glaze.Game.Proof.Argument.Argues.Tools
import Common.KeyOnly.Proof.Fixed
/-! # The environment that runs the whole protocol around the argument

The hash and the oracles of the pool are fixed functions `g`. The environment runs the adversary, the set-up, the coins and the steps of the
honest parties, and sends each call of the board out as a use of the argument. -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting}

abbrev Hash (Γ : Setting) := Bytes ⊕ Ora Γ ⊕ Ora₂ Γ
abbrev Fixed (Γ : Setting) := (y : Hash Γ) → Hashes₂ Γ y
/-- A program that calls coins and board alone. -/
abbrev Asks (Γ : Setting) := Prog (Ask₂ Γ) Ask₂.Ans
variable (g : Fixed Γ) (C : Finset (Party Γ.ρ))
def fixing : (y : Hash Γ ⊕ Ask₂ Γ) → Asks Γ (Two (Hashes₂ Γ) Ask₂.Ans y) | .inl y => pure (g y) | .inr x => call x
/-- A step of a party at the fixed oracles. -/
def stepAt (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : Asks Γ (Said₂ Γ × State₂ Γ) :=
  (step₂ i run x s).via (fixing g)
/-- Each toss gives a tame matrix. -/
def Fixed.Tame : Prop := ∀ seed l n, Game.Tame (Twist.rounded (R := Γ.R) (g (.inr (.inr (.tossOut seed l n)))))

/-! ## The environment -/
abbrev User (Γ : Setting) := Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ)
def use (x : Use Γ) : User Γ x.Ans := call (R := Uses Γ) (.inr x)
/-- The number of blocks of a pool. -/
def blocks (z : Ideal Γ) (id : B32) : ℕ := (z.coins id).elim 0 (·.blocks)
def filled (e : ℕ → Option Leaf) (n : ℕ) : Leaf := (e n).getD (⟨0, 0, 0, 0⟩, 0)
/-- How the calls of a step of party `i` are answered. The state holds the coins and the opening that the party sends. -/
def using' (i : Party Γ.ρ) (os : Party Γ.ρ → Option Opening) :
    (x : Ask₂ Γ) → Ideal Γ × Option Opening → User Γ (x.Ans × Ideal Γ × Option Opening)
  | .take id S B, s => (fun r => (r.1, r.2, s.2)) <$> sample (ideal₂ (· ∈ C) (some i) (.take id S B) s.1)
  | .commit id e, s => (·, s) <$> use (.commit id i (blocks s.1 id) (filled e))
  | .accept r, s => (·, s) <$> use (.accept r (blocks s.1 r.1))
  | .prove r c radius, s => (fun o : Option Opening => (o.isSome, s.1, o)) <$> use (.prove r.1 i c radius)
  | .verify r c, s => (os r.2.1).elim (pure (false, s)) fun o => (·, s) <$> use (.verify r c o)
  | .make .., s | .bind .., s => pure ((), s)
/-- The log, the states of the parties and the coins. -/
structure Run (Γ : Setting) where (log : Log (scheme₃ Γ)) (state : Party Γ.ρ → State₂ Γ) (coins : Ideal Γ)
abbrev Input (Γ : Setting) := Command (types Γ) ⊕ In₂ Γ × (Party Γ.ρ → Option Opening)
/-- The input without the openings, and the openings. -/
abbrev Input.bare (x : Input Γ) : Command (types Γ) ⊕ In₂ Γ := x.map id (·.1)
abbrev Input.came (x : Input Γ) : Party Γ.ρ → Option Opening := x.elim (fun _ _ => none) (·.2)
variable (Qa Qs Qr : ℕ)
/-- The step may run. -/
def May (w : Log (scheme₃ Γ)) (i : Party Γ.ρ) (run : ℕ) (x : Input Γ) : Prop :=
  i ∉ C ∧ (model₃ Γ Qa Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
def Run.stepped (w : Run Γ) (i : Party Γ.ρ) (run : ℕ) (x : Input Γ) (y : Said₂ Γ × Option Opening) (s : State₂ Γ) (z : Ideal Γ) : Run Γ :=
  ⟨w.log.add (.step i run x y []), update w.state i s, z⟩
/-- How the environment answers the moves of the adversary. -/
def hosting : (x : Move (scheme₃ Γ)) → Run Γ → User Γ (x.Reply × Run Γ)
  | .oracle (.inl x), w => pure (g (.inl x), w)
  | .oracle (.inr (.inl z)), w => pure (g (.inr z), w)
  | .oracle (.inr (.inr z)), w => (·, w) <$> call (R := Uses Γ) (.inl z)
  | .corrupt _, w => pure (none, w)
  | .ideal c x, w => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, { w with coins := r.2 })) <$> sample (ideal₂ (· ∈ C) c x.1 w.coins)
      else pure (none, w)
  | .step i run x, w => if May C Qa Qs Qr w.log i run x then
      if Empty₃ x then pure (some ((.inner .refused, none), []), w.stepped i run x (.inner .refused, none) (w.state i) w.coins) else
      (fun r => (some ((r.1.1, r.2.2), []), w.stepped i run x (r.1.1, r.2.2) r.1.2 r.2.1)) <$>
        (stepAt g i run (Input.bare x) (w.state i)).serve (using' C i (Input.came x)) (w.coins, none)
    else pure (none, w)
/-- The public output of the set-up and the first states. -/
def first (Γ : Setting) : PMF ((types Γ).Pub × (Party Γ.ρ → State₂ Γ)) := do
  let a ← Common.unif (Rho × Mat); let d ← given (deal Γ.ρ) Γ.Δ.pass; let K ← Common.unif _
  let k : Public := (a, image a.2 d.secret)
  pure ((k, d.estimate ∅), fun i => (dealt k d K i, fun _ => none))
/-- The forgery is valid and new in the log `w`. -/
def Won {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (M : Model S) (f : Forgery (types Γ)) (w : Log S) : Prop :=
  (acc (fun x => g (.inl x)) f.origin.key f.msg f.sig ∧ M.Protects w (strictAt 0) f.origin) ∧ M.New w w.Approved false 0 f
/-- What the adversary is given. -/
def handed (u : (types Γ).Pub × (Party Γ.ρ → State₂ Γ)) : (types Γ).Pub × (Party Γ.ρ → Option (scheme₃ Γ).State) :=
  (u.1, fun i => if i ∈ C then some (u.2 i, 0, fun _ => none) else none)
def Run.start (u : (types Γ).Pub × (Party Γ.ρ → State₂ Γ)) : Run Γ := ⟨⟨u.1, C.toList.map .corrupt⟩, u.2, {}⟩
/-- **The environment.** -/
def around (A : Adversary (scheme₃ Γ) (Forgery (types Γ))) : User Γ Prop := do
  let u ← sample (first Γ)
  (fun r => Won g (model₃ Γ Qa Qs Qr) r.1 r.2.log) <$> (A (handed C u)).serve (hosting g C Qa Qs Qr) (.start C u)

/-! ## The ghost: coins and notes on uses -/
abbrev Ghost (Γ : Setting) := Ideal Γ × Noted Γ
/-- Party `i` took its coins of the pool. -/
def Took (z : Ideal Γ) (id : B32) (i : Party Γ.ρ) : Prop := ∃ q, z.coins id = some q ∧ i ∈ q.taken
variable (cap : ℕ) (i : Party Γ.ρ)
/-- A call of party `i` is an allowed use. -/
def Ready : Ask₂ Γ → Ghost Γ → Prop
  | .commit id e, G => Took G.1 id i ∧ G.2.Allows C cap (.commit id i (blocks G.1 id) (filled e))
  | .accept r, G => G.2.Allows C cap (.accept r (blocks G.1 r.1))
  | .prove r c radius, G => G.2.Allows C cap (.prove r.1 i c radius)
  | .verify r c, G => Took G.1 r.1 i ∧ G.2.size r.1 = some (blocks G.1 r.1) ∧ r ∈ G.2.accepted ∧ Game.Tame c.w.rounded
  | _, _ => True
/-- How a call moves the ghost. -/
def Goes : (x : Ask₂ Γ) → Ghost Γ → x.Ans → Ghost Γ → Prop
  | .take id S B, G, r, G' => (r, G'.1) ∈ (ideal₂ (· ∈ C) (some i) (.take id S B) G.1).support ∧ G'.2 = G.2
  | .commit id e, G, _, G' => G' = (G.1, G.2.after (.commit id i (blocks G.1 id) (filled e)))
  | .accept r, G, _, G' => G' = (G.1, G.2.after (.accept r (blocks G.1 r.1)))
  | .prove r c radius, G, _, G' => G' = (G.1, G.2.after (.prove r.1 i c radius))
  | _, G, _, G' => G' = G
/-- The block has been through Prove. -/
def Spent : Stage Γ → Prop | .proved .. | .used => True | _ => False
/-- The state of an honest party fits the ghost. -/
structure Sound (k : Public) (s : State₂ Γ) (G : Ghost Γ) : Prop where
  key : s.1.1 = k
  round : ∀ id p, s.2 id = some p → Took G.1 id i ∧ p.size = blocks G.1 id * Γ.ρ.K ∧
    (1 ≤ p.step → (id, i) ∈ G.2.committed ∧ G.2.size id = some (blocks G.1 id)) ∧
    (2 ≤ p.step → ∀ m ∈ p.set, (id, m, (p.lines m).1) ∈ G.2.accepted)
  held : ∀ id h, s.1.2.1.pools id = some h → ∃ p, s.2 id = some p ∧ h.set = p.set ∧ h.blocks = blocks G.1 id ∧ 1 ≤ p.step ∧
    (h.tag ≠ none → p.step = 7) ∧ ∀ b, (h.stage b ≠ .fresh → h.tag ≠ none ∧ b < h.blocks) ∧
      ∀ ct picks o, h.stage b = .scored ct picks o → ∀ m c, picks m = some c → ∀ t, |c t| ≤ 1
  committed : ∀ id, (id, i) ∈ G.2.committed → Took G.1 id i
  proved : ∀ id b, (id, i, b) ∈ G.2.proved → ∃ h, s.1.2.1.pools id = some h ∧ Spent (h.stage b)
/-- Sizes fit the coins. -/
structure Sized (G : Ghost Γ) : Prop where
  small : ∀ id, blocks G.1 id * Γ.ρ.K < 2 ^ 16
  size : ∀ id B, G.2.size id = some B → G.1.coins id ≠ none ∧ blocks G.1 id = B
/-- What a move leaves in place. -/
structure Rises (G G' : Ghost Γ) : Prop where
  blocks : ∀ id, G.1.coins id ≠ none → G'.1.coins id ≠ none ∧ blocks G'.1 id = blocks G.1 id
  took : ∀ id l, Took G.1 id l → Took G'.1 id l
  size : ∀ id B, G.2.size id = some B → G'.2.size id = some B
  committed : G.2.committed ⊆ G'.2.committed
  accepted : G.2.accepted ⊆ G'.2.accepted
/-- The same, and nothing is new in the name of a party other than `c`. -/
structure Grows (c : Option (Party Γ.ρ)) (G G' : Ghost Γ) : Prop extends Rises G G' where
  others : ∀ l, c ≠ some l → (∀ id, (id, l) ∈ G'.2.committed → (id, l) ∈ G.2.committed) ∧
    (∀ id b, (id, l, b) ∈ G'.2.proved → (id, l, b) ∈ G.2.proved) ∧ ∀ id, Took G'.1 id l → Took G.1 id l
/-- The count of committed attempts moves in a first step alone. -/
def Adds (x : Command (types Γ) ⊕ In₂ Γ) (n n' : Noted Γ) : Prop := n'.count = n.count ∨
  ∃ id S B, x = .inr (.pool1 id S B) ∧ (id, i) ∉ n.committed ∧ (id, i) ∈ n'.committed ∧ n'.count = n.count + B * Γ.ρ.K

/-! ## The public state that the reduction keeps -/
/-- The oracles at `g`, as moves. -/
def asMoves : (x : Move (scheme₂ Γ)) → x.Reply | .oracle y => g y | .step .. | .corrupt _ | .ideal .. => none
def face (p : Round Γ) := (p.set, p.size, p.own, p.lines, p.seed, p.lam, p.links, p.step = 1)
/-- `t` is the public part of `s`. -/
structure Shadow (s t : State₂ Γ) : Prop where
  key : t.1.1 = s.1.1
  ledger : t.1.2.1 = s.1.2.1
  rounds : ∀ id, (t.2 id).map face = ((s.2 id).filter (1 ≤ ·.step)).map face
  link : ∀ id h b ct n c os p p', s.1.2.1.pools id = some h → h.stage b = .proved ct n c os → s.2 id = some p → t.2 id = some p' →
    (p'.coins (number b n)).link p'.lam = (p.coins (number b n)).link p.lam
/-- The public state after a step with the input `x` and the reply `y`, as the reduction forms it. -/
def track (k : Public) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (y : Said₂ Γ) (t : State₂ Γ) : State₂ Γ :=
  let ledger (x) := (eval (asMoves g) ((control k i run x t.1.2.1).via (echo t.2 y))).2
  match x with
  | .inl c => ((t.1.1, ledger (.inl c), t.1.2.2), t.2)
  | .inr x => ((t.1.1, x.inner.elim t.1.2.1 fun x => ledger (.inr x), t.1.2.2), eval (asMoves g) (follow k t.2 x y))
/-- What holds after a step. -/
structure After (k : Public) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) (G : Ghost Γ) (r : Said₂ Γ × State₂ Γ)
    (G' : Ghost Γ) : Prop where
  sound : Sound i k r.2 G'
  sized : Sized G'
  grows : Grows (some i) G G'
  adds : Adds i x G.2 G'.2
  shadow : ∀ t, Shadow s t → Shadow r.2 (track g i k run x r.1 t)
/-- A first step has blocks, and room under the cap. -/
def Room (x : Command (types Γ) ⊕ In₂ Γ) (n : Noted Γ) : Prop :=
  ∀ id S B, x = .inr (.pool1 id S B) → 0 < B ∧ ((id, i) ∉ n.committed → n.count + B * Γ.ρ.K ≤ cap)

/-! ## The invariant of a run -/
def joins₂ (w : Log (scheme₂ Γ)) : List (B32 × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.pool1 id _ B)) _ _ => some (id, B) | _ => none
def answers₂ (w : Log (scheme₂ Γ)) : List (B32 × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.answer id b _)) (.inner (.response _)) _ => some (id, b) | _ => none
structure Good (k : Public) (w : Run Γ) (n : Noted Γ) : Prop where
  corrupt : ∀ l, w.log.Corrupt l ↔ l ∈ C
  sound : ∀ l ∉ C, Sound l k (w.state l) (w.coins, n)
  sized : Sized (w.coins, n)
  count : ∃ J : Party Γ.ρ → Finset (B32 × ℕ), n.count = ∑ l, ∑ p ∈ J l, p.2 * Γ.ρ.K ∧
    ∀ l, J l ⊆ (joins₂ (plainLog w.log)).toFinset ∧ ∀ p ∈ J l, (p.1, l) ∈ n.committed

end Glaze.Game.Argument.Host
