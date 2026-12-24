import Ml87.Glaze.Joined.Statement.Extract
import Ml87.Glaze.Game.Proof.Argument.Argues.Tools
-- A copy of `Glaze.Joined.Proof.Argument.Argues.Defs` at the constants of ML-DSA-87.
/-! # The environment that runs the whole protocol around the argument -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {S : Session Γ}

abbrev Hash (Γ : Setting) := Bytes ⊕ Ora Γ ⊕ Ora₂ Γ
abbrev Fixed (Γ : Setting) := (y : Hash Γ) → Hashes₂ Γ y
/-- A program that calls session and board alone. -/
abbrev Asks (Γ : Setting) := Prog (Ask₂ Γ) Ask₂.Ans
def ses (x : Run Γ) : Asks Γ x.Ans := call (R := Ask₂.Ans) (.inl x)
def post (x : Post Γ) : Asks Γ x.Ans := call (R := Ask₂.Ans) (.inr x)
variable (g : Fixed Γ) (C : Finset (Party Γ.ρ))
def fixing : (y : Hash Γ ⊕ Ask₂ Γ) → Asks Γ (Two (Hashes₂ Γ) Ask₂.Ans y) | .inl y => pure (g y) | .inr x => call x
/-- A step of a party at the fixed oracles. -/
def stepAt (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : Asks Γ (Said₂ Γ × State₂ Γ) :=
  (step₂ false i run x s).via (fixing g)
/-- The value of an oracle of the pool. -/
abbrev at₂ (z : Ora₂ Γ) : z.Ans := g (.inr (.inr z))
/-- Each toss gives a tame matrix. -/
def Fixed.Tame : Prop := ∀ seed l b, Joined.Tame (Turn.rounded (R := Γ.R) (at₂ g (.turn seed l b)))

/-! ## The environment -/
abbrev User (Γ : Setting) := Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ)
def use (x : Use Γ) : User Γ x.Ans := call (R := Uses Γ) (.inr x)
/-- What the environment keeps of a party: the length of blocks and the values of the key block in each pool. -/
abbrev Own := (Sid → ℕ) × (Sid → Option ((Fin 128 → ℤ) × Four))
def sized (K : Sid → ℕ) : (x : Run Γ) → x.Ans → Sid → ℕ
  | .take id _ B, r => if r = none then K else update K id B.K
  | _, _ => K
/-- Session, notes on the party and the proof that it sends. -/
abbrev Mid (S : Session Γ) := S.State × Own × Option Evidence
/-- How the calls of a step of party `i` are answered. -/
def using' (i : Party Γ.ρ) (os : Party Γ.ρ → Option Evidence) : (x : Ask₂ Γ) → Mid S → User Γ (x.Ans × Mid S)
  | .inl x, s => (fun r => (r.1, r.2, (sized s.2.1.1 x r.1, s.2.1.2), s.2.2)) <$> sample (S.own (· ∈ C) i x s.1)
  | .inr (.commit id B κ ν e), s => (·, s.1, (s.2.1.1, update s.2.1.2 id (some (κ, ν))), s.2.2) <$> use (.commit id i (s.2.1.1 id) B (κ, ν) e)
  | .inr (.accept id l x), s => (·, s) <$> use (.accept id l (s.2.1.1 id) x)
  | .inr (.prove r c radius _), s => (fun o : Option (Trial × Opening) => (o.map (·.1), s.1, s.2.1, o.map fun o => .inl o.2)) <$> use (.prove r.1 i c radius)
  | .inr (.verify r c), s => ((os r.2.1).bind Sum.getLeft?).elim (pure (false, s)) fun o => (·, s) <$> use (.verify r c o)
  | .inr (.proveKey r c), s => (fun π : Option (Proof .key) => (π.isSome, s.1, s.2.1, π.map .inr)) <$> use (.proveKey r.1 i c)
  | .inr (.verifyKey r c), s => ((os r.2.1).bind Sum.getRight?).elim (pure (false, s)) fun π => (·, s) <$> use (.verifyKey r c π)
  | .inr (.bind ..), s => pure ((), s)
/-- The log, the states of the parties, the notes on them and the session. The run is lost once the board refuses an honest proof on a key block. -/
structure Play (S : Session Γ) where (log : Log (scheme₃ Γ S)) (state : Party Γ.ρ → State₂ Γ) (own : Party Γ.ρ → Own) (z : S.State) (dead : Prop)
abbrev Input (Γ : Setting) := Command (types Γ) ⊕ In₃ Γ
/-- The input without the proofs, and the proofs. -/
abbrev Input.bare (x : Input Γ) : Command (types Γ) ⊕ In₂ Γ := x.map id (·.1)
abbrev Input.came (x : Input Γ) : Party Γ.ρ → Option Evidence := x.elim (fun _ _ => none) (·.2)
/-- The secrets open the commitments at Link. -/
def Opens (id : Sid) (p : Round Γ) (secrets : Party Γ.ρ → B32) : Prop := p.step = 2 ∧ ∀ l ∈ p.set, at₂ g (.tossCommit id l (secrets l)) = (p.lines l).commit
/-- Link is refused after the secrets open. -/
def Failed (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) (y : Said₂ Γ) : Prop :=
  ∃ id secrets p, x = .inr (.link id secrets) ∧ s.2 id = some p ∧ Opens g id p secrets ∧ y = .inner .refused
variable (Qa Qs : ℕ)
/-- The step may run. -/
def May (w : Log (scheme₃ Γ S)) (i : Party Γ.ρ) (run : ℕ) (x : Input Γ) : Prop :=
  i ∉ C ∧ (model₃ Γ S Qa Qs).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
def Play.stepped (w : Play S) (i : Party Γ.ρ) (run : ℕ) (x : Input Γ) (r : Said₂ Γ × State₂ Γ) (m : Mid S) : Play S :=
  ⟨w.log.add (.step i run x (r.1, m.2.2) []), update w.state i r.2, update w.own i m.2.1, m.1, w.dead ∨ Failed g x.bare (w.state i) r.1⟩
/-- How the environment answers the moves of the adversary. -/
def hosting : (x : Move (scheme₃ Γ S)) → Play S → User Γ (x.Reply × Play S)
  | .oracle (.inl x), w => pure (g (.inl x), w)
  | .oracle (.inr (.inl z)), w => pure (g (.inr z), w)
  | .oracle (.inr (.inr z)), w => (·, w) <$> call (R := Uses Γ) (.inl z)
  | .corrupt _, w => pure (none, w)
  | .ideal c x, w => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, { w with z := r.2 })) <$> sample (ideal₃ S (· ∈ C) c x w.z) else pure (none, w)
  | .step i run x, w => if May C Qa Qs w.log i run x then
      (fun r => (some ((r.1.1, r.2.2.2), []), w.stepped g i run x r.1 r.2)) <$>
        (stepAt g i run (Input.bare x) (w.state i)).serve (using' C i (Input.came x)) (w.z, w.own i, none)
    else pure (none, w)
abbrev Start (S : Session Γ) := ((types Γ).Pub × (Party Γ.ρ → Public × Ledger Γ × Vault Γ)) × S.State
/-- The public output of the set-up and the first states. -/
def first (S : Session Γ) : PMF (Start S) := do
  let a ← Common.unif (Rho × Mat); let d ← given (deal Γ.ρ) Γ.Δ.pass; let K ← Common.unif _
  let k : Public := (a, image a.2 d.secret)
  pure (((k, d.estimate ∅), dealt k d K), ← S.start)
/-- The forgery is valid and new in the log `w`. -/
def Won {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (M : Model S) (f : Forgery (types Γ)) (w : Log S) : Prop :=
  (acc (fun x => g (.inl x)) f.origin.key f.msg f.sig ∧ M.Protects w (strictAt 0) f.origin) ∧ M.New w w.Approved false 0 f
/-- What the adversary is given. -/
def handed (u : Start S) : (types Γ).Pub × (Party Γ.ρ → Option (scheme₃ Γ S).State) :=
  (u.1.1, fun i => if i ∈ C then some ((u.1.2 i, fun _ => none), 0, fun _ => none) else none)
def Play.start (u : Start S) : Play S := ⟨⟨u.1.1, C.toList.map .corrupt⟩, fun i => (u.1.2 i, fun _ => none), fun _ => (0, fun _ => none), u.2, False⟩
/-- **The environment.** -/
def around (A : Adversary (scheme₃ Γ S) (Forgery (types Γ))) : User Γ Prop := do
  let u ← sample (first S)
  (fun r => Won g (model₃ Γ S Qa Qs) r.1 r.2.log ∧ ¬ r.2.dead) <$> (A (handed C u)).serve (hosting g C Qa Qs) (.start C u)

/-! ## The ghost: session, notes on the party and notes on uses -/
abbrev Ghost (S : Session Γ) := S.State × Own × Noted Γ
variable (cap : ℕ) (i : Party Γ.ρ)
/-- A call of party `i` is an allowed use. -/
def Ready : Ask₂ Γ → Ghost S → Prop
  | .inr (.commit id B κ ν e), G => G.2.2.Allows C cap (.commit id i (G.2.1.1 id) B (κ, ν) e)
  | .inr (.accept id l x), G => G.2.2.Allows C cap (.accept id l (G.2.1.1 id) x)
  | .inr (.prove r c radius _), G => G.2.2.Allows C cap (.prove r.1 i c radius)
  | .inr (.verify r c), G => G.2.2.size r.1 = some (G.2.1.1 r.1) ∧ ∀ o, G.2.2.Allows C cap (.verify r c o)
  | .inr (.proveKey r c), G => G.2.2.Allows C cap (.proveKey r.1 i c) ∧ ∃ k, G.2.1.2 r.1 = some k ∧ c.Holds k
  | .inr (.verifyKey r c), G => ∀ π, G.2.2.Allows C cap (.verifyKey r c π)
  | _, _ => True
/-- How a call moves the ghost. With `strict`, an honest proof on a key block is always made. -/
def Goes (strict : Prop) : (x : Ask₂ Γ) → Ghost S → x.Ans → Ghost S → Prop
  | .inl x, G, r, G' => (r, G'.1) ∈ (S.own (· ∈ C) i x G.1).support ∧ G'.2 = ((sized G.2.1.1 x r, G.2.1.2), G.2.2)
  | .inr (.commit id B κ ν e), G, _, G' => G' = (G.1, (G.2.1.1, update G.2.1.2 id (some (κ, ν))), G.2.2.after (.commit id i (G.2.1.1 id) B (κ, ν) e))
  | .inr (.accept id l x), G, _, G' => G' = (G.1, G.2.1, G.2.2.after (.accept id l (G.2.1.1 id) x))
  | .inr (.prove r c radius _), G, _, G' => G' = (G.1, G.2.1, G.2.2.after (.prove r.1 i c radius))
  | .inr (.proveKey r c), G, ok, G' => (strict → ok = true) ∧ G' = (G.1, G.2.1, G.2.2.after (.proveKey r.1 i c))
  | _, G, _, G' => G' = G
/-- The block has been through Prove. -/
def Spent : Stage Γ → Prop | .proved .. | .used => True | _ => False
/-- A round fits the notes. -/
structure Placed (id : Sid) (p : Round Γ) (o : Own) (n : Noted Γ) : Prop where
  early : p.late = false
  length : o.1 id = p.order.K
  key : o.2 id = some (p.κ, p.ν) ∧ Short p.κ
  size : n.size id = some p.order.K
  committed : (id, i) ∈ n.committed
  member : i ∈ p.set
  low : 1 ≤ p.step
  lines : 2 ≤ p.step → p.lines i = p.own ∧ ∀ m ∈ p.set, (id, m, p.lines m) ∈ n.accepted ∧ (p.lines m).nodes.length = p.order.blocks
/-- A pool of the ledger fits its round. -/
structure Fits (h : Held Γ) (p : Round Γ) : Prop where
  set : h.set = p.set
  order : h.order = p.order
  tag : h.tag ≠ none → p.step = 5
  begun : ∀ b, h.stage b ≠ .fresh → h.tag ≠ none ∧ b < h.order.blocks
  scored : ∀ b v kept o, h.stage b = .scored v kept o → ∀ m c, kept m = some c → ∀ t, |c.2 t| ≤ 1
  proved : ∀ b ct m x os ℓ, h.stage b = .proved ct m x os ℓ → m < h.order.K
/-- The state of an honest party fits the notes. -/
structure Sound (k : Public) (s : State₂ Γ) (o : Own) (n : Noted Γ) : Prop where
  key : s.1.1 = k
  short : ∀ T r, #T = (Γ.line r).T' → Γ.Δ.listed T r → i ∈ T → Short (Γ.Δ.shape r (Γ.Δ.rest s.1.2.2.key T i))
  round : ∀ id p, s.2 id = some p → Placed i id p o n
  held : ∀ id h, s.1.2.1.pools id = some h → ∃ p, s.2 id = some p ∧ Fits h p
  committed : ∀ id, (id, i) ∈ n.committed → s.1.2.1.pools id ≠ none
  proved : ∀ id b, (.block, id, i, b) ∈ n.proved → ∃ h, s.1.2.1.pools id = some h ∧ Spent (h.stage b)
  tied : ∀ id, (.key, id, i, 0) ∈ n.proved → ∃ p, s.2 id = some p ∧ 3 ≤ p.step
/-- The order under each name stays, and honest members take shares on it. -/
structure Orders (f : S.State → Sid → Option (Order Γ)) : Prop where
  net : ∀ x z, ∀ r ∈ (S.net (· ∈ C) x z).support, ∀ id, ∀ B ∈ f z id, f r.2 id = some B
  own : ∀ i x z, ∀ r ∈ (S.own (· ∈ C) i x z).support, ∀ id, ∀ B ∈ f z id, f r.2 id = some B
  take : ∀ i id T B z, i ∉ C → ∀ r ∈ (S.own (· ∈ C) i (.take id T B) z).support, r.1 ≠ none → f r.2 id = some B
/-- The noted lengths fit the orders. -/
def Sized (f : S.State → Sid → Option (Order Γ)) (z : S.State) (n : Noted Γ) : Prop := ∀ id K, n.size id = some K → ∃ B ∈ f z id, B.K = K
/-- What a move leaves in place. -/
structure Rises (n n' : Noted Γ) : Prop where
  size : ∀ id K, n.size id = some K → n'.size id = some K
  committed : n.committed ⊆ n'.committed
  accepted : n.accepted ⊆ n'.accepted
/-- The same, and nothing is new in the name of another party. -/
structure Grows (n n' : Noted Γ) : Prop extends Rises n n' where
  others : ∀ l ≠ i, (∀ id, (id, l) ∈ n'.committed → (id, l) ∈ n.committed) ∧ ∀ κ id b, (κ, id, l, b) ∈ n'.proved → (κ, id, l, b) ∈ n.proved
/-- The count of committed blocks moves at List alone. -/
def Adds (x : Command (types Γ) ⊕ In₂ Γ) (n n' : Noted Γ) : Prop := n'.count = n.count ∨
  ∃ id T B, x = .inr (.list id T B) ∧ (id, i) ∉ n.committed ∧ (id, i) ∈ n'.committed ∧ n'.count ≤ n.count + B.size ∧ n'.count ≤ cap
/-- The strings of one member in the pools that wait for Toss. -/
def due (p : Option (Round Γ)) : ℕ := p.elim 0 fun p => if p.step = 1 then p.order.blocks + 1 else 0
def owed (r : Rounds Γ) : ℕ := ∑ id, due (r id)

/-! ## The public state that the reduction keeps -/
/-- The oracles at `g`, as moves. -/
def asMoves (S : Session Γ) : (x : Move (scheme₂ Γ realTest S)) → x.Reply | .oracle y => g y | .step .. | .corrupt _ | .ideal .. => none
def face (p : Round Γ) := (p.set, p.order, p.own, p.lines, p.seed, p.lam, p.tie, p.ties, min p.step 4)
/-- `t` is the public part of `s`. -/
structure Shadow (s t : State₂ Γ) : Prop where
  key : t.1.1 = s.1.1
  ledger : t.1.2.1 = s.1.2.1
  rounds : ∀ id, (t.2 id).map face = (s.2 id).map face
/-- The ledger that the reduction forms. -/
def ledgerAt (S : Session Γ) (k : Public) (run : ℕ) (x : Command (types Γ) ⊕ In Γ) (y : Said₂ Γ) (t : State₂ Γ) : Ledger Γ :=
  (eval (asMoves g S) ((control k i run x t.1.2.1).via (echo t.2 y))).2
/-- The public state after a step with the input `x` and the reply `y`, as the reduction forms it. -/
def track (S : Session Γ) (k : Public) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (y : Said₂ Γ) (t : State₂ Γ) : State₂ Γ :=
  match x with
  | .inl c => ((t.1.1, ledgerAt g i S k run (.inl c) y t, t.1.2.2), t.2)
  | .inr x => ((t.1.1, x.inner.elim t.1.2.1 fun x => ledgerAt g i S k run (.inr x) y t, t.1.2.2), eval (asMoves g S) (follow k t.2 x y))
/-- What holds after a step. -/
structure After (f : S.State → Sid → Option (Order Γ)) (k : Public) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) (n : Noted Γ)
    (r : Said₂ Γ × State₂ Γ) (G' : Ghost S) : Prop where
  sound : Sound i k r.2 G'.2.1 G'.2.2
  sized : Sized f G'.1 G'.2.2
  grows : Grows i n G'.2.2
  adds : Adds cap i x n G'.2.2
  pays : G'.2.2.seen + 25 * owed r.2.2 + 25 * n.count ≤ n.seen + 25 * owed s.2 + 25 * G'.2.2.count
  shadow : ∀ t, Shadow s t → Shadow r.2 (track g i S k run x r.1 t)
  alive : ¬ Failed g x s r.1
/-- There is room under the caps. -/
def Room (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) (n : Noted Γ) : Prop :=
  (∀ id T B, x = .inr (.list id T B) → (id, i) ∉ n.committed → n.count + B.size ≤ cap) ∧ n.seen + 25 * owed s.2 ≤ 2 ^ 7 * cap

/-! ## The invariant of a run -/
def joins₂ {Γ : Setting} {τ : Testing} {S : Session Γ} (w : Log (scheme₂ Γ τ S)) : List (Sid × Order Γ) :=
  w.events.filterMap fun | .step _ _ (.inr (.list id _ B)) _ _ => some (id, B) | _ => none
def answers₂ {Γ : Setting} {τ : Testing} {S : Session Γ} (w : Log (scheme₂ Γ τ S)) : List (Sid × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.answer id b ..)) (.inner (.response _)) _ => some (id, b) | _ => none
structure Good (f : S.State → Sid → Option (Order Γ)) (k : Public) (w : Play S) (n : Noted Γ) : Prop where
  corrupt : ∀ l, w.log.Corrupt l ↔ l ∈ C
  sound : ∀ l ∉ C, Sound l k (w.state l) (w.own l) n
  sized : Sized f w.z n
  count : ∃ J : Party Γ.ρ → Finset (Sid × Order Γ), n.count ≤ ∑ l, ∑ p ∈ J l, p.2.size ∧
    ∀ l, J l ⊆ (joins₂ (plainLog w.log)).toFinset ∧ ∀ p ∈ J l, (p.1, l) ∈ n.committed
  capped : n.count ≤ cap
  debt : n.seen + 25 * ∑ l, owed (w.state l).2 ≤ 25 * n.count

end Glaze.Game.Joined.Arguing
