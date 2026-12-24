import Ml87.Glaze.Groups.Statement.Numbers
-- A copy of `Ml87.Glaze.Joined.Statement.Early` for keys on small groups.
/-! # The joined form: shares are read only after the pass

Over the board no step reads a party's shares before its pool is ready, but for the share of the link. So a session that deals at List may keep the shares back (`deferred`, `Defers`). The session
`early` then gives way to `late` at no loss (`Early`), and so does the engine at the price of its theorem (`Statement/Engine`). Each reduction runs the adversary once. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
variable {Γ : Setting} {τ : Testing} {S : Session Γ} {α : Type}

/-! ## Shares kept back -/
/-- What is kept for an honest member: its count of quartets with its shares, whether it sealed, its columns, whether it vouched, and the calls that wait. -/
structure Memo (Γ : Setting) where
  (took : Option (ℕ × (ℕ → Quartet)) := none) (sealed : Prop := False) (lam : Option Columns := none) (vouched : Prop := False) (waiting : List (Run Γ) := [])
/-- The shares of the links, with no pads. -/
def Memo.links (m : Memo Γ) : Option (List Four) := do
  let u ← m.took; let lam ← m.lam; pure ((List.range u.1).map fun g => linkOf lam (u.2 g).1 (u.2 g).2)
/-- The session `S` with late shares. Toss, Link and Check of an honest member reach `S` when the network asks, which then reads the member's shares of the links. -/
abbrev deferred (S : Session Γ) : Session Γ where
  State := S.State × (Sid × Party Γ.ρ → Memo Γ)
  Net := S.Net ⊕ Sid × Party Γ.ρ
  Reply := Two S.Reply fun _ => Option (List Four)
  start := S.start.map (·, fun _ => {})
  late := true
  net bad
    | .inl x, z => (S.net bad x z.1).map fun r => (r.1, r.2, z.2)
    | .inr y, z => ((z.2 y).waiting.foldlM (fun s x => (S.own bad y.2 x s).map (·.2)) z.1).map fun s => ((z.2 y).links, s, update z.2 y { z.2 y with waiting := [] })
  own bad i x z := if bad i then (S.own bad i x z.1).map fun r => (r.1, r.2, z.2) else
    let put (id : Sid) (ok : Memo Γ → Prop) (f : Memo Γ → Memo Γ) := let m := z.2 (id, i)
      (z.1, if ok m then update z.2 (id, i) { f m with waiting := m.waiting ++ [x] } else z.2)
    match x with
    | .take id T B => (S.own bad i (.take id T B) z.1).map fun r =>
        (r.1.map 0, r.2, update z.2 (id, i) { z.2 (id, i) with took := (z.2 (id, i)).took.or (r.1.map (B.quartets, ·)) })
    | .seal id _ => pure ((), put id (fun m => m.took ≠ none ∧ ¬ m.sealed) fun m => { m with sealed := True })
    | .open id _ lam => pure ((), put id (fun m => m.sealed ∧ m.lam = none) fun m => { m with lam := some lam })
    | .vouch id v => pure ((), put id (fun m => m.lam = some v.lam ∧ m.took.map (·.1) = some v.links.length ∧ ¬ m.vouched) fun m => { m with vouched := True })
    | .passed id => (S.own bad i (.passed id) z.1).map fun r => (r.1.bind fun _ => (z.2 (id, i)).took.map (·.2), r.2, z.2)
/-- The pool of a request for Toss, Link or Check. -/
def In₂.waits : In₂ Γ → Option Sid | toss id _ | link id _ | check id .. => some id | _ => none
/-- The adversary beside the session with late shares. After Toss, Link and Check it lets the call through, and it adds the shares of the links to the pads that the party sent. -/
def defer (A : Adversary (scheme₂ Γ τ S) α) : Adversary (scheme₂ Γ τ (deferred S)) α := fun x =>
  let move (y : Move (scheme₂ Γ τ (deferred S))) : Prog (Move (scheme₂ Γ τ (deferred S))) Move.Reply y.Reply := call y
  (A x).via fun
    | .oracle y => move (.oracle y)
    | .corrupt _ => pure none
    | .ideal c (.inl y) => move (.ideal c (.inl (.inl y)))
    | .ideal c (.inr y) => move (.ideal c (.inr y))
    | .step i run y => do
      let r ← move (.step i run y)
      (y.getRight?.bind In₂.waits).elim (pure r) fun id => do
        let u ← move (.ideal none (.inl (.inr (id, i))))
        pure (r.map fun | (.links l t, n) => (.links (List.zipWith (· + ·) l (u.join.getD [])) t, n) | r => r)
variable (n : Numbers) (C : Finset (Party Γ.ρ))
/-- **Shares wait until the pass**, over each session that deals at List. -/
def Defers : Prop := ∀ (Γ : Setting) τ (S : Session Γ) (n : Numbers) C (A : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))), S.late = false →
  advantage₂ n C A = advantage₂ n C (defer A)

/-! ## From one session to the late one -/
/-- Answers the calls of the network and of corrupt members to `S` by calls of the network to the late session. -/
structure Relay (S : Session Γ) where
  (State : Type) (start : PMF State)
  net : (x : S.Net) → State → Prog (Late.Net Γ) Late.Net.Reply (S.Reply x × State)
  own : Party Γ.ρ → (x : Run Γ) → State → x.Ans × State
def Late.Net.refuse : (x : Late.Net Γ) → x.Reply | .look _ => none | .make .. | .admit .. | .name .. | .finish .. => ()
/-- Passes oracle calls, steps and calls of the board on by `move`, and answers the calls to the session by `net` and `own`. -/
def relaying {M : Type → Type 1} [Monad M] {σ : Type} {S' : Session Γ} (move : (y : Move (scheme₂ Γ τ S')) → M y.Reply) (net : (x : S.Net) → σ → M (S.Reply x × σ))
    (own : Party Γ.ρ → (x : Run Γ) → σ → x.Ans × σ) : (y : Move (scheme₂ Γ τ S)) → σ → M (y.Reply × σ)
  | .oracle y, s => (·, s) <$> move (.oracle y)
  | .corrupt _, s => pure (none, s)
  | .step i run y, s => (·, s) <$> move (.step i run y)
  | .ideal c (.inr (.inr y)), s => (·, s) <$> move (.ideal c (.inr (.inr y)))
  | .ideal c (.inl y), s => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, r.2)) <$> net y s else pure (none, s)
  | .ideal c (.inr (.inl y)), s => pure (if ∀ i ∈ c, i ∈ C then c.elim (some y.refuse, s) fun i => Prod.map some id (own i y s) else (none, s))
/-- The adversary beside the late session. -/
def Relay.run (T : Relay S) (A : Adversary (scheme₂ Γ τ S) α) : Adversary (scheme₂ Γ τ (late Γ)) α := fun x => do
  let move (y : Move (scheme₂ Γ τ (late Γ))) : Prog (Move (scheme₂ Γ τ (late Γ))) Move.Reply y.Reply := call y
  Prod.fst <$> (A x).serve (relaying C move (fun y s => (T.net y s).via fun z => (·.getD z.refuse) <$> move (.ideal none (.inl z))) T.own) (← sample T.start)
/-- What the relay keeps of an early session: the named shares, the corrupt members that took, the views so far, and the shares of the links of `last`. -/
structure Drawn (Γ : Setting) extends Coins Γ where (links : Option (ℕ → Four) := none)
/-- All honest members hold the view `v`, and its links are true. -/
def Drawn.Passes (p : Drawn Γ) (v : Transcript Γ) : Prop := (∀ l ∈ p.set, l ∉ C → p.vouched l = some v) ∧
  ∃ u ∈ p.links, v.links = (List.range p.order.quartets).map fun g => u g + ∑ l ∈ p.set, linkOf v.lam (p.named g l).1 (p.named g l).2
/-- The relay for the early session. It names the part of the corrupt members and the coordinator at once, draws uniform shares of the links for `last`, and finishes a session whose links are true. -/
def delaying : Relay (deferred (early Γ)) where
  State := Sid → Option (Drawn Γ)
  start := pure fun _ => none
  net
    | .inl (id, T, B, last, named), z => if z id = none ∧ Makes (· ∈ C) T B last then do
        call (R := Late.Net.Reply) (.make id T B last); call (R := Late.Net.Reply) (.admit id T)
        call (R := Late.Net.Reply) (.name id fun g => named g last + ∑ l ∈ T ∩ C, named g l)
        pure ((), update z id (some { set := T, order := B, last, named }))
      else pure ((), z)
    | .inr (id, i), z => do
      let seen ← call (R := Late.Net.Reply) (.look id)
      (do pure (← z id, ← (← seen).opened i, (← seen).vouched i) : Option _).elim (pure (none, z)) fun (p, (_, lam), v) => do
        let links ← if i = p.last ∧ p.links = none then (some ∘ padWith 0) <$> sample (Common.unif (Fin p.order.quartets → Four)) else pure p.links
        let p := { p with links, vouched := update p.vouched i v }
        if ∃ v ∈ p.vouched p.last, p.Passes C v then call (R := Late.Net.Reply) (.finish id fun l g => p.named g l)
        pure (some ((List.range p.order.quartets).map fun g => if i = p.last then links.getD 0 g else linkOf lam (p.named g i).1 (p.named g i).2), update z id (some p))
  own i
    | .take id T B, z => (z id).elim (none, z) fun p => if p.set = T ∧ p.order = B ∧ i ∈ T ∧ i ∉ p.taken then
        (some (p.named · i), update z id (some { p with taken := insert i p.taken })) else (none, z)
    | .vouch id v, z => ((), update z id ((z id).map fun p => { p with vouched := update p.vouched i ((p.vouched i).or (some v)) }))
    | .passed id, z => (do let p ← z id; let v ← p.vouched i; if p.Passes C v then some (p.named · i) else none, z)
    | x, z => (x.refuse, z)
/-- The adversary beside the late session, and its counts. -/
def delay (A : Adversary (scheme₂ Γ τ (early Γ)) α) : Adversary (scheme₂ Γ τ (late Γ)) α := (delaying C).run C (defer A)
def Numbers.delayed : Numbers := { n with qM := 6 * n.qM }
/-- **The early session gives way to the late one**, at no loss. -/
def Early : Prop := ∀ (Γ : Setting) τ (n : Numbers) C (A : Adversary (scheme₂ Γ τ (early Γ)) (Forgery (types Γ))),
  advantage₂ n C A = advantage₂ n C (delay C A) ∧ (Counted₂ n A → Counted₂ n.delayed (delay C A))

end Glaze.Game.Joined
