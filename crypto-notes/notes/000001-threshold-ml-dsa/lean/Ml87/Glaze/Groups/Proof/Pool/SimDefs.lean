import Ml87.Glaze.Groups.Proof.Pool.Flat
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimDefs` for keys on small groups.
/-! # The last hybrid beside the simulator over the check: hosts and the relation between their states -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public)

/-! ## Hosts -/
/-- All that lies below the caller in the last hybrid: the table of `H` and the layers. -/
abbrev Below (Γ : Setting) := (Bytes → Option Out) × Up Γ × CoinSt Γ × BaseSt Γ
def topHost : (x : Mid Γ ⊕ Bytes) → Below Γ → PMF (Two Mid.Ans (fun _ => Out) x × Below Γ)
  | .inl x, s => (flat ν C Qa true true true x s.2).map fun r => (r.1, s.1, r.2)
  | .inr x, s => (ro (V := fun _ => Out) (fun _ => Common.unif Out) x s.1).map fun r => (r.1, r.2, s.2)
abbrev Left (Γ : Setting) (ν : PMF (Option Trial)) := (Log (pooled Γ ν) × (Party Γ.ρ → Own Γ)) × Below Γ
def left : (x : Move (pooled Γ ν)) → Left Γ ν → PMF (x.Reply × Left Γ ν) := under (topHost ν C Qa) (calling ν C Qa Qs k)
/-- The game over the check, with its oracles. -/
abbrev Game₁ (Γ : Setting) := Config (scheme Γ) × Tab (Hashes Γ)
def laws : (x : Bytes ⊕ Ora Γ) → PMF (Hashes Γ x) | .inl _ => Common.unif Out | .inr z => z.law
def envHost (Γ : Setting) : (x : Bytes ⊕ Ora Γ) → Tab (Hashes Γ) → PMF (Hashes Γ x × Tab (Hashes Γ)) := ro laws
def checkHost : (x : Move (scheme Γ)) → Game₁ Γ → PMF (x.Reply × Game₁ Γ) := under (envHost Γ) (model Γ Qa Qs).answer
abbrev Right (Γ : Setting) (ν : PMF (Option Trial)) := (Log (pooled Γ ν) × (Party Γ.ρ → State₂ Γ) × Stand Γ) × Game₁ Γ
def right : (x : Move (pooled Γ ν)) → Right Γ ν → PMF (x.Reply × Right Γ ν) := under (checkHost Qa Qs) (standing ν C Qa Qs k)

variable {ν}
namespace Left
variable (s : Left Γ ν)
abbrev log := s.1.1
abbrev ledger (i : Party Γ.ρ) := (s.1.2 i).1
abbrev vault (i : Party Γ.ρ) := (s.1.2 i).2
abbrev hash := s.2.1
abbrev up := s.2.2.1
abbrev coin := s.2.2.2.1
abbrev key := s.2.2.2.2.1
abbrev sec := s.2.2.2.2.2.1
abbrev toss := s.2.2.2.2.2.2
def Bad : Prop := s.up.clash ∨ s.sec.dup ∨ s.toss.early ∨ s.toss.reused ∨ s.toss.tied
end Left
namespace Right
variable (t : Right Γ ν)
abbrev log := t.1.1
abbrev st := t.1.2.1
abbrev stand := t.1.2.2
abbrev cfg := t.2.1
abbrev table := t.2.2
end Right

/-! ## Values that the relation reads -/
/-- The table of the oracles of the pool, from its three parts. -/
def joined (s : BaseSt Γ) : (z : Ora₂ Γ) → Option z.Ans
  | .tossCommit id i x => s.2.1.table ((id, i), x)
  | .pads key id a b g => s.1.pub (.pads key id a b g)
  | z => s.2.2.table z
/-- The pads of an honest member with the seat `p`. -/
def padsAt (hidden : Tab (Ora₂.Ans (Γ := Γ))) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) (g : ℕ) : Quartet :=
  if g < p.order.quartets then p.known g + signed (p.set \ C) i fun l => (hidden (.pads 0 id (min i l) (max i l) g)).getD (0 : Quartet) else 0
/-- The round that the simulator holds for a seat. -/
def roundOf (s : Left Γ ν) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) : Round Γ :=
  { p.toRound with
    pads := padsAt C s.key.hidden i id p, ν := (s.key.own (id, i)).getD 0, secret := (s.sec.names (id, i)).getD 0
    coins := (if p.step = 5 then ((s.coin.coins id).bind (·.shares)).elim 0 (· i) else 0) + padsAt C s.key.hidden i id p }
/-- The pads that member `l` shares with cheaters. -/
def Up.known (u : Up Γ) (id : Sid) (l : Party Γ.ρ) : ℕ → Quartet := (u.seats l id).elim 0 (·.known)
/-- What turns the shares of the split coins into those of the check. -/
def moved (u : Up Γ) (id : Sid) (S : Finset (Party Γ.ρ)) (n : ℕ) (i : Party Γ.ρ) : Score := if i ∈ S \ C then (u.known id i (n / 4)).1 (Fin.ofNat _ n) else 0
/-- The view on which a seat runs the final check. -/
def Seat.view (p : Seat Γ) : Transcript Γ := ⟨onSet p.set p.lines, onSet p.set p.secrets, p.lam, p.links, onSet p.set p.ties⟩
def joins₂ (w : Log (pooled Γ ν)) : List (Sid × Order Γ) := w.events.filterMap fun | .step _ _ (.inr (.list id _ B)) _ _ => some (id, B) | _ => none
def answers₂ (w : Log (pooled Γ ν)) : List (Sid × ℕ) := w.events.filterMap fun | .step _ _ (.inr (.answer id b ..)) (.inner (.response _)) _ => some (id, b) | _ => none

/-! ## The relation, in parts -/
/-- The two logs give one verdict, and the caps of the game over the check do not bind. -/
structure Logs (w : Log (pooled Γ ν)) (w₁ : Log (scheme Γ)) (u : Up Γ) : Prop where
  pub : w₁.pub = w.pub
  key : w.pub.1 = k
  corrupt : ∀ i, (w₁.Corrupt i ↔ i ∈ C) ∧ (w.Corrupt i ↔ i ∈ C)
  started : ∀ i run x, w₁.Started i run x ↔ w.Started i run x
  noted : ∀ i run y, ¬ w₁.Noted i run y ∧ ¬ w.Noted i run y
  joins : joins w₁ ⊆ (joins₂ w).toFinset
  answers : answers w₁ ⊆ (answers₂ w).toFinset
  upper : u.joins.Sublist (joins₂ w)
  files : ∀ p ∈ joins₂ w, ∀ p' ∈ joins₂ w, p.2.sn = p'.2.sn → p.2.file = p'.2.file
/-- Tables and resources agree. -/
structure Tables (s : Left Γ ν) (t : Right Γ ν) : Prop where
  hash : ∀ x, t.table (.inl x) = s.hash x
  ora : ∀ z, t.table (.inr z) = s.key.ora z
  pool : t.stand.table = joined s.2.2.2.2
  hidden : t.stand.hidden = s.key.hidden
  tossed : t.stand.tossed = s.toss.tossed
  lists : t.stand.lists = s.up.lists
  ideal : t.stand.ideal = (s.coin.coins, s.up.board)
  tr : ∀ x ∈ s.up.tr, ∃ o ∈ s.hash k.pk.encode, x = take 64 o
/-- Facts on the board alone. A proved statement in the name of a cheater is true of what it bound. -/
structure Sound (z : Board Γ) : Prop where
  blocks : ∀ r x y, z.proved (r, x) = some y → r.2.1 ∈ C → ∃ c e, z.bound r = some (some (c, e)) ∧ ∀ s : FullClaim Γ, s.shown = x → ∃ v, e.Proves v s y
  keys : ∀ r s, (r, s) ∈ z.tied → r.2.1 ∈ C → ∃ c x, z.keyed r = some (some (c, x)) ∧ s.Holds x
/-- Facts on the secrets alone. -/
structure Secrets (u : Up Γ) (s : SecSt Γ) : Prop where
  /-- A name is drawn at the step that makes its commitment. -/
  names : ∀ id i, (s.names (id, i) ≠ none ↔ ∃ p ∈ u.seats i id, 1 ≤ p.step) ∧ ∀ p ∈ u.seats i id, 1 ≤ p.step →
    s.made (id, i) = some p.own.commit ∧ ∀ x ∈ s.names (id, i), s.table ((id, i), x) = some p.own.commit
  seen : ∀ z, s.seen z ≠ s.table z → s.names z.1 = some z.2 ∧ ∃ p ∈ u.seats z.1.2 z.1.1, p.step = 1
  unique : ∀ h x x' d, s.table (h, x) = some d → s.table (h, x') = some d → x = x'
  accepted : ∀ i id, ∀ p ∈ u.seats i id, 2 ≤ p.step → ∀ l ∈ p.set, ((id, l), (p.lines l).commit) ∈ s.accepted
  /-- A common list whose toss is not set cannot be opened. -/
  stuck : ∀ i id, ∀ p ∈ u.seats i id, u.lists id = none → (∀ l ∈ p.set \ C, ∃ p' ∈ u.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) →
    ∃ l ∈ p.set, ∀ x, s.table ((id, l), x) ≠ some (p.lines l).commit
/-- What the state holds of one seat. -/
structure Sat (s : Left Γ ν) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) : Prop where
  honest : i ∉ C ∧ i ∈ p.set ∧ p.step ≤ 5 ∧ (id, p.order) ∈ s.up.joins ∧ p.order.blocks ≠ 0
  coins : ∃ c ∈ s.coin.coins id, c.set = p.set ∧ c.order = p.order.bare ∧ i ∈ c.taken ∧ (i ∈ c.sealed ↔ 2 ≤ p.step) ∧
    c.vouched i = (if 4 ≤ p.step then some p.view else none) ∧
    (p.step = 5 → ∃ u ∈ c.shares, ∀ g, p.mine g = linkOf p.lam (u i g).1 (u i g).2 + p.sent g)
  blank : p.coins = 0 ∧ p.pads = 0 ∧ p.late = true ∧ p.κ = 0 ∧ p.ν = 0 ∧ p.secret = 0 ∧ ∀ g, p.order.quartets ≤ g → p.known g = 0
  pads : ∀ g < p.order.quartets, ∀ l ∈ (p.set \ C).erase i, s.key.hidden (.pads 0 id (min i l) (max i l) g) ≠ none
  /-- Own nodes are bound by the party, and listed nodes are frozen. -/
  own : 1 ≤ p.step → p.own.nodes.length = p.order.blocks ∧ ∀ b, ∀ d ∈ p.own.nodes[b]?, ∃ y, s.up.board.bound (id, i, b, d) = some (some (some i, y))
  listed : 2 ≤ p.step → p.lines i = p.own ∧ ∀ l ∈ p.set, (p.lines l).nodes.length = p.order.blocks ∧ s.up.board.keyed (id, l, (p.lines l).key) ≠ none ∧
    ∀ b, ∀ d ∈ (p.lines l).nodes[b]?, s.up.board.bound (id, l, b, d) ≠ none
  linked : 3 ≤ p.step → s.toss.table (.link p.seed) = some p.lam ∧ (∀ l ∈ p.set, s.sec.table ((id, l), p.secrets l) = some (p.lines l).commit) ∧
    (∃ tr ∈ s.up.tr, s.toss.table (.toss tr p.order.sn id (onSet p.set p.lines) (onSet p.set p.secrets)) = some p.seed) ∧
    ∀ g, p.sent g = linkOf p.lam (padsAt C s.key.hidden i id p g).1 (padsAt C s.key.hidden i id p g).2
  tie : 3 ≤ p.step → s.toss.table (.tie p.seed i) ≠ none
  /-- The party has verified the key blocks of the members before it. -/
  checked : 4 ≤ p.step → p.links.length = p.order.quartets ∧ ∀ l ∈ before p.set i, ∃ Υ ∈ s.toss.table (.tie p.seed l),
    ((id, l, (p.lines l).key), (⟨p.seed, Υ, p.ties l⟩ : KeyClaim)) ∈ s.up.board.tied
/-- Facts on the last hybrid alone. -/
structure Seats (s : Left Γ ν) : Prop where
  sat : ∀ i id, ∀ p ∈ s.up.seats i id, Sat C s i id p
  same : ∀ i j id, ∀ p ∈ s.up.seats i id, ∀ p' ∈ s.up.seats j id, p.order = p'.order
  board : Sound C s.up.board
  secrets : Secrets C s.up s.sec
  /-- The cells of a member are read in the order of its steps. -/
  cells : ∀ i id, (s.key.own (id, i) ≠ none ↔ ∃ p ∈ s.up.seats i id, 1 ≤ p.step) ∧ ((id, i) ∈ s.coin.tied ↔ ∃ p ∈ s.up.seats i id, 3 ≤ p.step) ∧
    s.coin.lam (id, i) = (s.up.seats i id).bind fun p => if 3 ≤ p.step then some p.lam else none
  taken : ∀ id, ∀ c ∈ s.coin.coins id, Makes (· ∈ C) c.set c.order c.last ∧ (∀ i ∉ C, s.up.seats i id = none → i ∉ c.taken ∧ i ∉ c.sealed ∧ c.vouched i = none) ∧
    ∀ u ∈ c.shares, ∃ v ∈ c.vouched c.last, ∃ due ∈ c.due, (∀ l ∈ c.set \ C, c.vouched l = some v) ∧
      ∀ g < c.order.quartets, ∑ l ∈ c.set \ C, linkOf v.lam (u l g).1 (u l g).2 = v.links.getD g 0 - linkOf v.lam (due g).1 (due g).2
  /-- A complete list is held by all honest members, and its toss is set with the gaps of its blocks. -/
  lists : ∀ id, (s.up.lists id = none ↔ s.toss.tags id = none) ∧ ∀ L ∈ s.up.lists id, ∃ c ∈ s.coin.coins id,
    (∀ l ∈ c.set \ C, ∃ p ∈ s.up.seats l id, 2 ≤ p.step ∧ onSet c.set p.lines = onSet c.set L ∧ s.toss.order id = p.order) ∧
    (∀ l, ∀ b < c.order.blocks, s.toss.off id l b = if l ∈ c.set ∩ C then gapAt s.up.board id L l b else none) ∧
    ∀ tag ∈ s.toss.tags id, s.toss.tossed tag = some id ∧ (∀ l, ∀ Υ ∈ s.toss.table (.tie tag l), ¬ s.toss.Fits id l Υ) ∧
      ∃ sd : Party Γ.ρ → B32, (∀ l ∈ c.set, s.sec.table ((id, l), sd l) = some (L l).commit) ∧
        ∃ tr ∈ s.up.tr, s.toss.table (.toss tr c.order.sn id (onSet c.set L) (onSet c.set sd)) = some tag
  tossed : ∀ tag id, s.toss.tossed tag = some id → s.toss.tags id = some tag
  /-- Shares are drawn after the pass alone, and rotations for complete lists alone. -/
  drawn : ∀ id n, (s.coin.real (id, n) ≠ none → ∃ c ∈ s.coin.coins id, c.shares ≠ none ∧ n < c.order.size) ∧ (s.toss.spins (id, n) ≠ none → s.up.lists id ≠ none)
  /-- The ledger follows the seat. -/
  ledger : ∀ i ∉ C, ∀ id, ∀ h ∈ (s.ledger i).pools id, ∃ p ∈ s.up.seats i id, 1 ≤ p.step ∧ h.set = p.set ∧ h.order = p.order ∧
    (∀ x ∈ h.tag, p.step = 5 ∧ x = p.seed) ∧ (∀ n, p.entries n = ((s.vault i).listed (id, n)).map (·.1)) ∧ (∀ n < h.order.size, (s.vault i).listed (id, n) ≠ none) ∧
    ∀ b, h.stage b ≠ .fresh → h.tag ≠ none ∧ b < h.order.blocks ∧ s.toss.spins (id, b) ≠ none ∧ (∀ n : Fin h.order.K, (s.vault i).drawn (id, h.order.number b n) ≠ none) ∧
      (∀ v kept o, h.stage b = .scored v kept o → ∀ n, kept n ≠ none → n < h.order.K ∧ s.coin.real (id, h.order.number b n) ≠ none) ∧
      ∀ ct n x os ℓ, h.stage b = .proved ct n x os ℓ → n < h.order.K ∧ s.coin.real (id, h.order.number b n) ≠ none
  entered : ∀ i id, ∀ p ∈ s.up.seats i id, 1 ≤ p.step ↔ (s.ledger i).pools id ≠ none
  opened : ∀ id, ∀ c ∈ s.coin.coins id, ∀ i ∉ C, (c.opened i).map (·.2) = s.coin.lam (id, i)
/-- A block in the last hybrid, and the same block at the party over the check. -/
def Stages (x y : Stage Γ) : Prop := y = x ∨ x = .used ∧ ∀ v, y ≠ .bound v
/-- The honest parties on both sides. -/
structure Parties (s : Left Γ ν) (t : Right Γ ν) : Prop where
  stand : ∀ i ∉ C, t.st i = ((k, s.ledger i, { key := ⟨0, 0, 0⟩, pair := fun l => if l ∈ C then s.key.pair i l else 0 }), fun id => (s.up.seats i id).map (roundOf C s i id))
  key : ∀ i ∉ C, (t.cfg.state i).1 = k ∧ (t.cfg.state i).2.2 = { s.vault i with pair := s.key.pair i }
  approved : ∀ i ∉ C, (t.cfg.state i).2.1.approved = (s.ledger i).approved
  pools : ∀ i ∉ C, ∀ id, Option.Rel (fun h h₁ : Held Γ => h₁.set = h.set ∧ h₁.order = h.order ∧ h₁.tag = h.tag ∧ ∀ b, Stages (h.stage b) (h₁.stage b))
    ((s.ledger i).pools id) ((t.cfg.state i).2.1.pools id)
/-- One pool of the check, beside the session `c`. -/
structure Pooled (s : Left Γ ν) (t : Right Γ ν) (id : Sid) (q : Pool Γ) (c : Late Γ) : Prop where
  set : q.set = c.set
  order : q.order.bare = c.order ∧ ∀ l, ∀ p ∈ s.up.seats l id, q.order = p.order
  joined : ∀ l, l ∈ q.joined ↔ s.up.seats l id ≠ none
  honest : ∀ l ∉ C, q.entries l = (s.up.seats l id).bind fun p => if 1 ≤ p.step then some fun n => (p.entries n).map (⟨·, 0, 0⟩) else none
  cheaters : ∀ l ∈ C, (q.entries l = none ↔ l ∉ c.set ∨ s.up.lists id = none) ∧
    ∀ e ∈ q.entries l, ∀ L ∈ s.up.lists id, ∀ n < q.order.size, e n = t.stand.leaf id q.order L l n
  tossed : q.tossed.map (·.tag) = s.toss.tags id ∧ ∀ τ ∈ q.tossed, s.toss.table (.link τ.tag) = some τ.lam ∧
    let due := c.due.getD 0 - ∑ l ∈ c.set \ C, s.up.known id l; τ.due = (fun n => (due (n / 4)).1 (Fin.ofNat _ n)) ∧ τ.due' = fun g => (due g).2
  spins : ∀ b, q.spins b = s.toss.spins (id, b)
  shares : ∀ n, q.shares n = (s.coin.real (id, n)).map (· + moved C s.up id c.set n)
  links : (c.shares = none → q.links = none) ∧ ∀ u ∈ c.shares, ∃ w ∈ q.links, ∀ l, ∀ p ∈ s.up.seats l id, ∀ g, w g l = linkOf p.lam (u l g).1 (u l g).2 + p.sent g
  proved : ∀ l, ∀ p ∈ s.up.seats l id, 1 ≤ p.step → ∀ b, ∀ d ∈ p.own.nodes[b]?, ∀ x : Shown, s.up.board.proved ((id, l, b, d), x) ≠ none →
    q.proved ⟨x.n, l, x.ct, x.pick, x.o, x.link⟩ ≠ none
/-- The pools of the check. -/
structure Pools (s : Left Γ ν) (t : Right Γ ν) : Prop where
  absent : ∀ id, t.cfg.shared id = none ↔ ∀ i, s.up.seats i id = none
  present : ∀ id, ∀ q ∈ t.cfg.shared id, ∃ c ∈ s.coin.coins id, Pooled C s t id q c
structure Rel (s : Left Γ ν) (t : Right Γ ν) : Prop where
  log : t.log = s.log
  logs : Logs C k s.log t.cfg.log s.up
  tables : Tables k s t
  seats : Seats C s
  parties : Parties C k s t
  pools : Pools C s t
  good : ¬ s.Bad

variable (ν)
/-- After the move `x`, a flag is up, or the answers agree and the relation holds again. -/
def Follows (x : Move (pooled Γ ν)) : Prop := ∀ s t, Rel C k s t →
  Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ Rel C k r.2 r'.2) 1 0 (left ν C Qa Qs k x s) (right ν C Qa Qs k x t)
/-- A claim on all moves of one kind. -/
def Moves (P : ∀ (Γ : Setting) ν, Move (pooled Γ ν) → Prop) : Prop :=
  ∀ (Γ : Setting) ν C Qa Qs k x, Γ.OnLines → #C < Γ.ρ.T → P Γ ν x → Follows ν C Qa Qs k x
def OnOracles : Prop := Moves fun _ _ x => x matches .oracle _ | .corrupt _ | .step _ _ (.inl _)
def OnIdeal : Prop := Moves fun _ _ x => x matches .ideal ..
def OnJoin : Prop := Moves fun _ _ x => x matches .step _ _ (.inr (.list ..))
def OnToss : Prop := Moves fun _ _ x => x matches .step _ _ (.inr (.toss ..))
def OnPool : Prop := Moves fun _ _ x => x matches .step _ _ (.inr (.link ..)) | .step _ _ (.inr (.check ..)) | .step _ _ (.inr (.ready ..))
def OnCommit : Prop := Moves fun _ _ x => x matches .step _ _ (.inr (.commit ..)) | .step _ _ (.inr (.reveal ..))
def OnScore : Prop := Moves fun _ _ x => x matches .step _ _ (.inr (.score ..))
def OnProve : Prop := Moves fun _ _ x => x matches .step _ _ (.inr (.prove ..))
def OnAnswer : Prop := Moves fun _ _ x => x matches .step _ _ (.inr (.answer ..))

end Glaze.Game.Joined.Hybrid
