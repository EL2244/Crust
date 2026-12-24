import Ogive.Proof.Plan.PairsSteps
import Ogive.Proof.Shared.Eval
import Ogive.Proof.Shared.MarksRuns
/-! # Two pairs: what holds between moves, on the one oracle g -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common Common.Hop
open Ogive.Front (Shadow Inner AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} (a : Rho × Mat) (s rest : Pair) (g : Table slots Γ) (v : Vals slots Γ) (ℓ : Trace slots Γ)

/-! ## Names that rest on calls -/
abbrev Heard (x : Point slots Γ) : Prop := Op.pub (onH x) ∈ ℓ
abbrev Has (e : Event slots Γ) : Prop := Op.mark e ∈ ℓ
def Pooled (pid : Hash) (S : Seats slots Γ) : Prop := Seated _ S ∧ ∃ J r, Heard ℓ (.pool S J r) ∧ g (onH (.pool S J r)) = pid
def Content (pid : Hash) (S : Seats slots Γ) (b K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (ct : Hash) : Prop :=
  Pooled g ℓ pid S ∧ Heard ℓ (.content pid S b K cm sum) ∧ g (onH (.content pid S b K cm sum)) = ct
def sumAt (sum : Fin 64 → Γ.ρ.Wrap) (pad : Fin 4 → Fin 64 → Γ.ρ.Half) (t : Fin 64) : Vec 6 Fq := Γ.ρ.opened (sum t - (Form.pairs slots).add fun l => pad l t)
/-- The record comes from a Take that passed. -/
def Taken (S : Seats slots Γ) (x : Attempt) : Prop := x.toss = x.pid ∧ ∃ b K cm sum sd pad, ∃ t : Fin 64, Content g ℓ x.pid S b K cm sum x.ct ∧ t.val < K ∧
  x.j = b + t ∧ (∀ l, Heard ℓ (.commit x.pid b K (S l) (sd l))) ∧ takenPads g x.pid S b K cm sd = some pad ∧ x.w = sumAt (slots := slots) sum pad t
def keyOf : PK := .of a (sumOf a s rest)
def muOf (msg : Bytes) : Bytes := eval g (digest fips (keyOf a s rest) msg)
/-- The request r with the records l has the digest d₁. -/
structure Listing (d₁ : Hash) (r : Ask (.pairs slots) Γ) (l : List Attempt) : Prop where
  (pool : Pooled g ℓ r.pid r.S) (keys : l.map Attempt.key = r.places) (nodup : r.places.Nodup) (size : 1 ≤ l.length ∧ l.length ≤ 64)
  (slots : (Form.pairs slots).Slots r.w) (taken : ∀ x ∈ l, Taken g ℓ r.S x) (msg : Op.pub (.inl (take 64 (g (.inl (keyOf a s rest).encode)) ++ r.msg)) ∈ ℓ)
  (heard : Heard ℓ (.list r.pid r.S r.approvers r.w (muOf a s rest g r.msg) (l.map fun x => (x.j, x.ct))))
  (name : g (onH (.list r.pid r.S r.approvers r.w (muOf a s rest g r.msg) (l.map fun x => (x.j, x.ct)))) = d₁)
/-- The digest d comes from this list and the coin. -/
def Coined (d d₁ : Hash) (r : Ask (.pairs slots) Γ) (l : List Attempt) (coin : Fin 2 → Key) : Prop :=
  Listing a s rest g ℓ d₁ r l ∧ Heard ℓ (.opened d₁ coin) ∧ g (onH (.opened d₁ coin)) = d
section Static
variable (d₁ : Hash) (r : Ask (.pairs slots) Γ) (l : List Attempt) (coin : Fin 2 → Key)
def pickAt (k : ℕ) : Option (Attempt × Pick) := eval g (pick a.2 (sumOf a s rest) d₁ (⟨r.pid, muOf a s rest g r.msg, l, ()⟩ : Listed Unit) coin k).run
/-- The number of places with a pick from m on and before n. -/
def picked (m n : ℕ) : ℕ := ((List.range' m (n - m)).filter fun k => (pickAt a s rest g d₁ r l coin k).isSome).length
def pieceA : Key := eval g (coinOf r.pid r.S d₁ (hidden Γ + 1))
def trueCoin : Fin 2 → Key := coinWith Γ (pieceA g d₁ r) (piece v r.pid r.S d₁)
def flagA (y : Attempt × Pick) : Bool := (eval g (tested r.S a.2 (fun _ => rest) (hidden Γ + 1) y.1 y.2.c)).1
def flagB (y : Attempt × Pick) : Bool := (Look.flag y.1.pid r.S y.1.j y.2.c).view a.2 s v
/-- Both groups pass at the place k under the true coin. -/
def Joint (k : ℕ) : Prop := ∃ y, pickAt a s rest g d₁ r l (trueCoin g v d₁ r) k = some y ∧ flagB a s v r y ∧ flagA a rest g r y
/-- The flags of B up to the first joint pass. -/
structure Lives (lv : List Bool) : Prop where
  (size : 1 ≤ lv.length ∧ lv.length ≤ l.length)
  (flag : ∀ k < lv.length, lv.getD k false = (pickAt a s rest g d₁ r l (trueCoin g v d₁ r) k).elim false (flagB a s v r))
  (early : ∀ k, k + 1 < lv.length → ¬ Joint a s rest g v d₁ r l k) (last : lv.length < l.length → Joint a s rest g v d₁ r l (lv.length - 1))
def Node.start : Node → ℕ | .first => 0 | .root _ k => k + 1 | .next c .. => c.start
/-- The shut value e stands before the place n. -/
def At (e : Node) (n : ℕ) : Prop := e.start ≤ n ∧ e.size = picked a s rest g d₁ r l coin e.start n
end Static
/-- The open value ch stands m links behind the first value under d. -/
inductive Links (d : Hash) : ℕ → Hash → Prop
  | first {G x y ch} : Heard ℓ (.begin d G x y) → g (onH (.begin d G x y)) = ch → Links d 0 ch
  | next {m ch f x ch'} : Links d m ch → Heard ℓ (.chain ch f x) → g (onH (.chain ch f x)) = ch' → Links d (m + 1) ch'
variable (σ : State slots Γ) (t : Shadow (.pairs slots) Γ)

/-! ## Pools -/
structure Pools : Prop where
  runs : ∀ x, some x ∈ σ.runs → Seated _ x.S ∧ x.S x.p ≠ Γ.u
  sound : ∀ i, (σ.keepers i).Sound
  pool : ∀ i pid P, (σ.keepers i).pools pid = some P → Pooled g ℓ pid P.S ∧ P.S P.p = i ∧ i ≠ Γ.u ∧ P.toss = pid
  seat : ∀ pid S, Has ℓ (.seat pid S) → Pooled g ℓ pid S
  took : ∀ i pid δ, Has ℓ (.took i pid δ) → pid ∈ (σ.keepers i).seen ∧ ∀ P, (σ.keepers i).pools pid = some P →
    ∃ x, P.more.string = some x ∧ δ = x + (Look.string pid P.S (mateOf P.p)).view a.2 s v

/-! ## Blocks -/
/-- The Commit of the place p of B answered. -/
def Sent (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (b K : ℕ) : Prop := .make (.com pid S p b K) ∈ ℓ ∧
  (∃ parts, ((Look.sent pid S p b K).view a.2 s v).2 = some parts ∧ t.sent (S p, pid, b) = some ((v (.com pid S p b K)).1, parts)) ∧
  ∀ j < K, (Look.fails pid S (b + j)).view a.2 s v = false
def Ready (x : Attempt) : Prop := (x.pid, x.j) ∈ t.ready ∧ Has ℓ (.summed x.pid x.j x.w)
def Both (pid : Hash) (S : Seats slots Γ) (b K : ℕ) (ct : Hash) : Prop := ∀ e, Has ℓ (.opens (S (inB Γ e)) (S (partner (inB Γ e))) pid b K ct)
/-- The block is complete, and it is extractable or no Take passes on it. -/
def Done (pid : Hash) (S : Seats slots Γ) (b K : ℕ) : Prop := ∃ cm sum ct, Content g ℓ pid S b K cm sum ct ∧ Both ℓ pid S b K ct ∧
  ((∃ sd pad, (∀ e, Heard ℓ (.commit pid b K (S (inA Γ e)) (sd (inA Γ e)))) ∧ (∀ e, sd (inB Γ e) = v (.tag pid b K (S (inB Γ e)))) ∧
      takenPads g pid S b K cm sd = some pad ∧
      ∀ j : Fin 64, j.val < K → (pid, b + j) ∈ t.ready ∧ Has ℓ (.summed pid (b + j) (sumAt (slots := slots) sum pad j))) ∨
    ∃ e, Has ℓ (.void pid b K (S (inA Γ e)) (cm (inA Γ e))) ∨ ∃ sd, Heard ℓ (.commit pid b K (S (inA Γ e)) sd) ∧
      (g (onH (.commit pid b K (S (inA Γ e)) sd))).1 = cm (inA Γ e) ∧ padsOf K (g (onH (.commit pid b K (S (inA Γ e)) sd))).2 = none)
structure Blocks : Prop where
  token : ∀ i label pid b K, Has ℓ (.token i label pid b K) → Heard ℓ (.token pid b K i) ∧ g (onH (.token pid b K i)) = label
  made : ∀ pid S p b K, .make (.com pid S p b K) ∈ ℓ → Proper ℓ g (.com pid S p b K) ∧ 1 ≤ K ∧ ∀ j < b + K, (σ.keepers (S p)).Past pid j
  apart : ∀ pid S p b K b' K', .make (.com pid S p b K) ∈ ℓ → .make (.com pid S p b' K') ∈ ℓ → b = b' ∧ K = K' ∨ b + K ≤ b' ∨ b' + K' ≤ b
  committed : ∀ i pid b K P, InB i → (σ.keepers i).blocks (pid, b) = some (.committed K) → (σ.keepers i).pools pid = some P → Sent a s v ℓ t pid P.S P.p b K
  opened : ∀ i pid b K cm sum ct P, (σ.keepers i).blocks (pid, b) = some (.opened K cm sum ct) → (σ.keepers i).pools pid = some P →
    Content g ℓ pid P.S b K cm sum ct ∧ (InB i → ∃ l, Has ℓ (.opens i l pid b K ct))
  opens : ∀ i l pid b K ct, Has ℓ (.opens i l pid b K ct) → (σ.keepers i).Left (pid, b) ∧ (i, ct) ∈ t.opens ∧ block pid b K ⊆ σ.attempts ∧
    ∃ S p cm sum, S p = i ∧ l = S (partner p) ∧ Content g ℓ pid S b K cm sum ct ∧ cm p = (v (.com pid S p b K)).1 ∧ Sent a s v ℓ t pid S p b K
  shadow : ∀ i ct, (i, ct) ∈ t.opens → ∃ l pid b K, Has ℓ (.opens i l pid b K ct)
  done : ∀ pid S p b K, .make (.com pid S p b K) ∈ ℓ → ¬ Shut ℓ (.com pid S p b K) → Done g v ℓ t pid S b K
  summed : ∀ pid j w, Has ℓ (.summed pid j w) → ∃ S b K ct, Pooled g ℓ pid S ∧ Both ℓ pid S b K ct ∧ b ≤ j ∧ j < b + K
  count : ∃ D : Finset (Hash × ℕ), t.tosses = #D ∧ D ⊆ σ.attempts ∧ ∀ x ∈ D, ∃ w, Has ℓ (.summed x.1 x.2 w)
  records : ∀ i, (σ.keepers i).Recorded fun x => (∃ S, Taken g ℓ S x) ∧ (InB i → Ready ℓ t x)

/-! ## Lists -/
/-- The place n of the list d₁ lies behind its first joint pass. -/
def Behind (d₁ : Hash) (n : ℕ) : Prop := ∃ lv, σ.live d₁ = some lv ∧ lv.length ≤ n
structure Lists : Prop where
  entry : ∀ e ∈ σ.log, e.i ≠ Γ.u ∧ (∃ p, e.r.S p = e.i) ∧ Has ℓ (.listed e.i e.d₁) ∧ Has ℓ (.home e.d₁ e.r.pid e.r.S) ∧
    (∃ l, Listing a s rest g ℓ e.d₁ e.r l ∧ (InB e.i → ∀ x ∈ l, Ready ℓ t x)) ∧ (∀ x, e.r.places[0]? = some x → (σ.keepers e.i).First x) ∧
    ∀ x ∈ e.r.places, ¬ (σ.keepers e.i).Ahead x ∧ ¬ (σ.keepers e.i).InBlock x
  listed : ∀ i d₁, Has ℓ (.listed i d₁) → ∃ r, ⟨i, d₁, r⟩ ∈ σ.log
  held : ∀ i d₁ l, (σ.keepers i).lists d₁ = some l → ∃ r, ⟨i, d₁, r⟩ ∈ σ.log ∧ Listing a s rest g ℓ d₁ r l.places ∧ l.pid = r.pid ∧
    l.mu = muOf a s rest g r.msg ∧ l.more.w = r.w ∧ l.more.pid = r.pid ∧ l.more.S = r.S ∧ ∀ P, (σ.keepers i).pools l.pid = some P → P.more.string.isSome
  home : ∀ d pid S, Has ℓ (.home d pid S) → ∃ d₁ r l, r.pid = pid ∧ r.S = S ∧ (d = d₁ ∧ Listing a s rest g ℓ d₁ r l ∨ ∃ coin, Coined a s rest g ℓ d d₁ r l coin)
  live : ∀ d₁ lv, σ.live d₁ = some lv → Has ℓ (.opened d₁) ∧ ∃ r l, Listing a s rest g ℓ d₁ r l ∧ AllListed σ.log r.S d₁ ∧ Lives a s rest g v d₁ r l lv ∧
    ∀ k < lv.length, ∀ x, l[k]? = some x → Has ℓ (.placed x.pid x.j x.w (muOf a s rest g r.msg)
      ((pickAt a s rest g d₁ r l (trueCoin g v d₁ r) k).map (·.2.c)) (lv.getD k false))
  quiet : ∀ d₁, σ.live d₁ = none → ¬ Has ℓ (.opened d₁) ∧ (∀ pid S κ k, .make (.shf pid S d₁ κ k) ∉ ℓ) ∧ (∀ κ, ¬ Has ℓ (.known d₁ κ)) ∧
    ∀ e ∈ σ.log, e.d₁ = d₁ → ¬ AllListed σ.log e.r.S d₁
  shut : ∀ pid S d₁ κ k, ¬ Shut ℓ (.shf pid S d₁ κ k)
  placed : ∀ pid j w mu c b, Has ℓ (.placed pid j w mu c b) → ∃ d₁ r l lv k, σ.live d₁ = some lv ∧ Listing a s rest g ℓ d₁ r l ∧ AllListed σ.log r.S d₁ ∧
    k < lv.length ∧ r.places[k]? = some (pid, j) ∧ mu = muOf a s rest g r.msg
  free : ∀ e ∈ σ.log, InB e.i → ∀ n x, e.r.places[n]? = some x → ((σ.keepers e.i).free x).isSome → Behind σ e.d₁ n
  other : ∀ e ∈ σ.log, InB e.i → ∀ n x d n', e.r.places[n]? = some x → (σ.keepers e.i).Held x d n' → d ≠ e.d₁ → Behind σ e.d₁ n
  pair : ∀ e ∈ σ.log, ∀ e' ∈ σ.log, InB e.i → e.i = e'.i → e.d₁ ≠ e'.d₁ → ∀ n n' x, e.r.places[n]? = some x → e'.r.places[n']? = some x →
    Behind σ e.d₁ n ∨ Behind σ e'.d₁ n'

/-! ## Chains -/
/-- The chain c of a party of B, with its names y, after the places before n. -/
structure Chained (d₁ : Hash) (r : Ask (.pairs slots) Γ) (l : List Attempt) (lv : List Bool) (n : ℕ) (c : Chain) (node : Option Node)
    (sym : ℕ → Option (Hash ⊕ Node)) (gone : ℕ → Option Kept) : Prop where
  piece : c.coin (hidden Γ) = piece v r.pid r.S d₁
  «open» : node = none → c.coin = trueCoin g v d₁ r ∧ Links g ℓ c.d (picked a s rest g d₁ r l c.coin 0 n) c.ch ∧ ∀ k < n, ¬ Joint a s rest g v d₁ r l k
  shut : ∀ e, node = some e → Proper ℓ g (.ch r.pid r.S c.d e) ∧ At a s rest g d₁ r l c.coin e n ∧ (c.coin = trueCoin g v d₁ r → lv.length ≤ n)
  kept : ∀ k y, c.kept k = some y → k < n ∧ k < lv.length ∧ pickAt a s rest g d₁ r l (trueCoin g v d₁ r) k = some (y.x, y.pick) ∧ y.flag = lv.getD k false ∧
    (y.flag → (sym k = none → Joint a s rest g v d₁ r l k) ∧ ∀ e, sym k = some e → Proper ℓ g (.sho r.pid r.S c.d e k))
  gone : ∀ k y, gone k = some y → k < n ∧ ∃ e, sym k = some e ∧ Proper ℓ g (.sho r.pid r.S c.d e k)
/-- The party i has used the digest d, and its list under d, if it stands, meets Q. -/
def Used (i : Γ.Party) (d : Hash) (Q : Listed (After slots Γ) → Chain → Prop) : Prop := ∃ d₁ r coin, ⟨i, d₁, r⟩ ∈ σ.log ∧ Heard ℓ (.opened d₁ coin) ∧
  g (onH (.opened d₁ coin)) = d ∧ ∀ l, (σ.keepers i).lists d₁ = some l → ∃ c, l.more.chain = some c ∧ c.d = d ∧ Q l c
structure Chains : Prop where
  blank : ∀ i d₁ l, (σ.keepers i).lists d₁ = some l → l.more.chain = none ∨ ¬ InB i → l.more.node = none ∧ (∀ k, l.more.sym k = none) ∧ ∀ k, l.more.gone k = none
  chain : ∀ i d₁ l c r, (σ.keepers i).lists d₁ = some l → l.more.chain = some c → ⟨i, d₁, r⟩ ∈ σ.log →
    Coined a s rest g ℓ c.d d₁ r l.places c.coin ∧ Has ℓ (.home c.d r.pid r.S) ∧ (¬ InB i → c.coin (hidden Γ + 1) = pieceA g d₁ r) ∧
    (InB i → ∃ lv, σ.live d₁ = some lv ∧ Chained a s rest g v ℓ d₁ r l.places lv c.done c l.more.node l.more.sym l.more.gone)
  side : ∀ d b, Has ℓ (.side d b) → ∃ d₁ r l coin, Coined a s rest g ℓ d d₁ r l coin ∧ b = decide (coin (hidden Γ + 1) = pieceA g d₁ r)
  bit : ∀ d k b, Has ℓ (.bit d k b) → ∃ d₁ r l coin y, Coined a s rest g ℓ d d₁ r l coin ∧ pickAt a s rest g d₁ r l coin k = some y ∧ b = flagA a rest g r y
  link : ∀ ch d k, Has ℓ (.link ch d k) → ∃ d₁ r l coin, Coined a s rest g ℓ d d₁ r l coin ∧ (pickAt a s rest g d₁ r l coin k).isSome ∧
    Links g ℓ d (picked a s rest g d₁ r l coin 0 k) ch
  step : ∀ d e k, Has ℓ (.step d e k) → ∃ d₁ r l coin, Coined a s rest g ℓ d d₁ r l coin ∧ (pickAt a s rest g d₁ r l coin k).isSome ∧ At a s rest g d₁ r l coin e k
  body : ∀ pid S d e p x, .once (.bod pid S d e p x) ∈ ℓ → Used g ℓ σ (S p) d fun l _ => ∃ e', l.more.node = some e' ∧ e.size < e'.size
  slot : ∀ pid S d e k p x, .once (.slo pid S d (.inr e) k p x) ∈ ℓ → Used g ℓ σ (S p) d fun l _ => ∃ e', l.more.node = some e' ∧ e.size < e'.size
  fill : ∀ pid S d i x, .once (.str pid S (.fill d i x)) ∈ ℓ → Used g ℓ σ i d fun l c => l.places.length ≤ c.done

/-! ## All of it -/
structure Inv : Prop where
  (pools : Pools a s g v ℓ σ) (blocks : Blocks a s g v ℓ σ t) (lists : Lists a s rest g v ℓ σ t) (chains : Chains a s rest g v ℓ σ)
/-- With no key nothing has happened but calls of oracles. -/
def Idle : Prop := σ.runs = [] ∧ σ.attempts = ∅ ∧ (∀ i, σ.keepers i = .empty) ∧ σ.log = [] ∧ (∀ d, σ.live d = none) ∧ (∀ x ∈ ℓ, ∃ z, x = .pub z) ∧
  t.opens = [] ∧ t.tosses = 0
/-- The table holds the answers to the public calls. -/
def Tabled : Prop := ∀ z, t.table z = if .pub (.inr z) ∈ ℓ then some (g (.inr z)) else none
/-- The state of the game is the state on names, read as values. -/
def State.read : Pairs.State slots Γ := ⟨σ.dealt, σ.key.map (piecesOf Γ s), σ.runs, σ.attempts, fun i => (σ.keepers i).map (After.read v), σ.log⟩
structure Good (σ₀ : Pairs.State slots Γ) (σ : All slots Γ) (ℓ : Trace slots Γ) : Prop where
  (read : σ₀ = σ.1.read s v) (table : Tabled g ℓ σ.2) (idle : σ.1.key = none → Idle ℓ σ.1 σ.2) (dealt : σ.1.key.isSome → σ.1.dealt)
  (inv : ∀ rest, σ.1.key = some rest → Inv a s rest g v ℓ σ.1 σ.2)
/-- The moves that P names are safe and keep Good. -/
def Stays (P : ∀ {slots Γ}, Ora slots Γ ⊕ Move slots Γ → Prop) : Prop := ∀ slots (Γ : Setting) (a : Rho × Mat) s (g : Table slots Γ) (v : Vals slots Γ), Solves g v →
  ∀ x σ₀ σ ℓ, P x → Good a s g v σ₀ σ ℓ → Clean ℓ g v →
    Safe a.2 s g v (reply false a s x σ) ℓ fun r ℓ' => r.1 = (eval g (reply₀ a (some s) x σ₀)).1 ∧ Good a s g v (eval g (reply₀ a (some s) x σ₀)).2 r.2 ℓ'
def KeepsSmall : Prop := Stays fun x => match x with | .inl _ | .inr (.deal _) | .inr (.keep ..) => True | _ => False
def KeepsCommit : Prop := Stays fun x => match x with | .inr (.commit ..) => True | _ => False
def KeepsOpen : Prop := Stays fun x => match x with | .inr (.open ..) => True | _ => False
def KeepsTake : Prop := Stays fun x => match x with | .inr (.take ..) => True | _ => False
def KeepsList : Prop := Stays fun x => match x with | .inr (.list ..) => True | _ => False
def KeepsA : Prop := Stays fun x => match x with | .inr (.flags i ..) | .inr (.call i ..) => ¬ InB i | _ => False
def KeepsFlags : Prop := Stays fun x => match x with | .inr (.flags i ..) => InB i | _ => False
def KeepsCall : Prop := Stays fun x => match x with | .inr (.call i ..) => InB i | _ => False
end Ogive.Pairs.Sym
