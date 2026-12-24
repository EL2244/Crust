import Common.Hops.Statement.Boxes
import Moulin.Engine.Reductions
import MoulinUnaided.Whole.Pairwise.Prf
/-! # Channels and pairwise keys of threshold ML-DSA: the layer, the game, the reductions and the claim
This module lays real channels over a game whose channels are ideal, and it bounds what they cost. Each owner of a
long-term key holds a key of the encapsulation scheme. Key generation and resharing derive pairwise keys. Tags,
encryptions to one receiver and the streams of pads are PRF values under pairwise keys. The test of echoes (C4) and
the test of keys and ciphertexts (C8) are real, and a failure drops the party's run. The rest stays as ideal as in the
game below, and a stored share keeps its keys under a number. A flag counts as a win for the adversary. Beyond the
protocol, the adversary names the keys of corrupt parties and the bytes of encapsulations to them. It may read each
pairwise key that an honest party shares with a corrupt party, in a run or in a stored share. It may also ask an owner
for PRF values on inputs outside the setup, under the key of any ciphertext that passes C8. -/
open _root_.Common Common.Coin Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset
open _root_.Common (ofCoins Two Tab lazyT laws)
open _root_.Common (Layer Game Nothing Closed odds onBelow)
variable {G : Setup} {T : Kinds} {α β ι Q' : Type} {R' : Q' → Type}

/-- The step that a call moves. The options are round 1 (`start`), the reply to it that fixes the session identifier sid
and the context `label` for the derivation of pairwise keys (`first`), a reply that runs the test of echoes on the
title `n`, the digest `d` and the values `x` listed by sender (`test`), or any other step (`other`). -/
inductive Step (G : Setup) (T : Kinds)
  | start | first (sid : T.Sid) (label : T.L) | test (n : Title) (d : T.D) (x : Party G → T.X) | other
/-- The target of a call. It names the number `run` of the party's run, the party, the task `task` and the step `step`.
The run number also covers the party's steps after the final check. -/
structure Aim (G : Setup) (T : Kinds) where (run : ℕ) (seat : Party G) (task : Moulin.Engine.Task G) (step : Step G T)
/-- What a call has done. It has done nothing, started a run, sent an echo with title `n`, digest `d` and value `x`,
passed the final check, or taken an online round of a signing request on digest `d`. After the final check, `no` is
the number under which the new parties keep their keys, and `ring` gives this number for each share that the session writes. -/
inductive Done (T : Kinds)
  | nothing | started | echo (n : Title) (d : T.D) (x : T.X) | gated (no : ℕ) | wave (step : Fin 4) (d : T.D)
/-- The streams of a pair of parties. For `none`, the pair has the streams "pad" and "share". For an online round, the
pair has one stream of type `T.Long`. -/
abbrev Streams (T : Kinds) : Option (Fin 4) → Type | none => T.Pad × T.Share | some _ => T.Long
/-- A net tells the layer which party a call moves and what that party then did. The adversary of the layer makes the
calls `Q`, which `aim` and `go` turn into calls `Q₀` of the game below on notes of type `μ`. `free` marks the oracle
calls of the game below, and `ring` gives the number under which the stored share of a task keeps its keys. -/
structure Net (G : Setup) (T : Kinds) (I : Type) {Q₀ : Type} (R₀ : Q₀ → Type) where
  (Q μ : Type) (R : Q → Type) (free : Q₀ → Bool) (notes : I → μ) (ring : ℕ → ℕ)
  (aim : Q → μ → Coin.Prog Q₀ R₀ (Option (Aim G T))) (go : (x : Q) → Dealt → μ → Coin.Prog Q₀ R₀ ((R x × Done T) × μ))
variable {I σ Q₀ : Type} {R₀ : Q₀ → Type} (B : Net G T I R₀) (N : Hosts G)
/-- What the layer reads or changes of the state `σ` of the game below. It gives the ideal test of echoes (`logged`), what
party i encrypts to party j on a digest, and `refit`. `refit` puts given streams of honest pairs in place of the
streams that the call drew. Only the layer of the protocol's game uses it, and the reduction does not. -/
structure Sight (σ : Type) where
  (logged : B.μ × σ → Party G → Title → T.D → T.X → Prop) (sealed : σ → T.D → Party G → Party G → Dealt)
  (refit : (x : B.Q) → Moulin.Engine.Task G → (n : Option (Fin 4)) → (Party G → Party G → Streams T n) → B.R x × σ → B.R x × σ)

/-- What the coordinator adds to a call. For corrupt parties, it supplies the public keys `pk` and the seeds `seed` for
encapsulation to them. For each sender, it supplies the ciphertexts `ct`, the tags `tags` and the encryptions to one
receiver. -/
structure Given (G : Setup) where (pk ct : Party G → Bytes) (seed tags : Party G → Block) (seals : Party G → Dealt)
/-- What the corrupt old party `i` encrypts to the new party `j` under title `n` of task `t`, as the coordinator names it
in `e`. The value is zero unless `n` is the title `.inl .one`, `j` is new in `t`, and `i` is a corrupt old party of
`t`. -/
def Given.opened (e : Given G) (n : Title) (t : Moulin.Engine.Task G) (j i : Party G) : Dealt :=
  if n = .inl .one ∧ j ∈ t.new ∧ i ∈ t.old ∩ G.C then e.seals i else 0
/-- What the party adds to its message, listed by receiver. The message carries ciphertexts `ct`, tags `tags` and
encryptions to one receiver. Each field is empty or zero by default. -/
structure Shown (G : Setup) where
  (ct : Party G → Bytes := fun _ => []) (tags : Party G → Block := 0) (seals : Party G → Dealt := 0)
inductive Up (B : Net G T I R₀)
  | go (x : B.Q) (e : Given G) | key (w : T.Sid ⊕ ℕ) (j i : Party G) | outside (a : Party G) (ct y : Bytes) | ora (x : Q₀)
abbrev Up.Reply : Up B → Type
  | go x _ => Option (B.R x × Shown G) | key .. => Option Block | outside .. => Block | ora x => Option (R₀ x)
inductive Low (B : Net G T I R₀) (N : Hosts G)
  | aim (x : B.Q) | go (x : B.Q) (v : Dealt) | ora (x : Q₀)
  | logged (i : Party G) (n : Title) (d : T.D) (x : T.X) | sealed (d : T.D) (i j : Party G)
  | refit (x : B.Q) (t : Moulin.Engine.Task G) (n : Option (Fin 4)) (π : Party G → Party G → Streams T n) (r : B.R x) | svc (y : Svc N T)
abbrev Low.Reply : Low B N → Type
  | aim _ => Option (Aim G T) | go x _ => B.R x × Done T | ora x => R₀ x | logged .. => Bool
  | sealed .. => Dealt | refit x .. => B.R x | svc y => y.Reply
abbrev Lay := Coin.Prog (Low B N) (Low.Reply B N)
variable {B N}
def svc (y : Svc N T) : Lay B N y.Reply := Coin.call (Low.svc y)

/-- The derivation of pairwise keys runs for party `j` and party `i` in a run of task `t`. This holds when the two parties
differ, `i` is old or new in `t`, and one of the two is new. -/
def Keyed (t : Moulin.Engine.Task G) (j i : Party G) : Prop := i ≠ j ∧ i ∈ t.old ∪ t.new ∧ (i ∈ t.new ∨ j ∈ t.new)
variable (B) in
/-- The number under which the stored share of task `t` keeps its keys, obtained through `ring`. The result is none for a
task of kind `make`. -/
def Net.record (t : Moulin.Engine.Task G) : Option ℕ :=
  match t.kind with | .make _ => none | .batch _ _ no _ | .hand _ _ no _ => some (B.ring no)
structure Notes (N : Hosts G) (T : Kinds) where
  (used : Party G → Party G → ℕ) (own : ℕ → Party G → Option (Slot N ⊕ Bytes × Block)) (rid : ℕ → Option T.Sid)
  (rings : (T.Sid ⊕ ℕ) × Party G → Option (Party G → ℕ)) (out : List ℕ)
def Notes.init : Notes N T := ⟨0, fun _ _ => none, fun _ => none, fun _ => none, []⟩
def Notes.key (u : Notes N T) (w : T.Sid ⊕ ℕ) (j i : Party G) : ℕ := (u.rings (w, j)).elim 0 (· i)
def Notes.keep (u : Notes N T) (w : T.Sid ⊕ ℕ) (new : Party G → Option (Party G → ℕ)) : Notes N T :=
  { u with rings := fun y => u.rings y <|> if y.1 = w then new y.2 else none }
def Notes.slot (u : Notes N T) (j i : Party G) : Option (Slot N) :=
  if h : (j ∉ G.C ∧ i ∉ G.C ∧ j ≠ i) ∧ u.used j i < N.cap j i then some ⟨⟨(j, i), h.1⟩, ⟨_, h.2⟩⟩ else none
def pairs {β : Type} (P : Finset (Party G)) (d : β) (p : Party G → Party G → Lay B N β) : Lay B N (Party G → Party G → β) :=
  family fun a => family fun b => if a < b ∧ a ∈ P \ G.C ∧ b ∈ P \ G.C then p a b else pure d
variable (K : Kem) (nb : ℕ) (text : Bool) (pk : Party G → Bytes) (tab : Slot N → Bytes)
def adds (x : B.Q) (a : Aim G T) (e : Given G) (u : Notes N T) (r : B.R x) (done : Done T) :
    Lay B N (Option (B.R x × Shown G) × Notes N T) :=
  let j := a.seat; let t := a.task
  match done, u.rid a.run with
  | .started, _ =>
    let own (i : Party G) : Option (Slot N ⊕ Bytes × Block) := if ¬ Keyed t j i then none else
      if i ∈ G.C then some (.inr (K.enc (e.pk i) (e.seed i))) else (u.slot j i).map .inl
    pure (some (r, { ct := fun i => (own i).elim [] (·.elim tab (·.1)) }), { u with
      own := Function.update u.own a.run own, used := fun j' i => u.used j' i + if j' = j ∧ Keyed t j i then 1 else 0 })
  | .echo n d y, some sid => do
    let key := u.key (.inl sid) j
    let tags ← family fun i => if i ∈ (testers t n).erase j then svc (.eval (key i) (.echo ⟨n, j, i, d, y⟩)) else pure 0
    let seals ← family fun i => if n = .inl .one ∧ j ∈ t.old ∧ i ∈ (t.new \ G.C).erase j then do
      pure ((← if text then Coin.call (Low.sealed d j i) else pure 0) + (← svc (.eval (key i) (.encryption sid j i)))) else pure 0
    pure (some (r, { tags, seals }), u)
  | .gated no, some sid => do
    let u := u.keep (.inr no) fun i => if i ∈ t.new then u.rings (.inl sid, i) else none
    if ¬ text then pure (some (r, {}), u) else
    let π ← pairs t.old (Classical.arbitrary _) fun a b => do
      pure (← svc (.eval (u.key (.inl sid) a b) (.pad sid)), ← svc (.eval (u.key (.inl sid) a b) (.share sid)))
    (fun r => (some (r, {}), u)) <$> Coin.call (Low.refit x t none π r)
  | .wave n d, some sid => if ¬ text then pure (some (r, {}), u) else do
    let π ← pairs t.old (Classical.arbitrary _) fun a b => svc (.eval (u.key (.inl sid) a b) (.request n d))
    (fun r => (some (r, {}), u)) <$> Coin.call (Low.refit x t (some n) π r)
  | _, _ => pure (some (r, {}), u)
def moves (x : B.Q) (a : Aim G T) (e : Given G) (u : Notes N T) : Lay B N (Option (B.R x × Shown G) × Notes N T) :=
  let j := a.seat; let t := a.task
  let drop : Lay B N _ := pure (none, { u with out := a.run :: u.out })
  let go (v : Dealt) := do let (r, done) ← Coin.call (Low.go x v); adds K text tab x a e u r done
  match a.step, u.rid a.run with
  | .start, _ => if (∀ i, Keyed t j i → if i ∈ G.C then K.key (e.pk i) else K.key (pk i) ∧ (u.slot j i).isSome) ∧
      ∀ no ∈ B.record t, j ∈ t.old → (u.rings (.inr no, j)).isSome then go 0 else pure (none, u)
  | .first sid label, _ => if ¬ ∀ i, Keyed t j i → K.ct (e.ct i) then drop else do
    let (r, done) ← Coin.call (Low.go x 0)
    if ¬ done matches .echo .. then pure (some (r, {}), u) else
    let ring ← family fun i => match u.own a.run i with
      | some (.inl s) => svc (.pair s label (e.ct i))
      | some (.inr own) => if h : i ∈ G.C then svc (.pairC j ⟨i, h⟩ own label (e.ct i)) else pure 0
      | none => pure ((B.record t).elim 0 fun no => u.key (.inr no) j i)
    adds K text tab x a e { u.keep (.inl sid) (Function.update (fun _ => none) j ring) with
      rid := Function.update u.rid a.run sid } r done
  | .test n d y, some sid => do
    let key := u.key (.inl sid); let them := (senders t n).erase j
    if ¬ (← (them.sort (· ≤ ·)).allM fun i => svc (.test (key j i) ⟨n, i, j, d, y i⟩ (e.tags i))) then drop else
    if text then
      let _ ← family fun i => if i ∈ them \ G.C then do if ¬ (← Coin.call (Low.logged i n d (y i))) then svc .lose else pure ()
        else pure ()
      if n = .inl .final then let _ ← pairs (t.old ∪ t.new) () fun a b => svc (.agree (key a b) (key b a))
    let v ← family fun i => if n = .inl .one ∧ j ∈ t.new ∧ i ∈ (t.old \ G.C).erase j then do
      pure (e.seals i - (← svc (.eval (key j i) (.encryption sid i j))) - (← if text then Coin.call (Low.sealed d i j) else pure 0))
      else pure (e.opened n t j i)
    go (∑ i, v i)
  | .test .., none => pure (none, u)
  | .other, _ => go 0
def layer : (x : Up B) → Notes N T → Lay B N (x.Reply × Notes N T)
  | .go x e, u => do
    let some a ← Coin.call (Low.aim x) | (fun r : B.R x × Done T => (some (r.1, {}), u)) <$> Coin.call (Low.go x 0)
    if nb ≤ a.run ∨ a.run ∈ u.out then pure (none, u)
    else moves K text pk tab x a e u
  | .key w j i, u => (·, u) <$> svc (.read (u.key w j i))
  | .outside a ct y, u => if K.ct ct then (·, u) <$> svc (.outside a ct y) else pure (0, u)
  | .ora x, u => if B.free x then (fun r : R₀ x => (some r, u)) <$> Coin.call (Low.ora x) else pure (none, u)

structure Below (I σ : Type) {Q₀ : Type} (R₀ : Q₀ → Type) where (init : M (I × σ)) (answer : (x : Q₀) → σ → M (R₀ x × σ))
variable (S : Sight B σ) (Γ : Below I σ R₀) (H : Bytes → Out)
abbrev Sight.St (_ : Sight B σ) := B.μ × σ
variable (B) in
def Net.goes (x : B.Q) (v : Dealt) (z : B.μ × σ) : PMF ((B.R x × Done T) × B.μ × σ) :=
  (distM H ((B.go x v z.1).serve Γ.answer z.2)).map fun r => (r.1.1, r.1.2, r.2)
def Sight.fitted (x : B.Q) (t : Moulin.Engine.Task G) (n : Option (Fin 4)) (π : Party G → Party G → Streams T n)
    (o : (B.R x × Done T) × S.St) : (B.R x × Done T) × S.St :=
  let y := S.refit x t n π (o.1.1, o.2.2); ((y.1, o.1.2), o.2.1, y.2)
structure Ghost where
  (Good : S.St → Prop) (lost : σ → Prop) (Aims : S.St → B.Q → Option (Aim G T) → Prop)
  (born : S.St → ℕ → Option (Party G × Moulin.Engine.Task G)) (rid : S.St → ℕ → Option T.Sid) (root : S.St → T.D → Option (Moulin.Engine.Task G × T.Sid))
  (met : S.St → ℕ → Prop) (passed : S.St → T.Sid → Prop) (stored : S.St → Fin 4 → T.D → Option (Party G → Party G → T.Long))
variable {S} (g : Ghost S)
def Alike (t : Moulin.Engine.Task G) (π π' : Party G → Party G → β) : Prop := ∀ a b, a < b → a ∈ t.old \ G.C → b ∈ t.old \ G.C → π a b = π' a b
structure Ghost.Grows (z z' : S.St) : Prop where
  good : g.Good z'
  root : ∀ d w, g.root z d = some w → g.root z' d = some w
  logged : ∀ i n d x, S.logged z i n d x → S.logged z' i n d x
  sealed : ∀ i d x j, S.logged z i (.inl .one) d x → S.sealed z'.2 d i j = S.sealed z.2 d i j
structure Ghost.Still (z z' : S.St) : Prop extends g.Grows z z' where
  (born : g.born z' = g.born z) (rid : g.rid z' = g.rid z) (met : g.met z' = g.met z) (passed : g.passed z' = g.passed z)
  (stored : g.stored z' = g.stored z)
structure Ghost.Aimed (z : S.St) (a : Aim G T) : Prop where
  born : a.step ≠ .start → g.born z a.run = some (a.seat, a.task)
  test : ∀ n d y, a.step = .test n d y → ∀ r ∈ g.rid z a.run, g.root z d = some (a.task, r) ∧ (n ≠ .inl .one → g.met z a.run)
structure Ghost.Went (z : S.St) (a : Option (Aim G T)) (done : Done T) (z' : S.St) : Prop extends g.Grows z z' where
  started : done = .started → ∃ b ∈ a, b.step = .start ∧ g.born z b.run = none ∧ g.born z' b.run = some (b.seat, b.task) ∧
    b.task.Ok ∧ b.seat ∈ (b.task.old ∪ b.task.new) \ G.C
  born : ∀ c, g.born z' c = g.born z c ∨ done = .started ∧ ∃ b ∈ a, c = b.run
  first : ∀ b ∈ a, ∀ r label, b.step = .first r label → ∀ n d y, done = .echo n d y → n = .inl .one ∧ g.rid z b.run = none ∧
    g.rid z' b.run = some r ∧ ∀ c j t, g.born z c = some (j, t) → g.rid z c = some r → j ≠ b.seat ∧ t = b.task
  rid : ∀ c, g.rid z' c = g.rid z c ∨ ∃ b ∈ a, c = b.run ∧ (∃ r label, b.step = .first r label) ∧ ∃ n d y, done = .echo n d y
  met : ∀ c, (g.met z c → g.met z' c) ∧ (g.met z' c → g.met z c ∨ ∃ b ∈ a, c = b.run ∧ ∃ d y, b.step = .test (.inl .one) d y)
  echo : ∀ n d y, done = .echo n d y → ∃ b ∈ a, b.step ≠ .start ∧ ∃ r ∈ g.rid z' b.run, g.root z' d = some (b.task, r) ∧
    S.logged z' b.seat n d y ∧ (n = .inl .one → ∃ r label, b.step = .first r label) ∧ (n ≠ .inl .one → g.met z' b.run)
  gated : ∀ no, done = .gated no → ∃ b ∈ a, (∃ d y, b.step = .test (.inl .final) d y) ∧
    ∀ r ∈ g.rid z b.run, ¬ g.passed z r ∧ g.passed z' r
  passed : ∀ r, (g.passed z r → g.passed z' r) ∧
    (g.passed z' r → g.passed z r ∨ (∃ no, done = .gated no) ∧ ∃ b ∈ a, g.rid z b.run = some r)
  wave : ∀ n d, done = .wave n d → ∃ b ∈ a, (b.step matches .test .. | .other) ∧
    ∃ r ∈ g.rid z b.run, g.root z' d = some (b.task, r) ∧ g.passed z r
  stored : ∀ n d, g.stored z' n d = g.stored z n d ∨ done = .wave n d ∧ g.stored z n d = none
def Ghost.drew (z : S.St) : Done T → Option (Option (Fin 4))
  | .gated _ => some none
  | .wave n d => if g.stored z n d = none then some (some n) else none
  | _ => none
instance (n : Option (Fin 4)) : Fintype (Streams T n) := by cases n <;> infer_instance
instance (n : Option (Fin 4)) : Nonempty (Streams T n) := by cases n <;> infer_instance
structure Lawful : Prop where
  init : ∀ r ∈ (distM H Γ.init).support, let z : S.St := (B.notes r.1, r.2); g.Good z ∧ (∀ c, g.born z c = none ∧
    g.rid z c = none ∧ ¬ g.met z c) ∧ (∀ r, ¬ g.passed z r) ∧ ∀ n d, g.stored z n d = none
  stays : ∀ x z, g.lost z → ∀ r ∈ (distM H (Γ.answer x z)).support, g.lost r.2
  stays' : ∀ x t n π r z, g.lost z → g.lost (S.refit x t n π (r, z)).2
  aim : ∀ x z, g.Good z → ∀ r ∈ (distM H ((B.aim x z.1).serve Γ.answer z.2)).support, g.lost r.2 ∨
    g.Still z (z.1, r.2) ∧ g.Aims (z.1, r.2) x r.1 ∧ ∀ a ∈ r.1, g.Aimed (z.1, r.2) a
  go : ∀ x v z a, g.Good z → g.Aims z x a → ∀ o ∈ (B.goes Γ H x v z).support, g.lost o.2.2 ∨ g.Went z a o.1.2 o.2
  ora : ∀ x z, g.Good z → B.free x → ∀ r ∈ (distM H (Γ.answer x z.2)).support, g.lost r.2 ∨ g.Still z (z.1, r.2)
  fresh : ∀ x v z a, g.Good z → g.Aims z x (some a) → B.goes Γ H x v z = (B.goes Γ H x v z).bind fun o =>
    (g.drew z o.1.2).elim (.pure o) fun n => (Common.unif _).map (S.fitted x a.task n · o)
  reads : ∀ x t n π π' o, Alike t π π' → S.fitted x t n π o = S.fitted x t n π' o
  fits : ∀ x t n π o, let z := (S.fitted x t n π o).2
    g.root z = g.root o.2 ∧ S.logged z = S.logged o.2 ∧ S.sealed z.2 = S.sealed o.2.2
  stores : ∀ x v z a, g.Good z → g.Aims z x (some a) → ∀ o ∈ (B.goes Γ H x v z).support, ¬ g.lost o.2.2 → ∀ n d, o.1.2 = .wave n d →
    ∀ π, (g.stored z n d = none → ∃ π' ∈ g.stored (S.fitted x a.task (some n) π o).2 n d, Alike a.task π π') ∧
      ∀ π₀ ∈ g.stored z n d, Alike a.task π π₀ → S.fitted x a.task (some n) π o = o

def Kem.fail : ℝ := PrM 0 do
  let k := K.gen (← Coin.unif _); let c := K.enc k.1 (← Coin.unif _)
  pure (decide (K.dec k.2 c.1 ≠ c.2))
def Kem.clash : ℝ := PrM 0 do
  let k := K.gen (← Coin.unif _)
  pure (decide ((K.enc k.1 (← Coin.unif _)).1 = (K.enc k.1 (← Coin.unif _)).1))
def Kem.cca (D : Bytes × Bytes × Block → Common.Prog Bytes (fun _ => Option Block) Bool) : ℝ :=
  let game (real : Bool) := odds do
    let w ← sample (Common.unif (Wide × Block × Block)); let k := K.gen w.1; let c := K.enc k.1 w.2.1
    (D (k.1, c.1, if real then c.2 else w.2.2)).via fun y => pure (if y = c.1 then none else some (K.dec k.2 y))
  |game true - game false|
/-- The game of the PRF `f` over names in `ι`. With `true`, each name gets a uniform key, and a query returns `f` under
that key. With `false`, a query returns a random function of the name and the input. -/
def keying {X : Type} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (ι : Type) (f : Block → (x : X) → V x) :
    Bool → Game Unit (fun y : ι × X => V y.2) Bool
  | true => Hop.box (V := fun _ : ι => Block) (fun _ => Common.unif _) ()
      (fun y u => (fun k => (f k y.2, u)) <$> Common.call y.1) fun _ => True
  | false => Hop.box (V := fun y : ι × X => V y.2) (fun _ => Common.unif _) () (fun y u => (·, u) <$> Common.call y) fun _ => True
/-- The advantage of `D` against the PRF `f`. It is the gap between the chances of `D` in `keying` with real keys and with
random functions. -/
def prf {X ι : Type} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (f : Block → (x : X) → V x)
    (D : Caller fun y : ι × X => V y.2) : ℝ := |(keying ι f true).chance D - (keying ι f false).chance D|

structure Drawn (N : Hosts G) where (pk sk : Party G → Bytes) (table : Slot N → Bytes × Block)
def Drawn.of (w : Party G → Wide) (m : Slot N → Block) : Drawn N :=
  ⟨fun a => (K.gen (w a)).1, fun a => (K.gen (w a)).2, fun s => K.enc (K.gen (w (N.host s.receiver))).1 (m s)⟩
def hosts : Common.Prog Q' R' (Drawn N) := (fun w : (Party G → Wide) × (Slot N → Block) => .of K w.1 w.2) <$> sample (Common.unif _)
variable (f : Prf G T) (Λ : Game I R₀ α) (S : Sight B Λ.σ)
abbrev Above (N : Hosts G) (T : Kinds) (R' : Q' → Type) := Common.Prog (Q' ⊕ Λ.Z ⊕ Ora N T) (Two R' (Two Λ.V Ora.Reply))
def inside (p : Common.Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β) : Above Λ N T R' β :=
  (raise p).via fun z => Common.call (Sum.inr (Sum.inl z))
def atop (level : ℕ) (start : ι → Above Λ N T R' (Drawn N)) (ora : Drawn N → (y : Ora N T) → Above Λ N T R' y.Reply) :
    Layer (I × (Party G → Bytes)) (Up.Reply B) α ι R' Bool where
  σ := Drawn N × Notes N T × B.μ × Λ.σ × Vault G T
  Z := Λ.Z ⊕ Ora N T
  V := Two Λ.V Ora.Reply
  ν := laws Λ.ν fun _ => Common.unif _
  first i := do
    let k ← start i; let y ← inside Λ (Λ.first ())
    pure ((y.1, k.pk ∘ N.host), k, .init, B.notes y.1, y.2, ⟨[], [], false⟩)
  host x s := let k := s.1; let tab := (k.table · |>.1)
    let run {γ : Type} (p : Coin.Prog Q₀ R₀ γ) (z : Λ.σ) := inside Λ ((ofCoins p).serve Λ.host z)
    (fun r : (x.Reply × Notes N T) × B.μ × Λ.σ × Vault G T => (r.1.1, k, r.1.2, r.2)) <$>
    (ofCoins (layer K nb true (k.pk ∘ N.host) tab x s.2.1)).serve (fun
      | .aim x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> run (B.aim x m) z
      | .go x w, (m, z, v) => (fun r => (r.1.1, r.1.2, r.2, v)) <$> run (B.go x w m) z
      | .ora x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> inside Λ (Λ.host x z)
      | .logged i n d x, (m, z, v) => pure (decide (S.logged (m, z) i n d x), m, z, v)
      | .sealed d i j, (m, z, v) => pure (S.sealed z d i j, m, z, v)
      | .refit x t n π r, (m, z, v) => let y := S.refit x t n π (r, z); pure (y.1, m, y.2, v)
      | .svc y, (m, z, v) => (fun r => (r.1, m, z, r.2)) <$> (ofCoins (vault f level tab y v)).via (ora k)) s.2.2
  last a s := (· || s.2.2.2.2.lost) <$> inside Λ (Λ.last a s.2.2.2.1)
variable (N)
def keyed : Game (I × (Party G → Bytes)) (Up.Reply B) α := atop (N := N) K nb f Λ S 0 (fun _ => hosts K) fun k => fun
  | .dec a y => pure (K.dec (k.sk a) y) | .table s x => pure (f (k.table s).2 x) | .named _ x => pure (f 0 x)

def below : Below I (Λ.σ × Tab Λ.V) R₀ :=
  ⟨ofLaw ((lazyT Λ.ν (raise (Λ.first ())) fun _ => none).map fun r => (r.1.1, r.1.2, r.2)), fun x z => ofLaw (Λ.law x z)⟩
def Sight.tabled {B : Net G T I R₀} {τ : Type} (S : Sight B σ) : Sight B (σ × τ) :=
  ⟨fun z => S.logged (z.1, z.2.1), fun z => S.sealed z.1, fun x t n π r => let y := S.refit x t n π (r.1, r.2.1); (y.1, y.2, r.2.2)⟩
def Net.Costs (B : Net G T I R₀) (w m : ℕ) : Prop := ∀ x u, (B.aim x u).Calls B.free w ∧ (B.aim x u).Calls (!B.free ·) m ∧
  ∀ v, (B.go x v u).Calls B.free w ∧ (B.go x v u).Calls (!B.free ·) m
end MoulinUnaided.Whole.Pairwise
