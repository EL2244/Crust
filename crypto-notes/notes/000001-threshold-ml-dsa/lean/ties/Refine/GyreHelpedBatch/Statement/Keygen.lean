import Refine.GyreHelpedBatch.Statement.Engine
import Refine.GyreHelpedBatch.Statement.Image
import Refine.GyreHelpedBatch.Statement.KeyCircuit
import Refine.GyreHelpedBatch.Statement.Levels
import Refine.GyreHelpedBatch.Statement.Links
import Refine.GyreHelped.Statement.Signer
/-! # Key generation

A party runs the links, deals its values in forms, and, if it is a helper, takes all dealings, runs batch 1, follows the model's
plan `Key.rest` through the test of form and the sealed lists of `ρ` and `t`, runs batch 2, and ends with the echo on `kid` and the image. In setting B
a holder waits after its dealing for the last messages of all helpers. The two batches are helpers of `Statement/Engine`, and
`IsPlan` says that these parts are the model's plan of key generation.

The crate differs from the model in these ways. It has one level. Each batch has nonces, a name and a digest of its own, which
the run's digest takes in after the batch. It keeps and hands on each `σᵢ` by slot. It refuses a `ρ` on which ExpandA does not end
within its bound, and a failed test of MACs stops it. Its last MACs cover the image, which the model lacks. On one build the image is a
function of `ρ` and `t`, so no claim across parties gains from it. Digests, MACs, stage numbers, seeds and the coin's input meet a
specification of this tie alone.

**What the claims leave open.** `IsPlan` reads views and states, and covers helpers that reach their last message. `Receives` covers a holder
of setting B. `Statement/KeyJoin` compares the answered replies with the model's moves, and gives honest helpers one `kid` and `t = A s₁ + s₂`
with at most `h` corrupt helpers, true MACs, no clash of digests and no bad coin. `Statement/KeyShares` adds their shares of `s₁` and of each `σᵢ`. The
coordinator may give honest helpers different lists of nonces, a move that the
model's game lacks. It can move a dealing of `Kᵢ`, and a corrupt helper can shift the holders' shares under true MACs: the second half of
`Receives` needs the parts of all helpers as sent. `Statement/Relay` holds the coordinator's `relay`, and no bound on secrecy or forgery follows. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-! ## Committees -/

/-- `N` holders of whom `T` sign, `M` helpers of whom `h` may be corrupt, `k` lanes, the level `l`, and whether the holders are the helpers. -/
structure Committee where (N T M h k l : ℕ) (shared : Bool)
namespace Committee
variable (c : Committee)
def Valid : Prop := (1 ≤ c.T ∧ c.T ≤ c.N ∧ c.N ≤ 1024) ∧ (1 ≤ c.k ∧ c.k ≤ c.h + 1 ∧ c.k ≤ c.l ∧ 2 * c.h + c.k + c.l - 2 < c.M) ∧
  (2 ≤ c.M ∧ c.M ≤ 128) ∧ (c.shared → 2 ≤ c.T ∧ c.M = c.N ∧ c.h + 1 = c.T)
def of (x : keygen.Committee) : Committee := ⟨x.holders, x.threshold, x.helpers, x.corrupt, x.lanes, x.level, x.shared⟩
def parties : ℕ := if c.shared then c.N else c.M + c.N
/-- The party of holder `i`. -/
def holder (i : ℕ) : ℕ := if c.shared then i else c.M + i
def IsHolder (p : ℕ) : Prop := c.shared ∨ c.M ≤ p
/-- The values that party `p` deals, and the helpers that take them from streams. -/
def count (p : ℕ) : ℕ := (if c.IsHolder p then 3124 else 0) + if p < c.M then 16 else 0
def seeds (p : ℕ) : Finset (Fin c.M) := Deal.formSeeds c.M c.h (if p < c.M then p + 1 else p - c.M)
def helper (p : ℕ) : Option (Fin c.M) := if h : p < c.M then some ⟨p, h⟩ else none
/-- The values that a helper keeps or hands on: `s₁`, then each `σᵢ` by slot. -/
def handed : ℕ := 1280 + c.N * 256 * 11
def bytes : Bytes := [c.N, c.T, c.M, c.h, c.k, c.l].flatMap (le 4) ++ [if c.shared then 1 else 0]
abbrev geo : Geometry := Key.geo c.M c.h
/-- The setting of a key of this committee. -/
def setting (v : c.Valid) (a : Rho × Mat) (t : Vec 6 Fq) (kid : Dig) : Setting :=
  ⟨a, t, ofFn kid, c.N, c.T, c.M, c.h, c.k, c.l, List.length_ofFn, v.1, by obtain ⟨_, _, _, _⟩ := v; omega⟩
end Committee

/-- What is fixed for a party: the committee, its number, the task, all lasting keys, its decapsulation seed and its fresh seed. -/
structure Member where
  (c : Committee) (valid : c.Valid) (me : ℕ) (mem : me < c.parties) (task : Bytes) (keys : ℕ → Bytes) (own seed : Bytes)
inductive Phase | start | keys | ciphers | deals | circuit | middle | products | final | done | failed
/-- Where a party stands: the links, the pair keys and run keys, what reached it of each dealing, its two batches, the run's
digest, the inputs between the batches, the key, and the values that it keeps. -/
structure Party (c : Committee) where
  (phase : Phase) (link : Linking) (lasting runKey : ℕ → Bytes) (got : ℕ → List Fq) (one two : Helper c.geo) (dg : Bytes)
  (view : List (Input 1)) (rho : Rho) (t : Vec 6 Fq) (kid : Dig) (kept : ℕ → Fq)

variable (O : Oracles) (K : Kem) (raw : Bytes → List Bytes → ℕ → Fin 256) (w : Member) (y : Party w.c)
/-- The digest of a list of lasting keys. -/
def partiesOf (keys : List Bytes) : Bytes := ofFn (O.digest (label "parties") [keys.flatten])
/-- The name of the run. -/
def Member.run : Bytes := ofFn (O.digest (label "keygen") [w.task, w.c.bytes, partiesOf O ((List.range w.c.parties).map w.keys)])
/-- The party's key and blind. -/
def Member.values : ℕ → Fq := O.values (label "values") [w.seed, w.own, w.run O]
def Member.start : Party w.c :=
  ⟨.start, .new raw w.c.parties w.me (w.run O) w.keys w.own w.seed (ofFn (O.short (label "private") [w.seed, w.own, w.run O])),
    fun _ => [], fun _ => [], fun _ => [], .new _, .new _, w.run O, [], 0, 0, 0, 0⟩
/-- The name of a key, from the run's name and digest, the committee and the public key. -/
def Member.kidOf (d : Bytes) (rho : Rho) (t : Vec 6 Fq) : Dig :=
  O.digest (label "kid") [w.run O, d, w.c.bytes, (PK.of (rho, (expand rho).getD 0) t).encode]
namespace Party
/-- The stream from party `a` to party `b`, one of which is this party. -/
def stream (a b : ℕ) : ℕ → Fq := formStream O (y.runKey (if a = w.me then b else a)) (w.run O) a b
/-- The MAC from party `a` to party `b`, one of which is this party. -/
def mac (a b stage : ℕ) (d body : Bytes) : Bytes :=
  ofFn (O.short (label "seal") [y.lasting (if a = w.me then b else a), w.run O, le 4 a, le 4 b, le 4 stage, d, body])
/-- This party's MAC to each other helper. -/
def macs (stage : ℕ) (d body : Bytes) : Bytes :=
  (List.range w.c.M).flatMap fun b => if b = w.me then List.replicate 32 0 else y.mac O w w.me b stage d body
def absorb (b : Bytes) : Party w.c := { y with dg := ofFn (O.digest (label "keygen-common") [y.dg, b]) }
def after (l : List (Input 1)) : Party w.c := { y with view := y.view ++ l }
/-- What party `p` sends helper `b` of its values `v`. -/
def sent (p : ℕ) (v : ℕ → Fq) (b : Fin w.c.M) : List Fq :=
  Deal.formSent [w.c.l] (w.c.seeds p) (w.c.helper p) (w.c.count p) v (fun a => y.stream O w p a) b

variable (j : Fin w.c.M)
/-- Helper `j`'s points of all dealings, as `Proc.forms`. -/
def forms : Key.Forms Fq w.c.N w.c.M 284 11 :=
  let form (p c : ℕ) (f : Deal.Form) : Fq :=
    Deal.formTaken [w.c.l] (w.c.seeds p) (w.c.helper p) (w.values O) (fun a => y.stream O w p a) j (y.got p) c f
  let off := if w.c.shared then 3124 else 0
  ⟨fun i e c => form (w.c.holder i) (e * 11 + c) .share, fun l i e c => form (w.c.holder i) (e * 11 + c) (.level l),
    fun a e => form a (off + e) .share, fun l a e => form a (off + e) (.level l)⟩
/-- A batch of key generation: under the run keys and the run's name, with a task and a seed of its own. -/
def batch {α : Type} (what : String) (z : Sizes) (c : (ℕ → Fq) → Circ 1 Fq α) : Part w.c.geo α :=
  let task := ofFn (O.short (label "keygen-batch") [w.run O, what.toList.map fun x => .ofNat 256 x.toNat])
  ⟨j, fun a => y.runKey a, w.run O, task, ofFn (O.short (label "nonce-seed") [w.seed, task]), z, c⟩
def first : Part w.c.geo (Option (Key.Out1 Fq)) := y.batch O w j "circuit" keySizes (Key.circuit (At 1 (helperPt j)))
/-- The result of batch 1, once it has passed. -/
def drawn : Option (Key.Out1 Fq) := match y.one.node O (y.first O w j) with | .pass o => o | _ => none
def second : Part w.c.geo (Fin w.c.N → Fin 256 → Fin 11 → Fq) := y.batch O w j "products" (productSizes w.c.N)
  (Key.products (At 1 (helperPt j)) slots w.c.N (y.forms O w j).key
    (slots.baseAt ((expand y.rho).getD 0) (((y.drawn O w j).map (·.s1)).getD 0)))
/-- The model's plan after batch 1, on the tapes `τ` of batch 2. -/
def rest (τ : (ℕ → Fq) × (ℕ → Fq)) : Plan 1 Fq (Key.Held Fq w.c.N 284 11) :=
  Key.rest slots w.c.N w.c.M w.c.h [w.c.l] (fun r => (expand r).getD 0) (At 1 (helperPt j)) (y.forms O w j) τ.1 τ.2 (y.drawn O w j)
/-- The node at which that plan stands before batch 2. -/
def node : Plan 1 Fq (Key.Held Fq w.c.N 284 11) := (y.rest O w j 0).run y.view

/-! ## The steps of a helper -/

/-- The sealed lists in the view. -/
def seals : ℕ := y.view.countP (· matches .sealed _)
/-- Lists under MACs: a list and a MAC from each helper, its own list as it sent it. -/
def unsealed (stage : ℕ) (own : List Fq) (b : Bytes) : Except Abort ((Fin w.c.M → List Fq) × Party w.c) :=
  match readDelivery (fun _ => own.length) b with
  | some (L, τ) => if L j = own ∧ ∀ a, a ≠ j → τ a = y.mac O w a w.me stage y.dg (three (L a)) then
      .ok (L, y.absorb O w ((ofFn L).flatMap three)) else .error .Echo
  | none => .error .Malformed
/-- Each column fits the degree that the node names. -/
def Fit (v : List (Fq × ℕ)) (L : Fin w.c.M → List Fq) : Prop :=
  ∀ i < v.length, FitsOn univ (v.getD i (0, 0)).2 fun a => (L a).getD i 0
/-- The coordinator's message between the batches, as the answer to the node. The sealed lists fix `ρ` and `t`. -/
def hear (b : Bytes) : Except Abort (Party w.c) := match y.node O w j with
  | .list v _ => match readLists w.c.M v.length b with
    | some L => if L j ≠ v.map (·.1) then .error .Echo
      else if Fit w v L then .ok ((y.absorb O w b).after w [.listed (polysOf w.c.M v.length L)]) else .error .Fit
    | none => .error .Malformed
  | .echo _ => (y.unsealed O w j 4 [] b).map fun x => x.2.after w [.echoed]
  | .sealed v _ => (y.unsealed O w j (y.seals w) (v.map (·.1)) b).bind fun x => if Fit w v x.1 then
      let ps := polysOf w.c.M v.length x.1
      let y' := x.2.after w [.sealed ps]
      .ok (if y.seals w = 0 then { y' with rho := Key.rhoOf (Key.atZero 32 ps) } else { y' with t := Key.atZero (6 * 256) ps })
    else .error .Fit
  | _ => .error .Step
/-- The coin of the test of form hashes the digest and the values that opened. -/
def toss : Party w.c := match y.node O w j, y.view.getLast? with
  | .coin .., some (.listed ps) =>
    y.after w [.coin fun c => O.values (label "form-coin") [y.dg, three (ps.map (·.eval 0))] c]
  | _, _ => y
/-- A reply of batch 1 or 2, with the helper's new state. -/
def relay {α : Type} (p : Part w.c.geo α) (x : Helper w.c.geo) (b : Bytes) (k : Bytes → Helper w.c.geo → Except Abort (Bytes × Party w.c)) :
    Except Abort (Bytes × Party w.c) := (x.round O p b).1.bind fun r => k r (x.round O p b).2
/-- What the node asks the helper to send. At batch 2's first node that batch starts. -/
def speak : Except Abort (Bytes × Party w.c) :=
  let sealed (stage : ℕ) (v : List Fq) := 20 :: wire v ++ y.macs O w stage y.dg (three v)
  match y.node O w j with
  | .list v _ => .ok (19 :: wire (v.map (·.1)), y)
  | .echo _ => .ok (sealed 4 [], y)
  | .sealed v _ => if y.seals w = 1 ∧ expand y.rho = none then .error .Rule else .ok (sealed (y.seals w) (v.map (·.1)), y)
  | .deal .. => relay O w (y.second O w j) (.new _) (y.second O w j).task fun r x => .ok (r, { y with phase := .products, two := x })
  | _ => .error (match y.view.getLast? with | some (.listed _) => .Check | _ => .Rule)
/-- What a helper's MAC to a holder covers beside `kid`. -/
def handBody (v m : List Fq) : Bytes := keyImage y.rho y.t ++ ofFn y.rho ++ three (ofFn y.t) ++ three v ++ three m
/-- The last message: the echo on `kid` and the image, and in setting B the key, the digest, the values less masks, and for each holder its masks and a MAC. -/
def last : Bytes := 21 :: y.macs O w 2 (ofFn y.kid) (keyImage y.rho y.t) ++ if w.c.shared then [] else
  let S := Deal.maskSeeds w.c.N w.c.T w.me
  let st (i : Fin w.c.N) := y.stream O w w.me (w.c.M + i)
  let v := (List.range w.c.handed).map (Deal.masked S st y.kept)
  ofFn y.rho ++ wire (ofFn y.t) ++ y.dg ++ wire v ++ (List.finRange w.c.N).flatMap fun i =>
    let m := Deal.maskSent S st w.c.handed i
    wire m ++ y.mac O w w.me (w.c.M + i) 3 (ofFn y.kid) (y.handBody w v m)
/-- After batch 2: the name of the key, the values that the helper keeps, and its last message. -/
def finish : Bytes × Party w.c :=
  let y₁ := y.absorb O w y.two.dg
  let σ := match y.two.node O (y.second O w j) with | .pass x => Key.flat x | _ => 0
  let s₁ := ((y.drawn O w j).map (·.s1)).getD 0
  let y₂ : Party w.c := { y₁ with
    phase := .final
    kid := w.kidOf O y₁.dg y.rho y.t
    kept := fun v => if h : v < 5 * 256 then s₁ ⟨v, h⟩ else σ (v - 5 * 256) }
  (y₂.last O w, y₂)
/-- The step of helper `j` after the links. -/
def helps (b : Bytes) : Except Abort (Bytes × Party w.c) := match y.phase with
  | .deals => match read (fun x : {x : Fin w.c.parties → List Fq // ∀ p : Fin w.c.parties, (x p).length = (y.sent O w p 0 j).length} =>
        (ofFn fun p => wire (x.1 p)).flatten) b with
    | some x =>
      let y' : Party w.c := { y with phase := .circuit, got := fun p => if h : p < w.c.parties then x.1 ⟨p, h⟩ else [] }
      relay O w (y'.first O w j) (.new _) (y'.first O w j).task fun r x => .ok (r, { y' with one := x })
    | none => .error .Malformed
  | .circuit => relay O w (y.first O w j) y.one b fun r x => if x.stage = .passed then
      speak O w (absorb O w { y with phase := .middle, one := x } x.dg) j else .ok (r, { y with one := x })
  | .middle => (y.hear O w j b).bind fun y' => (y'.toss O w j).speak O w j
  | .products => relay O w (y.second O w j) y.two b fun r x =>
      .ok (if x.stage = .passed then finish O w { y with two := x } j else (r, { y with two := x }))
  | _ => if b.length ≠ 32 * w.c.M then .error .Malformed
    else if ∀ a : Fin w.c.M, a ≠ j → (b.drop (32 * a)).take 32 = y.mac O w a w.me 2 (ofFn y.kid) (keyImage y.rho y.t) then
      .ok ([], { y with phase := .done }) else .error .Echo

/-! ## The last step of a holder in setting B -/

/-- The last messages of all helpers to holder `i`: the key, the run's digest, and from each helper its values less masks, the masks and a MAC. -/
structure Handed (c : Committee) (i : Fin c.N) where
  (rho : Rho) (t : Vec 6 Fq) (dg : Dig) (v m : Fin c.M → List Fq) (tag : Fin c.M → Fin 32 → Fin 256)
  (lengths : ∀ a, (v a).length = c.handed ∧ (m a).length = if i ∈ Deal.maskSeeds c.N c.T a then 0 else c.handed)
def Handed.bytes {c : Committee} {i : Fin c.N} (x : Handed c i) : Bytes :=
  ofFn x.rho ++ wire (ofFn x.t) ++ ofFn x.dg ++ (ofFn fun a => wire (x.v a) ++ wire (x.m a) ++ ofFn (x.tag a)).flatten
/-- The holder forms `kid` under its own name of the run and its own committee, tests each helper's MAC and interpolates its shares. -/
def receive (i : Fin w.c.N) (b : Bytes) : Except Abort (Bytes × Party w.c) := match read (Handed.bytes (i := i)) b with
  | some x =>
    let kept := Deal.holderShare (fun a v => (x.v a).getD v 0)
      fun a => Deal.maskTaken (Deal.maskSeeds w.c.N w.c.T a) (fun _ => y.stream O w a w.me) i (x.m a)
    let y' : Party w.c := { y with phase := .done, rho := x.rho, t := x.t, kid := w.kidOf O (ofFn x.dg) x.rho x.t, kept := kept }
    if expand x.rho = none then .error .Rule
    else if ∀ a : Fin w.c.M, ofFn (x.tag a) = y.mac O w a w.me 3 (ofFn y'.kid) (y'.handBody w (x.v a) (x.m a)) then .ok ([], y')
    else .error .Echo
  | none => .error (if ∃ (rho : Rho) (t : Vec 6 Fq) (d : Dig) (rest : Bytes), b = ofFn rho ++ (wire (ofFn t) ++ (ofFn d ++ rest)) ∧
      expand rho = none then .Rule else .Malformed)

/-! ## One round -/

/-- The dealing of the party's values: a list for each party, empty for a holder. -/
def deal : Bytes := 18 :: le 4 w.c.parties ++ (List.range w.c.parties).flatMap fun p =>
  wire (((w.c.helper p).map (y.sent O w w.me (w.values O))).getD [])
/-- **One round.** A refusal ends key generation. A message after the end is refused and changes nothing. -/
def round (b : Bytes) : Except Abort Bytes × Party w.c :=
  let done (r : Except Abort (Bytes × Party w.c)) : Except Abort Bytes × Party w.c := match r with
    | .ok x => (.ok x.1, x.2)
    | .error e => (.error e, { y with phase := .failed })
  match y.phase with
  | .start => done (if b = w.task then (y.link.first O K).map fun x => (16 :: x.1, { y with phase := .keys, link := x.2 })
      else .error .Rule)
  | .keys => done ((y.link.second O K b).map fun x => (17 :: x.1, { y with phase := .ciphers, link := x.2 }))
  | .ciphers => done ((y.link.third O K b).map fun x =>
      let y' : Party w.c := { y with phase := if w.me < w.c.M then .deals else .final, lasting := x.1, runKey := x.2 }
      (y'.deal O w, y'))
  | .done | .failed => (.error .Step, y)
  | _ => done (if h : w.me < w.c.M then y.helps O w ⟨w.me, h⟩ b
      else if h : w.me - w.c.M < w.c.N then y.receive O w ⟨_, h⟩ b else .error .Step)

/-! ## The keys -/

def setting : Setting := w.c.setting w.valid (y.rho, (expand y.rho).getD 0) y.t y.kid
/-- The key of holder `i`: the values that it keeps, its own `K` and its pair keys. -/
def holderKey (i : Fin w.c.N) : HolderKey (y.setting w) :=
  ⟨i, fun v => y.kept v, fun a p => elem fun c => y.kept (5 * 256 + (a.val * 256 + p.val) * 11 + c.val),
    fun e => elem fun c => w.values O (e.val * 11 + c.val), fun a => y.lasting (w.c.holder a.val), fun a => y.lasting a.val⟩
/-- The key of helper `j`: its points of each holder's level and its pair keys. -/
def helperKey : HelperKey (y.setting w) :=
  ⟨j, fun i e => elem ((y.forms O w j).keyAt w.c.l i e), fun i => y.lasting (w.c.holder i.val), fun a => y.lasting a.val⟩
end Party

/-! ## The claims -/

/-- A value that is given out exactly when `due` holds, and then meets `P`. -/
def Out {α : Type} (due : Prop) (P : α → Prop) : Option α → Prop
  | some a => due ∧ P a
  | none => ¬ due
/-- What a party gives out: nothing before it is done, and then the public value and the keys of its roles. -/
structure Ends (x : keygen.Party) : Prop where
  step : keygen.Party.impl.step x ⦃ s => (s = .Done ↔ y.phase = .done) ∧ (s = .Failed ↔ y.phase = .failed) ⦄
  key : x.take_public ⦃ r _ => Out (y.phase = .done) (IsPublic · (y.setting w)) r ⦄
  holder : keygen.Party.impl.holder_key x ⦃ r _ => Out (y.phase = .done ∧ w.c.IsHolder w.me)
    (fun k => ∃ i : Fin w.c.N, w.c.holder i = w.me ∧ IsHolderKey k (y.holderKey O w i)) r ⦄
  helper : keygen.Party.impl.helper_key x ⦃ r _ => Out (y.phase = .done ∧ w.me < w.c.M)
    (fun k => ∃ j : Fin w.c.M, j.val = w.me ∧ IsHelperKey k (y.helperKey O w j)) r ⦄
/-- **Taken once.** A party that is done gives out the value that it holds and then holds none. Nothing else changes. -/
def TakesOnce : Prop := ∀ x : keygen.Party,
  x.take_public = ok (if x.step = .Done then (x.public, { x with «public» := none }) else (none, x)) ∧
  keygen.Party.impl.holder_key x = ok (if x.step = .Done then (x.holder_key, { x with holder_key := none }) else (none, x)) ∧
  keygen.Party.impl.helper_key x = ok (if x.step = .Done then (x.helper_key, { x with helper_key := none }) else (none, x))
/-- **Shown when done.** The call that lends the public value gives what the party holds if it is done, and none before. -/
def Lends : Prop := ∀ x : keygen.Party, keygen.Party.impl.public x = ok (if x.step = .Done then x.public else none)
/-- The arguments of `Party::new` name the member `w`: all keys are distinct and have their length, and its own is that of its seed. -/
structure Names (committee : keygen.Committee) (me : Usize) (task : Array U8 32#usize) (keys : alloc.vec.Vec (alloc.vec.Vec U8))
    (own : Array U8 64#usize) (seed : Array U8 32#usize) : Prop where
  shape : Committee.of committee = w.c ∧ me.val = w.me
  seeds : bytes task.val = w.task ∧ bytes own.val = w.own ∧ bytes seed.val = w.seed
  listed : owned keys.val = (List.range w.c.parties).map w.keys ∧ (owned keys.val).Nodup
  mine : (∀ p < w.c.parties, (w.keys p).length = 1568) ∧ K.key w.own = w.keys w.me
/-- **A party follows the specification.** `new` takes exactly the arguments that name a member. Some relation then holds between
the crate's party and the specification's, and each round on any message keeps it and gives the reply or the refusal. -/
def Generates : Prop := Wide → ∀ (X : Streams) O K raw, Outside X O K raw → ∀ committee me task (keys : alloc.vec.Vec _) own seed,
  (∀ k ∈ keys.val, k.val.length < 2 ^ 21) → keygen.Party.new committee me task keys own seed ⦃ r => match r with
    | .Err e => e = .Rule ∧ ¬ ∃ w, Names K w committee me task keys own seed
    | .Ok x => ∃ w, Names K w committee me task keys own seed ∧ ∃ R : keygen.Party → Party w.c → Prop, R x (w.start O raw) ∧
      ∀ x y, R x y → Ends O w y x ∧ ∀ b : Slice U8, Small b.val →
        x.round b ⦃ r x' => Gives Sent r (y.round O K w (bytes b.val)).1 ∧ R x' (y.round O K w (bytes b.val)).2 ⦄ ⦄
/-- The state after some messages. -/
def Member.after (l : List Bytes) : Party w.c := l.foldl (fun y b => (y.round O K w b).2) (w.start O raw)
/-- **The parts are the model's plan.** Once a helper has sent its last message, the model's plan of key generation, on the tapes
of the two batches and on the inputs of all parts in turn, stands at its last echo, and what it will keep is what the helper keeps. -/
def IsPlan : Prop := ∀ O K raw (w : Member) l (j : Fin w.c.M), j.val = w.me → let y := w.after O K raw l
  y.phase = .final ∨ y.phase = .done →
  let τ₁ := fun k => (y.one.held O (y.first O w j) k).1
  let τ₂ := fun k => (y.two.held O (y.second O w j) k).1
  ∃ o, (Key.plan slots w.c.N w.c.M w.c.h [w.c.l] (fun r => (expand r).getD 0) (At 1 (helperPt j)) (y.forms O w j)
      (τ₁ 0) (τ₁ 1) (τ₂ 0) (τ₂ 1)).run (.taken :: y.one.view ++ y.view ++ y.two.view) = .echo (.pass o) ∧
    o.rho = y.rho ∧ o.t = y.t ∧ (∀ i e, (y.helperKey O w j).K i e = slots.elt (o.levels w.c.l i e)) ∧
    ∀ i, (y.holderKey O w i).share = (o.s1, fun a k => slots.elt (o.sigma a k))
/-- **The holders' shares in setting B.** Fix what each helper keeps (`W`) and its streams to the holders (`st`). Each value then has one
polynomial of degree below `T`, whose value at 0 is that of the helpers' values, such that a holder who shares these streams, gets the
parts that `last` sends and accepts keeps its points of these polynomials. It accepts only if each helper's MAC covers the image that the
holder forms from the `ρ` and `t` of the message, the key, its part and a `kid` that hashes the holder's own run and committee.
The values are those by slot, of which `HolderKey.share` is a linear image. -/
def Receives : Prop := ∀ O (c : Committee) (valid : c.Valid) (W : Fin c.M → ℕ → Fq) (st : Fin c.M → Fin c.N → ℕ → Fq),
  ∃ Q : ℕ → Polynomial Fq, (∀ v < c.handed, (Q v).natDegree < c.T ∧ (Q v).eval 0 = ∑ a, helperWeight univ a 0 * W a v) ∧
    ∀ me mem task keys own seed, let w : Member := ⟨c, valid, me, mem, task, keys, own, seed⟩
    ∀ (y : Party c) (i : Fin c.N) (x : Party.Handed c i) z, Party.receive O w y i x.bytes = .ok z →
      (z.2.rho = x.rho ∧ z.2.t = x.t ∧ z.2.kid = w.kidOf O (ofFn x.dg) x.rho x.t ∧
        ∀ a : Fin c.M, ofFn (x.tag a) = Party.mac O w y a me 3 (ofFn z.2.kid) (Party.handBody w z.2 (x.v a) (x.m a))) ∧
      ((∀ a : Fin c.M, Party.stream O w y a me = st a i ∧
        x.v a = (List.range c.handed).map (Deal.masked (Deal.maskSeeds c.N c.T a) (st a) (W a)) ∧
        x.m a = Deal.maskSent (Deal.maskSeeds c.N c.T a) (st a) c.handed i) →
      ∀ v < c.handed, z.2.kept v = (Q v).eval (helperPt i))
/-- **The digest of the parties** is the one that the name of a run hashes. The call gives it exactly for a valid committee with one key of
1568 bytes for each party. It takes repeated keys and does not hash the committee. No claim ties the digest to a key or bounds a clash. -/
def NamesParties : Prop := Wide → ∀ (X : Streams) O, Draws X O → ∀ committee (keys : Slice (alloc.vec.Vec U8)), let c := Committee.of committee
  keygen.parties committee keys ⦃ r => r.map (bytes ·.val) =
    if c.Valid ∧ keys.val.length = c.parties ∧ ∀ k ∈ keys.val, k.val.length = 1568 then some (partiesOf O (owned keys.val)) else none ⦄
end Refine.GyreHelpedBatch
