import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsStatement
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.StoresSteps
/-! # The plan of the run that signs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Run (outOf)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Witness.More (fineTable)

abbrev tB (key : KeyInfo) : Task Tri := .batch univ key 4
abbrev FB (key : KeyInfo) (n : ℕ) : List (Field Tri) := MoulinMajority.ByteMove.Run.at' (tB key) n
abbrev FW (key : KeyInfo) (n : ℕ) : List (Field Tri) := (onlineRounds (tB key) 1 1 1).getD n []
/-- The identifier of the batch. -/
def one : Dig := fun _ => 1
/-- The parts of the task of the batch, where the hashes and the name are 0. -/
def partsB : List Bytes := [text "moulin-m-1", [2], [4], zeros 64, counted [1, 2, 3], zeros 64, zeros 64, text "sealed"]
def replyB (key : KeyInfo) (b : Sit → Message Tri) (n : ℕ) (i : Sit) : Bytes := let c := commonOf (tB key) (FB key n) b fun _ => zeros 64
  le 4 c.length ++ c ++ privateOf (tB key) (FB key n) b (fun _ _ => []) i ++ (if n ≤ 1 then [] else zeros 48) ++ zeros 192
def request : Bytes := encode [List.ofFn one, counted [0], []]
def replyW (key : KeyInfo) (b : Sit → Message Tri) (n : ℕ) (i : Sit) : Bytes := let c := commonOf (tB key) (FW key n) b fun _ => []
  le 4 c.length ++ c ++ privateOf (tB key) (FW key n) b (fun _ _ => []) i
/-- The entries that party i takes in round n + 1 of the phase. -/
def gotW (key : KeyInfo) (b : Sit → Message Tri) (n : ℕ) (i : Sit) : Sit → Vals :=
  if n = 1 then handOf (tB key) (FW key 1) b i false else listOf (tB key) (FW key n) b
def asked (key : KeyInfo) : Request (types Tri Unit) := ⟨MoulinMajority.Sessions.holding Tri Unit (formOf W).level [key] key, univ, [], .attempts [0]⟩
/-- The kind of the message of round n + 1 of the phase. -/
structure Kind (n : ℕ) (spread lists : Bool) (echo : Finset Sit) (step : MoulinMajority.Step) : Prop where
  (spread : spread = decide (n = 1)) (lists : lists = decide (1 ≤ n ∧ n ≤ 4)) (echo : echo = if n = 5 then ∅ else univ)
  (test : if n = 3 then ∃ y, step = .testValue y ∧ (List.range 32).countP (y · ≠ none) = 1 else ∀ y, step ≠ .testValue y)
  (accept : n = 4 → ∃ y, step = .accept y ∧ (List.range 32).countP (y · ≠ none) = 1)
/-- The face of the phase after n replies. -/
structure Phased (key : KeyInfo) (n : ℕ) (f : Face Tri) : Prop where
  (task : f.task = tB key) (kind : Kind n f.spread f.lists f.echo f.step)
  past : ∃ pre base, f.past = pre ++ { request := ([0], []) } :: base ∧ pre.length = n ∧ ∀ r ∈ pre, r.request.1 = []

/-! ## The values -/
/-- The values of the batch and of the phase, after the key generation S. -/
structure Sequel where
  (v : Sit → Vals) (T : Table Tri) (B : ℕ → Sit → Message Tri) (κ : Sit → PrepResult Tri) (p : ℕ → Sit → PreCommit Tri (PrepResult Tri))
  (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (pool : Sit → ReadyBatch) (BW : ℕ → Sit → Message Tri) (qW : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (σ : Sig)
variable (S : Plot) (U : Sequel)
def Sequel.own (j : Sit) : OutputShares := update (outOf (tB S.key) U.T 0 U.B U.κ j) .key (U.v j)
abbrev Sequel.Fits (n : ℕ) (r : Broadcast Tri) : Prop := MoulinMajority.ByteMove.Run.Fits (tB S.key) (FB S.key n) (U.B n) r
structure Sequel.Ok : Prop where
  (fine : S.g = fineTable) (home : S.key.committee = 0) (bare : ∀ n < 4, ∀ j, firstOf (S.own j) (S.A n j) = none) (share : ∀ j, firstOf (S.own j) (S.A 4 j) = some (S.key, U.v j))
  (plain : Plain U.T) (first : ∀ j, U.p 0 j = (tB S.key).plan.party (tB S.key) j) (done : ∀ j, U.p 17 j = .done (U.κ j))
  early : ∀ n < 17, ∀ j, ∃ m k, U.p n j = .send m k ∧ m.spread = false ∧ (∀ o, ByteMove.Run.Has (tB S.key) U.T 0 U.B n j o → m.body o = U.B n j) ∧
    (m.lists → listOf (tB S.key) (FB S.key n) (U.B n) j = (U.B n j).entry j) ∧ ∀ r, U.Fits S n r → k r r.list = U.p (n + 1) j
  enter : ∀ j, (servedW S.g (some <$> openMaskedKey (tB S.key) j S.key 0 (U.κ j).revealed)).2 = U.q 0 j
  late : ∀ n < 2, ∀ j, ∃ m k, U.q n j = .send m k ∧ m.body (U.own S j) = U.B (17 + n) j ∧
    let l := if m.spread then handOf (tB S.key) (FB S.key (17 + n)) (U.B (17 + n)) j false else listOf (tB S.key) (FB S.key (17 + n)) (U.B (17 + n))
    (m.lists → l j = (U.B (17 + n) j).entry j) ∧ ∀ r, U.Fits S (17 + n) r → (servedW S.g (k r l)).2 = U.q (n + 1) j
  ready : ∀ j, U.q 2 j = .done (some (U.pool j)) ∧ (U.pool j).image 0 ≠ none
  opens : ∀ j, (servedW S.g ((fun _ => none) <$> signing (tB S.key) j (U.pool j) [0] [] : PostCommit Tri (Option ReadyBatch))).2 = U.qW 0 j
  wave : ∀ n ≤ 5, ∀ j, ∃ m k, U.qW n j = .send m k ∧ m.body (U.own S j) = U.BW n j ∧ Kind n m.spread m.lists m.echo m.step ∧ (n < 5 →
    (m.lists → gotW S.key (U.BW n) n j j = (U.BW n j).entry j) ∧ ∀ r : Broadcast Tri, r.sum = 0 → (servedW S.g (k r (gotW S.key (U.BW n) n j))).2 = U.qW (n + 1) j)
  taken : ∃ y, fit Tri.point univ 1 (listOf (tB S.key) (FW S.key 4) (U.BW 4)) = some y ∧ (List.range 32).countP (fun n => (y 0 n).1 = 1) = 1
  signed : ∀ w₂ w₆ : Sit → Bytes, (∀ j, ∃ z, w₂ j = MoulinMajority.pack [(true, 1536)] (U.BW 1 j).toCoordinator ++ z) → (∀ j, w₆ j = MoulinMajority.pack [(true, 1280)] (U.BW 5 j).toCoordinator) →
    fixed S.g (finish (tB S.key) S.key [] w₂ w₆) = .pure (some U.σ)
  valid : ∀ msg, fixed S.g (do KeyOnly.accepts hash 55 (S.key.pk (← call (Ora.a S.key.rho))) msg U.σ) = .pure True
def ScriptPart : Prop := ∃ (S : Plot) (U : Sequel), S.Ok ∧ U.Ok S

/-! ## The table -/
/-- The answers to party i in both runs. The identifier is one on the parts of the batch, and the run key is the identifier. -/
structure Calm (g : Oracles) (T T' : Table Tri) (i : Sit) (a : (x : Wish Tri) → x.Ans) : Prop where
  (ora : ∀ κ z, a (.old κ (.ora z)) = g z) (cts : ∀ c, a (.cts c) = (0 : Dig)) (nonce : ∀ κ s, a (.old κ (.nonce s)) = (0 : Dig))
  hash : ∀ κ x, (∀ t u, x = .rid t u → u.parts = parts) → a (.old κ (.hash x)) = (0 : Dig)
  named : ∀ κ t (u : Nonces Tri), u.parts = partsB → u.row.length = 3 → a (.old κ (.hash (.rid t u))) = one
  due : ∀ κ v s, a (.old κ (.due v s 0)) = true
  check : ∀ κ j v (x : Bytes × Bytes), x.1.length < 2 ^ 64 → x.2.length < 2 ^ 64 → a (.old κ (.check j v (.inl x) 0)) = true
  flow : ∀ j h out, a (.flow j h 0 out) = if out then T i j else T j i
  wide : ∀ s th, a (.wide s th) = (0 : Vals)
  cohort : ∀ y, a (.cohort y) = (0 : Dig)
  runKey : ∀ κ j, a (.old κ (.runKey j one)) = one
  streams : ∀ κ x y, a (.old κ (.pub (.streams one x y))) = T' x y
  dither : ∀ κ x y z c, ditherAt i (a (.old κ (.pub (.dither x y z i c)))) = 0
  audit : ∀ κ rid (word : Bytes), a (.old κ (.pub (.audit rid word))) = (0 : Stream)
/-- The order that a move of the network gives. -/
def orderBy (key : KeyInfo) : Command (types Tri Unit) ⊕ Bid → Command (types Tri Unit) ⊕ Order Tri
  | .inr (.open 1 ..) => .inr (.start 1 (tB key) (2 ^ 64 * 2, 0) partsB []) | x => x.map id orderOf
def TableNext : Prop := ∀ g T T' (key : KeyInfo), Plain T → Plain T' → ∃ f, ∀ m, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, (∀ i, Calm g T T' i (a i)) ∧
  (∀ p : Prog (Threshold.Move (onBytes site kem Tri)) Threshold.Move.Reply Unit,
    eval (tableWith g f T' m) (p.serve rule.answer start) ∈ (fixed (tableWith g f T' m) (rule.play Tri.corrupt fun _ => p)).support) ∧
  ∀ (c : Board) i x, Clear c → (x = .inr (.open 0 (encode parts) 0 0 about) ∨ (∃ p y, x = .inr (.feed p y)) ∨
      x = .inr (.open 1 (encode partsB) 0 0 []) ∧ (c.state i).2.lookup (zeros 64) = some (key, zeros 64) ∨
      (∃ r, x = .inl r) ∧ ∀ t, ¬ c.log.Started i 0 t) →
    let y := eval (a i) ((c.state i).1.1.2.step i W (orderBy key x))
    ∃ u, let c' : Board := ⟨c.log.add (.step i 0 x y.1 []), update c.state i ((((0, 0), y.2), u), (c.state i).2.after y.1), c.shared⟩
      eval (tableWith g f T' m) (rule.answer (.step i 0 x) c) = (some (y.1, []), c') ∧ Clear c'

/-! ## The forms -/
structure FormNext : Prop where
  shape : W.shape partsB = some (.batch univ ⟨0, 0, 0, 0, 0⟩ 4, zeros 64)
  first : ∀ (key : KeyInfo) (a : Proc Tri) i l b, a.t = tB key → a.memory = {} → ∃ list, a.reads i (formOf W) l (.reply (replyB key b 0 i)) = pure (.first 0 list) ∧ list i = 0
  later : ∀ (key : KeyInfo) (a : Proc Tri) i l b n (w : (x : Want Tri) → x.Ans), a.t = tB key → a.depth = n → 1 ≤ n → n < 19 → ready a.memory = false →
    lastEntry i a.memory = (b i).entry i → (∀ rid (word : Bytes), w (.pub (.audit rid word)) = (0 : Stream)) →
    ∃ r list own, eval w (a.reads i (formOf W) l (.reply (replyB key b n i))) = .reply r (handOf (tB key) (FB key n) b i) 0 (if n ≤ 1 then none else some 0) list own ∧
      MoulinMajority.ByteMove.Run.Fits (tB key) (FB key n) b r ∧ r.request = ([], []) ∧ list i = 0
  said : ∀ (key : KeyInfo) (f : Face Tri) (b : Sit → Message Tri) i j e, key.committee = 0 → f.task = tB key → f.past.length < 19 → (∀ r ∈ f.past, r.request.1 = []) → j ≠ i →
    (e = listOf (tB key) (FB key f.past.length) b j ∧ (((FB key f.past.length).find? MoulinMajority.Linking.Field.Tags).isSome ∨ 17 ≤ f.past.length) ∨
      e = handOf (tB key) (FB key f.past.length) b i false j ∧ 17 ≤ f.past.length) →
    ∃ x, W.said f j e = .inl x ∧ x.1.length < 2 ^ 64 ∧ x.2.length < 2 ^ 64
  sign : ∀ (key : KeyInfo) (a : Proc Tri) i v, a.t = tB key → a.rid = one → a.reads i (formOf W) [(i, key, v)] (.sign 0 request) = pure (.sign 0 (asked key))
  online : ∀ (key : KeyInfo) (a : Proc Tri) i l (b : Phase Tri) (B : Sit → Message Tri) n s k, key.committee = 0 → a.t = tB key → a.memory.phases 1 = some b → b.wait = some k →
    b.log.head? = some (s, B i) → Phased key n (faceAt b) → n < 5 → (s.lists → gotW key B n i i = (B i).entry i) →
    a.reads i (formOf W) l (.online 0 (replyW key B n i)) = pure (.online 0 (gotW key B n i) 0)
  saidW : ∀ (key : KeyInfo) (f : Face Tri) (B : Sit → Message Tri) n i j, key.committee = 0 → Phased key n f → n < 5 → j ≠ i →
    ∃ x, W.said f j (gotW key B n i j) = .inl x ∧ x.1.length < 2 ^ 64 ∧ x.2.length < 2 ^ 64
  second : ∀ (key : KeyInfo) (f : Face Tri) i (b : Message Tri) tags, Phased key 1 f → ∃ z, W.clear f i b tags = MoulinMajority.pack [(true, 1536)] b.toCoordinator ++ z
  sixth : ∀ (key : KeyInfo) (f : Face Tri) i (b : Message Tri) tags y, key.committee = 0 → Phased key 5 f → fit Tri.point univ 1 (f.past.headD {}).list = some y →
    (List.range 32).countP (fun n => (y 0 n).1 = 1) = 1 → W.clear f i b tags = MoulinMajority.pack [(true, 1280)] b.toCoordinator
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
