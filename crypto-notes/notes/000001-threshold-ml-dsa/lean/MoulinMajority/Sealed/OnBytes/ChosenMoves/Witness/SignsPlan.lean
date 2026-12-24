import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StoresRun
import MoulinMajority.Witness.Correct.Full
/-! # The plan of the run that signs after a move -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (outOf Sc)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Witness.More (fineTable)

/-- The new committee. -/
abbrev new : Finset Sit := Tri.members 1
abbrev tB (key : KeyInfo) : Task Tri := .batch new key 4
abbrev FB (key : KeyInfo) (n : ℕ) : List (Field Tri) := MoulinMajority.ByteMove.Hand.at' (tB key) n
abbrev FW (key : KeyInfo) (n : ℕ) : List (Field Tri) := (onlineRounds (tB key) 1 1 1).getD n []
/-- The identifier of the batch. -/
def two : Dig := fun _ => 2
/-- The parts of the task of the batch, where the name and the hash of the key are 0. -/
def partsB : List Bytes := [text "moulin-m-1", [2], [4], List.ofFn (hashAt 1), counted [1, 2, 3], zeros 64, zeros 64, text "sealed"]
def replyB (key : KeyInfo) (b : Sit → Message Tri) (n : ℕ) (i : Sit) : Bytes := let c := commonOf (tB key) (FB key n) b fun _ => zeros 64
  le 4 c.length ++ c ++ privateOf (tB key) (FB key n) b (fun _ _ => []) i ++ (if n ≤ 1 then [] else zeros 48) ++ zeros 192
def request : Bytes := encode [List.ofFn two, counted [0], []]
theorem request_parts : decodeParts request = some [List.ofFn two, counted [0], []] :=
  MoulinMajority.Byte.decode_encode _ (lt_of_le_of_lt (show (encode [List.ofFn two, counted [0], []]).length ≤ 100 by decide +kernel) (by
    exact (show 100 < 2 ^ 7 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
def replyW (key : KeyInfo) (b : Sit → Message Tri) (n : ℕ) (i : Sit) : Bytes := let c := commonOf (tB key) (FW key n) b fun _ => []
  le 4 c.length ++ c ++ privateOf (tB key) (FW key n) b (fun _ _ => []) i
/-- The entries that party i takes in round n + 1 of the phase. -/
def gotW (key : KeyInfo) (b : Sit → Message Tri) (n : ℕ) (i : Sit) : Sit → Vals :=
  if n = 1 then handOf (tB key) (FW key 1) b i false else listOf (tB key) (FW key n) b
def asked (key : KeyInfo) : Request (types Tri Unit) := ⟨MoulinMajority.Sessions.holding Tri Unit (formOf W).level [key] key, new, [], .attempts [0]⟩
/-- The kind of the message of round n + 1 of the phase. -/
structure Sort' (n : ℕ) (spread lists : Bool) (echo : Finset Sit) (step : MoulinMajority.Step) : Prop where
  (spread : spread = decide (n = 1)) (lists : lists = decide (1 ≤ n ∧ n ≤ 4)) (echo : echo = if n = 5 then ∅ else new)
  (test : if n = 3 then ∃ y, step = .testValue y ∧ (List.range 32).countP (y · ≠ none) = 1 else ∀ y, step ≠ .testValue y)
  (accept : n = 4 → ∃ y, step = .accept y ∧ (List.range 32).countP (y · ≠ none) = 1)
/-- The face of the phase after n replies. -/
structure Phased (key : KeyInfo) (n : ℕ) (f : Face Tri) : Prop where
  (task : f.task = tB key) (kind : Sort' n f.spread f.lists f.echo f.step)
  past : ∃ pre base, f.past = pre ++ { request := ([0], []) } :: base ∧ pre.length = n ∧ ∀ r ∈ pre, r.request.1 = []

/-! ## The values -/
/-- The values of the batch and of the phase. -/
structure Sequel where
  (key : KeyInfo) (v : Sit → Vals) (T : Table Tri) (B : ℕ → Sit → Message Tri) (κ : Sit → PrepResult Tri) (p : ℕ → Sit → PreCommit Tri (PrepResult Tri))
  (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (pool : Sit → ReadyBatch) (BW : ℕ → Sit → Message Tri) (qW : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (σ : Sig)
variable (U : Sequel)
def Sequel.own (j : Sit) : OutputShares := update (outOf (tB U.key) U.T 0 U.B U.κ j) .key (U.v j)
abbrev Sequel.Fits (n : ℕ) (r : Broadcast Tri) : Prop := MoulinMajority.ByteMove.Hand.Fits (tB U.key) (FB U.key n) (U.B n) r
/-- The batch, up to the ready attempts. -/
structure Sequel.Batch : Prop where
  (home : U.key.committee = 1) (plain : Plain (tB U.key) U.T) (first : ∀ j ∈ new, U.p 0 j = (tB U.key).plan.party (tB U.key) j) (done : ∀ j ∈ new, U.p 17 j = .done (U.κ j))
  early : ∀ n < 17, ∀ j ∈ new, ∃ m k, U.p n j = .send m k ∧ m.spread = false ∧ (∀ o, ByteMove.Hand.Has (tB U.key) U.T 0 U.B n j o → m.body o = U.B n j) ∧
    (m.lists → listOf (tB U.key) (FB U.key n) (U.B n) j = (U.B n j).entry j) ∧ ∀ r, U.Fits n r → k r r.list = U.p (n + 1) j
  enter : ∀ j ∈ new, (servedW fineTable (some <$> openMaskedKey (tB U.key) j U.key 0 (U.κ j).revealed)).2 = U.q 0 j
  late : ∀ n < 2, ∀ j ∈ new, ∃ m k, U.q n j = .send m k ∧ m.body (U.own j) = U.B (17 + n) j ∧
    let l := if m.spread then handOf (tB U.key) (FB U.key (17 + n)) (U.B (17 + n)) j false else listOf (tB U.key) (FB U.key (17 + n)) (U.B (17 + n))
    (m.lists → l j = (U.B (17 + n) j).entry j) ∧ ∀ r, U.Fits (17 + n) r → (servedW fineTable (k r l)).2 = U.q (n + 1) j
  ready : ∀ j ∈ new, U.q 2 j = .done (some (U.pool j)) ∧ (U.pool j).image 0 ≠ none
  echo : (∀ n < 17, ∀ j ∈ new, ∀ m k, U.p n j = .send m k → m.echo ⊆ new) ∧ ∀ n < 2, ∀ j ∈ new, ∀ m k, U.q n j = .send m k → m.echo ⊆ new
/-- What the phase reads of the batch. -/
structure Sequel.Fine : Prop where
  pool : ∀ j ∈ new, (U.pool j).key = U.key ∧ (U.pool j).A = 0 ∧ ∀ i ∈ new, (U.pool j).maskedKey = (U.pool i).maskedKey
  nonce : ∀ j ∈ new, ∀ k, (U.own j (.nonce 0) k).2 = 0
  lined : ∃ K : ℕ → OutputShares, (∀ j ∈ new, ∀ x, x = .nonce 0 ∨ x = .cross 0 ∨ x = .noise 0 → U.own j x = curve 1 (K · x) (Tri.point j)) ∧ (∀ k, (K 0 (.cross 0) k).1 = 0) ∧
    (∀ k, (K 0 (.nonce 0) k).1 = 0) ∧ (K 0 (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ ∀ j, (K 0 (.noise 0) (1 + j)).1 = MoulinMajority.hotOf 0 j
/-- The phase. -/
structure Sequel.Phase : Prop where
  opens : ∀ j ∈ new, (servedW fineTable ((fun _ => none) <$> signing (tB U.key) j (U.pool j) [0] [] : PostCommit Tri (Option ReadyBatch))).2 = U.qW 0 j
  wave : ∀ n ≤ 5, ∀ j ∈ new, ∃ m k, U.qW n j = .send m k ∧ m.body (U.own j) = U.BW n j ∧ Sort' n m.spread m.lists m.echo m.step ∧ (n < 5 →
    (m.lists → gotW U.key (U.BW n) n j j = (U.BW n j).entry j) ∧ ∀ r : Broadcast Tri, r.sum = 0 → (servedW fineTable (k r (gotW U.key (U.BW n) n j))).2 = U.qW (n + 1) j)
  taken : ∃ y, fit Tri.point new 1 (listOf (tB U.key) (FW U.key 4) (U.BW 4)) = some y ∧ (List.range 32).countP (fun n => (y 0 n).1 = 1) = 1
  signed : ∀ w₂ w₆ : Sit → Bytes, (∀ j ∈ new, ∃ z, w₂ j = MoulinMajority.pack [(true, 1536)] (U.BW 1 j).toCoordinator ++ z) →
    (∀ j ∈ new, w₆ j = MoulinMajority.pack [(true, 1280)] (U.BW 5 j).toCoordinator) → fixed fineTable (finish (tB U.key) U.key [] w₂ w₆) = .pure (some U.σ)
  valid : ∀ msg, fixed fineTable (do KeyOnly.accepts hash 55 (U.key.pk (← call (Ora.a U.key.rho))) msg U.σ) = .pure True
/-- The key 0 is made and moved, with shares on lines through 0. -/
def KeyPart : Prop := FormPart → ∃ S S' : Sc, Plot S 0 ∧ Plot S' (fun j => if j ∈ Tri.members 0 then S.v j else 0) ∧ S.t = tK ∧ S'.t = tH S.key ∧ S.key.committee = 0 ∧
  S'.g = S.g ∧ S'.T = 0 ∧ S'.key = { S.key with runNo := 1, committee := 1 } ∧ S.sto = 4 ∧ S'.sto = 3 ∧ S.g = fineTable ∧ S.key.t = 0 ∧
  ∃ a a' : ℕ → Vals, a 0 = 0 ∧ a' 0 = 0 ∧ (∀ j ∈ Tri.members 0, S.v j = curve 1 a (Tri.point j)) ∧ ∀ j ∈ new, S'.v j = curve 1 a' (Tri.point j)
def BatchPart : Prop := ∀ (key : KeyInfo) (v : Sit → Vals) (a : ℕ → Vals), key.committee = 1 → (∀ j ∈ new, v j = curve 1 a (Tri.point j)) →
  ∃ U : Sequel, U.key = key ∧ U.v = v ∧ U.Batch ∧ U.Fine
def PhasePart : Prop := ∀ (U : Sequel) (a : ℕ → Vals), U.Batch → U.Fine → U.key.t = 0 → a 0 = 0 → (∀ j ∈ new, U.v j = curve 1 a (Tri.point j)) →
  ∃ BW qW σ, ({ U with BW := BW, qW := qW, σ := σ } : Sequel).Phase

/-! ## The table -/
/-- The further answers to party i in the batch and the phase. -/
structure Calm (T' : Table Tri) (i : Sit) (a : (x : Wish Tri) → x.Ans) : Prop where
  (opening : ∀ κ v ts m, a (.old κ (.hash (.opening v ts m))) = (0 : Dig)) (next : ∀ κ v r, a (.old κ (.hash (.next v r))) = (0 : Dig))
  named : ∀ κ t (u : Nonces Tri), u.parts = partsB → u.row.length = 3 → a (.old κ (.hash (.rid t u))) = two
  streams : i ∈ new → ∀ (κ : Ring Tri) j, κ.new = ∅ → let k : Dig := a (.old κ (.runKey j two))
    a (.old κ (.pub (.streams k i j))) = T' i j ∧ a (.old κ (.pub (.streams k j i))) = T' j i
  dither : ∀ κ x y z c, ditherAt i (a (.old κ (.pub (.dither x y z i c)))) = 0
  audit : ∀ κ rid (word : Bytes), a (.old κ (.pub (.audit rid word))) = (0 : Stream)
/-- The moves of the network at party i in the state c, and what they give to the desk. -/
inductive Tells (c : Board) (i : Sit) : Command (types Tri Unit) ⊕ Bid → Command (types Tri Unit) ⊕ Order Tri → Prop
  | old (b o) : Gives i (c.state i).1.1.2 b o → Tells c i (.inr b) (.inr o)
  | batch (key y) : i ∈ new → key.committee = 1 → (c.state i).1.1.2.named.lookup (zeros 64) = some (key, y) →
      Tells c i (.inr (.open 2 (encode partsB) 0 0 none (roster 0) (roster 1))) (.inr (.start 2 (tB key) (2 ^ 64 * 2, 0) partsB (roster 1, roster 1)))
  | sign : Tells c i (.inr (.feed 2 (.sign 0 request))) (.inr (.feed 2 (.sign 0 request)))
  | file (report) : Tells c i (.inr (.file 2 0 report (encode [List.ofFn two, counted [0], 255 :: zeros 64]))) (.inr (.feed 2 (.sign 0 (encode [List.ofFn two, counted [0], 255 :: zeros 64, report]))))
  | online (y) : Tells c i (.inr (.feed 2 (.online 0 y))) (.inr (.feed 2 (.online 0 y)))
  | approve (r) : (∀ t, ¬ c.log.Started i 0 t) → Tells c i (.inl r) (.inl r)
def TableNext : Prop := ∀ (T T' : Table Tri) (key : KeyInfo), Plain tK T → Plain (tB key) T' → ∃ f s,
  (∀ m, tableWith (G := Tri) fineTable f s m (.inr (.inl (hashIn "cohort" [roster 1]))) = hashAt 1 ∧ ∀ r, tableWith (G := Tri) fineTable f s m (.inr (.inl (hashIn "holds" [r]))) = (0 : Dig)) ∧ ∀ m, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans,
  (∀ i, Quiet fineTable T i (a i) ∧ Calm T' i (a i)) ∧
  (∀ p : Prog (Threshold.Move (onBytes kem Tri)) Threshold.Move.Reply Unit,
    eval (tableWith fineTable f s m) (p.serve rule.answer start) ∈ (fixed (tableWith fineTable f s m) (rule.play Tri.corrupt fun _ => p)).support) ∧
  ∀ (c : Board) i x o, Clear c → Tells c i x o → let y := eval (a i) ((c.state i).1.1.2.step i W o)
    ∃ u v, let c' : Board := ⟨c.log.add (.step i 0 x y.1 []), update c.state i ((((0, 0), y.2), u), v), c.shared⟩
      eval (tableWith fineTable f s m) (rule.answer (.step i 0 x) c) = (some (y.1, []), c') ∧ Clear c'

/-! ## The forms -/
structure FormNext : Prop where
  shape : W.shape partsB 1 1 = some (.batch new ⟨0, 0, 1, 0, 0⟩ 4, zeros 64)
  first : ∀ (key : KeyInfo) (a : Proc Tri) i l b, i ∈ new → a.t = tB key → a.memory = {} → ∃ list, a.reads i (formOf W) l (.reply (replyB key b 0 i)) = pure (.first 0 list) ∧ list i = 0
  later : ∀ (key : KeyInfo) (a : Proc Tri) i l b n (w : (x : Want Tri) → x.Ans), key.committee = 1 → i ∈ new → a.t = tB key → a.depth = n → 1 ≤ n → n < 19 → ready a.memory = false →
    lastEntry i a.memory = (b i).entry i → (∀ rid (word : Bytes), w (.pub (.audit rid word)) = (0 : Stream)) →
    ∃ r list own, eval w (a.reads i (formOf W) l (.reply (replyB key b n i))) = .reply r (handOf (tB key) (FB key n) b i) 0 (if n ≤ 1 then none else some 0) list own ∧
      MoulinMajority.ByteMove.Hand.Fits (tB key) (FB key n) b r ∧ r.request = ([], []) ∧ list i = 0
  said : ∀ (key : KeyInfo) (f : Face Tri) (b : Sit → Message Tri) i j e, key.committee = 1 → i ∈ new → j ∈ new → f.task = tB key → f.past.length < 19 → (∀ r ∈ f.past, r.request.1 = []) → j ≠ i →
    (e = listOf (tB key) (FB key f.past.length) b j ∧ (((FB key f.past.length).find? MoulinMajority.Linking.Field.Tags).isSome ∨ 17 ≤ f.past.length) ∨
      e = handOf (tB key) (FB key f.past.length) b i false j ∧ 17 ≤ f.past.length) →
    ∃ x, W.said f j e = .inl x ∧ x.1.length < 2 ^ 64 ∧ x.2.length < 2 ^ 64
  sign : ∀ (key : KeyInfo) (a : Proc Tri) i v, a.t = tB key → a.rid = two → a.reads i (formOf W) [(i, key, v)] (.sign 0 request) = pure (.sign 0 (asked key))
  online : ∀ (key : KeyInfo) (a : Proc Tri) i l (b : Phase Tri) (B : Sit → Message Tri) n s k, key.committee = 1 → i ∈ new → a.t = tB key → a.memory.phases 1 = some b → b.wait = some k →
    b.log.head? = some (s, B i) → Phased key n (faceAt b) → n < 5 → (s.lists → gotW key B n i i = (B i).entry i) →
    a.reads i (formOf W) l (.online 0 (replyW key B n i)) = pure (.online 0 (gotW key B n i) 0)
  saidW : ∀ (key : KeyInfo) (f : Face Tri) (B : Sit → Message Tri) n i j, key.committee = 1 → i ∈ new → j ∈ new → Phased key n f → n < 5 → j ≠ i →
    ∃ x, W.said f j (gotW key B n i j) = .inl x ∧ x.1.length < 2 ^ 64 ∧ x.2.length < 2 ^ 64
  second : ∀ (key : KeyInfo) (f : Face Tri) i (b : Message Tri) tags, i ∈ new → Phased key 1 f → ∃ z, W.clear f i b tags = MoulinMajority.pack [(true, 1536)] b.toCoordinator ++ z
  sixth : ∀ (key : KeyInfo) (f : Face Tri) i (b : Message Tri) tags y, key.committee = 1 → i ∈ new → Phased key 5 f → fit Tri.point new 1 (f.past.headD {}).list = some y →
    (List.range 32).countP (fun n => (y 0 n).1 = 1) = 1 → W.clear f i b tags = MoulinMajority.pack [(true, 1280)] b.toCoordinator
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
