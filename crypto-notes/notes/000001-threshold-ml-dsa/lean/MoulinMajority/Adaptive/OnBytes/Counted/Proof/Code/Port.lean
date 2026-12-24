import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Base
import MoulinMajority.Adaptive.OnBytes.Proof.ByteCount
import MoulinMajority.Adaptive.OnBytes.Proof.LinkPlan
/-! # The ports between the layers on bytes -/
open Cost MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)
open Moulin.Proof.Box (Ora Output)
open Circuits (UniformCell)
variable {G : Setup} {α γ Q : Type} {R : Q → Type} (β : ℕ) (φ : Fees) (b : ℕ)

/-! ## Moves and falls of the steps. The number b bounds the bits of what a fall shows. -/
def started (j : Party G) (t : Task G) : Rep (Response G) := fun x w => said x w ∧ ∀ y, x = .sent y → t.Ok ∧ j ∈ seats t
def waved (ts : List ℕ) : Rep (Response G) := fun x w => said x w ∧ ∀ y, x = .sent y → ts.length ≤ 32 ∧ ∀ τ ∈ ts, τ < 32
def looked : Rep (List Step × List (Party G × KeyInfo)) := fun x w => ∃ a b c d e, w = tuple [a, b, c, d, e] ∧ cnt x.1.length a ∧
  (∀ i : ℕ, ∀ s ∈ x.1[i]?, step s (b.get (code i).path)) ∧ cnt x.2.length c ∧ maybe (Cost.both (cnt (α := Party G)) record) x.2.head? d ∧
  ∀ i : ℕ, ∀ y ∈ x.2.reverse[i]?, Cost.both (cnt (α := Party G)) (fun r u => record r u.fst) y (e.get (code i).path).snd
def afterReply : (x : OnlineMove G) → Rep x.Reply
  | .ora z => oraReply z | .look => fun y => looked y.2 | .next .. => said | .sign _ ts _ => waved ts
def moveReply : (x : Move G) → Rep x.Reply
  | .start j t => started j t | .reply .. => said | .abort _ => said | .look => fun y => cnt y.2 | .online y => afterReply y
def moveFee : Move G → ℕ | .online (.ora _) | .look | .online .look => φ.ora | _ => φ.move
def coded (v : Val) : Val → Prop := fun w => w = v ∧ w.size ≤ b
def rowsAt : Rep (List (SessionId G × (Party G → PairStreams × PairStreams))) := fun l =>
  keyedBy Seated rkey (fun I => maybe (atSeats I.1 arcs)) fun I => l.lookup I
def shown : Rep (Shown G) := fun y w => rowsAt y.rows (place 0 w) ∧ table (maybe diths) (fun i : ℕ => y.prep[i]?.map (·.2)) (place 1 w) ∧
  table (maybe vals) (fun i : ℕ => y.online[i]?.map (·.2 .wideMask)) (place 2 w) ∧ coded b (Counted.points y.online y.stored) (place 3 w)
/-- The numbers of runs that a look tells are small against b. -/
def tally : (x : Move G) → x.Reply → Prop | .look, y => 2 ^ 38 * y.2 ≤ b | .online .look, y => 2 ^ 38 * y.2.1.length ≤ b | _, _ => True
def actPort : Port (Act G) Act.Reply := port (fun x w => match x with | .move y => moveCall β y w | .fall j => w = code (10, j))
  (fun | .move y => fun r w => moveReply y r w ∧ tally b y r | .fall _ => maybe (shown b)) Act.isOra fun | .move y => moveFee φ y | .fall _ => φ.move
/-- The value for run e of party j, from the parties and ranks of the runs and the values by rank. -/
def byRank [Zero γ] (r : Rep γ) (j : Party G) (f : ℕ → γ) (u w : Val) : Prop := ∃ (o : ℕ → Option (Party G × ℕ)) (d : ℕ → Option γ),
  table (maybe (Cost.both seat cnt)) o u ∧ table (maybe r) d w ∧ ∀ e, f e = (((o e).filter (·.1 = j)).bind fun y => d y.2).getD 0
def heldAt (ideal : Bool) (j : Party G) : Rep (OnBytes.Held G) := fun y w => coded b (Counted.points y.online y.stored) (place 3 w) ∧
  (ideal → rowsAt y.rows (place 0 w) ∧ byRank diths j y.dither (place 4 w) (place 1 w) ∧ byRank vals j y.wide (place 5 w) (place 2 w))
def bareCall (ideal : Bool) : Rep (StepCall G) := fun x w => match x with
  | .move y => moveCall β y w ∧ ¬ (y matches .reply ..)
  | .reply c r p d v => ∃ a b e g h, w = tuple [num 8, a, b, e, g, h] ∧ cnt c a ∧ common β r b ∧ privE p e ∧
      (ideal = false → diths d g ∧ vals v h) ∧ g.size + h.size ≤ 2 ^ 31
  | .next c r p => ∃ a b d, w = tuple [num 9, a, b, d] ∧ cnt c a ∧ common β r b ∧ priv p d
  | .fall j => w = code (10, j)
def bareReply (ideal : Bool) : (x : StepCall G) → Rep x.Reply
  | .move (.abort _) => fun y w => if ideal then said y w else w.fst.size ≤ 3 ∧ (w.fst = num 3 ↔ (y matches .disclosed ..))
  | .move y => moveReply y | .reply .. => said | .next .. => said | .fall j => heldAt b ideal j

/-! ## The safe -/
instance : Data StreamId := inferInstanceAs (Data (Use × Bool × Fin (2 ^ 16) × Fin (2 ^ 16)))
def under (h : Bool) : Rep Drawn := fun d w => drawn d w ∧ ∀ i, d i < modulus h
def fix : Rep Disclosure := fun x w => match x with
  | .draws s v => ∃ a, w = tuple [num 0, code s, a] ∧ drawn v a ∧ ∀ n, v n < modulus s.2.1
  | .dither y r d => ∃ a b c, w = tuple [num 1, a, b, c] ∧ sized (2 ^ 12) y a ∧ thin r b ∧ pairs 70 d c
  | .wide v => w.fst = num 2 ∧ vals v w.snd
def pad : Rep Pad := fun x w => ∃ a y d, w = tuple [a, y, code x.2.2.1, d] ∧ cnt x.1 a ∧ sized (2 ^ 12) x.2.1 y ∧ under x.2.2.1 x.2.2.2 d
def secCall : Rep (SecretCall G) := fun x w => match x with
  | .ask y => w.fst = num 0 ∧ sized (2 ^ 14) y w.snd
  | .hash y => w.fst = num 10 ∧ sized (big β) y w.snd | .hedge y n => w.fst = num 11 ∧ Cost.both (sized β) (sized β) (y, n) w.snd
  | .source h => w = code (12, h) | .nonce => w = tuple [num 13] | .seed => w = tuple [num 14]
  | .enc h => w.fst = num 15 ∧ sized (2 ^ 14) h w.snd
  | .pair h ct k x y => ∃ a b c d, w = tuple [num 16, code h, a, b, c, d] ∧ sized (2 ^ 14) ct a ∧ cnt k b ∧ parts β x c ∧ parts β y d
  | .outside h ct y => ∃ a b, w = tuple [num 17, code h, a, b] ∧ sized (2 ^ 14) ct a ∧ parts β y b
  | .run k y => ∃ a b, w = tuple [num 18, a, b] ∧ cnt k a ∧ parts β y b
  | .tag k y => ∃ a b, w = tuple [num 19, a, b] ∧ cnt k a ∧ parts β y b
  | .check k y τ => ∃ a b c, w = tuple [num 20, a, b, c] ∧ cnt k a ∧ parts β y b ∧ sized β τ c
  | .commitHash k key y => ∃ a b, w = tuple [num 21, a, code key, b] ∧ cnt k a ∧ parts β y b
  | .onlinePad k y h => ∃ a b, w = tuple [num 22, a, b, code h] ∧ cnt k a ∧ sized (2 ^ 12) y b
  | .draws k s => ∃ a, w = tuple [num 23, a, code s] ∧ cnt k a
  | .dither k y r => ∃ a b c, w = tuple [num 24, a, b, c] ∧ cnt k a ∧ sized (2 ^ 12) y b ∧ thin r c
  | .wide k => w.fst = num 25 ∧ cnt k w.snd
  | .disclose k l => ∃ a b, w = tuple [num 26, a, b] ∧ cnt k a ∧ fits (2 ^ 38) (many fix 152) l b ∧ l.countP (· matches .dither ..) ≤ 1
  | .refused k x => ∃ a b, w = tuple [num 27, a, b] ∧ cnt k a ∧ sized (2 ^ 12) x b
  | .fall h set pads => ∃ a b, w = tuple [num 28, code h, a, b] ∧ many (fits (2 ^ 31) (Cost.both cnt fix)) set.length set a ∧
      many (fits (2 ^ 31) pad) pads.length pads b ∧ set.length + pads.length < 2 ^ 320
def secReply : (x : SecretCall G) → Rep x.Reply
  | .ask y => funReply y | .hash _ => fun y w => sized 520 y w ∧ y.length = 64 | .nonce => fun y w => sized 520 y w ∧ y.length = 64
  | .outside .. => sized 520 | .tag .. => sized 520 | .commitHash .. => sized 1600 | .disclose .. => sized 520 | .hedge .. => any
  | .source _ => any | .seed => cnt | .pair .. => cnt | .run .. => cnt | .enc _ => maybe (Cost.both (sized (2 ^ 14)) cnt)
  | .check .. => sized 2 | .onlinePad .. => drawn | .draws .. => drawn | .dither .. => pairs 70 | .wide _ => vals
  | .refused .. => sized (2 ^ 26) | .fall .. => fun y => coded b (code (y.seed, y.coins, y.pairs, y.names))
/-- The calls that read whole streams. -/
def heavy : SecretCall G → Bool
  | .ask _ | .onlinePad .. | .draws .. | .dither .. | .wide _ | .refused .. | .disclose .. | .fall .. => true | _ => false
def secFee : SecretCall G → ℕ
  | .disclose .. | .dither .. | .wide _ => φ.show | .ask _ | .onlinePad .. | .draws .. | .refused .. => φ.sec
  | .fall _ set pads => (set.length + pads.length + 1) * φ.sec | _ => φ.ora
def secPort : Port (SecretCall G) SecretCall.Reply := port (secCall β) (secReply b) Linking.Sec.isOra (secFee φ)
def beneathCall (ideal : Bool) : Rep (StepCall G ⊕ SecretCall G) := fun x w => match x with
  | .inl y => ∃ v, bareCall β ideal y v ∧ w = pair v.fst (pair (num 0) v) | .inr y => ∃ v, secCall β y v ∧ w = pair v.fst (pair (num 1) v)
def Beneath.isOra : StepCall G ⊕ SecretCall G → Bool := Sum.elim (fun | .move y => y.isOra | _ => false) Linking.Sec.isOra
def beneathPort (ideal : Bool) : Port (StepCall G ⊕ SecretCall G) (Beneath G) :=
  port (beneathCall β ideal) (fun | .inl y => bareReply b ideal y | .inr y => secReply b y) Beneath.isOra
    fun | .inl (.move y) => moveFee φ y | .inl _ => φ.move | .inr y => secFee φ y

/-! ## The vault -/
def link (_ : ℕ) : Rep (Link G) := fun l w => ∃ a c e g i j k m n, w = tuple [code l.party, a, c, e, code l.sid, code l.ditherSalt, g, i, j, k,
    code l.audited, m, n] ∧ task l.task a ∧ (l.runBelow.isLeft → l.party ∈ seats l.task) ∧ (sized 310 l.runBelow c ∧ l.runBelow.elim id id < 2 ^ 300) ∧
  fits (2 ^ 20) (atSeats l.task cnt) l.keys e ∧ (l.sid.length ≤ 64 ∧ l.ditherSalt.length ≤ 64) ∧ fits (2 ^ 16) (many cnt 64) l.seeds g ∧
  fits (2 ^ 20) (table cnt) l.runs i ∧ fits (2 ^ 18) (many cnt 768) l.apart j ∧ cnt l.n k ∧ l.audited ⊆ range 64 ∧ cnt l.first m ∧
  fits 310 (maybe cnt) l.wide n
/-- The fall of the places P reaches the session of link l. -/
def Touched (P : List (Party G)) (l : Link G) : Prop := ∃ I ∈ l.rid, ∃ j ∈ P, j ∈ seats I.1
/-- A link as its session began, with the identifier and the places of the session that had fallen. -/
def falling (F : Finset (Party G)) : Rep (Link G) := fun l w => ∃ I ∈ l.rid, link β { l with task := I.1 } (place 0 w) ∧ l.party ∈ seats I.1 ∧
  rid I (place 1 w) ∧ (∀ j ∈ seats I.1, sized 2 (j ∈ F) ((place 2 w).get (code j).path)) ∧ w.size ≤ 2 ^ 31
/-- A bound on the statements that the fall makes for link l. -/
def load (F : Finset (Party G)) (P : List (Party G)) (l : Link G) : ℕ := l.rid.elim 0 fun I =>
  156 * (seats I.1).countP (fun o => o ≠ l.party ∧ o ∉ F ∧ l.party ∉ F ∧ (l.party ∈ P ∨ o ∈ P)) + (if l.party ∈ P then 65 else 0) + 1
def vaultCall : Rep (Vault G) := fun x w => match x with
  | .ora z => w.fst = num 0 ∧ w.snd.fst = num 0 ∧ oraCall β z w.snd.snd | .count => w = tuple [num 1] | .look => w = tuple [num 2]
  | .start j t => w.fst = num 3 ∧ moveCall β (.start j t) w.snd
  | .sign c ts m => w.fst = num 4 ∧ afterCall (G := G) β (.sign c ts m) w.snd
  | .step l r p => ∃ a b c, w = tuple [num 5, a, b, c] ∧ link β l a ∧ common β r b ∧ (if l.runBelow.isLeft then privE else priv) p c
  | .abort l => w.fst = num 6 ∧ link β l w.snd | .audit l b => w.fst = num 7 ∧ Cost.both (link β) body (l, b) w.snd
  | .sec y _ => w.fst = num (if Linking.Sec.isOra y then 0 else 8) ∧ w.snd.fst = num 1 ∧ secCall β y w.snd.snd
  | .fall h P F L => ∃ a c, w = tuple [num 9, code h, a, c] ∧ many seat (2 ^ 16) P a ∧ P.Nodup ∧
      many (falling β F) (2 ^ 300) (L.filter (Touched P)) c ∧ ∀ l ∈ L, ∀ I ∈ l.rid, l.party ∈ seats I.1
def vaultReply : (x : Vault G) → Rep x.Reply
  | .ora z => oraReply z | .count => cnt | .look => looked | .start j t => started j t | .sign _ ts _ => waved ts
  | .step .. => said | .abort _ => maybe (sized (2 ^ 18)) | .audit .. => sized (2 ^ 18) | .sec y _ => secReply b y
  | .fall .. => fun y => coded (2 ^ 17 * (b + 300)) (Counted.exposed y)
def vaultPort : Port (Vault G) Vault.Reply := port (vaultCall β) (vaultReply b) Linking.Vault.isOra
  fun | .ora _ | .count | .look => φ.ora | .sec y _ => secFee φ y | .audit .. => φ.show
      | .fall _ P F L => (P.length + 1) * φ.move + ((L.filter (Touched P)).map (load F P)).sum * φ.sec | _ => φ.move

/-! ## The top, and the private oracles -/
abbrev hostKeys : Rep (Party G → Bytes) := listed (sized (2 ^ 17))
/-- The moves on bytes, with the codes of Counted/Statement. -/
def topPort (f : ℕ) : Port (Counted.Call G) Counted.Call.Reply where
  call x u := u = .inl (code x) ∧ ¬ x.isOra ∧ (code x).size ≤ β
  reply | .h _ => never | .a _ => never | .hash _ => never | .g .. => never | .prf .. => never | .committee .. => sized (2 ^ 38)
        | .outside .. => sized (2 ^ 38) | .start .. => sized (2 ^ 38) | .reply .. => sized (2 ^ 38) | .abort _ => sized (2 ^ 38)
        | .sign .. => sized (2 ^ 38) | .hedge .. => sized (2 ^ 38) | .refused .. => sized (2 ^ 38)
        | .fall _ => fun y => coded (2 ^ 17 * (b + 300) + 8) y
  fee _ := f
instance : Data UniformCell := ⟨fun | .pub f => code (0, f) | .own x => code (1, x)⟩
def cellPort (f f' : ℕ) : Port (Bool × UniformCell) fun z => z.2.Ans :=
  ⟨fun z u => u = .inl (code z) ∧ (code z.2).size ≤ if z.1 then 2 ^ 15 else big β + 2 ^ 13,
    fun | (true, .pub x) => funReply x | (true, .own _) => stream | (false, .pub x) => headReply x | (false, .own _) => heads,
    fun z => if z.1 then f else f'⟩
abbrev heavier : StepCall G ⊕ SecretCall G → Bool := Sum.elim (fun _ => true) heavy
end MoulinMajority.Adaptive.OnBytes.Code
