import Moulin.Counted.Port
import MoulinHelped.Counted.Proof.Programs.Rep
import MoulinHelped.Proof.LinkWatch
open Cost MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output)
variable {G : Setup} {α γ Q : Type} {R : Q → Type} (β : ℕ)

structure Fees where (move «show» sec ora : ℕ)
variable (φ : Fees)

def port (call : _root_.Cost.Rep Q) (reply : (x : Q) → _root_.Cost.Rep (R x)) (o : Q → Bool) (fee : Q → ℕ) : Port Q R :=
  ⟨fun x u => ∃ v, u = .inl v ∧ call x v ∧ (v.fst = num 0 ↔ o x), reply, fee⟩
def big : ℕ := 2 ^ 28 + 8 * β
instance : ∀ z : Ora, Data z.Ans
  | .h _ => inferInstanceAs (Data Out) | .a _ => inferInstanceAs (Data Mat) | .tie .. => inferInstanceAs (Data Weights)
def oraCall : _root_.Cost.Rep Ora := fun z w => w.fst = num 0 ∧ sized (big β) z w.snd
abbrev oraReply (z : Ora) : _root_.Cost.Rep z.Ans := sized (2 ^ 18)
def funReply : (x : Fun) → _root_.Cost.Rep x.Ans | .hash _ => sized (α := Dig) 520 | .g .. => stream | .prf .. => stream

def useCall : _root_.Cost.Rep MoulinMajority.IdealSigner.Use := fun u w => match u with
  | .block no a => ∃ x y, w = tuple [num 0, x, y] ∧ sized 320 no x ∧ fits (2 ^ 22) (table (_root_.Cost.both (table fp) (table fp))) a y
  | .commit no i m W => ∃ x y z, w = tuple [num 1, x, code i, y, z] ∧ sized 320 no x ∧ sized β m y ∧ vecQ W z
  | .test no i c => ∃ x y, w = tuple [num 2, x, code i, y] ∧ sized 320 no x ∧ chal c y
  | .release no i => ∃ x, w = tuple [num 3, x, code i] ∧ sized 320 no x
def useValue : (u : MoulinMajority.IdealSigner.Use) → _root_.Cost.Rep u.Value
  | .block .. => table (pairs 50) | .commit .. => vecQ | .test .. => fp | .release .. => maybe vecQ
def stepCall : _root_.Cost.Rep MoulinMajority.IdealSigner.Step := fun x w => match x with
  | .mask j rid => w = code (0, j, rid) ∧ j = 0 | .seed j => w = code (1, j) ∧ j = 0 | .sums j => w = code (2, j) ∧ j = 0
  | .publish => w = tuple [num 3] | .use u => w.fst = num 4 ∧ useCall β u w.snd
def stepValue : (x : MoulinMajority.IdealSigner.Step) → _root_.Cost.Rep x.Value
  | .mask .. => table (sized 70) | .seed _ => table fp | .sums _ => table (sized 70)
  | .publish => _root_.Cost.both (_root_.Cost.both (sized 2) (sized 2)) (table fp) | .use u => useValue u
def boxPort : Port Call Call.Reply := port
  (fun x w => match x with
    | .ora z => oraCall β z w | .key c => w = code (1, c)
    | .under κ y => ∃ a b, w = tuple [num 2, a, b] ∧ sized (2 ^ 16) κ a ∧ stepCall β y b)
  (fun | .ora z => oraReply z | .key _ => maybe cnt | .under _ y => maybe (stepValue y)) Call.isOra
  fun x => if x.isOra then φ.ora else φ.move
def output : _root_.Cost.Rep Box.Output := fun o w => maybe (_root_.Cost.both (sized (2 ^ 16)) (_root_.Cost.both (sized β) (sized β))) o.forgery w.fst ∧
  many (_root_.Cost.both (sized (2 ^ 16)) (pairs β)) 1 o.guesses w.snd

def draft : _root_.Cost.Rep (Task G) := fun t w => sized (β + 2 ^ 17) t w ∧ (t.Ok → task t w)
def started (j : Party G) (t : Task G) : _root_.Cost.Rep (Response G) := fun x w => said x w ∧ ∀ b, x = .sent b → t.Ok ∧ j ∈ seats t
def waved (ts : List ℕ) : _root_.Cost.Rep (Response G) := fun x w => said x w ∧ ∀ b, x = .sent b → ts.length ≤ 32 ∧ ∀ τ ∈ ts, τ < 32
def looked : _root_.Cost.Rep (List Step × List (Party G × KeyInfo)) := fun x w => ∃ a b c d e, w = tuple [a, b, c, d, e] ∧ cnt x.1.length a ∧
  (∀ i : ℕ, ∀ s ∈ x.1[i]?, step s (b.get (code i).path)) ∧ cnt x.2.length c ∧ maybe (_root_.Cost.both (cnt (α := Party G)) record) x.2.head? d ∧
  ∀ i : ℕ, ∀ y ∈ x.2.reverse[i]?, _root_.Cost.both (cnt (α := Party G)) (fun r u => record r u.fst) y (e.get (code i).path).snd
def afterCall : _root_.Cost.Rep (OnlineMove G) := fun x w => match x with
  | .ora z => oraCall β z w | .look => w = tuple [num 5]
  | .next c r p => ∃ a b d, w = tuple [num 6, a, b, d] ∧ cnt c a ∧ common β r b ∧ priv p d
  | .sign c ts m => ∃ a b d, w = tuple [num 7, a, b, d] ∧ cnt c a ∧ fits (16 * β) (many (sized 9) β) ts b ∧ sized β m d
  | .fastSign c ts m x => ∃ a b d e, w = tuple [num 28, a, b, d, e] ∧ cnt c a ∧ fits (16 * β) (many (sized 9) β) ts b ∧ sized β m d ∧ vals x e
  | .fastNext c r x => ∃ a b e, w = tuple [num 29, a, b, e] ∧ cnt c a ∧ common β r b ∧ vals x e
  | .peek c r => ∃ a b, w = tuple [num 30, a, b] ∧ cnt c a ∧ common β r b
def afterReply : (x : OnlineMove G) → _root_.Cost.Rep x.Reply
  | .ora z => oraReply z | .look => fun y => looked y.2 | .next .. => said | .sign _ ts _ => waved ts
  | .fastSign _ ts .. => waved ts | .fastNext .. => said | .peek .. => step
def moveCall : _root_.Cost.Rep (Move G) := fun x w => match x with
  | .start j t => ∃ a, w = tuple [num 1, code j, a] ∧ draft β t a
  | .reply c r p => ∃ a b d, w = tuple [num 2, a, b, d] ∧ cnt c a ∧ common β r b ∧ privE p d
  | .abort c => w.fst = num 3 ∧ cnt c w.snd | .look => w = tuple [num 4] | .online y => afterCall β y w
def moveReply : (x : Move G) → _root_.Cost.Rep x.Reply
  | .start j t => started j t | .reply .. => said | .abort _ => said | .look => fun y => cnt y.2 | .online y => afterReply y
def moveFee : Move G → ℕ | .online (.ora _) | .look | .online .look => φ.ora | _ => φ.move
def movePort : Port (Move G) Move.Reply := port (moveCall β) moveReply Move.isOra (moveFee φ)
def bareCall (ideal : Bool) : _root_.Cost.Rep (StepCall G) := fun x w => match x with
  | .move y => moveCall β y w ∧ ¬ (y matches .reply .. | .online (.fastSign ..) | .online (.fastNext ..))
  | .reply c r p d v => ∃ a b e g h, w = tuple [num 8, a, b, e, g, h] ∧ cnt c a ∧ common β r b ∧ privE p e ∧
      (ideal = false → diths d g ∧ vals v h) ∧ g.size + h.size ≤ 2 ^ 31
  | .next c r p => ∃ a b d, w = tuple [num 9, a, b, d] ∧ cnt c a ∧ common β r b ∧ priv p d
  | .fastSign c ts m x => afterCall (G := G) β (.fastSign c ts m x) w | .fastNext c r x => afterCall β (.fastNext c r x) w
def bareReply (ideal : Bool) : (x : StepCall G) → _root_.Cost.Rep x.Reply
  | .move (.abort _) => fun y w => if ideal then said y w else w.fst.size ≤ 3 ∧ (w.fst = num 3 ↔ (y matches .disclosed ..))
  | .move y => moveReply y | .reply .. => said | .next .. => said | .fastSign _ ts .. => waved ts | .fastNext .. => said

def parts : _root_.Cost.Rep (List Bytes) := fun l w => sized (big β) l w ∧ l.length ≤ 8
instance : Narrow' (parts β) (big β) := ⟨fun _ _ h => h.1.2⟩
def fix : _root_.Cost.Rep Disclosure := fun x w => match x with
  | .draws s v => ∃ a, w = tuple [num 0, code s, a] ∧ drawn v a ∧ ∀ n, v n < modulus s.2.1
  | .dither y r d => ∃ a b c, w = tuple [num 1, a, b, c] ∧ sized (2 ^ 12) y a ∧ thin r b ∧ pairs 70 d c
def secCall : _root_.Cost.Rep (SecretCall G) := fun x w => match x with
  | .ask y => w.fst = num 0 ∧ sized (2 ^ 14) y w.snd
  | .hash y => w.fst = num 10 ∧ sized (big β) y w.snd | .hedge y n => w.fst = num 11 ∧ _root_.Cost.both (sized β) (sized β) (y, n) w.snd
  | .source => w = tuple [num 12] | .nonce => w = tuple [num 13] | .seed => w = tuple [num 14]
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
  | .wideMask => w = tuple [num 25]
  | .disclose k l => ∃ a b, w = tuple [num 26, a, b] ∧ cnt k a ∧ fits (2 ^ 38) (many fix 152) l b ∧ l.countP (· matches .dither ..) ≤ 1
  | .refused k x => ∃ a b, w = tuple [num 27, a, b] ∧ cnt k a ∧ sized (2 ^ 12) x b
def secReply : (x : SecretCall G) → _root_.Cost.Rep x.Reply
  | .ask y => funReply y | .hash _ => fun y w => sized 520 y w ∧ y.length = 64 | .nonce => fun y w => sized 520 y w ∧ y.length = 64
  | .outside .. => sized 520 | .tag .. => sized 520 | .commitHash .. => sized 1600 | .disclose .. => sized 520 | .hedge .. => any
  | .source => any | .seed => cnt | .pair .. => cnt | .run .. => cnt | .enc _ => maybe (_root_.Cost.both (sized (2 ^ 14)) cnt)
  | .check .. => sized 2 | .onlinePad .. => drawn | .draws .. => drawn | .dither .. => pairs 70 | .wideMask => vals
  | .refused .. => sized (2 ^ 26)
def heavy : SecretCall G → Bool | .ask _ | .onlinePad .. | .draws .. | .dither .. | .wideMask | .refused .. => true | _ => false
def secFee : SecretCall G → ℕ
  | .disclose .. | .dither .. | .wideMask => φ.show | .ask _ | .onlinePad .. | .draws .. | .refused .. => φ.sec | _ => φ.ora
def secPort : Port (SecretCall G) SecretCall.Reply := port (secCall β) secReply Linking.Sec.isOra (secFee φ)
def beneathCall (ideal : Bool) : _root_.Cost.Rep (StepCall G ⊕ SecretCall G) := fun x w => match x with
  | .inl y => ∃ v, bareCall β ideal y v ∧ w = pair v.fst (pair (num 0) v) | .inr y => ∃ v, secCall β y v ∧ w = pair v.fst (pair (num 1) v)
def Beneath.isOra : StepCall G ⊕ SecretCall G → Bool := Sum.elim (fun | .move y => y.isOra | _ => false) Linking.Sec.isOra
def beneathPort (ideal : Bool) : Port (StepCall G ⊕ SecretCall G) (Beneath G) :=
  port (beneathCall β ideal) (fun | .inl y => bareReply ideal y | .inr y => secReply y) Beneath.isOra
    fun | .inl (.move y) => moveFee φ y | .inl _ => φ.move | .inr y => secFee φ y
def ringPort : Port (KemCall G) KemCall.Reply := port
  (fun x w => match x with | .enc j => w = code (1, j) | .dec j ct => ∃ a, w = tuple [num 2, code j, a] ∧ sized (2 ^ 14) ct a)
  (fun | .enc _ => maybe (_root_.Cost.both (sized (2 ^ 14)) (sized 520)) | .dec .. => _root_.Cost.both (sized 520) (sized 2)) (fun _ => false) fun _ => φ.move

def link (_ : ℕ) : _root_.Cost.Rep (Link G) := fun l w => ∃ a c e g i j k, w = tuple [code l.party, a, c, e, code l.sid, code l.ditherSalt, g, i, j, k,
    code l.audited, code l.digest, code l.fast] ∧ task l.task a ∧ (l.runBelow.isLeft → l.party ∈ seats l.task) ∧ (sized 310 l.runBelow c ∧ l.runBelow.elim id id < 2 ^ 300) ∧
  fits (2 ^ 20) (atSeats l.task cnt) l.keys e ∧ (l.sid.length ≤ 64 ∧ l.ditherSalt.length ≤ 64 ∧ l.digest.length ≤ 64) ∧ fits (2 ^ 16) (many cnt 64) l.seeds g ∧
  fits (2 ^ 20) (table cnt) l.runs i ∧ fits (2 ^ 18) (many cnt 512) l.apart j ∧ cnt l.n k ∧ l.audited ⊆ range 64
def vaultCall : _root_.Cost.Rep (Vault G) := fun x w => match x with
  | .ora z => w.fst = num 0 ∧ w.snd.fst = num 0 ∧ oraCall β z w.snd.snd | .count => w = tuple [num 1] | .look => w = tuple [num 2]
  | .start j t => w.fst = num 3 ∧ moveCall β (.start j t) w.snd
  | .sign c ts m => w.fst = num 4 ∧ afterCall (G := G) β (.sign c ts m) w.snd
  | .step l r p => ∃ a b c e, w = tuple [num 5, a, b, c, e] ∧ link β l a ∧ common β r b ∧
      (if l.runBelow.isLeft then privE else priv) p c ∧ vals l.extra e
  | .abort l => w.fst = num 6 ∧ link β l w.snd | .audit l b => w.fst = num 7 ∧ _root_.Cost.both (link β) body (l, b) w.snd
  | .sec y _ => w.fst = num (if Linking.Sec.isOra y then 0 else 8) ∧ w.snd.fst = num 1 ∧ secCall β y w.snd.snd
  | .fastSign l c ts m => ∃ a b, w = tuple [num 9, a, b] ∧ link β l a ∧ afterCall (G := G) β (.sign c ts m) b
  | .peek c r => w.fst = num 10 ∧ afterCall β (.peek c r) w.snd
  | .owed l => ∃ a b, w = tuple [num 11, a, b] ∧ link β l a ∧ sized 520 l.ctx b
def vaultReply : (x : Vault G) → _root_.Cost.Rep x.Reply
  | .ora z => oraReply z | .count => cnt | .look => looked | .start j t => started j t | .sign _ ts _ => waved ts
  | .step .. => said | .abort _ => maybe (sized (2 ^ 18)) | .audit .. => sized (2 ^ 18) | .sec y _ => secReply y
  | .fastSign _ _ ts _ => waved ts | .peek .. => step | .owed _ => vals
def vaultPort : Port (Vault G) Vault.Reply := port (vaultCall β) vaultReply Linking.Vault.isOra
  fun | .ora _ | .count | .look => φ.ora | .sec y _ => secFee φ y | .audit .. => φ.show | .owed _ => 512 * φ.sec | .peek .. => φ.move / 2
      | .step l .. => if l.fast ∧ l.runBelow.isRight then φ.move / 2 else φ.move | _ => φ.move
def realPort : Port (ByteMove G) ByteMove.Reply where
  call x u := u = .inl (code x) ∧ ¬ x.isOra ∧ (code x).size ≤ β
  reply | .ora _ => never | .fn _ => never | .committee .. => sized (2 ^ 38) | .outside .. => sized (2 ^ 38) | .start .. => sized (2 ^ 38)
        | .reply .. => sized (2 ^ 38) | .abort _ => sized (2 ^ 38) | .sign .. => sized (2 ^ 38) | .hedge .. => sized (2 ^ 38)
        | .refused .. => sized (2 ^ 38)
  fee _ := φ.move
abbrev hostKeys : _root_.Cost.Rep (Party G → Bytes) := listed (sized (2 ^ 17))
end MoulinHelped.Counted.Programs
