import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Mldsa87.Proof.KeyGeneration.PrfSpec
noncomputable section
namespace Rime.Mldsa87.Costs
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Keygen Quantum
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
def Billed (L : Layer I R α I' R' α') (o : Q → Bool) (price : Q → L.σ → ℕ) : Prog Q R α → L.σ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, s, n => ∀ b ∈ p.support, Billed L o price (k b) s n
  | .ask x k, s, n => if o x then ∀ r, Billed L o price (k r) s n else
      price x s ≤ n ∧ Law.Spends (fun _ => false) (L.host x s) 0 fun r _ => Billed L o price (k r.1) r.2 (n - price x s)
def Bills (L : Layer I R α I' R' α') (o : Q → Bool) (price : Q → L.σ → ℕ) (A : I → Prog Q R α) (n : ℕ) : Prop :=
  ∀ i, Law.Spends (fun _ => false) (L.first i) 0 fun y _ => Billed L o price (A y.1) y.2 n
variable {G : Setting} {T : Signer G}
def keyWork (G : Setting) : ℕ := 200 * (G.width + 1) ^ 2 * (8 * G.width + 80)
def price (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ) (x : Call T) (s : Up T) : ℕ :=
  if ∃ y, serve C' ld r x s = pure y then 0 else match x with
    | .request n _ y => if ∃ z, s.signers[n]? = some (.inl z) then cost y else 0
    | .away .. => 7 * width G
    | .recover .. => (69 * G.width + 22) * width G
    | _ => keyWork G
def Costs (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ) (A : Attacker T) (n : ℕ) : Prop :=
  Bills (upper C' ld T r) Call.isOra (price C' ld r cost) A n
def Call.isRequest : Call T → Bool | .request .. => true | _ => false
def Kinds : Prop := ∀ G (T : Signer G) C' ld r cost (w a b : ℕ) (A : Attacker T), (∀ y, cost y ≤ w) →
  (∀ i, Law.Calls (fun x => !x.isOra && !Call.isRequest x) (A i) a) → (∀ i, Law.Calls Call.isRequest (A i) b) →
  Costs C' ld r cost A (a * keyWork G + b * w)
def Spent (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ)
    (L : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) I' R' α') (o' : Q' → Bool) (own : ℕ → ℕ) : Prop :=
  let m := Sum.elim o' fun _ : L.Z => true
  (∀ A n, Costs C' ld r cost A n → L.Own Call.isOra m A (own n)) ∧
  ∀ (D : Type) (data : L.σ → D) ans c fits i (A : Quantum.Attacker _ (Call T) Call.Reply (Forgery G)) q d h n, L.Reads Call.isOra o' data ans c → A.Caps Call.isOra 1 q d h →
    Costs C' ld r cost A.shadow n → ((A.wrap (L.wrap fits ans data i)).tree ()).Live m A.start (own n + c 1 * h)

def single (G : Setting) (b c : ℕ) : ℕ := 5 * G.W.qRun * keyWork G + b * ((69 * G.width + 22) * width G) + c * (7 * width G)
def Call.isRecover {G : Setting} {T : Signer G} : Call T → Bool | .recover .. => true | _ => false
def Call.isAway {G : Setting} {T : Signer G} : Call T → Bool | .away .. => true | _ => false

def AtMost (F : (I → Prog Q R α) → I' → Prog Q' R' α') (n : ℕ) : Prop := ∀ A i, Law.Calls (fun _ => true) (F A i) n
def Uses {G : Setting} (T : Signer G) (b w : ℕ) : Prop := ∀ c C' ld r i,
  AtMost (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)))
    (b * G.W.qOff + 3 * w * G.W.qC + 2 * G.n * G.W.qRun + 64)
end Rime.Mldsa87.Costs
