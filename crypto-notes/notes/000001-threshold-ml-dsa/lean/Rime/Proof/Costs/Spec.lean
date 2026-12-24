import Rime.Proof.Bound.Statement
import Rime.Proof.Lists.Spec
noncomputable section
namespace Rime.Costs
open Classical Finset Function Shared.Games Common Rime.Keygen Quantum Rime.Bound
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
def Billed (L : Layer I R α I' R' α') (o : Q → Bool) (price : Q → L.σ → ℕ) : Prog Q R α → L.σ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, s, n => ∀ b ∈ p.support, Billed L o price (k b) s n
  | .ask x k, s, n => if o x then ∀ r, Billed L o price (k r) s n else
      price x s ≤ n ∧ Law.Spends (fun _ => false) (L.host x s) 0 fun r _ => Billed L o price (k r.1) r.2 (n - price x s)
def Bills (L : Layer I R α I' R' α') (o : Q → Bool) (price : Q → L.σ → ℕ) (A : I → Prog Q R α) (n : ℕ) : Prop :=
  ∀ i, Law.Spends (fun _ => false) (L.first i) 0 fun y _ => Billed L o price (A y.1) y.2 n
variable {G : Setting} {T : Signer G}
def keyed (G : Setting) : ℕ := 200 * (G.width + 1) ^ 2 * (8 * G.width + 80)
def price (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ) (x : Call T) (s : Up T) : ℕ :=
  if ∃ y, serve C' ld r x s = pure y then 0 else match x with
    | .request n _ y => if ∃ z, s.signers[n]? = some (.inl z) then cost y else 0
    | .away .. => 7 * width G
    | .recover .. => (69 * G.width + 22) * width G
    | _ => keyed G
def Costs (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ) (A : Attacker T) (n : ℕ) : Prop :=
  Bills (upper C' ld T r) Call.isOra (price C' ld r cost) A n
def Call.isRequest : Call T → Bool | .request .. => true | _ => false
def Kinds : Prop := ∀ G (T : Signer G) C' ld r cost (w a b : ℕ) (A : Attacker T), (∀ y, cost y ≤ w) →
  (∀ i, Law.Calls (fun x => !x.isOra && !Call.isRequest x) (A i) a) → (∀ i, Law.Calls Call.isRequest (A i) b) →
  Costs C' ld r cost A (a * keyed G + b * w)
def Spent (C' : PieceSet G) (ld : Party G) (r : ℕ) (cost : T.Req → ℕ)
    (L : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) I' R' α') (o' : Q' → Bool) (own : ℕ → ℕ) : Prop :=
  let m := Sum.elim o' fun _ : L.Z => true
  (∀ A n, Costs C' ld r cost A n → L.Own Call.isOra m A (own n)) ∧
  ∀ (D : Type) (data : L.σ → D) ans c fits i (A : Foe T) q d h n, L.Reads Call.isOra o' data ans c → A.Caps Call.isOra 1 q d h →
    Costs C' ld r cost A.shadow n → ((A.wrap (L.wrap fits ans data i)).tree ()).Live m A.start (own n + c 1 * h)
def total (G : Setting) (k b w l : ℕ) (n : ℕ) : ℕ := k * (n + 2 * keyed G) + b * G.W.qOff + 3 * w * G.W.qC + l + 16
def costOpen {ℓ : Line} {W : World ℓ.n} : Open.Req ℓ W → ℕ | .offer => 2 * ℓ.K + 11 | _ => Sess.work ℓ
def costMasked {ρ : Row} {W : World ρ.n} : Masked.Req ρ W → ℕ | .offer => 1 | _ => Share.work ρ
def OwnOpen : Prop := EachOpen fun ℓ W C' ld x => ∀ r,
  let G := Open.setting ℓ W; let T := Open.signer ℓ W; let w := Sess.work ℓ; let D := toDealt T C' ld r
  let J := Core.Single.toIdeal ℓ W mark; let F := Core.Single.frame ℓ W (Constants.leastM ℓ) x.tries; let l := (x.tries + 1) * F.na
  (∀ weak, Spent C' ld r costOpen (D.comp ((Sess.toTries C').comp (J.comp (Core.toKey F (.claim weak))))) (fun _ => false)
    (total G 2 1 w (9 * l))) ∧
  Spent C' ld r costOpen (D.comp ((Sess.toTries C').comp (J.comp (Core.toSis F)))) (fun _ => true) (total G 2 1 w (16 * l)) ∧
  (∀ weak, Spent C' ld r costOpen (D.comp ((Lists.toTriesLate C').comp (J.comp (Core.toKey F (.claim weak))))) (fun _ => false)
    (total G 2 1 (3 * w) (9 * l))) ∧
  Spent C' ld r costOpen (D.comp ((Lists.toTriesLate C').comp (J.comp (Core.toSis F)))) (fun _ => true) (total G 2 1 (3 * w) (16 * l)) ∧
  Spent C' ld r costOpen (D.comp (Sess.toMsis T C')) (fun _ => true) (total G 1 (2 * ℓ.K + 11) w 0)
def OwnMasked : Prop := EachMasked fun ρ W C' ld x => ∀ r,
  let G := Masked.setting ρ W; let T := Masked.signer ρ W; let w := Share.work ρ; let D := toDealt T C' ld r
  let J := Core.Many.toIdeal C'; let F := Core.Many.frame ρ W x.tries; let l := (x.tries + 1) * F.na
  (∀ weak, Spent C' ld r costMasked (D.comp ((Share.toSums C').comp (J.comp (Core.toKey F (.claim weak))))) (fun _ => false)
    (total G 2 1 w (9 * l))) ∧
  Spent C' ld r costMasked (D.comp ((Share.toSums C').comp (J.comp (Core.toSis F)))) (fun _ => true) (total G 2 1 w (16 * l)) ∧
  Spent C' ld r costMasked (D.comp (Sess.toMsis T C')) (fun _ => true) (total G 1 1 w 0)
def Sizes : Prop :=
  (∀ ℓ ∈ lines, ∀ W : World ℓ.n, W.qOff = 2 ^ 92 → W.qC = 2 ^ 68 → W.qS = 2 ^ 64 → let G := Open.setting ℓ W
    total G 2 1 (3 * Sess.work ℓ) (16 * (481 * (W.qS * ℓ.K))) (2 ^ 65 * keyed G) ≤ 3 * 2 ^ 91 ∧
    total G 1 (2 * ℓ.K + 11) (Sess.work ℓ) 0 (2 ^ 65 * keyed G) ≤ (2 * ℓ.K + 12) * 2 ^ 92) ∧
  ∀ ρ ∈ allowed, ∀ W : World ρ.n, W.qOff = 2 ^ 92 → W.qC = 2 ^ 68 → W.qS = 2 ^ 64 → let G := Masked.setting ρ W
    total G 2 1 (Share.work ρ) (16 * (481 * (W.qS * ρ.K))) (2 ^ 65 * keyed G) ≤ 3 * 2 ^ 91
def Needed : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (i : Fin ρ.n) l, 0 < W.qOff → ∃ s,
  ¬ Law.Calls (fun _ => true) ((Share.toSums C').host (.request i l true .offer) s) 0
def Claims : Prop := Kinds ∧ OwnOpen ∧ OwnMasked ∧ Sizes ∧ Needed
end Rime.Costs
