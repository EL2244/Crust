import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Port
import MoulinMajority.Adaptive.Counted.Proof.PlanTop
import MoulinMajority.Counted.Proof.Programs.LawSplit
import MoulinMajority.Adaptive.OnBytes.Counted.Kem
/-! # The steps of the proof -/
open Cost MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)
open Moulin.Proof.Box (Ora Output)
open Circuits (UniformCell)
export MoulinMajority.Adaptive.OnBytes.Stored (Part Parts Memo known)
open MoulinMajority.Counted (Prices Caps)
open MoulinMajority.Counted.Forgery (Tolls Piece pieceAt pieceOf setAt rowAt bytesOf)
open MoulinMajority.Counted.Programs (Routes Lin)
export MoulinMajority.Adaptive.Counted (Signed)
variable {G : Setup} (k : Kit G)

/-! ## The certificates of the layers -/
abbrev wirePrice : Price := ⟨2 ^ 48, 2 ^ 17, 1, 1, 2 ^ 16, 2 ^ 12⟩
abbrev placePrice : Price := ⟨2 ^ 19, 8, 0, 0, 0, 0⟩
abbrev seatPrice : Price := ⟨2 ^ 22, 2, 1, 0, 0, 0⟩
def WireCert : Prop := Each k false (2 ^ 27) fun M E β π δ φ N u => ∀ (α : Type) (r : Rep α) b, ∃ S,
  CertTo' E δ M Counted.Call.isOra N (Stored.wired k α) (topPort β b (wirePrice.at π φ + Counted.width k * placePrice.at π φ))
    (atop E (vaultPort β φ b)) S hostKeys r hostKeys r (seatPrice.at π φ * (G.n + 1)) (fun _ => u + 16) fun _ => u
def vaultPrices : Prices4 := ⟨⟨2 ^ 48, 2 ^ 19, 1, 320, 38760, 2⟩, ⟨2 ^ 37, 192, 0, 64, 0, 0⟩, ⟨2 ^ 33, 16, 0, 0, 1, 0⟩, ⟨2 ^ 29 + 2 ^ 17, 16, 0, 0, 0, 1⟩⟩
def VaultCert (ideal : Bool) : Prop := Each k false (2 ^ 21) fun M E β π δ φ _ u => ∀ (α : Type) (r : Rep α) b, ∃ S,
  Cert' E δ M Linking.Vault.isOra (vault (G := G) ideal (Party G → Bytes) α) (vaultPort β (vaultPrices.at π φ) b) (atop E (beneathPort β φ b ideal)) S
    hostKeys r hostKeys r 16 (fun _ => u + 16) fun _ => u
/-- The first bytes of a stream, by blocks of 64. -/
def headAt : Rep Bytes := fun y w => upto (2 ^ 26) y.length w.fst ∧
  ∀ j, 64 * j < y.length → w.snd.get (num j).path = code ((headed 0 y).read (64 * j) 64)
/-- What a query reads of the relay's state. -/
def Viewed (s : HiddenStore G) (m : Memo) (w : Val) : Prop :=
  (table (maybe cnt) (fun y => s.opened.lookup y) (place 0 w) ∧ ∀ x ∈ s.opened, x.1.length = 64) ∧
  (table (maybe cnt) (fun y => (s.disclosed.find? (·.2 = y)).map (·.1)) (place 1 w) ∧ ∀ x ∈ s.disclosed, x.2.length = 64) ∧
  table (maybe (Cost.both cnt cnt)) (fun p : Bytes × Bytes =>
    s.shownKems.zipIdx.find? fun c => ∃ x ∈ s.cts[c.1]?, s.secret c.1 = p.1 ∧ x.2 = p.2) (place 2 w) ∧
  table (maybe cnt) (fun y => (s.shownPairs.find? (·.2 = y)).map (·.1)) (place 3 w) ∧
  table (maybe (either stream headAt)) (known s m) (place 4 w)
def relayPrices : Prices4 :=
  ⟨⟨2 ^ 47, 64, 1, 0, 0, 2⟩, ⟨2 ^ 45, 0, 0, 0, 152, 0⟩, ⟨2 ^ 39, 0, 0, 0, 2, 0⟩, ⟨2 ^ 37, 2 ^ 12, 0, 0, 0, 2⟩⟩
abbrev relayStart : Price := ⟨2 ^ 98, 4, 0, 0, 0, 0⟩
abbrev relaySeat : Price := ⟨2 ^ 16, 4, 0, 0, 0, 0⟩
def leakBits (β N : ℕ) : ℕ := (2 ^ 12 + 2 * β) * (N + 1)
def RelayCert : Prop := Each k false (2 ^ 23) fun M E β π δ φ N u => ∀ (α : Type) (r : Rep α) b b', b ≤ b' → leakBits β N ≤ b' → ∃ S,
  CertTo' E δ M Beneath.isOra N (marked (Stored.guarded k α) heavier) (beneathPort β (relayPrices.at π φ) b' true)
    (asking (actPort β φ b) (cellPort β φ.sec φ.ora)) S hostKeys r any r (relayStart.at π φ + relaySeat.at π φ * G.n + b / 2 ^ 23) (fun _ => u + 16) (fun _ => u) ∧
  ∀ j c x t, S j c x t → Viewed x.1.1 x.1.2 t.fst
abbrev actPrice : Price := ⟨2 ^ 58, 2 ^ 29, 64, 1, 16, 2 ^ 12⟩
abbrev lookPrice : Price := ⟨2 ^ 30, 32, 0, 0, 0, 1⟩
def pointBits (N : ℕ) : ℕ := 2 ^ 38 * (4 * N + 1)
def ActCert : Prop := ∀ all, Adaptive.Code.Each (G := G) ⟨⟩ true (2 ^ 33) fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M Act.isOra N (Stored.acts G all) (actPort β ⟨actPrice.at π φ, 0, 0, lookPrice.at π φ⟩ (pointBits N)) (atop E (notePort β φ)) S
    any (sized β) any (output β) 16 (fun _ => Adaptive.Code.endPrice.at π φ + u) fun _ => u

/-! ## Streams by chunks -/
instance : Data Part := ⟨fun | .short => num 0 | .chunk i => code (i.val + 1)⟩
def partBits : Part → ℕ | .short => 512 | .chunk _ => 2 ^ 14
def spot {Z : Type} [Data Z] (tag : ℕ) (z : Z × Part) : ℕ × Val := (1, pair (pair (num tag) (pair (code z.1) (code z.2))) (num (partBits z.2)))
def partOf : (p : Part) → Val → p.Ans | .short => bytesOf | .chunk _ => bytesOf
def CellRoutes : Prop := Made (2 ^ 14) fun c => ∀ E [Dice E] [Flips E] g [Tolls E g] β f f', 2 ^ 20 ≤ β → 2 ^ 35 + 2 ^ 20 * g ≤ f →
  2 ^ 30 + 32 * β + MoulinMajority.Counted.Forgery.far β g ≤ f' → Routes (V' := Parts UniformCell) E (cellPort β f f') Stored.way (spot 20) (fun z => partOf z.2) c

/-! ## The answers to queries -/
section
variable {Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
def piece (s : HiddenStore G) (m : Memo) (cell : (z : UniformCell × Part) → Prog Q R z.2.Ans) (c : UniformCell) (i : Fin (2 ^ 14)) : Prog Q R Counted.Chunk :=
  match c with
  | .own x => (known s m x).elim (cell (c, .chunk i)) (Sum.elim (fun u => pure (Counted.chunk i u))
      fun b => (fun (u : Counted.Chunk) j => b.getD (2048 * i + j) (u j)) <$> cell (c, .chunk i))
  | c => cell (c, .chunk i)
def ansOf (hash : Bytes → Prog Q R Out) (ora : (z : Piece) → Prog Q R z.Ans) (cell : (z : UniformCell × Part) → Prog Q R z.2.Ans)
    (s : HiddenStore G) (m : Memo) (rho : Shared.Gauss.Key) (A : Mat) (set : Chain.Cover) : (z : Counted.Call G) → Prog Q R z.Reply
  | .h y => (set y).elim (hash y) pure | .a x => if x = rho then pure A else ora (.a x) | .hash y => cell (.pub (.hash y), .short)
  | .g w y i => do
    let u ← piece s m cell (Stored.target s (.g w y)) i
    ((rowAt w y).filter fun _ => i = 0).elim (pure u) fun x =>
      (fun v j => if h : j.val < 1280 then v ⟨j, h⟩ else u j) <$> ora (.tie x.1 x.2.1 x.2.2)
  | .prf key w y i => piece s m cell (Stored.target s (.prf key w y)) i
  | .fall _ => pure (num 0)
  | .committee .. | .outside .. | .start .. | .reply .. | .abort _ | .sign .. | .hedge .. | .refused .. => pure none
def Reads (s : HiddenStore G) (m : Memo) (rho : Shared.Gauss.Key) (A : Mat) (set : Chain.Cover) (v : Val) : Prop := ∃ l t u, setAt l set t ∧
  Viewed s m u ∧ v = pair u (pair (num 0) (pair (code (rho, A)) t.snd))
variable [Data Q'] [∀ x, Data (R' x)]
def Answers (E : Library) (y : Prices) (c : ℕ → ℕ) (ρ : ℕ) (e : Z → ℕ × Val) (n : (z : Z) → Val → V z)
    (ans : (z : Counted.Call G) → Prog (Q' ⊕ Z) (Two R' V) z.Reply) (a : Code) (v : Val) : Prop :=
  ∀ z : Counted.Call G, z.isOra → Sim 0 (Port.low E R' ρ e n)
    (fun r (w : Val × ℕ) g => sized (2 ^ 18) r w.1 ∧ w.2 + (code z).size + g ≤ MoulinMajority.Counted.Forgery.steps y c z.kind (code z).size)
    (ans z) (run E a (pair (code z) v))
/-- The private oracles Z hold the chunks. -/
def Celled (e : Z → ℕ × Val) (n : (z : Z) → Val → V z) (cell : (z : UniformCell × Part) → Prog (Q' ⊕ Z) (Two R' V) z.2.Ans) : Prop :=
  ∀ p : UniformCell × Part, ∃ z, ∃ f : V z → p.2.Ans, e z = spot 20 p ∧ (∀ w, f (n z w) = partOf p.2 w) ∧ cell p = f <$> call (R := Two R' V) (.inr z)
end
/-- One code answers where H lies below, and one where it lies beside the stock signer. c holds their numbers from place 48 on. -/
def Answered (c : ℕ → ℕ) : Prop :=
  (∃ a : Code, a.size ≤ 2 ^ 16 ∧ ∀ (G : Setup) (Z : Type) (V : Z → Type) E (y : Prices) [Dice E] [Flips E] [Tolls E y.g]
    (e : Z → ℕ × Val) (n : (z : Z) → Val → V z) ora cell (s : HiddenStore G) m rho A set v, (∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 7680 * 25) →
    Adaptive.Code.Holding (R' := Counted.Hash) e n ora → Celled e n cell → Reads s m rho A set v →
    Answers E y c (2 ^ 14) e n (ansOf (fun y => call (R := Two Counted.Hash V) (.inl y)) ora cell s m rho A set) a v) ∧
  ∃ a : Code, a.size ≤ 2 ^ 16 ∧ ∀ (G : Setup) (Z : Type) (V : Z → Type) E (y : Prices) [Dice E] [Flips E] [Tolls E y.g]
    (e : Z → ℕ × Val) (n : (z : Z) → Val → V z) ora cell (s : HiddenStore G) m rho A set v, (∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 7680 * 25) →
    (∀ w : Bytes, E.toll (.inl (pair (num 0) (code w))) = E.toll (.inl (code w))) → Adaptive.Code.Holding (R' := Signed) e n ora → Celled e n cell →
    Reads s m rho A set v → Answers E y c (2 ^ 16) e n (ansOf (fun y => call (R := Two Signed V) (.inl (.inl y))) ora cell s m rho A set) a v

/-! ## Laws and joins -/
/-- The relay by chunks, where light calls read the first chunk alone. -/
abbrev relayed (α : Type) := split (marked (Stored.guarded k α) heavier) (V' := Parts UniformCell) (fun z => Stored.Part.law z.2) Stored.way
def ChunkLaw : Prop := ∀ (α : Type) B, Quantum.Same ((Stored.guarded k α).run B ()) ((relayed k α).run B ())
/-- The counts of calls between the layers. -/
def Counts : Prop := ∀ (α : Type) (A : ByteAdversary G α) M ideal, k.Ok → Counted.width k ≤ 2 ^ 16 → Sends ByteMove.isOra A M →
  Sends Linking.Vault.isOra ((wire k α).run A) (2 ^ 13 * (M + 2)) ∧
  Sends Beneath.isOra ((vault ideal (Party G → Bytes) α).run ((wire k α).run A)) (2 ^ 20 * (M + 2)) ∧
  Sends Act.isOra (reduced (k := k) A) (2 ^ 18 * (M + 2))
def price (x : Caps) (y : Prices) (η : ℕ) : ℕ := Adaptive.Code.price x y + η * 49155
def Lent : Prop := ∀ (G : Setup) (k : Kit G) D S x pre y η, Counted.Given k x D pre → let E := Counted.library k D S y η
  Lends E G k (MoulinMajority.Counted.bits x) (price x y η) ∧ Gauss E x.ε (price x y η) ∧ Tolls E y.g
def Programs (c : ℕ → ℕ → ℕ) : Prop := ∀ G (k : Kit G) D x pre S, Counted.Given k x D pre → ∃ F : Adaptive.Counted.Family,
  ∀ y η (A : Counted.Adversary G Win), let E := Counted.library k D S y η
  Counted.Brief x A → Counted.Costed k x y η E c F A ∧ Counted.Follows k x y η E c F A pre S
def Bounded : Prop := ∀ (G : Setup) (k : Kit G) (x : Caps) (y : Prices) η E c F (A : Counted.Adversary G Win) pre S, k.Ok → Counted.Brief x A →
  Counted.Follows k x y η E c F A pre S → Counted.Bounds k x y η E c F A
end MoulinMajority.Adaptive.OnBytes.Code
