import MoulinMajority.Adaptive.Counted.Proof.Plan
import MoulinMajority.Counted.Proof.Forgery.Close
import MoulinMajority.Counted.Proof.Programs.BoxOne
import MoulinMajority.Counted.Proof.Forgery.Ways
import MoulinMajority.Counted.Proof.KeyOnly.Cert
import MoulinMajority.Counted.Proof.Programs.TopCover
/-! # The layers below the simulator, and the joins -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)
open MoulinMajority.Counted.Forgery (hashTo Tolls setAt Since Piece oraWay pieceAt pieceOf upForm)
export MoulinMajority.Counted.Programs (Lin Lins Routes noBox noAsk)
open MoulinMajority.Counted (Prices Caps)
open MoulinMajority.Reduction MoulinMajority.KeyOnly
export MoulinMajority.Adaptive.Counted (Call Instance Hash Signed)

/-! ## The layers for one key -/
abbrev handing (C : Box.Caps) := MoulinMajority.Counted.KeyOnly.handing C
abbrev finding (C : Box.Caps) := solver C fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0
def CoreCert (s : ℕ) (p : Prices4) (e : Price) : Prop := Each k true s fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M IdealSigner.Call.isOra N (coreFor G.caps) (boxPort β (p.at π φ)) (asking (askPort β φ) (oraPort β φ.ora)) S any (output β)
    (fun i w => w = code i) (claimed β) (e.at π φ) (fun _ => e.at π φ + u) (fun _ => u) ∧
  ∀ j c x t, S j c x t → t.fst = code (rhoOf x.2.1, x.1)
/-- The last layer of a chain, which plays the attempts and gives the output out. Its state holds the programmed points of H. -/
def EndCert {I I' γ : Type} [Data I] [Data I'] (L : Layer I Reduction.Ask.Reply Chain.Claim I' Hash γ) (set : L.σ → Chain.Cover) (r : ℕ → Cost.Rep γ)
    (e : L.Z → ℕ × Val) (n : (z : L.Z) → Val → L.V z) (s : ℕ) (p : Prices4) (last : Price) : Prop := Each k true s fun M E β π δ φ N u => ∃ S,
  let C (S) (i : Cost.Rep I) (i' : Cost.Rep I') := CertTo' E δ M Ask.isOra N L (askPort β (p.at π φ))
    (ontoPort E (hashTo (big β) φ.ora) 64 e n) S i (claimed β) i' (r β) (2 ^ 26) (fun _ => last.at π φ + u) fun _ => u
  C S (fun A w => w = code A) (fun x w => w = code x) ∧ (∀ j c x t, S j c x t → setAt (16 * j) (set x) (MoulinMajority.Counted.Forgery.cells t)) ∧
    ∀ a, C (fun j c x t => S j c x t ∧ Since (2 ^ 13) a (MoulinMajority.Counted.Forgery.cells t)) never never
/-- A found key has coefficients from -4 to 4, or is 0. -/
def shortKey : Cost.Rep Pair := fun s w => w = code s ∧ size s.1 ≤ 4 ∧ size s.2 ≤ 4
def OraRoutes (l : Lin) : Prop := Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] g₀ [Tolls E g₀] g ζ, MoulinMajority.Counted.Forgery.far β g₀ ≤ g → ∀ f,
  l.at π g ζ ≤ f → Routes E (oraPort β f) oraWay pieceAt pieceOf c
/-- The certificates of the layers below the simulator, at the prices of the static family. -/
def Lower : Prop := OneCert k (2 ^ 22) MoulinMajority.Counted.Programs.Box.onePrices MoulinMajority.Counted.Programs.Box.oneLast ∧
  CoreCert k (2 ^ 17) MoulinMajority.Counted.Programs.Box.innerPrices MoulinMajority.Counted.KeyOnly.coreLast ∧
  CoreOfCert k (2 ^ 17) MoulinMajority.Counted.Programs.Box.innerPrices MoulinMajority.Counted.Programs.Box.innerLast ∧
  EndCert k (handing G.caps) (·.set) (fun β => sized (2 * β + 2 ^ 16)) Empty.elim (·.elim) (2 ^ 22) MoulinMajority.Counted.Forgery.Lattice.prices ⟨2 ^ 26, 0, 0, 0, 0, 0⟩ ∧
  EndCert k (finding G.caps) (·.set) (fun _ => shortKey) Empty.elim (·.elim) (2 ^ 23) MoulinMajority.Counted.Forgery.Lattice.prices ⟨2 ^ 38, 2 ^ 19, 0, 0, 0, 0⟩ ∧
  OraRoutes k ⟨2 ^ 29 + 2 ^ 14, 16, 1, 0⟩
/-- The width of strings and the price of a look at the setup or a draw. -/
def price (x : Caps) (y : Prices) : ℕ := MoulinMajority.Counted.bits x + y.γ + y.σ + 2
def Lent : Prop := ∀ (G : Setup) D S x pre y, Counted.Given G D x pre → let E := Counted.library G D S y
  Lends E G ⟨⟩ (MoulinMajority.Counted.bits x) (price x y) ∧ Gauss E x.ε (price x y) ∧ Tolls E y.g

/-! ## The layers that end a chain: a first step, the hash passed on, and a last step -/
section
variable {I α I' Q' α' σ : Type} {R' : Q' → Type}
def down (p : Prog Q' R' α) : Prog (Q' ⊕ Empty) (Two R' Nothing) α := p.via fun y => call (Sum.inl y)
@[reducible] def bottom (hash : Bytes → Prog Q' R' Out) (first : I' → Prog Q' R' (I × σ)) (last : α → σ → Prog Q' R' α') : Layer I Hash α I' R' α' :=
  ⟨σ, Empty, Nothing, (·.elim), fun i => down (first i), fun y s => (·, s) <$> down (hash y), fun a s => down (last a s)⟩
end
abbrev toMlwe := bottom (R' := Hash) call (fun i : Instance => pure (i, i)) fun (o : Bytes × Sig) i => Common.accepts call 55 (.of i.1 i.2) o.1 o.2
abbrev toSis := bottom (R' := Hash) call (fun i : Instance => pure (i, i)) fun (o : Bytes × Sig) i =>
  (fun y => ((y.1, y.2.1, o.2.z) : World.Target)) <$> Common.recompute call (.of i.1 i.2) o.1 o.2
abbrev toSign (pre : Bytes) := bottom (R' := Hash) call (fun i : Instance => pure ((i.1.2, i.2), i)) fun (s : Pair) i =>
  Common.KeyOnly.signWith .rom pre (2 ^ 17) (fun _ => pure s) i
abbrev toStock (pre : Bytes) (S : LowBits.Solver) := bottom (R' := Signed) (fun y => call (R := Signed) (.inl y))
  (fun i : Instance => (fun rows => ((i.1, i.2 + modq (S.solve (List.ofFn rows).reduceOption)), ())) <$> each (2 ^ 38) fun _ => LowBits.probe .rom pre i)
  fun (o : Bytes × Sig) _ => pure o
/-- The certificate of such a layer L over the port U, where the library meets ok. A call of H costs 2^30 + 16 π more than below. -/
def BottomCert {I α α' Q' : Type} {R' : Q' → Type} [Data I] (L : Layer I Hash α Instance R' α') (e : L.Z → ℕ × Val) (n : (z : L.Z) → Val → L.V z)
    (U : ℕ → ℕ → ℕ → Port Q' R') (r : ℕ → Cost.Rep α) (r' : ℕ → Cost.Rep α') (ok : Library → ℕ → Prop) (s : ℕ)
    (first last : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∃ M : Reduction, M.size ≤ s ∧ ∀ E β π [Lends E G k β π] δ f ζ κ u, 1 / 2 ^ 1000 ≤ δ → ok E κ → ∃ S,
  Cert' E δ M (fun _ => true) L (hashTo (big β) (f + 2 ^ 30 + 16 * π)) (ontoPort E (U β f ζ) 64 e n) S (fun i w => w = code i) (r β)
    (fun i w => w = code i) (r' β) (first π f ζ κ) (fun _ => last π f ζ κ + u) fun _ => u
def hashAt (β f _ζ : ℕ) := hashTo (big β) f
/-- Calls of H at the fee f, and requests for signatures at the fee ζ. -/
def signedAt (β f ζ : ℕ) : Port (Bytes ⊕ Bytes) Signed where
  call x u := u = .inl (code x) ∧ (code x).size ≤ big β + 3
  reply | .inl _ => sized (2 ^ 14) | .inr _ => sized (2 ^ 16)
  fee | .inl _ => f | .inr _ => ζ
/-- The library lends the solver, at κ steps for each bit of its input. -/
def Solves (S : LowBits.Solver) (E : Library) (κ : ℕ) : Prop := ∀ l : List LowBits.Row,
  Ev E (code l) (modq (S.solve l)) (fun y w => w = code y) (.box 9) (κ * (code l).size + 1)
def Bottoms : Prop :=
  BottomCert k toMlwe Empty.elim (·.elim) hashAt (fun β => sized (2 * β + 2 ^ 16)) (fun _ => sized 2) (fun _ _ => True) (2 ^ 20)
    (fun _ _ _ _ => 16) (fun π f _ _ => 2 ^ 40 + 2 ^ 20 * π + 4 * f) ∧
  BottomCert k toSis Empty.elim (·.elim) hashAt (fun β => sized (2 * β + 2 ^ 16)) (fun _ => sized (2 ^ 16)) (fun _ _ => True) (2 ^ 20)
    (fun _ _ _ _ => 16) (fun π f _ _ => 2 ^ 40 + 2 ^ 20 * π + 4 * f) ∧
  ∀ pre : Bytes, pre.length ≤ 257 → BottomCert k (toSign pre) Empty.elim (·.elim) hashAt (fun _ => shortKey) (fun _ => sized (2 ^ 17))
    (fun _ _ => True) (2 ^ 22) (fun _ _ _ _ => 16) fun _ f _ _ => 2 ^ 60 + 2 ^ 19 * f
def Probes : Prop := ∀ (pre : Bytes) S, pre.length ≤ 257 → BottomCert k (toStock pre S) Empty.elim (·.elim) signedAt
  (fun β => sized (2 * β + 2 ^ 16)) (fun β => sized (2 * β + 2 ^ 16)) (Solves S) (2 ^ 22)
  (fun _ f ζ κ => 2 ^ 38 * (2 ^ 40 + f + ζ) + 2 ^ 56 * κ) fun _ _ _ _ => 16

/-! ## The answers to queries -/
section
variable {Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
def ansOf (hash : Bytes → Prog Q R Out) (ora : (z : Piece) → Prog Q R z.Ans) (rho : Shared.Gauss.Key) (A : Mat) (set : Chain.Cover) :
    (z : Call G) → Prog Q R z.Reply
  | .h y => (set y).elim (hash y) pure | .a x => if x = rho then pure A else ora (.a x) | .tie sid ω l => ora (.tie sid ω l)
  | .start .. | .reply .. | .abort _ | .look | .next .. | .sign .. | .watch _ | .fall _ => pure (num 0)
/-- What an answer reads of the state. -/
def Reads (rho : Shared.Gauss.Key) (A : Mat) (set : Chain.Cover) (v : Val) : Prop := ∃ l t, setAt l set t ∧
  v = pair (num 0) (pair (num 0) (pair (code (rho, A)) t.snd))
variable [Data Q'] [∀ x, Data (R' x)]
def Answers (E : Library) (y : Prices) (c : ℕ → ℕ) (ρ : ℕ) (e : Z → ℕ × Val) (n : (z : Z) → Val → V z)
    (ans : (z : Call G) → Prog (Q' ⊕ Z) (Two R' V) z.Reply) (a : Code) (v : Val) : Prop :=
  ∀ z : Call G, z.isOra → Sim 0 (Port.low E R' ρ e n)
    (fun r (w : Val × ℕ) g => sized (2 ^ 18) r w.1 ∧ w.2 + (code z).size + g ≤ MoulinMajority.Counted.Forgery.steps y c z.kind (code z).size)
    (ans z) (run E a (pair (code z) v))
def Lays (c : ℕ → ℕ) (a : Code) (v : Val) : Prop := ∀ j < 3, ∀ a' ≥ 1, ∀ g u,
  ∃ x ∈ Circuit.lay (MoulinMajority.Counted.Forgery.lends true) a' g a (.node (Counted.site j u) ((upForm 1).fill v)),
    ∀ d, x.pre + (x.back d).1 ≤ MoulinMajority.Counted.Forgery.units c a' g j u (Counted.perms j d)
/-- The private oracles Z hold the pieces at ι. -/
def Holding (e : Z → ℕ × Val) (n : (z : Z) → Val → V z) (ora : (z : Piece) → Prog (Q' ⊕ Z) (Two R' V) z.Ans) : Prop :=
  ∀ p : Piece, ∃ z, ∃ f : V z → p.Ans, e z = pieceAt p ∧ (∀ w, f (n z w) = pieceOf p w) ∧ ora p = f <$> call (R := Two R' V) (.inr z)
end
/-- One code answers where H lies below, with circuits, and one where it lies beside the stock signer. c holds their numbers from place 48 on. -/
def Answered (c : ℕ → ℕ) : Prop :=
  (∃ a : Code, a.size ≤ 2 ^ 14 ∧ Cost.Plain (fun _ => true) a 2 ∧ ∀ (G : Setup) (Z : Type) (V : Z → Type) E (y : Prices) [Dice E] [Flips E] [Tolls E y.g]
    (e : Z → ℕ × Val) (n : (z : Z) → Val → V z) ora rho A set v, (∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 7680 * 25) →
    Holding (R' := Hash) e n ora → Reads rho A set v →
    Answers (G := G) E y c (2 ^ 14) e n (ansOf (fun y => call (R := Two Hash V) (.inl y)) ora rho A set) a v ∧ Lays c a v) ∧
  ∃ a : Code, a.size ≤ 2 ^ 14 ∧ ∀ (G : Setup) (Z : Type) (V : Z → Type) E (y : Prices) [Dice E] [Flips E] [Tolls E y.g]
    (e : Z → ℕ × Val) (n : (z : Z) → Val → V z) ora rho A set v, (∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 7680 * 25) →
    (∀ n, E.toll (.inl (pair (num 0) (num n))) = E.toll (.inl (num n))) → Holding (R' := Signed) e n ora → Reads rho A set v →
    Answers (G := G) E y c (2 ^ 16) e n (ansOf (fun y => call (R := Two Signed V) (.inl (.inl y))) ora rho A set) a v

/-! ## The joins -/
/-- The programs are fast and follow the reductions. -/
def Programs (c : ℕ → ℕ → ℕ) : Prop := ∀ G D x pre S, Counted.Given G D x pre → ∃ F : Counted.Family, ∀ y (A : Counted.Adversary G Win),
  let E := Counted.library G D S y; Counted.Brief x A → Counted.Costed x y E c F A ∧ Counted.Follows x y E c F A pre S
/-- The bounds follow from the laws. -/
def Bounded : Prop := ∀ (G : Setup) (x : Caps) (y : Prices) E c F (A : Counted.Adversary G Win) pre S, pre.length ≤ 257 → Counted.Brief x A →
  Counted.Follows x y E c F A pre S → Counted.Bounds x y E c F A
end MoulinMajority.Adaptive.Code
