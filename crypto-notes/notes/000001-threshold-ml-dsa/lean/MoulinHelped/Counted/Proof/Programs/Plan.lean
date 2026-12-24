import Cost.Proof.Join
import Moulin.Counted.Limit
import MoulinHelped.Counted.Proof.Programs.Port
open Cost MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.ManyKeys
noncomputable section
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)
open Moulin.Proof.Box (Ora Output X)
variable {G : Setup} {I Q α I' Q' α' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

@[reducible] def split (L : Layer I R α I' R' α') (ν : (z : Z') → PMF (V' z)) (route : (z : L.Z) → Prog Z' V' (L.V z)) :
    Layer I R α I' R' α' :=
  let g : (x : Q' ⊕ L.Z) → Prog (Q' ⊕ Z') (Two R' V') (Two R' L.V x) :=
    fun | .inl x => call (R := Two R' V') (Sum.inl x) | .inr z => (route z).via fun y => call (R := Two R' V') (Sum.inr y)
  ⟨L.σ, Z', V', ν, fun i => (L.first i).via g, fun x s => (L.host x s).via g, fun a s => (L.last a s).via g⟩
def asking (U : Port Q R) (W : Port Z V) : Port (Q ⊕ Z) (Two R V) where
  call | .inl x, u => ∃ v, u = .inl (pair (num 0) v) ∧ U.call x (.inl v) | .inr z, u => ∃ v, u = .inl (pair (num 1) v) ∧ W.call z (.inl v)
  reply | .inl x => U.reply x | .inr z => W.reply z
  fee | .inl x => U.fee x | .inr z => W.fee z
abbrev atop (E : Library) (U : Port Q R) : Port (Q ⊕ Empty) (Two R Nothing) := ontoPort E U 64 Empty.elim fun e => e.elim
def oraPort (β f : ℕ) : Port Ora Ora.Ans := ⟨fun z u => u = .inl (code z) ∧ (code z).size ≤ big β, oraReply, fun _ => f⟩
def marks (b : Bool) : (x : Q' ⊕ Z) → Prog (Q' ⊕ Bool × Z) (Two R' fun z => V z.2) (Two R' V x)
  | .inl x => call (R := Two R' fun z : Bool × Z => V z.2) (Sum.inl x) | .inr z => call (R := Two R' fun z : Bool × Z => V z.2) (Sum.inr (b, z))
@[reducible] def marked (L : Layer I R α I' R' α') (m : Q → Bool) : Layer I R α I' R' α' :=
  ⟨L.σ, Bool × L.Z, fun z => L.V z.2, fun z => L.ν z.2, fun i => (L.first i).via (marks true),
    fun x s => (L.host x s).via (marks (m x)), fun a s => (L.last a s).via (marks true)⟩
def side (W : Port (Bool × Z) fun z => V z.2) (b : Bool) : Port Z V := ⟨fun z => W.call (b, z), fun z => W.reply (b, z), fun z => W.fee (b, z)⟩
theorem Sim.marks {γ β : Type} {δ} {U : Port Q R} {W : Port (Bool × Z) fun z => V z.2} {b} {P : β → γ → ℕ → Prop} {p m}
    (h : Sim δ (asking U (side W b)) P p m) : Sim δ (asking U W) P (p.via (Programs.marks b)) m := by
  induction h with
  | ret h => exact .ret h
  | @ask _ x _ _ _ hc _ ih => cases x <;> exact .ask hc ih
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
def heads : _root_.Cost.Rep Stream := fun s w => w.size ≤ 2 ^ 12 ∧ ∀ j < 3, w.get (num j).path = code (s.read (64 * j) 64)
def headReply : (x : Fun) → _root_.Cost.Rep x.Ans | .hash _ => sized (α := Dig) 520 | .g .. => heads | .prf .. => heads
def funPort (β f f' : ℕ) : Port (Bool × Fun) fun z => z.2.Ans :=
  ⟨fun z u => u = .inl (code z) ∧ (code z.2).size ≤ if z.1 then 2 ^ 15 else big β + 2 ^ 13,
    fun z => if z.1 then funReply z.2 else headReply z.2, fun z => if z.1 then f else f'⟩
abbrev Block := Fin 64 → Fin 256
inductive OraPiece | h (y : Bytes) | a (rho : Shared.Gauss.Key) | tie (rid : Dig) (ω : Omega) (l : Fin 21) (j : Fin 20)
abbrev OraPiece.Ans : OraPiece → Type | h _ => Out | a _ => Mat | tie .. => Block
def OraPiece.law : (z : OraPiece) → PMF z.Ans | h _ => unif _ | a _ => unif _ | tie .. => unif _
def oraRoute : (z : Ora) → Prog OraPiece OraPiece.Ans z.Ans
  | .h y => call (OraPiece.h y) | .a rho => call (OraPiece.a rho)
  | .tie rid ω => (fun v l i => v l ⟨i / 64, by omega⟩ (.ofNat 64 i)) <$> each 21 fun l => each 20 fun j => call (OraPiece.tie rid ω l j)
def whole (z : Z) : Prog (Z × Fin (2 ^ 19)) (fun _ => Block) Stream :=
  (fun v i => v ⟨i / 64, by omega⟩ (.ofNat 64 i)) <$> each (2 ^ 19) fun j => call (z, j)

def headOf (z : Z) : Prog (Z × Fin (2 ^ 19)) (fun _ => Block) Stream :=
  (fun v i => if h : i.val < 192 then v ⟨i / 64, by omega⟩ (.ofNat 64 i) else 0) <$> each 3 fun j => call (z, ⟨j, by omega⟩)

def masked : (x : Move G) → GameState G → x.Reply → x.Reply
  | .abort c, z, .disclosed keys d => .disclosed (fun j => if ∃ a ∈ z.1.runs[c]?, j ∈ seats a.transcript.task then keys j else 0) d
  | _, _, y => y
def simM (G : Setup) : Layer Unit (Move.Reply (G := G)) Win Unit Call.Reply Box.Output :=
  { simulator G with host := fun x z => (fun r => (masked x z r.1, r.2)) <$> (simulator G).host x z }

structure Price where (a b move «show» sec ora : ℕ)
def Price.at (p : Price) (π : ℕ) (φ : Fees) : ℕ :=
  p.a + p.b * π + p.move * φ.move + p.show * φ.show + p.sec * φ.sec + p.ora * φ.ora
structure Prices4 where (move «show» sec ora : Price)
def Prices4.at (p : Prices4) (π : ℕ) (φ : Fees) : Fees := ⟨p.move.at π φ, p.show.at π φ, p.sec.at π φ, p.ora.at π φ⟩
variable (k : Kit G)
def Each (gauss : Bool) (s : ℕ) (claim : Reduction → (E : Library) → (β π : ℕ) → ENNReal → Fees → (N u : ℕ) → Prop) : Prop :=
  ∃ M : Reduction, M.size ≤ s ∧ ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (δ : ENNReal), (gauss → Gauss E δ π) →
    ∀ φ N u, N < 2 ^ 290 → claim M E β π δ φ N u
def twoShort : Price := ⟨2 ^ 44, 2 ^ 12, 2, 0, 512, 0⟩
def Prices4.vault (p : Prices4) (π : ℕ) (φ : Fees) : Fees := { p.at π φ with move := max (p.move.at π φ) (twoShort.at π φ) }
def VaultCert (ideal : Bool) (s : ℕ) (p : Prices4) : Prop := Each k false s fun M E β π δ φ _ u => ∀ (α : Type) (r : _root_.Cost.Rep α), ∃ S,
  Cert' E δ M Linking.Vault.isOra (vault (G := G) ideal (Party G → Bytes) α) (vaultPort β (p.vault π φ)) (atop E (beneathPort β φ ideal)) S
    hostKeys r hostKeys r 16 (fun _ => u + 16) fun _ => u
def SafeCert (s : ℕ) (n : ℕ) (p : Prices4) : Prop := Each k false s fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M Linking.Sec.isOra N (marked (safe k false) heavy) (secPort β (p.at π φ)) (asking (ringPort φ) (funPort β φ.sec φ.ora)) S
    hostKeys (sized 2) hostKeys (sized 2) (n * (G.n + 1)) (fun _ => u + 16) fun _ => u
def ManyCert (s : ℕ) (n p : Price) : Prop := Each k false s fun M E _ π δ φ N u => ∃ S,
  CertTo' E δ M (fun _ => false) N (toMany k) (ringPort ⟨p.at π φ, 0, 0, 0⟩)
    (atop E (.top (ManyKeys.Ask.Reply (ι := ManyKeys.Hosts k)) (2 ^ 14) fun _ => φ.move)) S hostKeys (sized 2)
    (fun y w => w = code y ∧ ∀ h, (y h).length ≤ 4096) (sized 2) (n.at π φ * (G.n + 1)) (fun _ => u + 16) fun _ => u
def SimCert (s : ℕ) (p : Prices4) (e : Price) : Prop := Each k true s fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M Move.isOra N (simM G) (movePort β (p.at π φ)) (atop E (boxPort β φ)) S any (sized β) any (output β)
    (e.at π φ) (fun _ => e.at π φ + u) fun _ => u
def OneCert (s : ℕ) (p : Prices4) (e : Price) : Prop := ∀ κ < G.maxKeys, Each k true s fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M Call.isOra N (oneKey G.caps κ) (boxPort β (p.at π φ)) (atop E (boxPort β φ)) S any (output β) any (output β)
    (e.at π φ) (fun _ => e.at π φ + u) fun _ => u
def askPort (β : ℕ) (φ : Fees) : Port MoulinMajority.Reduction.Ask MoulinMajority.Reduction.Ask.Reply := port
  (fun x w => match x with
    | .hashCall y => w.fst = num 0 ∧ sized (big β) y w.snd | .publish c rho => w = code (1, c, rho) | .use y => w.fst = num 2 ∧ useCall β y w.snd)
  (fun | .hashCall _ => sized 2050 | .publish .. => maybe vecQ | .use y => maybe (useValue y)) Ask.isOra
  fun x => if x.isOra then φ.ora else φ.move
def claimed (β : ℕ) : _root_.Cost.Rep Moulin.Proof.Chain.Claim := _root_.Cost.both (maybe (_root_.Cost.both (sized β) (sized β))) (many (pairs β) 1)
def CoreOfCert (s : ℕ) (p : Prices4) (e : Price) : Prop := Each k true s fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M Call.isOra N (keyFree G.caps) (boxPort β (p.at π φ)) (asking (askPort β φ) (oraPort β φ.ora)) S any (output β)
    (fun A w => w = code A) (claimed β) (e.at π φ) (fun _ => e.at π φ + u) (fun _ => u) ∧
  ∀ j c x t, S j c x t → t.fst = code (rhoOf x.2.1, x.1)
def written (j : ℕ) : _root_.Cost.Rep Moulin.Proof.Chain.Cover := fun f w => w.size ≤ 2 ^ 19 * j + 1 ∧ (∀ y, w.get (code y).path = (f y).elim (num 0) code) ∧
  ∀ y : Val, ∃ n, w.get y.path = num n ∧ n.size ≤ 2049
def hAt (y : Bytes) : ℕ × Val := (1, pair (pair (num 0) (code y)) (num 2048))
def outOf (w : Val) : Out := fun i => .ofNat 256 (w.nat / 256 ^ i.val)
def nothing : Port Empty Nothing := ⟨fun e => e.elim, fun e => e.elim, fun e => e.elim⟩
end MoulinHelped.Counted.Programs
