import Cost.Proof.Sound
import Cost.Proof.Wire
import Rime.Counted.Proof.Flat
import Rime.Counted.Proof.Library.Circuit.Form
import Rime.Counted.Proof.Library.Tables.Plan
open Cost Cost.Circuit Rime.Bound Rime.Counted.Library.Tables Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
namespace Rime.Counted
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger typedOf lift)
open Cost.Data (code)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple)
open Rime.Counted.Library.Tables (Tab Since)
open scoped ENNReal
variable (x : Caps)

def Flags (o : Option Bytes) (w : Val) : Prop := match o with | some y => w = num (2 * (Data.code y).nat + 1) | none => w.nat % 2 = 0
def shownAt (n : ℕ) : Cost.Rep (List (ℕ × Key)) := fun l w => Library.Tables.Tab 258 257 n w ∧
  ∀ y : Key, w.snd.get (Data.code y).path = (l.find? (·.2 = y)).elim (num 0) fun p => num (p.1 + 1)
def imageBytes (z : Dig × List (Vec 6 Fq) × Dig × List Wide) : Bytes :=
  Whole.packPt (.image z.1 x.dl 0 : Point x.G) (z.2.2.1, fun n => Wide.xor (z.2.2.2.getD n 0) ((z.2.1.map Wide.of).getD n 0))
variable {x} in
def dataAt (n : ℕ) : Cost.Rep (Keygen.Data x.G) := fun d w => ∃ t, w = tuple [Data.code (d.rho₀, d.sid₀, d.A₀), Data.code d.pid, Data.code d.toss, t,
  Data.code d.image, Data.code d.si, Data.code (d.image.map (imageBytes x))] ∧ shownAt n d.shown t ∧ d.Fits x.dl
def cmBits : ℕ := 8 * (64 + 192 * bits 1 * x.ρ.K) + 2
def cellsAt (n : ℕ) : Cost.Rep (Share.Above x.ρ x.W) := fun s w => w.fst = Data.code (s.group.map (·.gid)) ∧ Library.Tables.Tab 400 (cmBits x) n w.snd ∧
  (∀ g i d, s.cells ((g, i), d) ≠ none → s.group.map (·.gid) = some g) ∧ ∀ g ∈ s.group, ∀ (i : Fin x.ρ.n) (d : Seed),
    Flags ((s.cells ((g.gid, i), d)).map (Whole.packMasked (W := x.W) (.commit g.gid i d))) (w.snd.snd.get (Data.code (i, d)).path)
def setAt (n : ℕ) : Cost.Rep Core.Cover := fun f w => Library.Tables.Tab (2 ^ 13) 2050 n w ∧ ∀ y, (f y ≠ none → y.length = 832) ∧
  Flags (if x.C.sort y = .f y then (f y).map B.bytes else none) (w.snd.get (Data.code y).path)

def Each (gauss : Bool) (s : ℕ) (claim : Reduction → (E : Library) → Fees → ℝ≥0∞ → (N u : ℕ) → Prop) : Prop :=
  ∃ M : Reduction, M.size ≤ s ∧ ∀ (E : Library) (φ : Fees) [Lends E x φ] (δ : ℝ≥0∞), (gauss → Gauss E x δ φ) → ∀ N u, N < 2 ^ 290 → claim M E φ δ N u
structure Uses where (key sign verify calls : ℕ := 0)
def Uses.at (n : Uses) (κ : Dues) (φ : Fees) : ℕ := n.key * κ.key + n.sign * κ.sign + n.verify * κ.verify + n.calls * (x.b * hashFee φ x.lam)
def seeds : Cost.Rep (Keys x.ρ x.W) := fun vk w => ∃ xi : Fin x.ρ.n → Option Key, vk = (fun j => (xi j).map Shake.Stock.pad) ∧ w = Data.code xi
def MarkerCert (s : ℕ) (p e : Price) (n : Uses) (q : ℕ) : Prop := Each x false s fun M E φ δ N u => ∀ κ [Scheme E x κ], x.B + 2 ^ 14 ≤ φ.β → ∃ S,
  CertTo E δ M Sum.isLeft N (marker x.C x.S) (topPort x (p.at φ + n.at x κ φ + q * (φ.β / 8) ^ 2)) (Library.Programs.atop E (midPort x φ)) S exact (sized (φ.β - 2 ^ 14)) exact (sized φ.β)
    16 (fun _ => e.at φ + n.at x κ φ + q * (φ.β / 8) ^ 2 + u) fun _ => u
def midMark : (Hash ⊕ Move x.ρ x.W) ⊕ Shake.Want x.ρ.n → Bool | .inl (.inl _) => true | _ => false
def signing (φ : Fees) (n : ℕ) : Fees := { φ with op := φ.op + n }
def RelabelCert (s : ℕ) (p : Rates) (e : Price) (n n₀ : Uses) : Prop := Each x false s fun M E φ δ _ u => ∀ κ [Scheme E x κ],
  ∃ S : Ghost x → ℕ → Cost.Rep _, (∀ θ, Cert E δ M (midMark x) (relabel x.C x.S) (midPort x (signing (p.at φ) (n.at x κ φ))) (Library.Programs.atop E (fullPort θ φ))
      (S θ) never (sized φ.β) never (sized φ.β) 0 (fun _ => u + 16) fun _ => u) ∧ (∀ θ k s t, S θ k s t → s.2.getD 1 = θ.τ) ∧
    ∀ vk w, seeds x vk w → Sim δ (Library.Programs.atop E (fullPort ⟨1, vk⟩ φ)) (fun y (z : Val × ℕ) g => exact y.1 z.1.fst ∧
      S ⟨y.2.2.getD 1, vk⟩ 0 y.2 z.1.snd ∧ z.2 + g ≤ e.at φ + n₀.at x κ φ) ((relabel x.C x.S).first vk) (run E M.first w)
def SendCert (s : ℕ) (p e : Price) : Prop := Each x false s fun M E φ δ N u => ∃ S, ∀ θ r,
  CertTo E δ M Sum.isLeft N (send x) (movePort θ { φ with req := p.at φ } _) (Library.Programs.atop E (callPort θ φ)) S r (sized φ.β) r (forgery φ)
    16 (fun _ => e.at φ + u) fun _ => u
def UpperCert (s : ℕ) (p e : Price) : Prop := ∀ r < x.W.qG, Each x false s fun M E φ δ N u => ∃ S : Ghost x → ℕ → ℕ → Cost.Rep _,
  (∀ θ, CertTo E δ M Rime.Call.isOra N (upper (G := x.G) x.U x.dl x.T r) (callPort θ { φ with req := p.at φ }) (Library.Programs.atop E (opPort θ φ)) (S θ)
    never (forgery φ) never (maybe (strings φ)) 0 (fun _ => e.at φ + u) fun _ => u) ∧
  ∀ θ w, Sim δ (Library.Programs.atop E (opPort θ φ)) (fun y (z : Val × ℕ) g => seeds x y.1 z.1.fst ∧ (∀ τ, S ⟨τ, y.1⟩ 0 0 y.2 z.1.snd) ∧ z.2 + g ≤ e.at φ)
    ((upper (G := x.G) x.U x.dl x.T r).first ()) (run E M.first w)
def pairPort (φ : Fees) : Port (Pairing x.k.kem (Fin x.W.qRun)) (Pairing.Reply x.k.kem) := port
  (fun | .key m, w => w = Data.code (1, m) | .enc m, w => w = Data.code (2, m) | .dec m c, w => w = Data.code (α := ℕ × _ × B 1568) (3, m, c))
  (fun | .key _ => exact (α := B 1568) | .enc _ => exact (α := Option (B 1568 × Key)) | .dec .. => exact (α := Option Key))
  (fun _ => false) fun _ => φ.op
def seedPort (φ : Fees) : Port (Fin x.W.qRun) fun _ => Dig := ⟨fun m u => u = .inl (Data.code m), fun _ => exact, fun _ => φ.cell⟩
def hiddenPort (φ : Fees) : Port (HiddenKey x.G × Use) fun c => c.2.Ans :=
  port (fun c w => w = Data.code (1, c) ∧ UseFits c.2) (fun _ => exact) (fun _ => false) fun c => blocks c.2 * φ.op
def keyPort (φ : Fees) : Port (HiddenKey x.G × Use) fun c => c.2.Ans :=
  ⟨fun c u => u = .inl (Data.code c) ∧ UseFits c.2, fun _ => exact, fun c => blocks c.2 * φ.cell⟩
def gamePort {Q : Type} (R : Q → Type) [Cost.Data Q] [∀ z, Cost.Data (R z)] (b : ℕ) (φ : Fees) : Port Q R :=
  ⟨fun z u => u = .inl (Data.code z) ∧ (Data.code z).size ≤ b, fun _ => exact, fun _ => φ.req⟩
def KemCert (s : ℕ) (p : Rates) (e : Price) : Prop := Each x false s fun M E φ δ N u => ∃ S, ∀ θ,
  CertTo E δ M Keygen.Op.isOra N (toKem x.T (Model.claim x.weak) x.U x.dl) (opPort θ (p.at φ)) (asking (pairPort x φ) (lowPort θ φ)) S
    any (maybe (strings φ)) any (sized 2) (e.at φ) (fun _ => e.at φ + u) fun _ => u
def PairCert (s : ℕ) (p : Price) : Prop := ∀ j < x.ρ.n ^ 2, ∀ m, Each x false s fun M E φ δ N u => ∃ S,
  CertTo E δ M (fun _ => false) N (toPair' x j m) (pairPort x { φ with op := p.at φ }) (asking (gamePort Decaps (2 ^ 14) φ) (seedPort x φ)) S
    any (sized 2) exact (sized 2) 16 (fun _ => u + 16) fun _ => u
def PrfCert (s : ℕ) (p : Rates) (e : Price) : Prop := Each x false s fun M E φ δ N u => ∃ S,
  let C (θ S) (i : Cost.Rep Unit) := CertTo E δ M Keygen.Op.isOra N (toPrf x.T (Model.claim x.weak) x.U x.dl) (opPort θ (p.at φ))
    (asking (hiddenPort x φ) (lowPort θ φ)) S i (maybe (strings φ)) i (sized 2) (e.at φ) (fun _ => e.at φ + u) fun _ => u
  (∀ θ, C θ S any) ∧ (∀ j c s t, j ≤ N → S j c s t → dataAt j s.data t.fst) ∧
    ∀ θ a, C θ (fun j c s t => S j c s t ∧ Since 258 a t.fst.snd.snd.snd.fst) never
def RandCert (s : ℕ) (p e : Price) : Prop := ∀ i, Each x false s fun M E φ δ _ u => ∃ S,
  Cert E δ M (fun _ => false) (toKey x.W₀.prf i) (hiddenPort x { φ with op := p.at φ }) (asking (gamePort Use.Ans (2 ^ 10) φ) (keyPort x φ)) S
    any (sized 2) any (sized 2) (e.at φ) (fun _ => u + 16) fun _ => u
def dealtIn : Cost.Rep (Dealt.Input x.G) := fun i w => w = Data.code (i.1, i.2.1)
def BottomCert (s : ℕ) (p : Rates) (e : Price) : Prop := Each x false s fun M E φ δ N u => 8 ≤ φ.β → ∃ S,
  let C (θ S) (i : Cost.Rep Unit) (i' : Cost.Rep (Dealt.Input x.G)) := CertTo E δ M Keygen.Op.isOra N (bottom x.T x.U x.dl) (opPort θ (p.at φ))
    (asking (dealtPort θ φ) (lowPort θ φ)) S i (maybe (strings φ)) i' (strings φ) (e.at φ) (fun _ => u + 64) fun _ => u
  (∀ θ, C θ S any (dealtIn x)) ∧ (∀ j c s t, j ≤ N → S j c s t → dataAt j s.1.data t.fst) ∧
    ∀ θ a, C θ (fun j c s t => S j c s t ∧ Since 258 a t.fst.snd.snd.snd.fst) never never
def SumsCert (s : ℕ) (p : Rates) (e : Price) : Prop := Each x true s fun M E φ δ N u => ∃ S,
  let C (θ S) (i : Cost.Rep (Dealt.Input x.G)) (i' : Cost.Rep (Key × Mat)) := CertTo E δ M Dealt.Call.isOra N (Share.toSums (W := x.W) x.U)
    (dealtPort θ (p.at φ)) (asking (sumsPort x φ) (sidePort θ φ)) S i (strings φ) i' (claimed φ) (e.at φ)
    (fun _ => e.at φ + u) fun _ => u
  (∀ θ, C θ S (dealtIn x) exact) ∧ (∀ j c s t, j ≤ N → S j c s t → cellsAt x j s t.fst) ∧
    ∀ θ a, C θ (fun j c s t => S j c s t ∧ Since 400 a t.fst.snd) never never
def IdealCert (s : ℕ) (p : Rates) (e : Price) : Prop := Each x true s fun M E φ δ N u => ∃ S,
  CertTo E δ M Sums.Call.isOra N (Core.Many.toIdeal (W := x.W) x.U) (sumsPort x (p.at φ)) (Library.Programs.atop E (corePort x φ)) S exact
    (claimed φ) exact (claimed φ) (e.at φ) (fun _ => u + 16) fun _ => u
def attempts : ℕ := x.W.qS * x.ρ.K * (x.tries + 1)
def KeyCert (s : ℕ) (p : Rates) (e t : Price) : Prop := Each x true s fun M E φ δ N u => ∃ S,
  let C (S) (i : Cost.Rep (Key × Mat)) (i' : Cost.Rep (Mat × Vec 6 Fq)) := CertTo E δ M Core.Call.isOra N (Core.toKey (frame x) (.claim x.weak))
    (corePort x (p.at φ)) (asking nothing (fipsPort φ)) S i (claimed φ) i' (sized 2) (e.at φ + attempts x * t.at φ)
    (fun _ => e.at φ + u) fun _ => u
  C S exact exact ∧ (∀ j c s t, S j c s t → s.g = none ∧ setAt x (8 * (x.W.qS * x.ρ.K)) s.set t.fst) ∧
    ∀ a, C (fun j c s t => S j c s t ∧ Since (2 ^ 13) a t.fst) never never
def SisCert (s : ℕ) (p : Rates) (e t : Price) : Prop := Each x true s fun M E φ δ N u => ∃ S,
  let C (S) (i : Cost.Rep (Key × Mat)) (i' : Cost.Rep (Mat × Vec 6 Fq)) := CertTo E δ M Core.Call.isOra N (Core.toSis (frame x))
    (corePort x (p.at φ)) (Library.Programs.atop E (fipsPort φ)) S i (claimed φ) i' (sized (2 ^ 17)) (e.at φ + attempts x * t.at φ)
    (fun _ => e.at φ + u) fun _ => u
  C S exact exact ∧ (∀ j c s t, S j c s t → s.g = none ∧ setAt x (2 * (x.W.qS * x.ρ.K)) s.set t.fst) ∧
    ∀ a, C (fun j c s t => S j c s t ∧ Since (2 ^ 13) a t.fst) never never

def eufWay : (z : Ora x.T ⊕ Cell x.G) → Own x (Keygen.Below x.T z)
  | .inl (.a _) => pure (0 : Mat) | .inl z => (x.C.reading · z) <$> readStr x (.long (Data.code (0, z))) | .inr c => cellWay x c
def noMid : (z : (Hash ⊕ Move x.ρ x.W) ⊕ Shake.Want x.ρ.n) → Shake.Mid x.ρ x.W Bytes x.L z
  | .inl z => noMove x (Rp := Ans x.L) (fun | .inl _ => 0 | .inr _ => 0) z | .inr _ => none
abbrev eufL (use : Bool) (j : HonestParty x.G) := limited (split (forger x.C x.S use j) (Piece.law x.L) (eufWay x)) (midMark x) (2 * x.N) (noMid x)
def signsPort (φ : Fees) : Port (Hash ⊕ Signed × Key) (Signs x.L Bytes) where
  call z u := u = .inl (Data.code z) ∧ (Data.code z).size ≤ most x φ + 8 ∧ ∀ m, z = .inr m → m.1.1.length + m.1.2.length ≤ 128
  reply | .inl _ => exact (α := Ans x.L _) | .inr _ => sized (α := Option Bytes) (2 ^ 23)
  fee | .inl z => hashFee φ (Data.code z).size | .inr _ => φ.req
def EufCert (s : ℕ) (p : Rates) (e : Price) (n n₀ : Uses) : Prop := ∀ use j, Each x false s fun M E φ δ N u => ∀ κ [Scheme E x κ],
  (∀ k, E.toll (.inr (3, pair (num 0) k)) ≤ φ.call + φ.bit * k.size) →
  (∀ k n, n < 2 ^ 32 → E.toll (.inr (1, pair k (num (8 * n)))) ≤ (n / 136 + 2) * φ.cell + φ.bit * k.size) →
  ∃ S, CertTo E δ M (midMark x) N (split (forger x.C x.S use j) (Piece.law x.L) (eufWay x)) (midPort x (signing (p.at φ) (n.at x κ φ)))
    (Chain.onto E (signsPort x φ) 64 (pieceAt (x := x) ⟨1, fun _ => none⟩) (pieceOf x.L)) S exact (sized φ.β) exact (sized (2 * φ.β)) (e.at φ + n₀.at x κ φ)
    (fun _ => e.at φ + u) fun _ => u

section
variable (D : Player (Shake.full x.C) (Output x.ρ x.W)) (r : ℕ)
def above := (upper (G := x.G) x.U x.dl x.T r).run (typedOf (w := wire x.suite) D)
def heldKem (j : ℕ) (m : Fin x.W.qRun) := (toPair x.k.kem (x.ρ.n ^ 2) j m).run ((toKem x.T (Model.claim x.weak) x.U x.dl).run (above x D r))
def heldPrf (i : HiddenKey x.G) := (toKey x.W₀.prf i).run ((toPrf x.T (Model.claim x.weak) x.U x.dl).run (above x D r))
def heldBox := (Core.Many.toIdeal (W := x.W) x.U).run ((Share.toSums (W := x.W) x.U).run ((bottom x.T x.U x.dl).run (above x D r)))
def heldKey := (Core.toKey (frame x) (.claim x.weak)).run (heldBox x D r)
def heldSis := (Core.toSis (frame x)).run (heldBox x D r)
end
def latRho {σ : Type} (r : ℕ) (s : (latChain x r).σ × σ) : Option Key := some s.1.1.1.2.2.1.rho₀
def Laws : Prop := x.ρ ∈ Rime.rows → Bound.Fit (G := x.G) x.U x.dl → ∀ D, Sends Sum.isLeft D x.N → ∀ r, let e : ℝ≥0∞ := 1 / 2 ^ 1100
  (∀ j m i, Close (2 ^ 23) e (heldKem x D r j m i) ((flat' x (kemChain x r j m) (fun _ => pure 0) (fat x _ fun _ => none)).run D i)) ∧
  (∀ j i, Close (2 ^ 23) e (heldPrf x D r j i) ((flat' x (prfChain x r j) (fun _ => pure 0) (fat x _ fun _ => none)).run D i)) ∧
  (∀ i, Close (2 ^ 23) e (heldKey x D r i) ((flat' x (keyChain x r) (fun i => patch i.1) (fat x _ (latRho x r))).run D i)) ∧
  ∀ i, Close (2 ^ 23) e (heldSis x D r i) ((flat' x (sisChain x r) (fun i => patch i.1) (fat x _ (latRho x r))).run D i)

def EufLaw : Prop := x.ρ ∈ Rime.rows → ∀ use j D, Sends (midMark x) D (2 * x.N) → ∀ v,
  Quantum.Same ((forger x.C x.S use j).run D v) ((eufL x use j).run D v)

open Cost.Circuit (nought marked)
open Cost.Circuit.Shape (node)
def dataForm : Shape := node nought (node nought (node nought (node (node nought (marked (.bits 257))) nought)))
def cellsForm : Shape := node nought (node nought (marked (.bits (cmBits x))))
def setForm : Shape := node nought (marked (.bits 2050))
def latForm : Shape := node dataForm (node (cellsForm x) (node setForm nought))
def LatView (d : Keygen.Data x.G) (s : Share.Above x.ρ x.W) (b : Core.State) (P : Wide.Patch) (v : Val) : Prop :=
  ∃ i j l t₁ t₂ t₃, dataAt i d t₁ ∧ cellsAt x j s t₂ ∧ b.g = none ∧ setAt x l b.set t₃ ∧ v = tuple [t₁, t₂, t₃, Data.code P]
section
variable {I' Q' α' : Type} [Cost.Data Q'] {R' : Q' → Type} [∀ z, Cost.Data (R' z)]
def Answers (E : Library) (y : Prices) (i : ℕ) (c : ℕ → ℕ) (θ : Ghost x) (ans : (z : Hash) → Low x R' (Ans x.L z)) (a : Code)
    (φ : Shape) (v : Val) : Prop :=
  (∀ z : Hash, Sim 0 (Port.low E R' (2 ^ 23) (pieceAt θ) (pieceOf x.L)) (fun r (w : Val × ℕ) g => sized (2 ^ 23) r w.1 ∧
    w.2 + (Data.code (Sum.inl z : Call x)).size + g ≤ steps y c (kind x (.inl z)) (Data.code (Sum.inl z : Call x)).size)
    (ans (moved θ z)) (run E a (pair (Data.code (Sum.inl z : Call x)) v))) ∧
  ∀ j < 2, ∀ a' g w, ∃ u ∈ Circuit.lay (lends x i) a' g a (node (site j w) (φ.fill v)), ∀ d, u.pre + (u.back d).1 ≤ units c a' g j w (perms x j d)
def AnsCert (i s : ℕ) (c : ℕ → ℕ) (X : Chain x I' R' α') [Merges x X.V] (lay : I' → PMF Wide.Patch) (at₀ : X.σ → Option Key)
    (view : X.σ × Wide.Patch → Val → Prop) (φ : Shape) : Prop := x.ρ ∈ Rime.rows → Bound.Fit (G := x.G) x.U x.dl → x.W.qRun < 2 ^ 256 →
  ∃ thin a, a.size ≤ s ∧ Cost.Plain (fun _ => i = 4) a (c 3) ∧
    (∀ D z, Quantum.Same ((flat' x X lay (fat x X at₀)).run D z) ((flat' x X lay thin).run D z)) ∧
    (∀ t z, ¬ Shake.long z → Law.Calls (Sum.elim (fun _ => false) turns) (thin t z) 0) ∧ ∀ D y θ t v, view t v → Answers x (library x D y i) y i c θ (thin t) a φ v
end
def KemAns (s : ℕ) (c : ℕ → ℕ) : Prop := ∀ r j m, AnsCert x 1 s c (kemChain x r j m) (fun _ => pure 0) (fun _ => none) (fun _ _ => True) nought
def PrfAns (s : ℕ) (c : ℕ → ℕ) : Prop := ∀ r j, AnsCert x 2 s c (prfChain x r j) (fun _ => pure 0) (fun _ => none)
  (fun t v => ∃ n, dataAt n t.1.1.2.2.data v) dataForm
def KeyAns (s : ℕ) (c : ℕ → ℕ) : Prop := ∀ r, AnsCert x 3 s c (keyChain x r) (fun i => patch i.1) (latRho x r)
  (fun t => LatView x t.1.1.1.1.2.2.1.data t.1.1.1.2.2 t.1.2.2 t.2) (latForm x)
def SisAns (s : ℕ) (c : ℕ → ℕ) : Prop := ∀ r, AnsCert x 4 s c (sisChain x r) (fun i => patch i.1) (latRho x r)
  (fun t => LatView x t.1.1.1.1.2.2.1.data t.1.1.1.2.2 t.1.2.2 t.2) (latForm x)

structure Hyps (D : Val → PMF ℤ) : Prop where
  (row : x.ρ ∈ Rime.rows) (ok : x.S.Ok x.b) (short : Short x) (fit : Bound.Fit (G := x.G) x.U x.dl) (floor : 1 / 2 ^ 1000 ≤ x.ε)
  (samples : Samples x D) (caps : x.W.qG + x.W.qRun + x.W.qOff + x.W.qC + x.W.qS + x.N + x.B + x.b + x.lam + x.tries + x.q < 2 ^ 256)
def blank : Shake.Output x.ρ x.W Bytes := ⟨⟨0, ⟨0, 0, fun _ => (0, [], none), 0⟩, fun _ => (([], 0), [])⟩, [], [], []⟩
def countedSteps (y : Prices) (Λ : ℕ) (c : ℕ → ℕ) : ℕ := ownSteps x y c + x.q * (c 54 + c 55 * y.g) + Λ * (c 56 + c 57 * (y.g / 1088 + 1))
section
variable (D : Val → PMF ℤ) (i : ℕ) (c : ℕ → ℕ) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [Cost.Data I'] [Cost.Data Q'] [∀ z, Cost.Data (R' z)]
  [Cost.Data α'] [Nonempty α'] (below : Q' → Bool) (held : Adversary x → I' → Prog Q' R' α') (e : ℕ → ℝ≥0∞)
def Solved : Prop :=
  (∃ M, ∀ y A, Brief x A → Fast x D y i c Sum.isLeft (ownSteps x y c) A M I' R' α' below ∧ ∀ z : I', (Data.code z).size ≤ 2 ^ 18 →
    Close (2 ^ 23) (e (ownSteps x y c)) (held A z) ((layer x D y i Sum.isLeft M I' R' α').run A z)) ∧
  ∃ M, ∀ y A Λ, Brief x A → (∀ vk, Writes Sum.isLeft (A vk) Λ) →
    Fast x D y i c (fun _ => false) (countedSteps x y Λ c) A M I' R' α' below ∧ ∀ z : I', (Data.code z).size ≤ 2 ^ 18 →
      Close (2 ^ 23) (e (countedSteps x y Λ c)) (held (fun vk => Shared.Games.Roster.Core.cut Sum.isLeft (blank x) (A vk) x.q) z)
        ((layer x D y i (fun _ => false) M I' R' α').run A z)
end
def Parts (c : Row → ℕ → ℕ → ℕ) : Prop := ∀ (x : Caps) D, Hyps x D → let L (A : Adversary x) := (lift x.C x.S).run A
  (∀ use (j : HonestParty x.G), Solved x D 0 (c x.ρ 0) (B 2592) (Signs x.L Bytes) (Option (Signed × Bytes)) Sum.isLeft
    (fun A => (forger x.C x.S use j).run ((marker x.C x.S).run A)) fun _ => 0) ∧ ∀ r < x.W.qG,
  (∀ j < x.ρ.n ^ 2, ∀ m, Solved x D 1 (c x.ρ 1) (B 1568 × B 1568 × Key) Decaps Bool (fun _ => false) (fun A => heldKem x (L A) r j m)
    fun _ => 1 / 2 ^ 1001) ∧
  (∀ j, Solved x D 2 (c x.ρ 2) Unit Use.Ans Bool (fun _ => false) (fun A => heldPrf x (L A) r j) fun _ => 1 / 2 ^ 1001) ∧
  Solved x D 3 (c x.ρ 3) (Mat × Vec 6 Fq) Nothing Bool (fun _ => false) (fun A => heldKey x (L A) r) (fun T => 2 * x.ε * T) ∧
  Solved x D 4 (c x.ρ 4) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution (fun _ => true) (fun A => heldSis x (L A) r) fun T => 2 * x.ε * T
end Rime.Counted
