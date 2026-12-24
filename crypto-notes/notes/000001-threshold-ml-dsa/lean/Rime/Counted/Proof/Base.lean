import Cost.Proof.BoxDraw
import Quantum.Proof.BuiltOwn
import Rime.Counted.Claim
import Rime.Counted.Proof.Library.Programs.AlgTab
open Cost Rime.Masked Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
namespace Rime.Counted
open Classical Finset Common Cost.Val Rime Rime.Keygen
open Common (Bytes Mat Vec Fq Out Pair Prog unif gauss sample)
open Rime.Model (Keys)
open Cost.Data (code)
abbrev Caps.T (x : Caps) := Model.signer x.ρ x.W

structure Fees where (β ψ μ γ call big cell bit long op req : ℕ)
structure Price where (a β ψ μ γ call big cell bit long op req : ℕ := 0)
def Price.at (p : Price) (φ : Fees) : ℕ := p.a + p.β * φ.β + p.ψ * φ.ψ + p.μ * φ.μ + p.γ * φ.γ + p.call * φ.call + p.big * φ.big +
  p.cell * φ.cell + p.bit * φ.bit + p.long * φ.long + p.op * φ.op + p.req * φ.req
structure Rates where (op req call big : Price := {}) (bit₀ bit₁ : ℕ := 0)
def Rates.at (r : Rates) (φ : Fees) : Fees := { φ with
  op := r.op.at φ, req := r.req.at φ, call := r.call.at φ, big := r.big.at φ
  bit := r.bit₀ + r.bit₁ * φ.bit, long := r.bit₀ * φ.β + r.bit₁ * φ.long }

class Lends (E : Library) (x : outParam Caps) (φ : outParam Fees) : Prop extends Dice E, Flips E where
  row : x.ρ ∈ Rime.rows
  fit : Bound.Fit (G := x.G) x.U x.dl
  caps : x.W.qG + x.W.qRun + x.W.qOff + x.W.qC + x.W.qS + x.N + x.B + x.b + x.lam + x.tries + x.q < 2 ^ 256
  long : φ.β * φ.bit ≤ φ.long ∧ φ.β < 2 ^ 257
  xof : ∀ v, E.law 2 v = (unif Wide.Stream).map Data.code ∧ E.fee 2 v ≤ 10752
  str : ∀ v, E.law 3 v = (unif (B x.L)).map Data.code ∧ E.fee 3 v ≤ 8 * x.L
  prf : ∀ (K : Key) (p c : ℕ) (l : Dig), p < 16 → c < 2 ^ 32 → Ev E (Data.code (K, p, c, l)) (x.W₀.prf K p c l) (sized 1090) (.box 12) φ.ψ
  gen : ∀ d, Ev E (Data.code d) (x.k.gen d) (sized (2 ^ 16)) (.box 8) φ.μ
  valid : ∀ e, Ev E (Data.code e) (x.k.valid e) (sized 2) (.box 9) φ.μ
  enc : ∀ e m, Ev E (Data.code (e, m)) (x.k.enc e m) (sized (2 ^ 14)) (.box 10) φ.μ
  dec : ∀ d c, Ev E (Data.code (d, c)) (x.k.dec d c) (sized 258) (.box 11) φ.μ
theorem Lends.rates {E x φ} (h : Lends E x φ) (r : Rates) : Lends E x (r.at φ) :=
  { h with long := ⟨by have := Nat.mul_le_mul_left r.bit₁ h.long.1; simp only [Rates.at]; nlinarith, h.long.2⟩ }
class Gauss (E : Library) (x : outParam Caps) (δ : ENNReal) (φ : outParam Fees) : Prop where
  slack : 1 / 2 ^ 1000 ≤ δ
  near : ∀ (Q : Type) (R : Q → Type) (J : Port Q R) (two : Bool) (h : Fin 5) (u : ℤ), |u| < 2 ^ 40 →
    _root_.Cost.Ex E δ J (Data.code (two, h, u)) (sample (gauss √((h + 1 : ℕ) * if two then (x.ρ.V : ℝ) else 32 * x.ρ.V) (u / (4 * x.ρ.L))))
                  (fun z w => w = Data.code z ∧ |z| < 2 ^ 40) (.draw 4) φ.γ
structure Dues where (key sign verify : ℕ)
class Scheme (E : Library) (x : outParam Caps) (κ : outParam Dues) : Prop where
  ok : x.S.Ok x.b ∧ Short x
  key : E.box 5 = _root_.Cost.boxed x.S.key ∧ ∀ v, E.fee 5 v ≤ v.size + κ.key
  sign : E.box 6 = _root_.Cost.boxed (fun z : _ × _ × _ × _ => x.S.sign z.1 z.2.1 z.2.2.1 z.2.2.2) ∧ ∀ v, E.fee 6 v ≤ v.size + κ.sign
  verify : E.box 7 = _root_.Cost.boxed (fun z : _ × _ × _ × _ => x.S.verify z.1 z.2.1 z.2.2.1 z.2.2.2) ∧ ∀ v, E.fee 7 v ≤ v.size + κ.verify

variable {α β : Type}
def exact [_root_.Cost.Data α] : _root_.Cost.Rep α := fun a w => w = Data.code a
def coded [_root_.Cost.Data α] (P : α → Prop) : _root_.Cost.Rep α := fun a w => w = Data.code a ∧ P a
abbrev cnt [_root_.Cost.Data α] : _root_.Cost.Rep α := sized 301
def Slim (b : ℕ) (e : Pair) : Prop := (∀ i, |e.1 i| < 2 ^ b) ∧ ∀ i, |e.2 i| < 2 ^ b
abbrev pairs (b : ℕ) : _root_.Cost.Rep Pair := coded (Slim b)
abbrev chal : _root_.Cost.Rep Challenge := coded fun c => ∀ k, |c k| ≤ 1
def Fine (p : Pick) : Prop := p.point.length = 832 ∧ p.ctilde.length = 48 ∧ (∀ k, |p.c k| ≤ 1) ∧ #{k | p.c k ≠ 0} ≤ 49

def sets (n m : ℕ) : List {C : Finset (Fin n) // #C = m} := (List.range (2 ^ n)).filterMap fun j =>
  let C := univ.filter fun i : Fin n => j.testBit i; if h : #C = m then some ⟨C, h⟩ else none
instance {n m : ℕ} [_root_.Cost.Data α] : _root_.Cost.Data ({C : Finset (Fin n) // #C = m} → α) := ⟨fun f => Data.code ((sets n m).map f)⟩
variable {ρ : Row} {W₀ : World ρ.n} {k : Kit}
abbrev Gs (W₀ : World ρ.n) (k : Kit) := Model.setting ρ (world W₀ k)
abbrev Ts (W₀ : World ρ.n) (k : Kit) := Model.signer ρ (world W₀ k)
instance : _root_.Cost.Data (Entry (Gs W₀ k)) := ⟨fun | .one e => Data.code (1, e) | .two e => Data.code (2, e) | .three e => Data.code (3, e) | .four e => Data.code (4, e)⟩
instance : _root_.Cost.Data (DrawName (Gs W₀ k)) := ⟨fun
  | .nonce => Data.code (0, ()) | .role => Data.code (1, ()) | .kem => Data.code (2, ()) | .sig => Data.code (3, ()) | .m j e => Data.code (4, j, e)⟩
instance : _root_.Cost.Data (Deal (Gs W₀ k)) := ⟨fun | .coin => Data.code (0, ()) | .root => Data.code (1, ()) | .seed C => Data.code (2, C) | .opening V => Data.code (3, V)⟩
instance : ∀ z : DrawName (Gs W₀ k), _root_.Cost.Data z.Ans := fun z => by cases z <;> infer_instance
instance : ∀ z : Deal (Gs W₀ k), _root_.Cost.Data z.Ans := fun z => by cases z <;> infer_instance
instance : _root_.Cost.Data (Point (Gs W₀ k)) := ⟨fun
  | .identity a => Data.code (0, a) | .description a => Data.code (1, a) | .other a => Data.code (2, a) | .run a b c => Data.code (3, a, b, c)
  | .draw a b c => Data.code (4, a, b, c) | .entry a => Data.code (5, a) | .round a b c d => Data.code (6, a, b, c, d)
  | .view a b c d => Data.code (7, a, b, c, d) | .pair a b c d e => Data.code (8, a, b, c, d, e) | .pad a => Data.code (9, a)
  | .tag a b => Data.code (10, a, b) | .give a => Data.code (11, a) | .group a b c => Data.code (12, a, b, c) | .publicValues a => Data.code (13, a)
  | .mac a b c d => Data.code (14, a, b, c, d) | .box a b => Data.code (15, a, b) | .certify a b c => Data.code (16, a, b, c) | .id a => Data.code (17, a)
  | .piece a b c => Data.code (18, a, b, c) | .pieceKey a b c => Data.code (19, a, b, c) | .dealDraw a b => Data.code (20, a, b)
  | .rootKey a => Data.code (21, a) | .coin a b c => Data.code (22, a, b, c) | .dealDigest a b c d => Data.code (23, a, b, c, d)
  | .rho a b => Data.code (24, a, b) | .pairKey a => Data.code (25, a) | .image a b c => Data.code (26, a, b, c)⟩
instance : ∀ z : Point (Gs W₀ k), _root_.Cost.Data z.Ans := fun z => by cases z <;> infer_instance
instance {W : World ρ.n} : _root_.Cost.Data (Masked.Point ρ W) := ⟨fun
  | .handle a => Data.code (0, a) | .token a b c d => Data.code (1, a, b, c, d) | .nonce a b => Data.code (2, a, b) | .coin a b c => Data.code (3, a, b, c)
  | .mask a b => Data.code (4, a, b) | .commit a b c => Data.code (5, a, b, c) | .session a b S c d => Data.code (6, a, b, S, Encoding.members S.1 c, d)
  | .challenges a b => Data.code (7, a, b)⟩
instance {W : World ρ.n} : ∀ z : Masked.Point ρ W, _root_.Cost.Data z.Ans := fun z => by cases z <;> infer_instance
instance : _root_.Cost.Data (Ora (Ts W₀ k)) := ⟨fun | .h z => Data.code (0, z) | .a r => Data.code (1, r) | .s z => Data.code (α := ℕ × Masked.Point ρ _) (2, z) | .f y => Data.code (3, y)⟩
instance : ∀ z : Ora (Ts W₀ k), _root_.Cost.Data z.Ans
  | .h z => inferInstanceAs (_root_.Cost.Data z.Ans) | .a _ => inferInstanceAs (_root_.Cost.Data Mat)
  | .s z => inferInstanceAs (_root_.Cost.Data (Masked.Point.Ans z)) | .f _ => inferInstanceAs (_root_.Cost.Data Out)
instance : _root_.Cost.Data SeedUse := ⟨fun | .host => Data.code (0, ()) | .run a b => Data.code (1, a, b) | .mac a b c => Data.code (2, a, b, c) | .box a => Data.code (3, a)⟩
instance : ∀ z : SeedUse, _root_.Cost.Data (z.Ans (Gs W₀ k)) := fun z => by cases z <;> infer_instance
instance : _root_.Cost.Data (Cell (Gs W₀ k)) := ⟨fun
  | .seed a b => Data.code (0, a, b) | .draw a b c => Data.code (1, a, b, c) | .deal a b => Data.code (2, a, b) | .kem a => Data.code (3, a)
  | .enc a b => Data.code (4, a, b) | .root a => Data.code (5, a) | .si => Data.code (6, ()) | .coin => Data.code (7, ()) | .rootKey a => Data.code (8, a)
  | .pair a b c d e => Data.code (9, a, b, c, d, e) | .coinDig a => Data.code (10, a) | .rho a b => Data.code (11, a, b) | .give a b => Data.code (12, a, b)
  | .pairKey a b => Data.code (13, a, b) | .dealt a b c d => Data.code (14, a, b, c, d) | .pieceKey a b => Data.code (15, a, b)
  | .own a b => Data.code (16, a, b) | .both a b c => Data.code (17, a, b, c) | .toss a b => Data.code (18, a, b) | .pad a b c => Data.code (19, a, b, c)
  | .image a b => Data.code (20, a, b) | .sigma a => Data.code (21, a) | .key a b => Data.code (22, a, b)⟩
instance : ∀ z : Cell (Gs W₀ k), _root_.Cost.Data z.Ans := fun z => by cases z <;> infer_instance
instance : _root_.Cost.Data (RecoveryData (Gs W₀ k)) := ⟨fun r => Data.code (r.view, r.publicValues, r.certifications)⟩
instance : _root_.Cost.Data (Rime.Reply (Gs W₀ k)) := ⟨fun
  | .one e => Data.code (1, e) | .two e => Data.code (2, e) | .three e l => Data.code (3, e, l) | .four e => Data.code (4, e)⟩
instance : _root_.Cost.Data (Message (Gs W₀ k)) := ⟨fun
  | .one e => Data.code (1, e) | .two e => Data.code (2, e) | .three e l t => Data.code (3, e, l, t) | .four e => Data.code (4, e)
  | .certification v p s => Data.code (5, v, p, s) | .failed a b c => Data.code (6, a, b, c)⟩
instance : _root_.Cost.Data (Model.Message ρ (world W₀ k)) := ⟨fun
  | .one e => Data.code (1, e) | .two e => Data.code (2, e) | .three e l => Data.code (3, e, l) | .four e => Data.code (4, e) | .certification v p s => Data.code (5, v, p, s)⟩
instance : _root_.Cost.Data (Move ρ (world W₀ k)) := ⟨fun
  | .name p => Data.code (0, p) | .start i => Data.code (1, i) | .deliver m r => Data.code (2, m, r) | .recover i r => Data.code (3, i, r)
  | .ack i d => Data.code (4, i, d) | .request m y => Data.code (5, m, y)⟩
instance : ∀ y : Move ρ (world W₀ k), _root_.Cost.Data y.Reply := fun y => by cases y <;> infer_instance
instance : _root_.Cost.Data (Output ρ (world W₀ k)) := ⟨fun f => Data.code (f.recoveryData, f.ctx, f.msg, f.sig)⟩
instance : _root_.Cost.Data (Forgery (Gs W₀ k)) := ⟨fun f => Data.code (f.recoveryData, f.ctx, f.msg, f.first, f.second)⟩
instance : _root_.Cost.Data (Run (Gs W₀ k)) := ⟨fun
  | .one a b c => Data.code (1, a, b, c) | .two a b c d e => Data.code (2, a, b, c, d, e) | .three a b c d e f g h i => Data.code (3, a, b, c, d, e, f, g, h, i)
  | .four a b c d e f g h i j => Data.code (4, a, b, c, d, e, f, g, h, i, j)⟩
instance : _root_.Cost.Data (Group (Gs W₀ k)) := ⟨fun g => Data.code (g.gid, g.rho, g.A, g.img, g.vs)⟩
instance : _root_.Cost.Data (Rime.Share (Gs W₀ k)) := ⟨fun a => Data.code (a.i, a.ks, a.E)⟩
instance : _root_.Cost.Data (Rime.Held (Gs W₀ k)) := ⟨fun a => Data.code (a.toShare, a.rootKey, a.pairKeys)⟩
instance : _root_.Cost.Data (Note (Gs W₀ k)) := ⟨fun
  | .offer => Data.code (0, ()) | .commit => Data.code (1, ()) | .bind a b c => Data.code (2, a, b, c) | .answer a b => Data.code (3, a, b)⟩
instance : _root_.Cost.Data Pick := ⟨fun p => Data.code (p.point, p.ctilde, p.c)⟩
instance {W : World ρ.n} : _root_.Cost.Data (Session ρ W) := ⟨fun c => Data.code (c.S, c.mu, c.ssid, c.commits, c.sum)⟩
end Rime.Counted
