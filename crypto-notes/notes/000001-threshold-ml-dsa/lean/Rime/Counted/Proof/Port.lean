import Rime.Counted.Proof.Base
import Rime.Counted.Proof.Library.Programs.Port
import Rime.Counted.Proof.Library.Programs.Rep
import Rime.Proof.Shake.RelabelPad
open Cost Rime.Masked Rime.Model Rime.Shake
noncomputable section
set_option synthInstance.maxSize 2000
namespace Rime.Counted
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Mid turn moveString)
open Cost.Data (code)
open Rime.Counted.Library.Programs (port fits tuple)
variable {ρ : Row} {W₀ : World ρ.n} {k : Kit} {x : Caps}

theorem row_bits {ρ : Row} (h : ρ ∈ Rime.rows) : 11 ≤ bits ρ.t ∧ bits ρ.t ≤ 13 :=
  (by decide : ∀ ρ ∈ Rime.rows, 11 ≤ bits ρ.t ∧ bits ρ.t ≤ 13) _ h
instance : _root_.Cost.Data (Keygen.Op (Ts W₀ k)) := ⟨fun
  | .pub z => Data.code (0, z) | .own a b => Data.code (1, a, b) | .make a b c d => Data.code (2, a, b, c, d) | .watch a => Data.code (3, a)
  | .draw a b c => Data.code (4, a, b, c) | .deal a b => Data.code (5, a, b) | .dealt a b c => Data.code (6, a, b, c) | .ek a b => Data.code (7, a, b)
  | .dec a b => Data.code (8, a, b) | .coinDig => Data.code (9, ()) | .star a => Data.code (10, a) | .toss a b c => Data.code (11, a, b, c)
  | .seen a => Data.code (12, a) | .send a b c d => Data.code (13, a, b, c, d) | .take a b c d => Data.code (14, a, b, c, d) | .kid a => Data.code (15, a)
  | .ids a b => Data.code (16, a, b) | .vs a => Data.code (17, a) | .guessKid a b => Data.code (18, a, b) | .tries => Data.code (19, ())
  | .image a b => Data.code (20, a, b) | .guessSi a => Data.code (21, a) | .showSi a => Data.code (22, a) | .opened a => Data.code (23, a)
  | .load a b c => Data.code (24, a, b, c) | .close a b c d => Data.code (25, a, b, c, d) | .name a b => Data.code (26, a, b)
  | .request a b c d => Data.code (α := ℕ × _ × _ × _ × Masked.Req ρ _) (27, a, b, c, d) | .quit => Data.code (28, ())⟩
instance : ∀ z : Keygen.Op (Ts W₀ k), _root_.Cost.Data z.Reply := fun z => by cases z <;> infer_instance
instance : _root_.Cost.Data (Dealt.Call (Ts W₀ k)) := ⟨fun
  | .s z => Data.code (0, Ora.s (T := Ts W₀ k) z) | .f y => Data.code (0, Ora.f (T := Ts W₀ k) y) | .tries => Data.code (1, ()) | .deal a => Data.code (2, a)
  | .load a b c => Data.code (3, a, b, c) | .name a b => Data.code (4, a, b)
  | .request a b c d => Data.code (α := ℕ × _ × _ × _ × Masked.Req ρ _) (5, a, b, c, d)⟩
instance : ∀ z : Dealt.Call (Ts W₀ k), _root_.Cost.Data z.Reply := fun z => by cases z <;> infer_instance
instance : _root_.Cost.Data (Sums.Call ρ (world W₀ k)) := ⟨fun
  | .f y => Data.code (0, y) | .tries => Data.code (1, ()) | .deal a => Data.code (2, a) | .load a b => Data.code (3, a, b) | .start a b => Data.code (4, a, b)
  | .bind a b c => Data.code (5, a, b, c) | .sign a b c => Data.code (6, a, b, c)⟩
instance : ∀ z : Sums.Call ρ (world W₀ k), _root_.Cost.Data z.Reply := fun z => by cases z <;> infer_instance
instance {t : ℕ} : _root_.Cost.Data (Core.Call (.cells t)) := ⟨fun
  | .f y => Data.code (0, y) | .deal a => Data.code (1, a) | .draw a => Data.code (α := ℕ × _ × Wrap 1 × _) (2, a.mu, a.off, a.h, a.e, a.w) | .peek a b => Data.code (3, a, b)⟩
instance {t : ℕ} : ∀ z : Core.Call (.cells t), _root_.Cost.Data z.Reply := fun z => by cases z <;> infer_instance
instance {W : World ρ.n} : _root_.Cost.Data (Share.Low ρ W) := ⟨fun
  | .s z => Data.code (0, z) | .f y => Data.code (1, y) | .tok n => Data.code (2, n) | .pad a b c => Data.code (3, a, b, c) | .mk a b c => Data.code (4, a, b, c)⟩
instance {W : World ρ.n} : ∀ z : Share.Low ρ W, _root_.Cost.Data z.Ans := fun z => by cases z <;> infer_instance
instance {W : World ρ.n} : _root_.Cost.Data (Ask (Model.setting ρ W) (Masked.Point ρ W)) := ⟨fun
  | .h z => Data.code (0, z) | .f y => Data.code (1, y) | .own u => Data.code (2, u) | .pair j u => Data.code (3, j, u)⟩
instance {W : World ρ.n} : ∀ z : Ask (Model.setting ρ W) (Masked.Point ρ W), _root_.Cost.Data (z.Reply Masked.Point.Ans) := fun z => by cases z <;> infer_instance

theorem shows_wire (suite : Fin 256) :
    Shake.Shows (wire (ρ := ρ) (W₀ := W₀) (k := k) suite).vk Shake.Stock.pad := by
  simp only [wire]; exact Shake.Stock.shows_pad
structure Ghost (x : Caps) where (τ : Equiv.Perm (B 2592)) (vk : Keys x.ρ x.W)
variable (θ : Ghost x) (φ : Fees)
def real (p : Description x.G) : Description x.G := Shake.turn θ.τ⁻¹ p
def back : Ora x.T → Ora x.T | .h (.description p) => .h (.description (real θ p)) | z => z
def named : _root_.Cost.Rep (Description x.G) := fun p w => sized φ.β (real θ p) w ∧ p.name.length < 256
def Keyed (p : Description x.G) : Prop := Function.Injective p.keys ∧ ∀ i, Honest i → θ.vk i = some (p.keys i)

def Heavy : Ora x.T → Bool
  | .a _ | .h (.rho ..) | .h (.image ..) | .h (.pad _) | .h (.box ..) | .h (.publicValues _) | .h (.entry (.three _)) | .s (.commit ..) | .s (.session ..) | .s (.challenges ..) => true
  | _ => false
def Few (k : ℕ) : Ora x.T → Prop
  | .h (.view _ _ l _) => l.length ≤ k | .h (.tag _ l) | .h (.dealDigest _ _ _ l) => l.length ≤ k | .h (.entry (.one e)) => e.deals.length ≤ k
  | .h (.entry (.three e)) => e.tags.length ≤ k ∧ e.pairIds.length ≤ k ∧ ∀ y ∈ e.images, y.2.length ≤ 10
  | .h (.publicValues P) => ∀ j, (P.ids j).2.1.length ≤ k | .s (.challenges _ c) => ∀ j, (c j).length ≤ 48 | _ => True
def oraCall : _root_.Cost.Rep (Ora x.T) := fun z w => sized (φ.β + 2 ^ 23) (back θ z) w ∧ (∀ p, z = .h (.description p) → p.name.length < 256) ∧ Few 10 z
def oraFee (z : Ora x.T) : ℕ := (if Heavy z then φ.big else φ.call) + φ.bit * (Data.code (back θ z)).size
def oraPort : Port (Ora x.T) Ora.Ans := ⟨fun z u => ∃ v, u = .inl v ∧ oraCall θ φ z v, fun _ => exact, oraFee θ φ⟩
def Routed : Ora x.T → Bool | .h (.identity _) | .h (.run ..) | .h (.mac ..) | .h (.box ..) | .h (.draw ..) | .h (.dealDraw ..) => true | _ => false
def textPort : Port (Ora x.T) Ora.Ans := ⟨fun z u => (oraPort θ φ).call z u ∧ (Routed z → (Data.code z).size ≤ 2 ^ 14), fun _ => exact,
  fun z => oraFee θ φ z + if Routed z then φ.op else 0⟩
def blocks : Use → ℕ | .mask .. => 99 | .coins _ | .seeds _ => 160 | .nonce _ | .piece _ | .dither _ => 320 | _ => 1
def UseFits : Use → Prop | .id c _ => c < 2 ^ 32 | .mask m _ => m < 2 ^ 23 | .tag .. => False | _ => True
def askPort : Port (Ask x.G (Masked.Point x.ρ x.W)) (Ask.Reply Masked.Point.Ans) where
  call z u := u = .inl (Data.code z) ∧ (Data.code z).size + 8 ≤ φ.β + 2 ^ 23 ∧ match z with
    | .own y | .pair _ y => UseFits y | .h y => Few (x := x) 10 (.s y) | _ => True
  reply _ := exact
  fee | .h z => oraFee θ φ (.s z) | .f y => oraFee θ φ (.f y) | .own y | .pair _ y => blocks y * φ.op + φ.req
def Shown : Cell x.G → Bool | .coinDig _ | .rho .. | .dealt .. | .pieceKey .. | .toss .. | .pad .. | .image .. => true | _ => false
def cellFee : Cell x.G → ℕ
  | .own _ u | .both _ _ u => blocks u * φ.cell | .pad .. | .image .. => φ.big | c => if Shown c then φ.call + φ.bit * 2 ^ 12 else 40 * φ.cell
def lowPort : Port (Ora x.T ⊕ Cell x.G) (Keygen.Below x.T) where
  call | .inl z, u => ∃ v, u = .inl (pair (num 0) v) ∧ oraCall θ φ z v | .inr c, u => u = .inl (pair (num 1) (Data.code c)) ∧ (Data.code c).size ≤ 2 ^ 15 ∧
    match c with | .own _ y | .both _ _ y => UseFits y | .dealt _ _ _ l => l.length ≤ 10 | _ => True
  reply | .inl _ => exact | .inr _ => exact
  fee | .inl z => oraFee θ φ z | .inr c => cellFee φ c
def sidePort : Port (Share.Low x.ρ x.W) Share.Low.Ans where
  call z u := u = .inl (Data.code z) ∧ (Data.code z).size ≤ φ.β + 2 ^ 23 ∧ match z with
    | .f _ | .mk .. => False | .tok n => n < 2 ^ 300
    | .s y => Few (x := x) 10 (.s y) ∧ (Data.code (Ora.s (T := x.T) y)).size ≤ φ.β + 2 ^ 23 | _ => True
  reply _ := exact
  fee | .s z => oraFee θ φ (.s z) | .tok _ => φ.cell | _ => φ.big
def fipsPort : Port Bytes fun _ => Out :=
  ⟨fun y u => u = .inl (Data.code y) ∧ (Data.code y).size ≤ φ.β + 2 ^ 23 + 8, fun _ => exact, fun y => φ.call + φ.bit * (Data.code y).size⟩
def most (x : Caps) (φ : Fees) : ℕ := φ.β + x.lam + 2 ^ 24
def moved : Hash → Hash | .inl y => .inl y | .inr y => .inr (moveString x.C θ.τ y)
def hashCall : _root_.Cost.Rep Hash := fun z w => ∃ y, z = moved θ y ∧ sized (most x φ) y w
def hashFee (w : ℕ) : ℕ := φ.call + φ.bit * w

def topPort (x : Caps) (f : ℕ) : Port (Call x) (Shake.Replies x.ρ x.W Bytes x.L) :=
  ⟨fun z u => u = .inl (Data.code z) ∧ z.isRight ∧ (Data.code z).size ≤ x.B, fun _ => sized (2 ^ 24), fun _ => f⟩
def moveReply (y : Model.Move x.ρ x.W) : _root_.Cost.Rep y.Reply := fun r w => sized (2 ^ 23 - 2 ^ 16) r w ∧ match y, r with
  | .deliver .., some (.two (_, m)) | .deliver .., some (.certification _ _ (_, m)) | .ack .., some m => m.1.1.1.length + m.1.1.2.length ≤ 128 ∧ m.2 = none
  | _, _ => True
def midPort (x : Caps) (φ : Fees) : Port ((Hash ⊕ Model.Move x.ρ x.W) ⊕ Shake.Want x.ρ.n) (Shake.Mid x.ρ x.W Bytes x.L) := port
  (fun | .inl (.inl z), w => w.fst = num 0 ∧ sized (most x φ) z w.snd | .inl (.inr y), w => w.fst = num 1 ∧ sized φ.β y w.snd
       | .inr y, w => w = Data.code (2, y) ∧ y.2.1.1.length + y.2.1.2.length ≤ 128)
  (fun | .inl (.inl _) => exact | .inl (.inr y) => moveReply y | .inr _ => sized (α := Option Bytes) (2 ^ 23 + 3))
  (fun | .inl (.inl _) => true | _ => false) fun | .inl (.inl z) => hashFee φ (Data.code z).size | .inl (.inr _) => φ.req | .inr _ => φ.op
def moveCall : _root_.Cost.Rep (Model.Move x.ρ x.W) := fun y w => match y with
  | .name p => ∃ v, w = tuple [num 0, v, Data.code (Keyed θ p)] ∧ sized φ.β (real θ p) v | y => sized φ.β y w
def fullPort : Port (Hash ⊕ Model.Move x.ρ x.W) (Model.Replies (Shake.full x.C)) := port
  (fun | .inl z, w => w.fst = num 0 ∧ hashCall θ φ z w.snd | .inr y, w => w.fst = num 1 ∧ moveCall θ φ y w.snd)
  (fun | .inl _ => exact (α := Ans x.L _) | .inr y => moveReply y) Sum.isLeft fun | .inl z => hashFee φ (Data.code z).size | .inr _ => φ.req
def movePort {O : Type} (Rp : O → Type) : Port (O ⊕ Model.Move x.ρ x.W) (Upper x.ρ x.W Rp) where
  call | .inl _, _ => False | .inr y, u => ∃ v, u = .inl (pair (num 1) v) ∧ moveCall θ φ y v
  reply | .inl _ => never | .inr y => moveReply y
  fee _ := φ.req
def message : _root_.Cost.Rep (Message x.G) := fun m w => sized (2 ^ 21) m w ∧ match m with
  | .two (_, s) | .certification _ _ (_, s) => s.1.1.1.length + s.1.1.2.length ≤ 128 ∧ s.2 = none | _ => True
def callPort : Port (Rime.Call x.T) Rime.Call.Reply := port
  (fun | .name p, w => ∃ v, w = tuple [num 1, v, Data.code (Keyed θ p)] ∧ named θ φ p v | .start i, w => w = Data.code (2, i)
       | .step m r, w => sized φ.β (3, m, r) w | .recover i r, w => sized (φ.β + 1) (4, i, r) w
       | .request s l y, w => sized (α := ℕ × ℕ × ℕ × Masked.Req x.ρ x.W) (φ.β + 400) (5, s, l, y) w ∧ l < 2 ^ 300
       | .away i (.ack d r), w => w = Data.code (6, i, d, r) | _, _ => False)
  (fun | .ora _ => never | .name _ => any | .start _ | .step .. => maybe message | .recover .. => sized (2 ^ 13)
       | .request _ _ y => sized (α := Option (Masked.Req.Rep y)) (2 ^ 23 - 2 ^ 17)
       | .away _ (.ack ..) => fun s w => sized (α := Option (Shake.Mark Bytes)) (2 ^ 12) s w ∧
           ∀ m ∈ s, m.1.1.1.length + m.1.1.2.length ≤ 128 ∧ m.2 = none
       | .away .. => never) Rime.Call.isOra fun _ => φ.req
def OneOk (e : FirstEntry) : Prop := e.deals.length ≤ 4
def ThirdOk (e : ThirdEntry x.G) : Prop := e.tags.length ≤ 4 ∧ e.pairIds.length ≤ 4 ∧ e.sessionKey = none ∧ ∀ y ∈ e.images, y.2.length ≤ 10
def MarkOk (s : Shake.Mark Bytes) : Prop := s.1.1.1.length + s.1.1.2.length ≤ 128 ∧ s.2 = none
def InstOk : Run x.G → Prop
  | .one _ _ m => OneOk m | .two _ _ _ e m => (∀ j, OneOk (e j)) ∧ MarkOk m.2
  | .three _ _ _ _ e _ _ _ m => (∀ j, OneOk (e j)) ∧ ThirdOk m
  | .four _ _ _ _ _ _ e _ got _ => ∀ j, ThirdOk (e j) ∧ (got j).length ≤ 15
def inst : _root_.Cost.Rep (Run x.G) := coded InstOk
abbrev group : _root_.Cost.Rep (Group x.G) := sized (2 ^ 20)
def share : _root_.Cost.Rep (Rime.Share x.G) := coded fun a => ∀ C, Slim 9 (a.E C)
def holder : _root_.Cost.Rep (Rime.Held x.G) := coded fun a => ∀ C, Slim 9 (a.E C)

def opHeavy : Keygen.Op x.T → Bool
  | .request .. | .load .. | .tries | .image .. | .seen _ | .opened _ | .name .. | .showSi _ => true | _ => false
def OpOk : Keygen.Op x.T → Prop
  | .vs _ => False | .load _ E _ => ∀ C, Slim 9 (E C) | .star ms => ∀ j, ms j < 2 ^ 300 | .request _ l .. => l.2 < 2 ^ 300
  | .make m .. | .deal m _ | .ek m _ | .dec m _ => m < 2 ^ 300 | .own _ y => (Data.code y).size ≤ 2 ^ 14
  | .draw m _ y => m < 2 ^ 300 ∧ (Data.code y).size ≤ 2 ^ 14 | .dealt m _ l => m < 2 ^ 300 ∧ l.length ≤ 9
  | .send _ _ _ l => l.length ≤ 9 | .image _ l => l.length ≤ 10 | _ => True
def opPort : Port (Keygen.Op x.T) Keygen.Op.Reply := port
  (fun | .pub z, w => w.fst = num 0 ∧ oraCall θ φ z w.snd
       | z, w => sized (if z matches .request .. then φ.β + 2 ^ 10 else 2 ^ 21) z w ∧ OpOk z)
  (fun | .request .. => fun r w => w = Data.code r ∧ ∀ y ∈ r, (Data.code y.2).size ≤ φ.β + 2 ^ 21 ∧ y.2.length ≤ 2
       | .send .. => coded fun r => ∀ y ∈ r, y.1.2.length ≤ 15 | .image .. => coded fun r => ∀ y ∈ r, y.2.length ≤ 10
       | .close .. => coded fun r => ∀ y ∈ r, y.1.length ≤ 480 | _ => exact)
  Keygen.Op.isOra fun | .pub z => oraFee θ φ z | z => if opHeavy z then φ.req else φ.op
def dealtPort : Port (Dealt.Call x.T) Dealt.Call.Reply := port
  (fun z w => sized (φ.β + 2 ^ 23 + 8) z w ∧ match z with
    | .load _ E _ => ∀ C, Slim 9 (E C) | .request _ l .. => l.2 < 2 ^ 300 ∧ w.size ≤ φ.β + 2 ^ 10
    | .s y => Few 10 (.s y) ∧ (Data.code (Ora.s (T := x.T) y)).size ≤ φ.β + 2 ^ 23
    | .f y => (Data.code (Ora.f (T := x.T) y)).size ≤ φ.β + 2 ^ 23 | _ => True)
  (fun | .request .. => fun r w => w = Data.code r ∧ (Data.code r.2).size ≤ φ.β + 2 ^ 21 ∧ r.2.length ≤ 2 | _ => exact) Dealt.Call.isOra
  fun | .s z => oraFee θ φ (.s z) | .f y => oraFee θ φ (.f y) | .request .. => φ.req | _ => φ.op
def sumsPort (x : Caps) (φ : Fees) : Port (Sums.Call x.ρ x.W) Sums.Call.Reply := port
  (fun z w => sized (φ.β + 2 ^ 23 + 8) z w ∧ match z with
    | .load _ E => ∀ C, Slim 9 (E C) | .bind m .. | .sign m .. => m < 2 ^ 300 | _ => True)
  (fun | .sign .. => coded fun r => ∀ f ∈ r, ∀ j, ∀ p ∈ (f j).1, Fine p | _ => exact) Sums.Call.isOra
  fun | .f y => φ.call + φ.bit * (Data.code y).size | .bind .. | .sign .. => φ.req | _ => φ.op
def corePort (x : Caps) (φ : Fees) : Port (Core.Call (.cells x.ρ.t)) Core.Call.Reply := port
  (fun z w => sized (φ.β + 2 ^ 23 + 8) z w ∧ match z with
    | .draw a => a.V = x.ρ.V ∧ a.D = x.ρ.L ∧ a.M = Core.rowM x.ρ ∧ a.u = 0 ∧ a.h ≤ 5 ∧ Slim 20 a.e
    | .peek m i => m < 2 ^ 300 ∧ i < 5 | _ => True)
  (fun | .draw _ => coded fun r => ∀ y ∈ r, ∀ p ∈ y.2, Fine p | .peek .. => coded fun r => ∀ y ∈ r, ∀ Z ∈ y.2, Slim 40 Z | _ => exact)
  Core.Call.isOra fun | .f y => φ.call + φ.bit * (Data.code y).size | _ => φ.op
def forgery : _root_.Cost.Rep (Forgery x.G) := fun f w => sized (2 * φ.β) f w ∧ (Data.code (f.recoveryData, f.ctx, f.msg, f.first)).size ≤ φ.β
def strings : _root_.Cost.Rep Dealt.Output := fun o w => sized (2 * φ.β) o w ∧ (Data.code (o.1, o.2.1, o.2.2.1)).size ≤ φ.β
def claimed : _root_.Cost.Rep (Bytes × Bytes) := fun o w => sized (2 * φ.β + 2 ^ 12) o w ∧ (Data.code o.1).size ≤ φ.β + 2 ^ 12
end Rime.Counted
