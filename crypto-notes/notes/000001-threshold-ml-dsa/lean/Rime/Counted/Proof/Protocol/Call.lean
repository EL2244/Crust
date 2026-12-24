import Cost.Proof.Control.Size
import Rime.Counted.Proof.Protocol.Bits
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

class Point (x : Caps) (φ : Fees) (z : Rime.Point x.G) (r : outParam (_root_.Cost.Rep z.Ans)) (f a b : outParam ℕ) : Prop where
  back : ∀ θ : Ghost x, back θ (.h z) = .h z ∧ ∀ p, z ≠ .description p
  fee : (if Heavy (x := x) (.h z) then φ.big else φ.call) + (if Routed (x := x) (.h z) then φ.op else 0) = f
  cap : a ≤ 1 ∧ b + 2 ≤ 2 ^ 23 ∧ (Routed (x := x) (.h z) → a = 0 ∧ b + 2 ≤ 2 ^ 14)
  reply : x.ρ ∈ Rime.rows → ∀ y, r y (code y)
theorem fits [Data α] [u : Snug ⟨fun _ _ => pure (num 0), fun _ _ => pure (num 0), fun _ _ => 0, fun _ => 0⟩ α b] (y : α) :
    sized b y (code y) := ⟨rfl, u.out y⟩
theorem free {t : Bool} (h : t = false) : 1 ≤ 1 ∧ 8388606 + 2 ≤ 2 ^ 23 ∧ (t → 1 = 0 ∧ 8388606 + 2 ≤ 2 ^ 14) := by simp [h]
section
variable {K K' : Key} {V d d' : Dig} {i j : Party x.G} {C : PieceSet x.G} {y : Bytes} {l : List Key} {ct ek : B 1568}
instance : Point x φ (.identity K) (sized (α := Key) 258) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance : Point x φ (.run K V K') (sized (α := Dig) 514) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance : Point x φ (.draw d V .nonce) (sized (α := Key) 258) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance : Point x φ (.draw d V .role) (sized (α := Dig) 514) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance : Point x φ (.draw d V .kem) (sized (α := Dig) 514) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance : Point x φ (.draw d V .sig) (sized (α := Key) 258) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance : Point x φ (.draw d V (.m k ek)) (sized (α := Key) 258) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance {z} : Point x φ (.entry (.one z)) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance {z} : Point x φ (.entry (.two z)) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance {z} : Point x φ (.entry (.three z)) (sized (α := Dig) 514) φ.big 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance {z} : Point x φ (.entry (.four z)) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.round V k m d) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance {z} : Point x φ (.view V k z y) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.pair K V k m ct) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.tag d l) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.give d) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.group d V d') (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance {z} : Point x φ (.publicValues z) (sized (α := Dig) 514) φ.big 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.mac K d k y) (sized (α := Dig) 514) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance {z} : Point x φ (.certify d k z) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.id d) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance {z} : Point x φ (.piece d C z) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.pieceKey K d C) (sized (α := Key) 258) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.dealDraw d .coin) (sized (α := Key) 258) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance : Point x φ (.dealDraw d .root) (sized (α := Key) 258) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance : Point x φ (.dealDraw d (.seed C)) (sized (α := Key) 258) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance : Point x φ (.dealDraw d (.opening V)) (sized (α := Seed) 386) (φ.call + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp, fun _ => fits⟩
instance : Point x φ (.rootKey K) (sized (α := Key × Key) 517) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.coin d i K) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.dealDigest d i j l) (sized (α := Dig) 514) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance {z} : Point x φ (.rho V z) (sized (α := Key × Dig) 773) φ.big 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
instance : Point x φ (.pairKey d) (sized (α := Key) 258) φ.call 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun _ => fits⟩
class Scant (x : Caps) (E : Library) (v : Val) (z : Rime.Point x.G) : Prop where out : Few (x := x) 10 (.h z)
instance (priority := 500) {z} [h : Fact (Few (x := x) 10 (.h z))] : Scant x E v z := ⟨h.out⟩
instance : Scant x E v (.identity K) := ⟨trivial⟩
instance : Scant x E v (.run K V K') := ⟨trivial⟩
instance {z} : Scant x E v (.draw d V z) := ⟨trivial⟩
instance {z} : Scant x E v (.entry (.two z)) := ⟨trivial⟩
instance {z} : Scant x E v (.entry (.four z)) := ⟨trivial⟩
instance : Scant x E v (.round V k m d) := ⟨trivial⟩
instance : Scant x E v (.pair K V k m ct) := ⟨trivial⟩
instance : Scant x E v (.pad d) := ⟨trivial⟩
instance : Scant x E v (.give d) := ⟨trivial⟩
instance : Scant x E v (.group d V d') := ⟨trivial⟩
instance : Scant x E v (.mac K d k y) := ⟨trivial⟩
instance : Scant x E v (.box K d) := ⟨trivial⟩
instance {z} : Scant x E v (.certify d k z) := ⟨trivial⟩
instance : Scant x E v (.id d) := ⟨trivial⟩
instance {z} : Scant x E v (.piece d C z) := ⟨trivial⟩
instance : Scant x E v (.pieceKey K d C) := ⟨trivial⟩
instance {z} : Scant x E v (.dealDraw d z) := ⟨trivial⟩
instance : Scant x E v (.rootKey K) := ⟨trivial⟩
instance : Scant x E v (.coin d i K) := ⟨trivial⟩
instance {z} : Scant x E v (.rho V z) := ⟨trivial⟩
instance : Scant x E v (.pairKey d) := ⟨trivial⟩
instance {z} : Scant x E v (.image V i z) := ⟨trivial⟩
instance {z r} [h : Ev E v z (many r a) c n] [u : Le a 10] : Scant x E v (.view V k z y) := ⟨h.long.trans u.out⟩
instance {r} [h : Ev E v l (many r a) c n] [u : Le a 10] : Scant x E v (.tag d l) := ⟨h.long.trans u.out⟩
instance {r} [h : Ev E v l (many r a) c n] [u : Le a 10] : Scant x E v (.dealDigest d i j l) := ⟨h.long.trans u.out⟩
end
instance {d} : Point x φ (.pad d) (sized (α := Fin x.G.width → Key) 3886) φ.big 1 8388606 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl,
  fun h y => ⟨rfl, (fun_size (b := 258) y fun _ => (fits _).2).trans (by have := width_15 h; omega)⟩⟩
instance {K d} : Point x φ (.box K d) (sized (α := B (32 * x.G.width)) 3842) (φ.big + φ.op) 0 16382 := ⟨fun _ => ⟨rfl, nofun⟩, rfl, by simp,
  fun h y => ⟨rfl, (fits y).2.trans (by have := width_15 h; omega)⟩⟩
instance {V i z} : Point x φ (.image V i z) (both (sized (α := Dig) 514) (sized (α := Fin (dealtBy i).length → Wide) 384021)) φ.big 1 8388606 :=
  ⟨fun _ => ⟨rfl, nofun⟩, rfl, free rfl, fun h y => ⟨fits _, rfl,
    (fun_size (b := 38401) y.2 fun _ => (fits _).2).trans (by have := led_le h i; omega)⟩⟩
theorem toll [h : Lends E x φ] (g : e ≤ a * φ.β + b) : φ.bit * e ≤ a * φ.long + b * φ.bit := by
  have := Nat.mul_le_mul_left a h.long.1; have := Nat.mul_le_mul_left φ.bit g; nlinarith
abbrev asked (c : Code) : Code := .pair (.num 1) (.comp .ask c)
theorem ask {z : Ora x.T} {r : _root_.Cost.Rep z.Ans} {f : ℕ} {w : Val} (run_c : run E c v = pure (w, m)) (call : (textPort θ φ).call z (.inl w))
    (reply : ∀ y, r y (code y)) (fee : m + w.size + (textPort θ φ).fee z + 4 ≤ f) :
    _root_.Cost.Ex E δ (textPort θ φ) v (OptionT.lift (Common.call z) : Y x.T z.Ans).run (maybe r) (asked c) f := by
  refine ⟨?_⟩
  simp only [run, run_c]
  exact .ask call fun y u hy => .ret ⟨⟨rfl, hy ▸ reply y⟩, by simp only [Nat.size_one]; omega⟩
theorem exH [L : Lends E x φ] {z : Rime.Point x.G} {r : _root_.Cost.Rep z.Ans} {f a₀ b₀ : ℕ} [P : Point x φ z r f a₀ b₀] [h : Ev E v z (sized s) c n]
    [l : Lin φ s a b] [u : Le a a₀] [u' : Le b b₀] [few : Scant x E v z] :
    _root_.Cost.Ex E δ (textPort θ φ) v (H (T := x.T) z).run (maybe r) (asked (.pair (.num 0) c))
                  (n + a * φ.β + b + 8 + f + a * φ.long + (b + 2) * φ.bit) := by
  obtain ⟨w, j, h1, ⟨rfl, h2⟩, h3⟩ := h.out
  obtain ⟨c1, c2, c3⟩ := P.cap; have := u.out; have := u'.out; have hl := l.out
  have e : (code (Ora.h z : Ora x.T)).size = (code z).size + 2 := by change 1 + (code z).size + 1 = _; omega
  have := Nat.mul_le_mul_right φ.β (show a ≤ 1 by omega)
  have := toll (E := E) (show (code (Ora.h z : Ora x.T)).size ≤ a * φ.β + (b + 2) by omega)
  refine ask (w := code (Ora.h z : Ora x.T)) (m := 1 + j + 1) (by simp only [run, h1]; rfl) ⟨⟨_, rfl, ⟨by rw [(P.back θ).1], by omega⟩,
    fun p g => absurd (Ora.h.inj g) ((P.back θ).2 p), few.out⟩, fun g => ?_⟩ (P.reply L.row) ?_
  · obtain ⟨g, g'⟩ := c3 g; rw [show a = 0 by omega] at hl; omega
  · have := P.fee; simp only [textPort, oraFee, (P.back θ).1]; omega
section
variable [L : Lends E x φ] {K K' : Key} {V d d' : Dig} {i j : Party x.G} {C : PieceSet x.G} {y : Bytes} {l : List Key} {ct ek : B 1568}
instance [Ev E v (Point.identity K : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.identity K)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key) (H (.identity K))) (maybe (α := Key) (sized (α := Key) 258))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.run K V K' : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.run K V K')] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.run K V K'))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.draw d V .nonce : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.draw d V .nonce)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key) (H (.draw d V .nonce))) (maybe (α := Key) (sized (α := Key) 258))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.draw d V .role : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.draw d V .role)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.draw d V .role))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.draw d V .kem : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.draw d V .kem)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.draw d V .kem))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.draw d V .sig : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.draw d V .sig)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key) (H (.draw d V .sig))) (maybe (α := Key) (sized (α := Key) 258))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.draw d V (.m k ek) : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.draw d V (.m k ek))] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key) (H (.draw d V (.m k ek)))) (maybe (α := Key) (sized (α := Key) 258))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance {z} [Ev E v (Point.entry (.one z) : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.entry (.one z))] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.entry (.one z)))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance {z} [Ev E v (Point.entry (.two z) : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.entry (.two z))] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.entry (.two z)))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance {z} [Ev E v (Point.entry (.three z) : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.entry (.three z))] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.entry (.three z)))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.big + a * φ.long + (b + 2) * φ.bit) := exH
instance {z} [Ev E v (Point.entry (.four z) : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.entry (.four z))] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.entry (.four z)))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.round V k m d : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.round V k m d)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.round V k m d))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance {z} [Ev E v (Point.view V k z y : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.view V k z y)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.view V k z y))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.pair K V k m ct : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.pair K V k m ct)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.pair K V k m ct))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.tag d l : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.tag d l)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.tag d l))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.give d : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.give d)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.give d))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.group d V d' : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.group d V d')] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.group d V d'))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance {z} [Ev E v (Point.publicValues z : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.publicValues z)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.publicValues z))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.big + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.mac K d k y : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.mac K d k y)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.mac K d k y))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance {z} [Ev E v (Point.certify d k z : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.certify d k z)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.certify d k z))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.id d : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.id d)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.id d))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance {z} [Ev E v (Point.piece d C z : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.piece d C z)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.piece d C z))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.pieceKey K d C : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.pieceKey K d C)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key) (H (.pieceKey K d C))) (maybe (α := Key) (sized (α := Key) 258))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.dealDraw d .coin : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.dealDraw d .coin)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key) (H (.dealDraw d .coin))) (maybe (α := Key) (sized (α := Key) 258))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.dealDraw d .root : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.dealDraw d .root)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key) (H (.dealDraw d .root))) (maybe (α := Key) (sized (α := Key) 258))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.dealDraw d (.seed C) : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.dealDraw d (.seed C))] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key) (H (.dealDraw d (.seed C)))) (maybe (α := Key) (sized (α := Key) 258))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.dealDraw d (.opening V) : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.dealDraw d (.opening V))] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Seed) (H (.dealDraw d (.opening V)))) (maybe (α := Seed) (sized (α := Seed) 386))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.call + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.rootKey K : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.rootKey K)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key × Key) (H (.rootKey K))) (maybe (α := Key × Key) (sized (α := Key × Key) 517))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.coin d i K : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.coin d i K)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.coin d i K))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.dealDigest d i j l : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.dealDigest d i j l)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig) (H (.dealDigest d i j l))) (maybe (α := Dig) (sized (α := Dig) 514))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance {z} [Ev E v (Point.rho V z : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.rho V z)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key × Dig) (H (.rho V z))) (maybe (α := Key × Dig) (sized (α := Key × Dig) 773))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.big + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.pairKey d : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.pairKey d)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Key) (H (.pairKey d))) (maybe (α := Key) (sized (α := Key) 258))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.call + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.pad d : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.pad d)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Fin x.G.width → Key) (H (.pad d))) (maybe (α := Fin x.G.width → Key) (sized (α := Fin x.G.width → Key) 3886))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.big + a * φ.long + (b + 2) * φ.bit) := exH
instance [Ev E v (Point.box K d : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 0] [Le b 16382] [Scant x E v (.box K d)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (B (32 * x.G.width)) (H (.box K d))) (maybe (α := B (32 * x.G.width)) (sized (α := B (32 * x.G.width)) 3842))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + (φ.big + φ.op) + a * φ.long + (b + 2) * φ.bit) := exH
instance {z} [Ev E v (Point.image V i z : Rime.Point x.G) (sized s) c n] [Lin φ s a b] [Le a 1] [Le b 8388606] [Scant x E v (.image V i z)] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) (Dig × (Fin (dealtBy i).length → Wide)) (H (.image V i z))) (maybe (α := Dig × (Fin (dealtBy i).length → Wide)) (both (sized (α := Dig) 514) (sized (α := Fin (dealtBy i).length → Wide) 384021)))
                  (asked (.pair (.num 0) c)) (n + a * φ.β + b + 8 + φ.big + a * φ.long + (b + 2) * φ.bit) := exH
end
instance exParams [L : Lends E x φ] {p : Description x.G} [h : Ev E v p (named θ φ) c n] :
    _root_.Cost.Ex E δ (textPort θ φ) v (@OptionT.run (X x.T) Dig (H (.description p))) (maybe (α := Dig) (sized 514)) (asked (.pair (.num 0) (.pair (.num 1) c)))
                  (n + φ.β + 14 + φ.call + φ.long + 5 * φ.bit) := by
  obtain ⟨w, j, h1, ⟨⟨rfl, h2⟩, h4⟩, h3⟩ := h.out
  have e : (code (back θ (Ora.h (.description p)))).size = (code (real θ p)).size + 5 := by
    change (pair (num 0) (pair (num 1) (code (real θ p)))).size = _; simp only [Val.size, Nat.size_zero, Nat.size_one]; omega
  have := toll (E := E) (show (code (back θ (Ora.h (.description p)))).size ≤ 1 * φ.β + 5 by omega)
  refine ask (w := code (back θ (Ora.h (.description p)))) (m := 1 + (2 + j + 1) + 1) (by simp only [run, h1]; rfl)
    ⟨⟨_, rfl, ⟨rfl, by omega⟩, fun p g => by cases g; exact h4, trivial⟩, nofun⟩ fits ?_
  change _ + _ + (φ.call + φ.bit * (code (back θ (Ora.h (.description p)))).size + 0) + 4 ≤ _; omega
instance exExpand {rho : Key} [h : Ev E v rho (sized s) c n] : _root_.Cost.Ex E δ (textPort θ φ) v (expandA (T := x.T) rho).run
    (maybe (sized (α := Mat) 192073)) (asked (.pair (.num 1) c)) (n + 268 + φ.big + 261 * φ.bit) := by
  obtain ⟨w, j, h1, ⟨rfl, h2⟩, h3⟩ := h.out
  have e : (code (Ora.a rho : Ora x.T)).size = 261 := by
    change (pair (num 1) (code (List.ofFn rho : Bytes))).size = _; simp only [Val.size, Nat.size_one, _root_.Cost.bytes_size, List.length_ofFn]
  refine ask (w := code (Ora.a rho : Ora x.T)) (m := 2 + j + 1) (by simp only [run, h1]; rfl)
    ⟨⟨_, rfl, ⟨rfl, by omega⟩, nofun, trivial⟩, nofun⟩ fits ?_
  change _ + _ + (φ.big + φ.bit * (code (Ora.a rho : Ora x.T)).size + 0) + 4 ≤ _; rw [e]; omega

end Rime.Counted.Protocol
