import Rime.Counted.Proof.Library.BytesSig
import Rime.Counted.Proof.Samplers.Base
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 2000
namespace Rime.Counted.Steering
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig)
open Cost.Data (code)
variable {α β : Type} {E : Library} {v : Val} {c c' d : Code} {a b j m m' n : ℕ}

abbrev poly : _root_.Cost.Rep Wide.Poly := sized 6401
abbrev vec5 : _root_.Cost.Rep (Vec 5 Fq) := sized 32001
abbrev vec6 : _root_.Cost.Rep (Vec 6 Fq) := sized 38401
abbrev matrix : _root_.Cost.Rep Mat := sized 192073
abbrev len (n : ℕ) : _root_.Cost.Rep Bytes := coded (·.length = n)
abbrev slim (b : ℕ) : _root_.Cost.Rep (Fin n → ℤ) := coded fun x => ∀ i, |x i| < 2 ^ b
abbrev light : _root_.Cost.Rep Challenge := coded fun c => (∀ k, |c k| ≤ 1) ∧ #{k | c k ≠ 0} ≤ 49
abbrev pubKey : _root_.Cost.Rep PK := via Library.Core.pkParts exact
abbrev signature : _root_.Cost.Rep Sig := via sigParts (both (sized 386) (both vec5 (sized 4609)))

class Coding [Data α] (r : _root_.Cost.Rep α) (d : outParam Code) (j : outParam ℕ) : Prop where
  out : ∀ E (z : _root_.Cost.Held r), Ev E z.w z.a exact d j
section
variable [Data α] [Data β] {r : _root_.Cost.Rep α} {P : α → Prop} {x : α} {y : β}
instance (priority := 900) [s : Encodes r b d j] : Coding r d j := ⟨fun E z => (s.out E z).as fun _ h => h.1⟩
instance [s : _root_.Cost.Sub r exact] : Coding r .id 1 := ⟨fun _ z => ev_id (s.out _ _ z.ok)⟩
instance [s : _root_.Cost.Small α b] : _root_.Cost.Sub (exact : _root_.Cost.Rep α) (sized b) := ⟨fun _ _ h => ⟨h, h ▸ s.out _⟩⟩
instance [s : _root_.Cost.Small α b] : _root_.Cost.Sub (coded P) (sized b) := ⟨fun _ _ h => ⟨h.1, h.1 ▸ s.out _⟩⟩
theorem toCode (h : Ev E v x r c m) [s : Coding r d j] : Ev E v x exact (.comp d c) (m + j + 1) := h.comp fun w g => s.out E ⟨x, w, g⟩
theorem pairUp (h : Ev E v x exact c m) (h' : Ev E v y exact c' m') : Ev E v (x, y) exact (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g, g']; rfl
theorem useCode {γ : Type} {e : γ} {r' : _root_.Cost.Rep γ} (h : Ev E v x exact c m) (g : Ev E (code x) e r' c' n) :
    Ev E v e r' (.comp c' c) (m + n + 1) := h.comp fun _ p => p ▸ g
theorem withFact (h : Ev E v x r c m) [s : _root_.Cost.Sub r (coded P)] : Ev E v x exact c m ∧ P x :=
  ⟨h.as fun _ g => (s.out _ _ g).1, let ⟨_, _, _, g, _⟩ := h.out; (s.out _ _ g).2⟩
end

theorem len_sized {y : Bytes} {w : Val} (h : len n y w) : sized (8 * n + 2) y w := sized_pack.2 ⟨h.1, by rw [h.2]⟩
instance : Encodes (len n) (8 * n + 2) .id 1 := ⟨fun _ z => ev_id (len_sized z.ok)⟩
instance (priority := 450) {y : Bytes} [h : Ev E v y (len n) c m] : Ev E v y (sized (8 * n + 2)) c m := h.as fun _ => len_sized
theorem int_sized {z : ℤ} (h : |z| < 2 ^ b) : sized (b + 4) z (code z) := ⟨rfl, (size_int z).2.1.trans (by
  have : z.natAbs.size ≤ b := Nat.size_le.2 (by zify; simpa using h)
  omega)⟩
theorem slim_mono {x : Fin n → ℤ} (e : a ≤ b) (h : ∀ i, |x i| < 2 ^ a) (i) : |x i| < 2 ^ b :=
  (h i).trans_le (pow_le_pow_right₀ one_le_two e)
instance [l : Le a b] : _root_.Cost.Sub (slim a : _root_.Cost.Rep (Fin n → ℤ)) (slim b) := ⟨fun _ _ h => ⟨h.1, slim_mono l.out h.2⟩⟩
instance [l : Le a b] : _root_.Cost.Sub (pairs a) (pairs b) := ⟨fun _ _ h => ⟨h.1, slim_mono l.out h.2.1, slim_mono l.out h.2.2⟩⟩
instance {x : Pair} [h : Ev E v x (pairs b) c m] : Ev E v x.1 (slim b) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, ⟨by rw [g.1]; rfl, g.2.1⟩, le_rfl⟩
theorem slim_listed {x : Fin n → ℤ} {w : Val} (h : slim b x w) : listed (sized (b + 4)) x w :=
  ⟨_, h.1.trans (code_listed x), fun i => int_sized (h.2 i)⟩
theorem slim_sized {x : Fin n → ℤ} {w : Val} (h : slim b x w) : sized (n * (b + 5) + 1) x w :=
  ⟨h.1, by simpa using (code_of_many (many_spine (N := n) (slim_listed h) le_rfl)).2⟩
theorem chal_sized {x : Challenge} {w : Val} (h : chal x w) : sized 1537 x w :=
  slim_sized (b := 1) ⟨h.1, fun i => (h.2 i).trans_lt (by norm_num)⟩
theorem fine_sized {p : Pick} {w : Val} (h : coded Fine p w) : sized 8583 p w := ⟨h.1, by
  have := (len_sized (y := p.point) ⟨rfl, h.2.1⟩).2; have := (len_sized (y := p.ctilde) ⟨rfl, h.2.2.1⟩).2
  have := (chal_sized (x := p.c) ⟨rfl, h.2.2.2.1⟩).2
  rw [h.1]; change (code p.point).size + ((code p.ctilde).size + (code p.c).size + 1) + 1 ≤ _; omega⟩
instance : _root_.Cost.Sub light chal := ⟨fun _ _ h => ⟨h.1, h.2.1⟩⟩
instance : Encodes (coded Fine) 8583 .id 1 := ⟨fun _ z => ev_id (fine_sized z.ok)⟩
section
variable {p : Pick} [h : Ev E v p (coded Fine) c m]
instance : Ev E v p.point (len 832) (.comp .fst c) (m + 1 + 1) := h.comp fun _ g => ⟨_, _, rfl, ⟨by rw [g.1]; rfl, g.2.1⟩, le_rfl⟩
instance : Ev E v p.ctilde (len 48) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, ⟨by rw [g.1]; rfl, g.2.2.1⟩, le_rfl⟩
instance : Ev E v p.c light (.comp (.comp .snd .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, ⟨by rw [g.1]; rfl, g.2.2.2⟩, le_rfl⟩
end

def spotPort (f : ℕ) : Port Wide.Spot fun _ => Wide.Stream := ⟨fun p u => u = .inl (code p), fun _ => exact, fun _ => f⟩
theorem hidden_lt {x φ} (h : Lends E x φ) : Fact (x.ρ.hidden < 2 ^ 15) :=
  ⟨(by decide : ∀ ρ ∈ Rime.rows, ρ.hidden < 2 ^ 15) _ h.row⟩
end Rime.Counted.Steering
