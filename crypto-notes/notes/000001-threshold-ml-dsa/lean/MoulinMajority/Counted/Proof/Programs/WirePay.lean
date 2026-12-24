import MoulinMajority.Counted.Proof.Programs.AlgTab
import MoulinMajority.Counted.Proof.Programs.WireMonad
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option exponentiation.threshold 600
namespace MoulinMajority.Counted.Programs
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
structure Poly where (a b q p m s o : ℕ) (z : ℕ := 0)
namespace Poly
def pure (P : Poly) (β π : ℕ) : ℕ := P.a + P.b * β + P.q * (β * β) + P.p * π
def «at» (P : Poly) (β π : ℕ) (φ : Fees) : ℕ := P.pure β π + P.m * φ.move + P.s * φ.sec + P.o * φ.ora
def add (P Q : Poly) : Poly := ⟨P.a + Q.a, P.b + Q.b, P.q + Q.q, P.p + Q.p, P.m + Q.m, P.s + Q.s, P.o + Q.o, P.z + Q.z⟩
def sup (P Q : Poly) : Poly :=
  ⟨max P.a Q.a, max P.b Q.b, max P.q Q.q, max P.p Q.p, max P.m Q.m, max P.s Q.s, max P.o Q.o, P.z + Q.z⟩
def rest (P : Poly) : ℕ := P.q + P.p + P.m + P.s + P.o
def mul (P Q : Poly) : Poly := ⟨P.a * Q.a, P.a * Q.b + P.b * Q.a, P.a * Q.q + P.q * Q.a + P.b * Q.b, P.a * Q.p + P.p * Q.a,
  P.a * Q.m + P.m * Q.a, P.a * Q.s + P.s * Q.a, P.a * Q.o + P.o * Q.a, P.z + Q.z + P.rest * (Q.b + Q.rest) + P.b * Q.rest⟩
def size (P : Poly) : Poly := ⟨(P.a + P.b * 2 ^ 257).size, 0, 0, 0, 0, 0, 0, P.z + P.rest⟩
def le (P Q : Poly) : Bool :=
  P.z = 0 ∧ P.a ≤ Q.a ∧ P.b ≤ Q.b ∧ P.q ≤ Q.q ∧ P.p ≤ Q.p ∧ P.m ≤ Q.m ∧ P.s ≤ Q.s ∧ P.o ≤ Q.o
end Poly
class Pay (β π : ℕ) (φ : Fees) (e : ℕ) (P : outParam Poly) : Prop where out : β < 2 ^ 257 → P.z = 0 → e ≤ P.at β π φ
variable {β π e e' : ℕ} {φ : Fees} {P Q : Poly}
theorem Poly.mono (h : P.le Q) : P.at β π φ ≤ Q.at β π φ := by
  simp only [le, decide_eq_true_eq] at h
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold Poly.at Poly.pure; gcongr
instance (priority := 10) : Pay β π φ e ⟨e, 0, 0, 0, 0, 0, 0, 0⟩ := ⟨fun _ _ => by simp [Poly.at, Poly.pure]⟩
instance [h : Pay β π φ e P] [h' : Pay β π φ e' Q] : Pay β π φ (e + e') (P.add Q) := ⟨fun u z => by
  simp only [Poly.add] at z
  have := h.out u (by omega); have := h'.out u (by omega)
  simp only [Poly.at, Poly.pure, Poly.add, Nat.add_mul] at *; omega⟩
instance [h : Pay β π φ e P] [h' : Pay β π φ e' Q] : Pay β π φ (max e e') (P.sup Q) := ⟨fun u z => by
  simp only [Poly.sup] at z
  exact max_le ((h.out u (by omega)).trans (by unfold Poly.at Poly.pure Poly.sup; gcongr <;> exact le_max_left _ _))
    ((h'.out u (by omega)).trans (by unfold Poly.at Poly.pure Poly.sup; gcongr <;> exact le_max_right _ _))⟩
instance [h : Pay β π φ e P] [h' : Pay β π φ e' Q] : Pay β π φ (e * e') (P.mul Q) := ⟨fun u z => by
  simp only [Poly.mul, Nat.add_eq_zero_iff, Nat.mul_eq_zero, Poly.rest] at z
  refine (Nat.mul_le_mul (h.out u z.1.1.1) (h'.out u z.1.1.2)).trans (le_of_eq ?_)
  obtain ⟨a, b, q, p, m, s, o, _⟩ := P; obtain ⟨a', b', q', p', m', s', o', _⟩ := Q
  simp only [Poly.at, Poly.pure, Poly.mul] at *
  obtain ⟨⟨-, ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ | ⟨e0, ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩⟩⟩, f0 | ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩⟩ := z <;> subst_vars <;> ring⟩
theorem size_at {B : ℕ} (u : β < B) (h : P.z = 0 → e ≤ P.at β π φ) (z : P.z + P.rest = 0) : e.size ≤ (P.a + P.b * B).size := by
  simp only [Poly.rest, Nat.add_eq_zero_iff] at z
  have := h z.1
  obtain ⟨-, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := z
  simp only [Poly.at, Poly.pure, h1, h2, h3, h4, h5, Nat.zero_mul, Nat.add_zero] at this
  exact Nat.size_le_size (this.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ u.le) _))
theorem at_const (a z : ℕ) : (⟨a, 0, 0, 0, 0, 0, 0, z⟩ : Poly).at β π φ = a := by simp [Poly.at, Poly.pure]
instance [h : Pay β π φ e P] : Pay β π φ e.size P.size := ⟨fun u z => (size_at u (h.out u) z).trans (at_const _ _).ge⟩
instance [h : Pay β π φ (e.size + 1) P] : Pay β π φ (wd e) P := wd_eq e ▸ h
instance : Pay β π φ β ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ := ⟨fun _ _ => by simp [Poly.at, Poly.pure]⟩
instance : Pay β π φ π ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ := ⟨fun _ _ => by simp [Poly.at, Poly.pure]⟩
instance : Pay β π φ φ.move ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := ⟨fun _ _ => by simp [Poly.at, Poly.pure]⟩
instance : Pay β π φ φ.sec ⟨0, 0, 0, 0, 0, 1, 0, 0⟩ := ⟨fun _ _ => by simp [Poly.at, Poly.pure]⟩
instance : Pay β π φ φ.ora ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ := ⟨fun _ _ => by simp [Poly.at, Poly.pure]⟩
instance : Pay β π φ (big β) ⟨2 ^ 28, 8, 0, 0, 0, 0, 0, 0⟩ := ⟨fun _ _ => by simp [Poly.at, Poly.pure, big]⟩
instance : Pay β π φ (P.at β π φ) P := ⟨fun _ _ => le_rfl⟩
instance : Pay β π φ (P.pure β π) P := ⟨fun _ _ => by unfold Poly.at; omega⟩
variable {G : Setup} {k : Kit G} {E : Library} [L : Lends E G k β π]
variable (E)
include L
theorem paid [h : Pay β π φ e P] (g : P.le Q) : e ≤ Q.at β π φ :=
  (h.out L.large.2.2 (by simp only [Poly.le, decide_eq_true_eq] at g; exact g.1)).trans (Poly.mono g)
theorem paid₀ [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le Q) : e ≤ Q.pure β π := by simpa [Poly.at] using paid E (φ := ⟨0, 0, 0, 0⟩) g
theorem bits {a b : ℕ} [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le ⟨a, b, 0, 0, 0, 0, 0, 0⟩) : e ≤ a + b * β := by
  simpa [Poly.pure] using paid₀ E g
theorem bits₀ {a : ℕ} [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le ⟨a, 0, 0, 0, 0, 0, 0, 0⟩) : e ≤ a := by simpa using bits E g
theorem bitsBig [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le ⟨2 ^ 28, 8, 0, 0, 0, 0, 0, 0⟩) : e ≤ big β := bits E g
theorem bitsWide [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le ⟨2 ^ 28 + 2 ^ 22, 4, 0, 0, 0, 0, 0, 0⟩) : e ≤ big β := by
  have := bits (e := e) E g; have := L.large.1; unfold big; omega
theorem bitsLow [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le ⟨2 ^ 20, 0, 0, 0, 0, 0, 0, 0⟩) : e ≤ β := (bits₀ E g).trans L.large.1
omit L in
theorem _root_.Cost.Ev.within {E : Library} {α : Type} [Data α] {v c m a b} {x : α} (h : Ev E v x (sized a) c m) (e : a ≤ b) : Ev E v x (sized b) c m :=
  h.as fun _ => sized_le e
class PayShow (β π : ℕ) (φ : Fees) (e : ℕ) (P : outParam Poly) (n : outParam ℕ) : Prop where
  out : β < 2 ^ 257 → P.z = 0 → e ≤ P.at β π φ + n * φ.show
section
omit L
variable {n n' : ℕ}
instance (priority := 10) [h : Pay β π φ e P] : PayShow β π φ e P 0 := ⟨fun u z => by simpa using h.out u z⟩
instance : PayShow β π φ φ.show ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ 1 := ⟨fun _ _ => by simp⟩
instance [h : PayShow β π φ e P n] [h' : PayShow β π φ e' Q n'] : PayShow β π φ (e + e') (P.add Q) (n + n') := ⟨fun u z => by
  simp only [Poly.add] at z
  have := h.out u (by omega); have := h'.out u (by omega)
  simp only [Poly.at, Poly.pure, Poly.add, Nat.add_mul] at *; omega⟩
instance [h : PayShow β π φ e P n] [h' : PayShow β π φ e' Q n'] : PayShow β π φ (max e e') (P.sup Q) (max n n') := ⟨fun u z => by
  simp only [Poly.sup] at z
  exact max_le ((h.out u (by omega)).trans (by unfold Poly.at Poly.pure Poly.sup; gcongr <;> exact le_max_left _ _))
    ((h'.out u (by omega)).trans (by unfold Poly.at Poly.pure Poly.sup; gcongr <;> exact le_max_right _ _))⟩
end
theorem paidShow {n : ℕ} [h : PayShow β π φ e P n] (g : P.le Q) (g' : n ≤ 1 := by decide) : e ≤ Q.at β π φ + φ.show :=
  (h.out L.large.2.2 (by simp only [Poly.le, decide_eq_true_eq] at g; exact g.1)).trans
    (Nat.add_le_add (Poly.mono g) (by simpa using Nat.mul_le_mul_right φ.show g'))

variable (k) {X Y : Type}
omit L
abbrev Does (s : ℕ) (r : ℕ → _root_.Cost.Rep X) (f : X → W G Y) (r' : ℕ → X → _root_.Cost.Rep Y) (P : Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (S : _root_.Cost.Rep (Wires G)) x w, r β x w →
    St E δ (vaultPort β φ) (fun _ => 0) any w S (steps (f x)) (r' β x) S c (P.at β π φ)
abbrev DoesShow (s : ℕ) (r : ℕ → _root_.Cost.Rep X) (f : X → W G Y) (r' : ℕ → X → _root_.Cost.Rep Y) (P : Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (S : _root_.Cost.Rep (Wires G)) x w, r β x w →
    St E δ (vaultPort β φ) (fun _ => 0) any w S (steps (f x)) (r' β x) S c (P.at β π φ + φ.show)
abbrev Makes (s : ℕ) (r : ℕ → _root_.Cost.Rep X) (f : X → Y) (r' : ℕ → X → _root_.Cost.Rep Y) (P : Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] x w, r β x w → Ev E w (f x) (r' β x) c (P.pure β π)
variable {k E} {s m : ℕ} {r : ℕ → _root_.Cost.Rep X} {r' : ℕ → X → _root_.Cost.Rep Y} {v : Val} {c : Code} {x : X} [L : Lends E G k β π]
theorem Does.call {f : X → W G Y} (H : Does k s r f r' P) {δ S} (h : Ev E v x (r β) c m) :
    St E δ (vaultPort β φ) (fun _ => 0) any v S (steps (f x)) (r' β x) S (.comp (Made.code H) (.pair (.comp c .fst) .snd))
      (m + P.at β π φ + 5) := St.call h fun w e => Made.spec H E β π δ φ S x w e
theorem DoesShow.call {f : X → W G Y} (H : DoesShow k s r f r' P) {δ S} (h : Ev E v x (r β) c m) :
    St E δ (vaultPort β φ) (fun _ => 0) any v S (steps (f x)) (r' β x) S (.comp (Made.code H) (.pair (.comp c .fst) .snd))
      (m + (P.at β π φ + φ.show) + 5) := St.call h fun w e => Made.spec H E β π δ φ S x w e
theorem Makes.call {f : X → Y} (H : Makes k s r f r' P) (h : Ev E v x (r β) c m) :
    Ev E v (f x) (r' β x) (.comp (Made.code H) c) (m + P.pure β π + 1) := h.comp fun w e => Made.spec H E β π x w e
end MoulinMajority.Counted.Programs
