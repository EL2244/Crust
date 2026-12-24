import Rime.Counted.Proof.Library.Programs.SafeBase
import Rime.Counted.Proof.Library.Programs.Sizes
import Rime.Counted.Proof.Plan
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Kem
open Classical Common Cost.Val Rime Rime.Keygen
open Common (Prog call)
open Cost.Data (code)
open Rime.Counted.Library.Programs (asking size_le_of_lt)
open Rime.Counted.Library.Programs.Safe (asked)
open scoped ENNReal
variable {I Q Z α γ I' Q' α' : Type} {R : Q → Type} {V : Z → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {E : Library} {v : Val} {c c' : Code}
  {a b m m' n s f : ℕ} {x : Caps} {φ : Fees}

class Fair (x : Caps) : Prop where
  row : x.ρ ∈ Rime.rows
  fit : Bound.Fit (G := x.G) x.U x.dl
  few : x.W.qRun < 2 ^ 256
theorem Lends.fair (h : Lends E x φ) : Fair x := ⟨h.row, h.fit, by have := h.caps; omega⟩
theorem each_of {g : Bool} {claim} (h : Fair x → Each x g (s + 4) claim) : Each x g (s + 4) claim := by
  by_cases e : Fair x
  · exact h e
  · exact ⟨⟨.id, .id, .id, .id⟩, by simp [Reduction.size, Code.size], fun _ _ L => (e (Lends.fair L)).elim⟩
theorem parties_le [h : Fair x] : x.ρ.n ≤ 5 := (by decide : ∀ ρ ∈ Rime.rows, ρ.n ≤ 5) _ h.row
theorem inst_size [h : Fair x] (i : Fin x.W.qRun) : (code i).size ≤ 257 := size_le_of_lt (i.isLt.trans h.few)
theorem ev_fixed (k : ℕ) (h : k < 2 ^ b) : Ev E v k (sized (b + 1)) (.num k) (b + 1) :=
  ⟨_, _, rfl, ⟨rfl, size_le_of_lt h⟩, size_le_of_lt h⟩
theorem size_fixed (k : ℕ) (h : k < 2 ^ b) : Sized (.num k) (b + 1) := ⟨size_le_of_lt h⟩
theorem certTo {M : Reduction} {o : Q → Bool} {N start e u : ℕ} {L : Layer I R α I' R' α'} {U : Port Q R}
    {J : Port (Q' ⊕ L.Z) (Two R' L.V)} (S : ℕ → _root_.Cost.Rep L.σ) {rI : _root_.Cost.Rep I} {rα : _root_.Cost.Rep α} {rI' : _root_.Cost.Rep I'} {rα' : _root_.Cost.Rep α'}
    (first : ∀ i w, rI' i w → _root_.Cost.Ex E δ J w (L.first i) (both rI (S 0)) M.first start)
    (ans : ∀ j ≤ N, ∀ x v s t, o x → U.call x (.inl v) → S j s t →
      ∃ p, L.host x s = (·, s) <$> p ∧ _root_.Cost.Ex E 0 J (pair v t) p (U.reply x) M.ans (U.fee x))
    (host : ∀ j < N, ∀ x v s t, ¬ o x → U.call x (.inl v) → S j s t →
      _root_.Cost.Ex E δ J (pair v t) (L.host x s) (both (U.reply x) (S (j + 1))) M.host (U.fee x))
    (last : ∀ j ≤ N, ∀ a w s t, rα a w → S j s t → _root_.Cost.Ex E δ J (pair w t) (L.last a s) rα' M.last e) :
    CertTo E δ M o N L U J (fun j _ => S j) rI rα rI' rα' start (fun _ => e + u) fun _ => u where
  first i w h := (first i w h).out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, g.2⟩
  ans j hj x v s t _ ho hc hS := by
    obtain ⟨p, e, h⟩ := ans j hj x v s t ho hc hS
    rw [e]; exact h.out.left _ fun _ _ _ g => ⟨g.1, rfl, g.2⟩
  host j hj x v s t _ ho hc hS := (host j hj x v s t ho hc hS).out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, by have := g.2; omega⟩
  last j hj a w s t _ h hS := (last j hj a w s t h hS).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; omega⟩
theorem below {U : Port Q R} {W : Port Z V} {z : Q} {y : γ} {r : _root_.Cost.Rep γ} (h : Ev E v y r c n)
    (H : ∀ w, r y w → U.call z (.inl w) ∧ w.size ≤ s ∧ U.fee z ≤ f) :
    _root_.Cost.Ex E δ (asking U W) v (call (Sum.inl z)) (U.reply z) (.comp .ask (.pair (.num 0) c)) (n + s + f + 5) :=
  (asked (s := s + 2) (f := f) (h.tag 0 (y := ()) (r' := fun _ w => ∃ u, w = pair (num 0) u ∧ r y u) fun u g => ⟨u, rfl, g⟩)
    fun _ ⟨u, e, g⟩ => e ▸ ⟨⟨u, rfl, (H u g).1⟩, by have := (H u g).2.1; simp only [Val.size, Nat.size_zero]; omega, (H u g).2.2⟩).mono
    (fun _ _ => id) (by simp only [Nat.size_zero]; omega)
theorem beside {U : Port Q R} {W : Port Z V} {z : Z} {y : γ} {r : _root_.Cost.Rep γ} (h : Ev E v y r c n)
    (H : ∀ w, r y w → W.call z (.inl w) ∧ w.size ≤ s ∧ W.fee z ≤ f) :
    _root_.Cost.Ex E δ (asking U W) v (call (Sum.inr z)) (W.reply z) (.comp .ask (.pair (.num 1) c)) (n + s + f + 7) :=
  (asked (s := s + 3) (f := f) (h.tag 1 (y := ()) (r' := fun _ w => ∃ u, w = pair (num 1) u ∧ r y u) fun u g => ⟨u, rfl, g⟩)
    fun _ ⟨u, e, g⟩ => e ▸ ⟨⟨u, rfl, (H u g).1⟩, by have := (H u g).2.1; simp only [Val.size, Nat.size_one]; omega, (H u g).2.2⟩).mono
    (fun _ _ => id) (by simp only [Nat.size_one]; omega)
theorem small_of [_root_.Cost.Data α] [h : _root_.Cost.Small α b] {y : α} {w : Val} (e : exact y w) : sized b y w := ⟨e, e ▸ h.out y⟩
theorem exact_of [_root_.Cost.Data α] {y : α} {w : Val} (h : sized b y w) : exact y w := h.1
theorem evPair {α' γ' : Type} {y : α} {z : γ} {y' : α'} {z' : γ'} {r r' r₁ r₂} (h : Ev E v y' r₁ c m) (h' : Ev E v z' r₂ c' m')
    (e : ∀ w, r₁ y' w → r y w) (e' : ∀ w, r₂ z' w → r' z w) : Ev E v (y, z) (both r r') (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, g, p, p'⟩ => g ▸ ⟨e _ p, e' _ p'⟩

variable [L : Lends E x φ]
scoped instance {d : Dig} [h : Ev E v d (sized b) c m] : Ev E v (x.k.gen d) (sized (2 ^ 16)) (.comp (.box 8) c) (m + φ.μ + 1) :=
  h.comp fun _ e => e.1 ▸ L.gen d
scoped instance {e : B 1568} {k : Key} [h : WantCode E v (e, k) b c m] :
    Ev E v (x.k.enc e k) (sized (2 ^ 14)) (.comp (.box 10) c) (m + φ.μ + 1) := h.out.comp fun _ u => u.1 ▸ L.enc e k
scoped instance {d : B 3168} {e : B 1568} [h : WantCode E v (d, e) b c m] :
    Ev E v (x.k.dec d e) (sized 258) (.comp (.box 11) c) (m + φ.μ + 1) := h.out.comp fun _ u => u.1 ▸ L.dec d e
end Rime.Counted.Kem
