import Common.Hops.Proof.Eval
import Cost.Proof.StepCase
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.BytesSig
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Library.Programs.Safe
open Classical Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {I Q α γ I' Q' α' : Type} {R : Q → Type} {δ : ℝ≥0∞} {E : Library} {v : Val} {c c' : Code} {b m m' n s f β π : ℕ}

theorem size_lit {n : ℕ} [n.AtLeastTwo] : Nat.size (no_index (OfNat.ofNat n)) = Nat.log 2 (OfNat.ofNat n) + 1 := by
  have : (OfNat.ofNat n : ℕ) ≠ 0 := by have := Nat.AtLeastTwo.prop (n := n); change n ≠ 0; omega
  rw [size_log, if_neg this]
theorem asked {J : Port Q R} {x : Q} {y : γ} {r : _root_.Cost.Rep γ} (h : Ev E v y r c n)
    (H : ∀ w, r y w → J.call x (.inl w) ∧ w.size ≤ s ∧ J.fee x ≤ f) : _root_.Cost.Ex E δ J v (call x) (J.reply x) (.comp .ask c) (n + s + f + 1) :=
  Ex.call (r := fun _ => r y) (h := h.as fun _ => id) (a := ⟨H⟩)
theorem onAsk {J : Port Q R} {x : Q} {p : R x → Prog Q R α} {r : _root_.Cost.Rep (R x)} {r' : _root_.Cost.Rep α} (h : _root_.Cost.Ex E δ J v (call x) r c n)
    (h' : ∀ z : Held r, _root_.Cost.Ex E δ J (pair v z.w) (p z.a) r' c' m) : _root_.Cost.Ex E δ J v (.ask x p) r' (.comp c' (.pair .id c)) (n + m + 3) :=
  Ex.bind (k := p) (f := fun _ => r') (h := h) (h' := h')
section
variable {J : Port Q R} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep γ} {c'' : Code} {n' : ℕ}
theorem evAs (e : γ) {e' : α} [h : Ev E v e r' c m] (hr : ∀ w, r' e w → r e' w) : Ev E v e' r c m := h.as hr
theorem evIte {P : Prop} {d : Decidable P} {x y : α} (h : Ev E v P (sized b) c m) (h' : P → Ev E v x r c' m')
    (h'' : ¬ P → Ev E v y r c'' n) : Ev E v (ite P x y) r (.ite c c' c'') (m + max m' n + 1) :=
  h.branch (fun _ => test_zero) (fun e => (if_pos e).symm ▸ h' e) fun e => (if_neg e).symm ▸ h'' e
theorem exLe {p : Prog Q R α} (h : _root_.Cost.Ex E δ J v p r c n) (e : n ≤ n') : _root_.Cost.Ex E δ J v p r c n' := h.mono (fun _ _ => id) e
theorem exAs (p' : Prog Q R α) {p : Prog Q R α} (e : p = p') (h : _root_.Cost.Ex E δ J v p' r c n) : _root_.Cost.Ex E δ J v p r c n := e ▸ h
theorem exPure {a : α} (h : Ev E v a r c n) : _root_.Cost.Ex E δ J v (pure a) r c n := Ex.pure
theorem exRet {a : α} (h : Ev E v a r c n) : _root_.Cost.Ex E δ J v (.ret a) r c n := Ex.pure
theorem exBind {p : Prog Q R α} {q : α → Prog Q R γ} (h : _root_.Cost.Ex E δ J v p r c n)
    (h' : ∀ z : Held r, _root_.Cost.Ex E δ J (pair v z.w) (q z.a) r' c' m) : _root_.Cost.Ex E δ J v (p >>= q) r' (.comp c' (.pair .id c)) (n + m + 3) :=
  Ex.bind (f := fun _ => r')
theorem exMap {p : Prog Q R α} {g : α → γ} (h : _root_.Cost.Ex E δ J v p r c n)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (g z.a) r' c' m) : _root_.Cost.Ex E δ J v (g <$> p) r' (.comp c' (.pair .id c)) (n + m + 3) :=
  Ex.map (s := fun _ => r')
theorem exDite {P : Prop} {d : Decidable P} {p : P → Prog Q R α} {p' : ¬ P → Prog Q R α} (h : Ev E v P (sized b) c n)
    (h' : ∀ e, _root_.Cost.Ex E δ J v (p e) r c' m) (h'' : ∀ e, _root_.Cost.Ex E δ J v (p' e) r c'' m') :
    _root_.Cost.Ex E δ J v (dite P p p') r (.ite c c' c'') (n + max m m' + 1) :=
  Ex.diteAny (d := ⟨d⟩) (f := fun _ => r) (f' := fun _ => r) (h' := fun e => h' e.down) (h'' := fun e => h'' e.down)
theorem exIte {P : Prop} {d : Decidable P} {p p' : Prog Q R α} (h : Ev E v P (sized b) c n)
    (h' : P → _root_.Cost.Ex E δ J v p r c' m) (h'' : ¬ P → _root_.Cost.Ex E δ J v p' r c'' m') :
    _root_.Cost.Ex E δ J v (ite P p p') r (.ite c c' c'') (n + max m m' + 1) := exDite h h' h''
end
theorem passed {J : Port Q R} {r : _root_.Cost.Rep α} {a : α} {w t : Val} (h : r a w) : _root_.Cost.Ex E δ J (pair w t) (pure a) r .fst 16 :=
  (Ex.pure (h := ⟨_, _, rfl, h, le_rfl⟩)).mono (fun _ _ => id) (by omega)

end Rime.Counted.Library.Programs.Safe
