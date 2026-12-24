import Rime.Counted.Proof.Upper.One
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Protocol
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' c₁ c₂ c₃ c₄ : Code} {a a' b k m n n' n'' n₁ n₂ n₃ n₄ s : ℕ}
  {α β : Type} {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {i j : Party x.G}

omit U L in
theorem evSome' {y : α} {r} (h : Ev E v y r c n) : Ev E v (some y) (maybe r) (.pair (.num 1) c) (n + 3) := inferInstance
omit U L in
theorem small [_root_.Cost.Data α] {y : α} (h : Ev E v y (sized a) c n) (g : a ≤ b) : Ev E v y (sized b) c n := h.as fun _ => sized_le g
instance (priority := 460) sizedParcel {y : B 1568 × List Key} [h : Ev E v y (both (sized 12546) payloads) c n] :
    Ev E v y (sized 16433) (.comp (.pair .fst .snd) c) (n + 4) :=
  (h.comp (m' := 3) fun w g => ⟨_, _, rfl, ⟨by rw [g.1.1, g.2.1]; rfl, by
    have := short_size (E := E) g.2.2; have := g.1.2; rw [← g.2.1] at *; simp only [Val.size]; omega⟩, le_rfl⟩).le (by omega)
omit U L in
theorem mapThen {Q : Type} {R : Q → Type} {J : Port Q R} {y : OptionT (Prog Q R) α} {f : α → β} {T}
    (h : _root_.Cost.Ex E δ J v (y >>= fun a => pure (f a)).run T c n) : _root_.Cost.Ex E δ J v (f <$> y).run T c n := optMap
include U L in
theorem textOf {y : Y x.T α} {T} (h : _root_.Cost.Ex E δ (textPort θ φ) v y.run T c n) [hi : Ev E v i (sized a) c' n'] [hm : Ev E v m (sized 301) c'' n''] :
    _root_.Cost.Ex E δ J v (text i m y).run T (viaCode c (.pair c' c'') (routing x)) (n + (n' + n'' + 1) + 6) := exText
omit U L in
theorem done {Q : Type} {R : Q → Type} {J : Port Q R} {y : α} {r} (h : Ev E v y r c n) :
    _root_.Cost.Ex E δ J v (pure y : OptionT (Prog Q R) α).run (maybe r) (.pair (.num 1) c) (n + 3) := Ex.optPure (h := Ex.pure (h := evSome' h))
include U in
theorem keepI {P : Prop} {y : W x.T β} {r : _root_.Cost.Rep β} [h : WantCode E v P b c m] (h' : P → _root_.Cost.Ex E δ J v y.run (maybe r) c' n) :
    _root_.Cost.Ex E δ J v (Keygen.keep P >>= fun _ => y).run (maybe r) (.ite c c' quitC) (m + max n (20 + φ.op) + 1) := keepThen h.out h'
omit U L in
theorem iteI {Q : Type} {R : Q → Type} {J : Port Q R} {P : Prop} {d : Decidable P} {y z : OptionT (Prog Q R) α} {r} [h : WantCode E v P b c n]
    (h' : P → _root_.Cost.Ex E δ J v y.run (maybe r) c' n') (h'' : ¬ P → _root_.Cost.Ex E δ J v z.run (maybe r) c'' n'') :
    _root_.Cost.Ex E δ J v (@ite _ P d y z).run (maybe r) (.ite c c' c'') (n + max n' n'' + 1) := iteThen h.out h' h''
end Rime.Counted.Upper
