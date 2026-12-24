import Rime.Counted.Proof.Upper.Start
import Rime.Counted.Witness.Proof.Code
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
theorem iteThen {Q : Type} {R : Q → Type} {J : Port Q R} {P : Prop} {d : Decidable P} {y z : OptionT (Prog Q R) α} {r} (h : Ev E v P (sized b) c n)
    (h' : P → _root_.Cost.Ex E δ J v y.run (maybe r) c' n') (h'' : ¬ P → _root_.Cost.Ex E δ J v z.run (maybe r) c'' n'') :
    _root_.Cost.Ex E δ J v (@ite _ P d y z).run (maybe r) (.ite c c' c'') (n + max n' n'' + 1) := by
  refine ⟨Sim.test h (fun j hj g => ?_) fun j hj g => ?_⟩
  · rw [if_pos g]; exact (h' g).out.mono fun _ _ _ u => ⟨u.1, by have := u.2; simp only; omega⟩
  · rw [if_neg g]; exact (h'' g).out.mono fun _ _ _ u => ⟨u.1, by have := u.2; simp only; omega⟩
omit U L in
theorem sub {Q : Type} {R : Q → Type} {J : Port Q R} {y : Prog Q R α} {r r'} (h : _root_.Cost.Ex E δ J v y r c n) [s : _root_.Cost.Sub r r'] : _root_.Cost.Ex E δ J v y r' c n :=
  h.mono s.out le_rfl
def fresh (ms : Party x.G → ℕ) (e : Party x.G → FirstEntry) (f : Party x.G → Option (SecondEntry x.G)) : Keygen.Run x.G :=
  ⟨ms, e, f, none, fun _ => none, fun _ _ => [], none, false, none, fun _ => none, false⟩
instance evFresh {ms e f} [h : Ev E v ms (listed (sized 301)) c n] [h' : Ev E v e (listed one) c' n'] [h'' : Ev E v f (table (maybe (sized 12805))) c'' n''] :
    Ev E v (fresh (x := x) ms e f) runAt (.pair c (.pair c' (.pair c'' (.num 0)))) (n + (n' + (n'' + 1 + 1) + 1) + 1) :=
  (evBoth h (evBoth h' (evBoth h'' (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E v () (fun _ w => w = num 0) (.num 0) 1)))).as fun _ ⟨a, b, d, g⟩ =>
    ⟨a, b, d, g ▸ ⟨rfl, fun _ => get_zero _, fun _ _ => by rw [show (num 0).snd.snd.fst = num 0 from rfl, get_zero, get_zero]; exact many_nil.2 rfl, rfl,
      ⟨rfl, by decide⟩, rfl, fun _ => get_zero _, rfl, by decide⟩⟩
instance evZeros {k : ℕ} [u : Le k 64] : Ev E v (0 : Party x.G → B k) (sized (5 * (8 * k + 3) + 1)) (Protocol.fixed (0 : Party x.G → B k) (5 * (8 * k + 3) + 1))
    (5 * (8 * k + 3) + 1) := ev_fixed (Snug.out (E := E) _) ⟨rfl, Snug.out (E := E) _⟩

def Early (s : Keygen.Up x.T) (e : Party x.G → FirstEntry) (j : Party x.G) (n : ℕ) : Prop :=
  ∃ y ∈ s.insts[n]?, y.1 = j ∧ ∃ a ∈ y.2, IsOne a ∨ ∃ z ∈ twoOf a, z.1 = e
def secondAt (s : Keygen.Up x.T) (n : ℕ) : Option (SecondEntry x.G) := s.insts[n]?.bind fun y => y.2.bind fun a => (twoOf a).map (·.2)
def naming (i : Party x.G) (s : Keygen.Up x.T) (V : Dig) (e : Party x.G → FirstEntry) (ms : Party x.G → ℕ) : W x.T (Key × Option (Keygen.Run x.G)) := do
  Keygen.keep (∀ j, Honest j → ¬ j = i → Early s e j (ms j))
  OptionT.mk (call (Op.star ms))
  let cs ← (parties x.G).mapM fun j => if Honest j ∧ ¬ j = i then text j (ms j) (H (.dealDraw 0 .coin)) else pure 0
  let c ← OptionT.mk (call (Op.toss V (fun j => cs.getD j 0) fun j => (e j).coin))
  pure (c, some (fresh ms e fun j => secondAt s (ms j)))
def unnamed (V : Dig) (e : Party x.G → FirstEntry) : W x.T (Key × Option (Keygen.Run x.G)) := do
  (parties x.G).forM fun j => OptionT.mk (call (Op.watch (e j).nonce))
  pure (← OptionT.mk (call (Op.toss V 0 0)), none)
omit U L in
theorem found_eq (i : Party x.G) (m : ℕ) (s : Keygen.Up x.T) (V : Dig) (e : Party x.G → FirstEntry) : found i m s V e =
    if ∀ j, Honest j → (j, e j) ∈ s.firsts then naming i s V e fun j => if j = i then m else s.firsts.idxOf (j, e j) else unnamed V e := by
  unfold found naming unnamed fresh
  dsimp only
  congr 3
  · refine propext (forall₃_congr fun j _ _ => ?_)
    unfold Early
    generalize s.insts[if j = i then m else s.firsts.idxOf (j, e j)]? = o
    rcases o with _ | ⟨k, _ | a⟩
    · simp
    · simp
    · cases a <;> simp [IsOne, twoOf]
  · refine funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun cs => congrArg _ (funext fun c => ?_)))
    congr; funext j
    unfold secondAt
    generalize s.insts[if j = i then m else s.firsts.idxOf (j, e j)]? = o
    rcases o with _ | ⟨k, _ | a⟩
    · rfl
    · rfl
    · cases a <;> rfl
def namingP (x : Caps) : Price := { a := 167000, op := 7, call := 5, bit := 2650 }
theorem naming_made (x : Caps) : Made 2820 fun c => Given x fun E φ θ δ J => ∀ j (i : Party x.G) (s : Keygen.Up x.T) V e ms t u w o y
    [Has (sized 4) i t] [Has (state θ φ j) s u] [Has (sized 514) V w] [Has (listed one) e o] [Has (listed (sized 301)) ms y],
    _root_.Cost.Ex E δ J (pair (pair t (pair u w)) (pair o y)) (naming i s V e ms).run (maybe (both (sized 258) (maybe runAt))) c ((namingP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U j i s V e ms t u w o y _ _ _ _ _ => ?_, ?_⟩
  · unfold naming Early secondAt
    apply Ex.mono
    · apply keepThen
      · exact inferInstance
      intro _
      apply bindThen
      · exact inferInstance
      intro _
      apply bindThen
      · exact inferInstance
      intro _
      apply bindThen
      · exact inferInstance
      intro _
      exact inferInstance
    · exact fun _ _ h => h
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [namingP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance exNaming {s : Keygen.Up x.T} {V e ms} [h : Ev E v i (sized a) c n] [h' : Ev E v s (state θ φ k) c' n'] [h'' : Ev E v V (sized a') c'' n'']
    [h₁ : Ev E v e (listed one) c₁ n₁] [h₂ : Ev E v ms (listed (sized b)) c₂ n₂] [u : Le b 301] :
    _root_.Cost.Ex E δ J v (naming i s V e ms).run (maybe (both (sized 258) (maybe runAt))) (.comp (naming_made x).code (.pair (.pair c (.pair c' c'')) (.pair c₁ c₂)))
                  (n + (n' + n'' + 1) + 1 + (n₁ + n₂ + 1) + 1 + ((namingP x).at φ) + 1) :=
  Ex.from ((h.two (h'.two h'')).two (h₁.two h₂)) fun _ ⟨_, _, e₀, ⟨t, _, e₁, g₁, u, w, e₂, g₂, g₃⟩, o, y, e₃, g₄, g₅⟩ => e₀ ▸ e₁ ▸ e₂ ▸ e₃ ▸
    have : Has (sized 4) i t := ⟨g₁.1, g₁.1 ▸ Snug.out (E := E) i⟩; have := Has.mk g₂; have : Has (sized 514) V w := ⟨g₃.1, g₃.1 ▸ (fits V).2⟩
    have := Has.mk g₄; have : Has (listed (sized 301)) ms y := ⟨Sub.out _ _ g₅⟩
    (naming_made x).spec E φ θ δ J k i s V e ms t u w o y
def foundP (x : Caps) : Price := { a := 226000, op := 7, call := 5, bit := 2650 }
theorem found_made (x : Caps) : Made 7320 fun c => Given x fun E φ θ δ J => ∀ j (i : Party x.G) (m : ℕ) (s : Keygen.Up x.T) V e t u w o y
    [Has (sized 4) i t] [Has (sized 301) m u] [Has (state θ φ j) s w] [Has (sized 514) V o] [Has (listed one) e y],
    _root_.Cost.Ex E δ J (pair (pair t (pair u w)) (pair o y)) (found i m s V e).run (maybe (both (sized 258) (maybe runAt))) c ((foundP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U j i m s V e t u w o y _ _ _ _ _ => ?_, ?_⟩
  · rw [found_eq]; unfold unnamed
    apply Ex.mono (r := maybe (both (sized 258) (maybe runAt)))
    · apply iteThen
      · exact inferInstance
      · exact fun _ => exNaming (h₂ := evListed (h := inferInstance))
      · exact fun _ => sub inferInstance
    · exact fun _ _ h => h
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [foundP, namingP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
