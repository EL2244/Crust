import Graupel.Adaptive.Keygen.Witness.NetPlan
import Graupel.Keygen.Whole.Witness.RelayRates
/-! # The counts of the coordinator on the lattice engine -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole.Relay.Rates (cost take_calls)
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {o : Move T N F → Bool} {a b : ℕ}

/-- The mark o weighs b on oracles and streams, a on replies, falls and passes, and nothing on the other moves. -/
structure Weighs (o : Move T N F → Bool) (a b : ℕ) : Prop where
  ask : ∀ z, (o (.base (.move (.oracle z)))).toNat ≤ b
  stream : ∀ z, (o (.base (.stream z))).toNat ≤ b
  reply : ∀ i r O u, (o (.base (.reply i r O u))).toNat ≤ a
  fall : ∀ i, (o (.base (.fall i))).toNat ≤ a
  pass : ∀ d, (o (.pass d)).toNat ≤ a
  start : ∀ j, o (.start j) = false
  step : ∀ j i r x, o (.reply j i r x) = false
  coin : ∀ e d, o (.coin e d) = false
  tape : ∀ j, o (.tape j) = false
theorem calls_move {x : Move T N F} {k} (h : (o x).toNat ≤ k) : (move T N D F x).Calls o k := (Prog.Calls.call x).mono h
theorem calls_free {x : Move T N F} (h : o x = false) : (move T N D F x).Calls o 0 := calls_move (by rw [h]; rfl)
theorem calls_fold {Q β ι : Type} {R : Q → Type} {o : Q → Bool} {f : β → ι → Prog Q R β} (h : ∀ z x, (f z x).Calls o 0) :
    ∀ (l : List ι) z, (l.foldlM f z).Calls o 0
  | [], _ => trivial
  | x :: l, z => by rw [List.foldlM_cons]; exact (h z x).bind (calls_fold h l)
theorem each_free {Q β : Type} {R : Q → Type} {o : Q → Bool} {n : ℕ} {f : Fin n → Prog Q R β} (h : ∀ i, (f i).Calls o 0) :
    (each n f).Calls o 0 := (Prog.Calls.each h).mono (Nat.mul_zero n).le
variable (w : Weighs o a b)
include w
theorem calls_round (L S z i) : (round T N D F L S z i).Calls o 0 := by
  unfold round
  refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => Prog.Calls.bind (a := 0) (b := 0)
    (each_free fun j => .ite (.map (.sample _ _)) (.ite (.map (calls_free (w.step ..))) (.pure ..))) fun _ => .pure ..
  cases opens i
  exacts [.pure .., calls_free (w.coin ..)]
theorem calls_falls (s S z) : (falls T N D F s S z).Calls o (N * a) :=
  .map (Prog.Calls.each fun _ => .ite ((Prog.Calls.pure ..).mono (Nat.zero_le _))
    ((calls_move (w.fall _)).bind (b := 0) fun _ => (calls_free (w.tape _)).bind (b := 0) fun _ => .pure ..))
theorem calls_asks {α : Type} {p : Keygen.Whole.Code α} {n} (h : p.Calls (fun _ => true) n) : (asks T N D F p).Calls o (b * n) := by
  refine Prog.Calls.via ?_ h
  rintro (z | z)
  exacts [calls_move ((w.ask _).trans (mul_one b).ge), calls_move ((w.stream _).trans (mul_one b).ge)]
theorem calls_closing (C y x) : (closing T N D F C y x).Calls o (1280 * a + 6 * b) := by
  have one (O ι v r) : (deliver T N D F O ι v r).Calls o (128 * a + b * cost ι) := by
    unfold deliver
    refine Prog.Calls.bind (Prog.Calls.each fun i => calls_move (w.reply ..)) fun _ => ?_
    exact Prog.Calls.bind (b := 0) (calls_asks w (take_calls ..)) fun _ => Prog.Calls.pure ..
  unfold closing
  refine ((one _ 22 ..).bind fun _ => (one _ 23 ..).bind fun _ =>
    (one _ 24 ..).bind fun _ => (one _ 25 ..).bind fun _ => (one _ 26 ..).bind fun _ => (one _ 27 ..).bind fun _ =>
    (one _ 28 ..).bind fun _ => (one _ 29 ..).bind fun _ => (one _ 30 ..).bind fun _ => (one _ 31 ..).map).mono ?_
  simp [cost]; omega
theorem calls_breaking (pk msg) : (breaking T N D F pk msg).Calls o (4 * b) :=
  Prog.Calls.mono ((calls_move (w.ask _)).bind fun _ => (calls_move (w.ask _)).bind fun _ =>
    (calls_move (w.ask _)).bind fun _ => (calls_move (w.ask _)).bind (b := 0) fun _ => Prog.Calls.pure ..) (by omega)
theorem calls_forging (S ι msg s) : (forging T N D F S ι msg s).Calls o ((1281 + N) * a + 10 * b) := by
  have first : (starts T N D F).Calls o 0 := .map (each_free fun j => calls_free (w.start j))
  unfold forging
  refine (first.bind fun _ => (calls_fold (calls_round w _ _) _ _).bind fun _ => (calls_falls w ..).bind fun _ =>
    (calls_fold (calls_round w _ _) _ _).bind fun _ => (calls_move (w.pass _)).bind fun _ => (calls_closing w ..).bind fun _ =>
      calls_breaking w _ msg).mono (le_of_eq ?_)
  ring
omit w
theorem capped : Capped := fun T N D E F S ι msg s =>
  ⟨((calls_forging (a := 0) (b := 1) (by constructor <;> intros <;> rfl) S ι msg s).mono (by omega)).law,
    ((calls_forging (a := 1) (b := 0) (by constructor <;> intros <;> rfl) S ι msg s).mono (by omega)).law⟩
end Graupel.Adaptive.Keygen.Net.Control
