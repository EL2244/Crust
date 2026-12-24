import MoulinMajority.Counted.Proof.Programs.AlgVals
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Early
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}

theorem sum_le {x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : N * a + x ≤ N * b + y := Nat.add_le_add (Nat.mul_le_mul_left N h) h'
theorem mulN_made : Made 20 fun g => ∀ E (z : Held (_root_.Cost.both fp fp)), Ev E z.w (z.a.1.val * z.a.2.val) (sized 90) g 2040 :=
  ⟨_, fun _ _ => Ev.le ev_into (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem castP_made : Made 100 fun g => ∀ E (z : Held (sized 104 : _root_.Cost.Rep ℕ)), Ev E z.w (z.a : Fp) fp g 4800 :=
  ⟨_, fun _ _ => Ev.le ev_into (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev dotCode (d c : Code) : Code :=
  .comp castP_made.code (upToBy d (.num 0) (.comp (.op .add) (.pair .snd (.comp (.comp mulN_made.code c) .fst))))
theorem ev_dot {f f' : ℕ → Fp} (hn : Ev E v n (upto N) d j) (hN : N < 2 ^ 13)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a, f' i.a) (_root_.Cost.both fp fp) c m) :
    Ev E v (∑ i ∈ range n, f i * f' i) fp (dotCode d c) (N * (m + 2290) + j + 4820) := by
  have hs : N.size ≤ 13 := Nat.size_le.2 hN
  have := wd_eq N
  have h1 := evSumNat (f := fun i : Fin n => (f i).val * (f' i).val) (hn := ⟨hn⟩)
    (h := onFin (f := fun i => (f i).val * (f' i).val) hn.most fun i l => (h i l).comp fun u p => mulN_made.spec E ⟨_, u, p⟩)
  refine ((call1 (f := fun a : ℕ => (a : Fp)) (castP_made.spec E) (h1.as (r' := sized 104) fun _ => sized_le (by omega))).as fun _ p => ?_).le (by
    simp only [Nat.add_assoc]; exact sum_le (by omega) (by omega))
  simpa [sum_range] using p
end MoulinMajority.Counted.Programs.Early
