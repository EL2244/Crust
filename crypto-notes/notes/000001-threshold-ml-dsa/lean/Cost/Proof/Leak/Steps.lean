import Cost.Proof.Leak.Begun
/-! # The two steps of the machine as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Val Cost.Mldsa Cost.Ladder
open Cost.Short (pairOf)
open Cost.Nilas (lib)
open Data (code)
open Cost.Short (sized_up)
open Cost.Nilas (ex_bind')
variable {Q α β : Type} {R : Q → Type} {J : Port Q R} {v : Val} {c c' : Code} {m m' : ℕ}

theorem draw_bind {p : PMF α} {f : α → PMF β} {r : Rep α} {r' : Rep β} (h : Ex lib 0 J v (sample p) r c m)
    (h' : ∀ z : Held r, Ex lib 0 J (pair v z.w) (sample (f z.a)) r' c' m') : Ex lib 0 J v (sample (p >>= f)) r' (.comp c' (.pair .id c)) (m + m' + 3) :=
  Ex.alike (alike_bind p f) (ex_bind' h h')
theorem draw_pure {x : α} {r : Rep α} (h : Ev lib v x r c m) : Ex lib 0 J v (sample (pure x)) r c m := Ex.alike (.sure _ _) (Ex.pure (h := h))
theorem pair_up {a b : ℕ} (h : a ≤ b) {x : Pair} {w} (p : pairOf a x w) : pairOf b x w := ⟨fun i => sized_up h (p.1 i), fun i => sized_up h (p.2 i)⟩
theorem hint_eq (x : Ask) (s : Mem) : hintBy x s = cellsBy 1 1 1 1 >>= fun g => (fun y : Pair × Mem =>
    aroundBy (4 * max x.k 1) 1 (4 * max x.k 1) 1 y.1 >>= fun z => pure (some z, y.2)) (centres x s g, after x s g) := by rw [hintBy]
theorem hint_window {k : ℕ} (h : k ≤ 128) : window (4 * max k 1) 1 ≤ 646 := by
  have : Nat.sqrt (4 * max k 1 / 1) < 23 := Nat.sqrt_lt.2 (by omega)
  unfold window; omega
theorem start_windows (large : Bool) : let a := (left large).1; let d := (left large).2
    window (4096 * 50 - 25 * 625) 25 ≤ 2500 ∧ window (4096 * 10 * d - 25 * a) (25 * d) ≤ 2500 ∧ 4096 * 10 * d - 25 * a < 2 ^ 24 ∧ 0 < 25 * d ∧
    4 * (25 * d) ≤ 4096 * 10 * d - 25 * a ∧ (code (4096 * 50 - 25 * 625, (25 : ℕ), 4096 * 10 * d - 25 * a, 25 * d)).size ≤ 60 := by
  cases large <;> decide +kernel
theorem add_made : Made 600 fun c => ∀ (x y : Pair) u w, pairOf 20 x u → pairOf 20 y w → Ev lib (pair u w) (x + y) (pairOf 28) c (2 ^ 23) :=
  ⟨_, fun x y u w p p' => have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    Ev.mono (r := pairOf 22) (inferInstance : Ev lib (pair u w) ((fun i => x.1 i + y.1 i, fun i => x.2 i + y.2 i) : Pair) _ _ _) (fun _ => pair_up (by decide))
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
attribute [local irreducible] aroundBy cellsBy centres after begun restAt' window base frac hintBy
theorem draw_once {x : α} (f : α → PMF β) {r : Rep α} {r' : Rep β} (h : Ev lib v x r c m) (h' : ∀ z : Held r, Ex lib 0 J (pair v z.w) (sample (f z.a)) r' c' m') :
    Ex lib 0 J v (sample (f x)) r' (.comp c' (.pair .id c)) (m + m' + 3) := Ex.once (fun y => sample (f y)) h h'
theorem hintCode (cells : CellsCode) (around : AroundCode) (step : StepCode) : HintCode := by
  have C := cells (1, 1, 1, 1) (by simp)
  have around : Made (2 ^ 13) _ := around; have step : Made (2 ^ 19) _ := step
  apply Exists.intro
  refine ⟨fun x s u w hx pu pw Q R J => ?_, ?_⟩
  · let v := pair (pair (num x.T) (pair (num x.k) u)) w
    have k : x.k ≤ 128 := hx.2.1
    have last := fun (g : Held (pairOf 530)) (y : Held (both (pairOf 650) mem : Rep (Pair × Mem))) =>
      let v' := pair (pair v g.w) y.w
      have K : Ev lib v' x.k (sized 9) (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 :=
        ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (show x.k < 2 ^ 8 by omega))⟩, le_rfl⟩
      have N : Ev lib v' () (fun _ z => z = code (4 * max x.k 1, (1 : ℕ), 4 * max x.k 1, (1 : ℕ))) _ _ :=
        (inferInstance : Ev lib v' (4 * max x.k 1) (sized _) _ _).comp fun a p =>
          (⟨pair a (pair (num 1) (pair a (num 1))), 9, rfl, by rw [p.1]; rfl, le_rfl⟩ : Ev lib a () _ (.pair .id (.pair (.num 1) (.pair .id (.num 1)))) 9)
      have U : Ev lib v' y.a.1 (pairOf 650) (.comp .fst .snd) 3 := ⟨_, _, rfl, y.ok.1, le_rfl⟩
      have A : Ex lib 0 J v' (sample (aroundBy (4 * max x.k 1) 1 (4 * max x.k 1) 1 y.a.1)) (pairOf 140) _ _ := Ex.from (N.two U) fun _ ⟨a, b, e, p, p'⟩ => by
        rw [e, p]
        exact around.spec _ _ _ _ 646 650 y.a.1 b (by omega) (by omega) one_pos (by omega) one_pos (by omega) (hint_window k) (hint_window k) (by decide) (by decide) le_rfl p' Q R J
      draw_bind (f := fun z => pure (some z, y.a.2)) A fun z => draw_pure (⟨pair (pair (num 1) z.w) y.w.snd, 10, rfl, ⟨⟨rfl, z.ok⟩, y.ok.2⟩, le_rfl⟩ :
        Ev lib (pair v' z.w) (some z.a, y.a.2) (both (maybe (pairOf 140)) mem) (.pair (.pair (.num 1) .snd) (.comp .snd (.comp .snd .fst))) 10)
    rw [hint_eq]
    exact (draw_bind (C.spec v Q R J) fun g => draw_once (r := both (pairOf 650) mem) (fun y : Pair × Mem =>
      aroundBy (4 * max x.k 1) 1 (4 * max x.k 1) 1 y.1 >>= fun z => pure (some z, y.2)) (evAfter (c' := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (k := 9)
      (step.spec x s g.a u w g.w hx pu pw g.ok) rfl) (last g)).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem startCode (cells : CellsCode) (around : AroundCode) (rest : RestCode) (begins : BegunCode) : StartCode := fun large => by
  have C := cells (625, 1, (left large).1, (left large).2) (by cases large <;> simp [left])
  have around : Made (2 ^ 13) _ := around
  have S : Made (2 ^ 13) _ := rest large; obtain ⟨F, B⟩ := begins large
  obtain ⟨w₁, w₂, h₁, h₂, h₃, h₄⟩ := start_windows large
  let n : ℕ × ℕ × ℕ × ℕ := (4096 * 50 - 25 * 625, 25, 4096 * 10 * (left large).2 - 25 * (left large).1, 25 * (left large).2)
  have : Sized (quote (code n)) 60 := ⟨(size_quote _).trans_le h₄⟩
  apply Exists.intro
  refine ⟨fun v Q R J => ?_, ?_⟩
  · have last := fun (g : Held (pairOf 530)) (ν : Held (pairOf 20)) =>
      let v' := pair (pair v g.w) ν.w
      have N : Ev lib v' () (fun _ z => z = code n) (quote (code n)) 60 := ⟨_, _, run_quote _ _ _, rfl, h₄⟩
      have U := evAfter (v := v') (c' := .comp .snd .fst) (k := 3) (F.spec g.a g.w g.ok) rfl
      have A : Ex lib 0 J v' (sample (aroundBy n.1 n.2.1 n.2.2.1 n.2.2.2 (fun i => frac (g.a.1 i), fun i => frac (g.a.2 i)))) (pairOf 20) _ _ :=
        Ex.from (N.two U) fun _ ⟨a, b, e, p, p'⟩ => by
          rw [e, p]
          exact around.spec _ _ _ _ 2500 530 _ b (by decide) h₁ (by decide) (by decide) h₂ h₃ w₁ w₂ (by decide) le_rfl (by decide) p' Q R J
      draw_bind (f := fun j => pure (ν.a + j, begun large j g.a)) A fun j => draw_pure (ev_pair
        (evAfter (c' := .pair (.comp .snd .fst) .snd) (k := 5) (add_made.spec ν.a j.a ν.w j.w ν.ok j.ok) rfl)
        (evAfter (c' := .pair .snd (.comp .snd (.comp .fst .fst))) (k := 7) (B.spec j.a g.a j.w g.w j.ok g.ok) rfl))
    rw [startBy]
    exact (draw_bind (C.spec v Q R J) fun g => draw_bind ((S.spec g.a g.w g.ok Q R J).after (v := pair v g.w) (c' := .snd) (k := 1) rfl) (last g)).mono
      (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Leak
