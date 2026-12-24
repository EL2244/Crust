import Cost.Proof.Leak.CodeExp
/-! # Code for draws from lists of weights -/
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
variable {E : Library} {v w : Val} {c c' : Code} {a b k m n : ℕ} {Q : Type} {R : Q → Type} {J : Port Q R}

/-- The sum of the weights and the running sums, the last first. -/
def sums (l : List ℕ) : ℕ × List ℕ := l.foldl (fun s w => (s.1 + w, (s.1 + w) :: s.2)) (0, [])
theorem sums_from (r : ℕ) : ∀ (l : List ℕ) (x : ℕ) (t : List ℕ), let s := l.foldl (fun s w => (s.1 + w, (s.1 + w) :: s.2)) (x, t)
    s.1 = x + l.sum ∧ s.2.countP (· ≤ r) = t.countP (· ≤ r) + if x ≤ r then place l (r - x) else 0
  | [], x, t => by simp [place]
  | w :: l, x, t => by
    obtain ⟨a, b⟩ := sums_from r l (x + w) ((x + w) :: t)
    refine ⟨by rw [List.foldl_cons, a, List.sum_cons]; omega, ?_⟩
    rw [List.foldl_cons, b, List.countP_cons, place, Nat.sub_add_eq]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
theorem sums_spec (l : List ℕ) (r : ℕ) : (sums l).1 = l.sum ∧ place l r = (sums l).2.countP (· ≤ r) := by
  have := sums_from r l 0 []; simp only [List.countP_nil, Nat.zero_le, if_true, Nat.zero_add, Nat.sub_zero] at this; exact ⟨this.1, this.2.symm⟩
abbrev summed (K : ℕ) : Rep (ℕ × List ℕ) := both (upto (2 ^ 656)) (many (sized 657) K)
theorem sums_made : Made 100 fun k => ∀ E (K : ℕ) l w, many weight K l w → K ≤ 2 ^ 15 → Ev E w (sums l) (summed K) k (K * 2800 + 100) :=
  ⟨_, fun E K l w p hK => by
    have s : K.size ≤ 16 := Nat.size_le.2 (by omega)
    let I (d : List ℕ) : Val → Prop := both (upto (d.length * one)) (many (sized 657) d.length) (sums d)
    have all := (ev_id (E := E) p).walk (x := ()) (s₀ := fun _ => I []) (e := sums l) (s₁ := summed K) (m'' := 2700) I
      (⟨_, _, rfl, ⟨⟨rfl, by simp [sums]⟩, many_nil.2 rfl⟩, le_rfl⟩ : Ev E _ () _ (.pair (.num 0) (.num 0)) _) (fun _ => id)
      (fun d y t e x s g g' => by
        let z := pair (pair w s) x
        have l₁ := done_lt e p.1
        have b₁ : (sums d).1 + y ≤ (d.length + 1) * one := by have := g'.1.2; have := g.2; rw [Nat.succ_mul]; omega
        have b₂ : (d.length + 1) * one < 2 ^ 656 := (Nat.mul_le_mul_right _ (show d.length + 1 ≤ 2 ^ 15 by omega)).trans_lt (by norm_num)
        have : Has _ y x := ⟨weight_sized g⟩
        have : Ev E z (sums d).1 (sized 657) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, g'.1.1 ▸ held_lt (by omega), le_rfl⟩
        have a := (inferInstance : Ev E z ((sums d).1 + y) (sized _) _ _)
        exact ((a.two (a.two (⟨_, _, rfl, g'.2, le_rfl⟩ : Ev E z (sums d).2 (many (sized 657) d.length) (.comp .snd (.comp .snd .fst)) 5))).as
          fun _ ⟨_, _, e, x₁, _, _, e', x₂, x₃⟩ => by
            subst e e'
            simp only [I, sums, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
            exact ⟨⟨x₁.1, b₁⟩, many.cons (x₂.1 ▸ held_lt (b₁.trans_lt b₂)) x₃⟩).le (by decide +kernel))
      fun s h => ⟨⟨h.1.1, h.1.2.trans ((Nat.mul_le_mul_right _ (p.1.trans hK)).trans (by norm_num))⟩, h.2.le (h.2.1.trans p.1)⟩
    exact all.le (by
      have := Nat.mul_le_mul_left K (show 2700 + K.size + 23 ≤ 2800 by omega)
      simp only [Nat.size_zero] at *; omega),
    Sized.out.trans (by decide +kernel)⟩
theorem ex_map {α β : Type} {p : Prog Q R α} {f : α → β} {r : Rep α} {r' : Rep β} {m' : ℕ} (h : Ex E 0 J v p r c m)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) r' c' m') : Ex E 0 J v (f <$> p) r' (.comp c' (.pair .id c)) (m + m' + 3) :=
  Ex.map (s := fun _ => r') (h := h) (h' := h')
theorem count_made : Made 80 fun k => ∀ E (K r : ℕ) (l : List ℕ) w u, many (sized 657) K l w.snd → sized 658 r u → K ≤ 2 ^ 15 →
    Ev E (pair w u) (l.countP fun y => decide (y ≤ r)) (upto K) k (K * 1420 + 100) :=
  ⟨_, fun E K r l w u p p' hK => by
    have s : K.size ≤ 16 := Nat.size_le.2 (by omega)
    have : Ev E (pair w u) l (many (sized 657) K) (.comp .snd .fst) 3 := ⟨_, _, rfl, p, le_rfl⟩
    have : Has _ r u := ⟨p'⟩
    exact (inferInstance : Ev E (pair w u) (l.countP fun y => decide (y ≤ r)) (upto K) _ _).le
      (le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left K (show _ ≤ 1420 by norm_num; omega)) _) _) (by omega)),
    Sized.out.trans (by decide +kernel)⟩
theorem pick_made : Made 150 fun k => ∀ (K : ℕ) (l : List ℕ) w, summed K (sums l) w → K ≤ 2 ^ 15 → Draws w (pick l) (upto K) k (K * 1420 + 4000) :=
  ⟨_, fun K l w p hK Q R J => by
    have t : Ev lib w l.sum (sized 658) .fst 1 := ⟨_, _, rfl, (sums_spec l 0).1 ▸ p.1.1 ▸ held_lt (p.1.2.trans_lt (by norm_num)), le_rfl⟩
    have : Up lib w (l.sum - 1 + 1) (2 ^ 656) _ _ := ⟨(inferInstance : Ev lib w (l.sum - 1 + 1) (sized _) _ _).upto (by
      have := p.1.2; rw [(sums_spec l 0).1] at this; have : 1 ≤ 2 ^ 656 := Nat.one_le_two_pow; omega)⟩
    have draw := (inferInstance : Ex lib 0 J w (sample (unif (Fin (l.sum - 1 + 1)))) (sized _) _ _).mono (r₁ := sized 658) (n' := 3000)
      (fun _ _ => sized_le (by decide +kernel)) (by decide +kernel)
    have all := ex_map (f := fun r : Fin (l.sum - 1 + 1) => place l r.val) (r' := upto K) draw fun z =>
      (sums_spec l z.a).2 ▸ count_made.spec lib K z.a.val _ w z.w p.2 z.ok hK
    exact (Ex.alike (alike_map _ _) all).mono (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem near_sized {z : ℤ} {k : ℕ} (h : z.natAbs < 2 ^ k) : sized (k + 4) z (code z) := ⟨rfl, code_int h⟩
/-- An integer of at most this size. -/
def near (n : ℕ) : Rep ℤ := fun z w => w = code z ∧ z.natAbs ≤ n
/-- On (the window, the sums). -/
theorem centred_made : Made 400 fun k => ∀ (T K : ℕ) l u w, sized 15 T u → summed K (sums l) w → K ≤ 2 * T + 1 → T < 2 ^ 14 →
    Draws (pair u w) (centred T l) (near (T + 1)) k (K * 1420 + 5000) :=
  ⟨_, fun T K l u w p p' hK hT Q R J => by
    have all := ex_map (f := fun i : ℕ => (i : ℤ) - T) (r' := near (T + 1)) (m' := 800) ((pick_made.spec K l w p' (by omega) Q R J).after (v := pair u w) (c' := .snd) (k := 1) rfl)
      fun z => by
        have : Has (sized 17) z.a z.w := ⟨z.ok.1 ▸ held_lt (by have := z.ok.2; omega)⟩; have : Has _ T u := ⟨p⟩
        exact ((inferInstance : Ev lib (pair (pair u w) z.w) ((z.a : ℤ) - T) (sized _) _ _).as fun _ q => ⟨q.1, by have := z.ok.2; omega⟩).le (by decide +kernel)
    exact (Ex.alike (alike_map _ _) all).mono (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩
/-- The window, from a fraction under 2^18 + 1. -/
theorem window_small {a d : ℕ} (h : a ≤ 2 ^ 18 * d) : window a d ≤ 14366 := by
  have : a / d ≤ 2 ^ 18 := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact h)
  have : Nat.sqrt (a / d) ≤ 512 := (Nat.sqrt_le_sqrt this).trans (by decide +kernel)
  unfold window; omega
theorem rootStep_made : Made 60 fun k => ∀ E (x i r : ℕ) w, sized 20 x w → i < 2 ^ 10 → r < 2 ^ 10 →
    Ev E (pair (pair w (num i)) (num r)) (if i * i ≤ x then i else r) (sized 11) k 300 :=
  ⟨_, fun E x i r w p hi hr => have : Has (sized 11) i (num i) := ⟨held_lt hi⟩; have : Has _ x w := ⟨p⟩; have : Has (sized 11) r (num r) := ⟨held_lt hr⟩
    Ev.mono (r := sized _) inferInstance (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem smallRoot_made : Made 100 fun k => ∀ E (x : ℕ) w, sized 20 x w → Ev E w x.sqrt (sized 11) k 500000 := by
  refine ⟨upTo 1024 (.num 0) rootStep_made.code, fun E x w p => ?_, Sized.out.trans (by decide +kernel)⟩
  have hx : x < 2 ^ 19 := below p
  have hs : x.sqrt < 2 ^ 10 := Nat.sqrt_lt'.2 (by omega)
  refine (Ev.upTo (n := 1024) (x := (0 : ℕ)) (m := 300) (fun i s => s = num (min (i - 1) x.sqrt)) (ev_num 0 1) (fun _ u => u.1) (fun i hi s h => ?_)
    fun s h => h ▸ (show min (1024 - 1) x.sqrt = x.sqrt by omega).symm ▸ held_lt hs).le (by decide +kernel)
  subst h
  refine (rootStep_made.spec E x i _ w p hi (by omega)).as fun _ u => u.1.trans (congrArg num ?_)
  simp only [← Nat.le_sqrt]; split_ifs <;> omega
theorem window_made : Made 250 fun k => ∀ E (a d : ℕ) u w, sized 1050 a u → sized 1050 d w → a ≤ 2 ^ 18 * d → Ev E (pair u w) (window a d) (sized 15) k 1700000 :=
  ⟨_, fun E a d u w p p' h => by
    have : Has _ a u := ⟨p⟩; have : Has _ d w := ⟨p'⟩
    have : a / d ≤ 2 ^ 18 := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact h)
    have r := ((inferInstance : Ev E (pair u w) (a / d) (sized _) _ _).comp fun z q => smallRoot_made.spec E (a / d) z (q.1 ▸ held_lt (by omega))).once
      (f := fun s => 28 * (s + 1) + 2) (r' := sized _) fun _ => inferInstance
    exact (r.as fun _ q => q.1 ▸ held_lt (k := 14) ((window_small h).trans_lt (by decide))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- One code for each place of the first part, and one for each place of the second. -/
def twice (c c' : Code) : Code := .comp (.comp (.pair (.comp .snd .fst) .snd) (.pair .id (times (.num (6 * 256)) (.num 0) (eachBody c'))))
  (.pair .id (times (.num (5 * 256)) (.num 0) (eachBody c)))
instance [h : Sized c a] [h' : Sized c' b] : Sized (twice c c') (a + b + 150) := ⟨by
  have := h.out; have := h'.out; unfold twice; exact Sized.out.trans (by norm_num [size_log]; omega)⟩
theorem ex_indep {p : Fin (5 * 256) → PMF ℤ} {p' : Fin (6 * 256) → PMF ℤ} {r : Rep ℤ} (h : ∀ i, Ex E 0 J (pair v (num i.val)) (sample (p i)) r c m)
    (h' : ∀ x i, Ex E 0 J (pair (pair v x) (num i.val)) (sample (p' i)) r c' m) :
    Ex E 0 J v (sample (indep₂ p p')) (both (table r) (table r)) (twice c c') (2816 * m + 300000) := by
  have one := Ex.alike (alike_each _ p) (Ex.each (E := E) (δ := 0) (J := J) (v := v) (c := c) (n := m) (f := fun i => sample (p i)) (s := fun _ => r) (hk := ⟨evFixedUpto⟩)
    (h := fun i => by rw [i.ok.1]; exact h i.a))
  have two (x : Val) := Ex.alike (alike_each _ p') (Ex.each (E := E) (δ := 0) (J := J) (v := pair v x) (c := c') (n := m) (f := fun i => sample (p' i)) (s := fun _ => r)
    (hk := ⟨evFixedUpto⟩) (h := fun i => by rw [i.ok.1]; exact h' x i.a))
  exact (Ex.alike (alike_bind _ _) (Nilas.ex_bind' one fun x => Ex.alike (alike_bind _ _) (Nilas.ex_bind' (two x.w) fun y => Ex.alike (.sure _ _)
    (Ex.pure (h := Short.ev_both (Short.ev_sf x.ok) (ev_snd y.ok)))))).mono (fun _ _ => id) (by norm_num [wd_eq, size_log]; omega)
end Cost.Leak
