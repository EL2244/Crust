import Glaze.Game.Proof.Line.Plan
/-! # Code for products, quotients and the logarithm of the specification -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.SpecCode
open Common hiding Vec
open Classical Cost Cost.Val
open Cost.Leak (near_sized held_lt below)
open Cost.Short (ev_both)
open Cost.Nilas (lib ex_bind')
open Data (code)
variable {E : Library} {v w : Val} {c c' : Cost.Code} {a b k m m' n : ℕ} {x y : ℤ}

theorem held {z : ℤ} (h : z.natAbs < 2 ^ k) (u : sized a z w) : sized (k + 4) z w := u.1 ▸ near_sized h

/-! ## Products and quotients -/
theorem times_le {A B C : ℕ} (h : x.natAbs ≤ A) (h' : y.natAbs ≤ B) (e : A * B ≤ C * 2 ^ 48) : (Spec.times x y).natAbs ≤ C := by
  have := (Int.natAbs_mul x y).le.trans ((Nat.mul_le_mul h h').trans e)
  unfold Spec.times; generalize x * y = p at *; omega
theorem times_made : Cost.Made 420 fun g => ∀ E (x y : ℤ) u w, sized 60 x u → sized 60 y w →
    Ev E (.pair u w) (Spec.times x y) (sized 80) g 16000 :=
  ⟨_, fun E x y u w p p' => have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    Ev.mono (r := sized _) (by unfold Spec.times; infer_instance) (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance evTimes {s s'} [h : Ev E v x s c m] [e : Sub s (sized 60)] [h' : Ev E v y s' c' m'] [e' : Sub s' (sized 60)] :
    Ev E v (Spec.times x y) (sized 80) (.comp times_made.code (.pair c c')) (m + m' + 1 + 16000 + 1) :=
  h.via h' fun u w p p' => times_made.spec E x y u w (e.out _ _ p) (e'.out _ _ p')
theorem tdiv_eq (x y : ℤ) : Cost.signed (Odds x y) (x.natAbs / y.natAbs) = x.tdiv y := by
  unfold Cost.signed
  cases x <;> cases y <;> simp [Int.tdiv, Odds, Int.negSucc_lt_zero] <;> rfl
theorem tdiv_made : Cost.Made 70 (Binary Int.tdiv (fun a _ => a + 1) fun a b => a * b + 60) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (.pair u w) (Cost.signed (Odds x y) (x.natAbs / y.natAbs)) _ _ _)
    rw [tdiv_eq] at h
    have := size_int x; have := size_int (x.tdiv y); have := p.1 ▸ p.2
    have := Nat.size_le_size (Int.natAbs_tdiv_le_natAbs x y)
    exact (h.tight (by beta_reduce; omega)).le (by beta_reduce; omega), Sized.out.trans (by decide +kernel)⟩
instance evTdiv [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (x.tdiv y) (sized (a + 1)) (.comp tdiv_made.code (.pair c c')) (m + m' + 1 + (a * b + 60) + 1) := h.via h' (tdiv_made.spec a b E x y)

/-! ## The logarithm -/
def lnStep (q : ℤ) (i : ℕ) (s : ℤ × ℤ) : ℤ × ℤ := (s.1 + s.2.tdiv (2 * i + 1 : ℕ), Spec.times s.2 q)
def lnUp (t q : ℤ) : ℕ → ℤ × ℤ | 0 => (0, t) | i + 1 => lnStep q i (lnUp t q i)
theorem lnUp_eq (t : ℤ) : ∀ n, (List.range n).foldl (fun (s, u) (i : ℕ) => (s + u.tdiv (2 * i + 1), Spec.times u (Spec.times t t))) ((0, t) : ℤ × ℤ) =
    lnUp t (Spec.times t t) n
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.foldl_append, lnUp_eq t n, lnUp, lnStep]; push_cast; rfl
theorem lnUp_le {t q : ℤ} (h : t.natAbs ≤ 2 ^ 48) (h' : q.natAbs ≤ 2 ^ 48) : ∀ i, (lnUp t q i).1.natAbs ≤ i * 2 ^ 48 ∧ (lnUp t q i).2.natAbs ≤ 2 ^ 48
  | 0 => ⟨by simp [lnUp], h⟩
  | i + 1 => by
    obtain ⟨l, l'⟩ := lnUp_le h h' i
    have := Int.natAbs_tdiv_le_natAbs (lnUp t q i).2 (2 * i + 1 : ℕ)
    exact ⟨(Int.natAbs_add_le ..).trans (by omega), times_le l' h' le_rfl⟩
theorem lnStep_made : Cost.Made 700 fun g => ∀ E (q : ℤ) (i : ℕ) s z u w, sized 60 q u → i < 16 → both (sized 60) (sized 60) s w →
    Ev E (.pair (.pair (.pair z u) (num i)) w) (lnStep q i s) (both (sized 80) (sized 80)) g 20000 :=
  ⟨_, fun E q i s z u w p hi p' => have : Has _ q u := ⟨p⟩; have : Has _ s w := ⟨p'⟩; have : Has (sized 5) i (num i) := ⟨held_lt (k := 4) hi⟩
    Ev.mono (r := both (sized _) (sized _)) (by unfold lnStep; infer_instance)
      (fun _ z => ⟨sized_le (by decide +kernel) z.1, sized_le (by decide +kernel) z.2⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem lnSum_made : Cost.Made 1200 fun g => ∀ E (t : ℤ) w, sized 60 t w → t.natAbs ≤ 2 ^ 48 →
    Ev E w (lnUp t (Spec.times t t) 16).1 (sized 60) g 340000 :=
  ⟨_, fun E t w p ht => by
    have : Has _ t w := ⟨p⟩
    have hq := times_le ht ht le_rfl
    have fit (i) (hi : i ≤ 16) (s : Val) (h : both (sized 80) (sized 80) (lnUp t (Spec.times t t) i) s) :
        both (sized 60) (sized 60) (lnUp t (Spec.times t t) i) s := by
      obtain ⟨l, l'⟩ := lnUp_le ht hq i
      exact ⟨held (k := 56) (by omega) h.1, held (k := 56) (by omega) h.2⟩
    have all := (inferInstance : Ev E w (Spec.times t t) _ _ _).keep fun z q =>
      Ev.upTo (n := 16) (m := 20000) (fun i => both (sized 60) (sized 60) (lnUp t (Spec.times t t) i))
        (inferInstance : Ev E (.pair w z) ((0 : ℤ), t) _ _ _) (fun _ h => ⟨sized_le (by decide) h.1, h.2⟩)
        (fun i hi s h => (lnStep_made.spec E _ i _ w z s (held (k := 56) (by omega) q) hi h).as fun _ y => fit (i + 1) hi _ y) fun _ => id
    exact (inferInstance : Ev E w (lnUp t (Spec.times t t) 16).1 _ _ _).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The argument of the series. -/
def ratio (m : ℕ) : ℕ := (m - 2 ^ 48) * 2 ^ 48 / (m + 2 ^ 48)
theorem ratio_le (m : ℕ) : (ratio m : ℤ).natAbs ≤ 2 ^ 48 :=
  (Int.natAbs_natCast _).trans_le (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega)))
theorem log2_eq (x : ℕ) : x.log2 = x.size - 1 := by
  rw [Nat.log2_eq_log_two, Cost.Ladder.size_log]; split_ifs with h <;> simp [*]
theorem lnf_eq {x : ℕ} (h : x ≠ 0) : let t : ℤ := ratio (x * 2 ^ 48 / 2 ^ (x.size - 1))
    Spec.lnf x = 2 * (lnUp t (Spec.times t t) 16).1 + ((x.size - 1 : ℕ) - 64) * 195103586505167 := by
  have n0 : 2 ^ 48 ≤ x * 2 ^ 48 / 2 ^ x.log2 :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le h))
  have e (m : ℕ) (l : 2 ^ 48 ≤ m) : (ratio m : ℤ) = (m - 2 ^ 48) * 2 ^ 48 / (m + 2 ^ 48) := by
    rw [ratio, Int.natCast_div, Nat.cast_mul, Nat.cast_sub l, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [← log2_eq, e _ n0]; intro t; rw [← lnUp_eq]; rfl
theorem lnf_le {x : ℕ} (h : x ≠ 0) (h' : x ≤ 2 ^ 64) : (Spec.lnf x).natAbs < 2 ^ 55 := by
  have s : x.size ≤ 65 := Nat.size_le.2 (by omega)
  have t := ratio_le (x * 2 ^ 48 / 2 ^ (x.size - 1))
  have := (lnUp_le t (times_le t t le_rfl) 16).1
  rw [lnf_eq h]; omega
theorem lnf_made : Cost.Made 1950 fun g => ∀ E (x : ℕ) w, sized 67 x w → x ≠ 0 → x ≤ 2 ^ 64 → Ev E w (Spec.lnf x) (sized 59) g 400000 :=
  ⟨_, fun E x w p h h' => by
    have : Has _ x w := ⟨p⟩
    have : Ev E w x.size _ _ _ := (ev_id p).bits
    have e := (inferInstance : Ev E w (x.size - 1) (sized _) _ _)
    have s := (((inferInstance : Ev E w (x * 2 ^ 48) (sized _) _ _).shr e).once (f := fun m => (ratio m : ℤ)) (r' := sized _)
      fun z => by unfold ratio; infer_instance).comp fun z q => lnSum_made.spec E _ z (held (k := 56) ((ratio_le _).trans_lt (by norm_num)) q) (ratio_le _)
    have all (a : ℤ) (d : ℕ) c n c' n' (g : Ev E w a (sized 60) c n) (g' : Ev E w d (sized (wd 67)) c' n') :=
      (inferInstance : Ev E w (2 * a + (d - 64) * 195103586505167) (sized _) _ _)
    exact ((all _ _ _ _ _ _ s e).as fun _ q => held (k := 55) (lnf_le h h') (lnf_eq h ▸ q)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.SpecCode
