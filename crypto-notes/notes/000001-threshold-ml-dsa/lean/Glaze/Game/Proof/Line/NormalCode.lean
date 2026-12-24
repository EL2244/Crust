import Glaze.Game.Proof.Line.Plan
/-! # Normal values on whole numbers: the code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val
open Finset hiding image
open Cost.Nilas (lib)
open Cost.Leak (held_lt near_sized abs_lt_of abs_div_le fits readied marksOf sums base window rung foot climb_made ready_made draw_bind draw_pure)
open Cost.Short (ev_fst ev_ff ev_sf ev_both ev_at)
open Data (code)

/-- A shift to the left, on (the places, the integer). -/
theorem up_made : Cost.Made 60 fun m => ∀ E (a k : ℕ) (x : ℤ) w, k < 2 ^ 20 → sized a x w →
    Ev E (.pair (num k) w) (x * 2 ^ k) (sized (a + k + 3)) m (a + k + 100) :=
  ⟨_, fun E a k x w hk p => by
    have : Has _ x w := ⟨p⟩
    have s := (inferInstance : Ev E (.pair (num k) w) x.natAbs (sized a) _ _).shl (ev_fst (held_lt hk)) le_rfl
    have h := (inferInstance : Ev E (.pair (num k) w) (Cost.signed (x < 0) (x.natAbs * 2 ^ k)) _ _ _)
    rw [show Cost.signed (x < 0) (x.natAbs * 2 ^ k) = x * 2 ^ k by
      unfold Cost.signed; push_cast; split_ifs with e
      · rw [abs_of_neg e, neg_mul, neg_neg]
      · rw [abs_of_nonneg (not_lt.1 e)]] at h
    exact h.le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem down_eq (x : ℤ) (k : ℕ) : Cost.signed (x < 0) (if x < 0 then (x.natAbs - 1) / 2 ^ k + 1 else x.natAbs / 2 ^ k) = x / 2 ^ k := by
  have := ediv_nat x (2 ^ k)
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  rw [← this]
  split_ifs with e
  · rw [show x.natAbs + 2 ^ k - 1 = x.natAbs - 1 + 2 ^ k by generalize 2 ^ k = K; omega, Nat.add_div_right _ (by positivity)]
  · rfl
/-- A shift to the right, on (the places, the integer). -/
theorem down_made : Cost.Made 100 fun m => ∀ E (b k : ℕ) (x : ℤ) w, k < 2 ^ 20 → sized (b + k + 3) x w →
    Ev E (.pair (num k) w) (x / 2 ^ k) (sized (b + 5)) m (3 * (b + k) + 200) :=
  ⟨_, fun E b k x w hk p => by
    have : Has _ x w := ⟨p⟩
    have s := (inferInstance : Ev E (.pair (num k) w) x.natAbs (sized _) _ _).shr (ev_fst (held_lt hk))
    have s' := (inferInstance : Ev E (.pair (num k) w) (x.natAbs - 1) (sized _) _ _).shr (ev_fst (held_lt hk))
    have h := (inferInstance : Ev E (.pair (num k) w)
      (Cost.signed (x < 0) (if x < 0 then (x.natAbs - 1) / 2 ^ k + 1 else x.natAbs / 2 ^ k)) _ _ _)
    rw [down_eq] at h
    exact (h.tight (fits (abs_div_le (by positivity) (by rw [← pow_add]; exact (abs_lt_of p).le)))).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
section
variable {E : Library} {v : Val} {x : ℤ} {a m : ℕ} {c : Cost.Code}
theorem ev_up (k : ℕ) (hk : k < 2 ^ 20) (h : Ev E v x (sized a) c m) :
    Ev E v (x * 2 ^ k) (sized (a + k + 3)) (.comp up_made.code (.pair (.num k) c)) (m + a + k + 123) :=
  ((ev_num k 21 (held_lt hk).2).via h fun u w p p' => by obtain ⟨rfl, -⟩ := sized_num.1 p; exact up_made.spec E a k x w hk p').le (by omega)
theorem ev_down (k : ℕ) (hk : k < 2 ^ 20) (h : Ev E v x (sized (a + k + 3)) c m) :
    Ev E v (x / 2 ^ k) (sized (a + 5)) (.comp down_made.code (.pair (.num k) c)) (m + 3 * (a + k) + 223) :=
  ((ev_num k 21 (held_lt hk).2).via h fun u w p p' => by obtain ⟨rfl, -⟩ := sized_num.1 p; exact down_made.spec E a k x w hk p').le (by omega)
end

/-- The window and the sums of the weights, as a value. -/
theorem ready_held {a d : ℕ} (ha : a.size < 1050) (hd : d.size < 1050) (h : a ≤ 2 ^ 18 * d) :
    ∃ u, readied (window a d) (window a d, sums (base a d (window a d))) u ∧ u.size ≤ (2 * window a d + 1) * 658 + 700 := by
  obtain ⟨w, -, -, p, -⟩ := (ready_made.spec lib a d (num a) (num d) (sized_num.2 ⟨rfl, ha⟩) (sized_num.2 ⟨rfl, hd⟩) h).out
  refine ⟨.pair w.fst (.pair w.snd.fst w.snd.snd), p, ?_⟩
  have s₁ := p.1.2
  have s₂ : w.snd.fst.size ≤ 658 := p.2.1.1 ▸ (held_lt (k := 657) (p.2.1.2.trans_lt (by norm_num))).2
  have s₃ := (code_of_many p.2.2).2.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ p.2.2.1))
  simp only [Val.size]; omega
theorem cell_made : Cost.Made 1500000 fun m => ∀ v, Plays v (Cost.Leak.ladder (4 ^ 512) 1 254) (sized 522) m 518400000 := by
  obtain ⟨f, e⟩ : ∃ f, foot (4 ^ 512) 1 254 = f := ⟨_, rfl⟩
  simp only [Cost.Leak.ladder, e]
  have facts : f.1.size < 1050 ∧ f.2.size < 1050 ∧ f.1 ≤ 2 ^ 18 * f.2 ∧ window f.1 f.2 = 422 := by subst e; decide +kernel
  obtain ⟨u, p, s⟩ := ready_held facts.1 facts.2.1 facts.2.2.1
  obtain ⟨w, p', s'⟩ := ready_held (a := 576) (d := 1) (by decide +kernel) (by decide +kernel) (by decide)
  rw [← rung, Cost.Leak.window_rung] at p'
  rw [Cost.Leak.window_rung] at s'
  rw [facts.2.2.2] at p s ⊢
  have p'' : many (sized 1) 254 (List.replicate 254 ()) (code (List.replicate 254 ())) :=
    (many_code fun _ _ => ⟨rfl, le_rfl⟩).le (List.length_replicate ..).le
  have s'' := (code_of_many p'').2
  rw [List.length_replicate] at s''
  generalize code (List.replicate 254 ()) = z at *
  have S : (Val.pair u (.pair w z)).size ≤ 1490000 := by simp only [Val.size]; omega
  have : Sized (quote (.pair u (.pair w z))) 1490000 := ⟨(size_quote _).trans_le S⟩
  exact ⟨.comp climb_made.code (quote (.pair u (.pair w z))), fun v Q R J =>
    ((climb_made.spec 422 254 _ u w z p p' (many_mono (fun _ _ _ => trivial) p'' p''.1) (by decide) Q R J).after (run_quote ..)).mono
      (fun _ _ q => q.1 ▸ near_sized (k := 518) (q.2.trans_lt (by norm_num))) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem normalCode : NormalCode :=
  ⟨_, fun v Q R J => (draw_bind (r' := int (P + 16)) (m' := 2100000) (cell_made.spec v Q R J) fun z => by
      have lo := ev_up (E := lib) (v := .pair v z.w) (P - 512) (by decide) (ev_snd z.ok)
      exact (Ex.from ((ev_num (P - 512) 18 (by decide +kernel)).two lo) fun _ ⟨u, w, e, p, p'⟩ => by
        obtain ⟨rfl, -⟩ := sized_num.1 p
        subst e
        exact (even_made.spec _ (P - 512) (P + 15) w (by decide) (by decide) (sized_le (by decide) p') Q R J).mono (fun _ _ q => q.1) le_rfl).mono
          (fun _ _ => id) (by decide +kernel)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

theorem square_made : Cost.Made 100 fun m => ∀ E (t i : ℕ) (y : ℤ) u u' w, sized 10 t u → sized 10 i u' → sized 1298 y w →
    Ev E (.pair (.pair u u') w) (if t + i < 257 then y ^ 2 else 0) (sized 2600) m 1700000 :=
  ⟨_, fun E t i y u u' w p p' p'' => have : Has _ t u := ⟨p⟩; have : Has _ i u' := ⟨p'⟩; have : Has _ y w := ⟨p''⟩
    Ev.mono (r := sized _) inferInstance (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem weigh_made : Cost.Made 700 fun m => ∀ E (x : ℕ × ℤ) (y : ℤ × ℤ) u w, both (sized 10) (sized 2634) x u → both (sized 74) (sized 2620) y w →
    Ev E (.pair u w) (decide ((257 - x.1 : ℤ) * x.2 ≤ y.1 * y.2)) (sized 2) m 300000 :=
  ⟨_, fun E x y u w p p' => have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem test_made : Cost.Made 4000 fun m => ∀ E (t : Fin 257) G w, ints G w → Ev E (.pair (num t) w) (decide (longTest t G)) (sized 2) m 540000000 :=
  ⟨_, fun E t G w p => by
    have ht : sized 10 t.val (num t) := held_lt (by omega)
    have one (i : Cost.Held (sized (wd 258) : Rep (Fin 258))) := by
      have hi : sized 10 i.a.val i.w := i.ok.1 ▸ held_lt (by omega)
      have q := ev_down (E := E) (v := .pair (.pair (num t) w) i.w) (a := 1293) (P - 1280) (by decide) (ev_at (ev_sf p) (ev_snd i.ok))
      exact ((ev_ff ht).two (ev_snd hi)).via q fun _ z ⟨u, u', e, g, g'⟩ g'' => e ▸ square_made.spec E t i.a _ u u' z g g' g''
    have sum := evSumInt (E := E) (v := .pair (num t) w) (N := 258) (f' := fun k : Fin 258 => if t.val + k < 257 then (G k / 2 ^ (P - 1280)) ^ 2 else 0)
      (hn := ⟨evFixedUpto⟩) (h := one)
    generalize e : (∑ k : Fin 258, if t.val + k < 257 then (G k / 2 ^ (P - 1280)) ^ 2 else 0) = s at sum
    have a := (const_made (k := 2630) (z := (10 * 2 ^ 29 - 22) ^ 2 * 4 ^ 1280) (by decide +kernel)).spec E (.pair (num t) w)
    have b := (const_made (k := 70) (z := 4 * (10 * 2 ^ 29) ^ 2) (by decide +kernel)).spec E (.pair (num t) w)
    have c : longTest t G ↔ (257 - t.val : ℤ) * ((10 * 2 ^ 29 - 22) ^ 2 * 4 ^ 1280) ≤ 4 * (10 * 2 ^ 29) ^ 2 * s := by rw [longTest, e, mul_assoc]
    rw [decide_eq_decide.2 c]
    exact ((ev_both (ev_fst ht) a).via (ev_both b (sum.as fun _ => sized_le (by decide +kernel))) (weigh_made.spec E _ _)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem longCode_of (h : NormalCode) : LongCode := by
  unfold NormalCode at h
  exact ⟨_, fun t Q R J => by
    have all := Ex.alike (alike_each _ fun _ : Fin 258 => normalBy) (Ex.each (E := lib) (δ := 0) (J := J) (v := num t) (N := 258)
      (f := fun _ => sample normalBy) (s := fun _ => int (P + 16)) (hk := ⟨evFixedUpto⟩) (h := fun i => h.spec _ Q R J))
    have last : Ev lib (num t) (0 : Ints 258) ints _ _ := (evTable (E := lib) (v := num t) (N := 258) (f := fun _ : Fin 258 => (0 : ℤ)) (s := fun _ => sized 3)
      (hn := ⟨evFixedUpto⟩) (h := fun _ => inferInstance)).as fun _ q i => sized_le (by decide) (q i)
    exact (ex_retry (n := 200) all (fun z => draw_pure (test_made.spec lib t z.a z.w z.ok)) last).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem longCode : LongCode := longCode_of normalCode

end Glaze.Game.Line
