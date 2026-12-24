import Cost.Proof.Leak.Plan
/-! # Code for the exponential and for lists of weights -/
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
variable {E : Library} {v w : Val} {c c' : Code} {a b k m n : ℕ}

instance (priority := 1100) shrBy {x : ℕ} [Numeral k] [h : Ev E v x (sized a) c m] :
    Ev E v (x / 2 ^ k) (sized a) (ap .shr c (.num k)) (m + wd k + 1 + (a + wd k) + 1) := h.shr evFixed
instance (priority := 1100) shlBy {x : ℕ} [Numeral k] [h : Ev E v x (sized a) c m] :
    Ev E v (x * 2 ^ k) (sized (a + k)) (ap .shl c (.num k)) (m + wd k + 1 + (a + wd k + k) + 1) := h.shl evFixed le_rfl
theorem powBy [Numeral k] : Ev E v (2 ^ k) (sized (2 + k)) (ap .shl (.num 1) (.num k)) (2 + wd k + 1 + (2 + wd k + k) + 1) :=
  ((ev_num 1 2).shl evFixed le_rfl).as fun _ u => by rwa [one_mul] at u
instance (priority := 1100) : Ev E v (2 ^ 640 : ℕ) (sized 642) (ap .shl (.num 1) (.num 640)) 670 := (powBy (k := 640)).le (by decide +kernel)
instance (priority := 1100) : Ev E v (2 ^ 650 : ℕ) (sized 652) (ap .shl (.num 1) (.num 650)) 680 := (powBy (k := 650)).le (by decide +kernel)
theorem held_lt {x : ℕ} (h : x < 2 ^ k) : sized (k + 1) x (num x) := sized_num.2 ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 h)⟩
theorem below {x : ℕ} (h : sized (k + 1) x w) : x < 2 ^ k := Nat.size_le.1 (by have := (sized_num.1 h).2; omega)
theorem scaled_le {x y : ℕ} (h : y ≤ 2 ^ 640) : x * y / 2 ^ 640 ≤ x :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right x h)
abbrev one : ℕ := 2 ^ 640
/-- A weight. -/
abbrev weight : Rep ℕ := upto one
abbrev oneCode : Code := ap .shl (.num 1) (.num 640)
theorem ev_one : Ev E v one weight oneCode 670 := ((powBy (k := 640)).upto le_rfl).le (by decide +kernel)
theorem weight_sized {x : ℕ} (h : weight x w) : sized 642 x w := h.1 ▸ held_lt (h.2.trans_lt (by norm_num))

/-! ## The series -/
def term (y i : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := let t := s.1 * y / 2 ^ 640 / (i + 1)
  (t, if i % 2 = 0 then s.2.1 else s.2.1 + t, if i % 2 = 0 then s.2.2 + t else s.2.2)
theorem series_le {y : ℕ} (h : y ≤ 2 ^ 640) : ∀ i, (series y i).1 ≤ 2 ^ 640 ∧ (series y i).2.1 ≤ (i + 1) * 2 ^ 640 ∧ (series y i).2.2 ≤ i * 2 ^ 640
  | 0 => by simp [series]
  | i + 1 => by
    obtain ⟨a, b, d⟩ := series_le h i
    have t : (series y i).1 * y / 2 ^ 640 / (i + 1) ≤ 2 ^ 640 := (Nat.div_le_self ..).trans ((scaled_le h).trans a)
    simp only [series]
    generalize (2 : ℕ) ^ 640 = N at *
    refine ⟨t, ?_, ?_⟩ <;> split_ifs <;> nlinarith
abbrev terms : Rep (ℕ × ℕ × ℕ) := both (sized 642) (both (sized 648) (sized 648))
theorem term_made : Made 200 fun k => ∀ E (y i : ℕ) s u w, sized 636 y u → i < 64 → terms s w →
    Ev E (pair (pair u (num i)) w) (term y i s) (both (sized 1300) (both (sized 1400) (sized 1400))) k 430000 :=
  ⟨_, fun E y i s u w p hi p' => by
    have : Has _ y u := ⟨p⟩; have : Has _ s w := ⟨p'⟩; have : Has (sized 8) i (num i) := ⟨held_lt (k := 7) (by omega)⟩
    have t := (inferInstance : Ev E (pair (pair u (num i)) w) (s.1 * y / 2 ^ 640 / (i + 1)) (sized _) _ _)
    have more (x : ℕ) (z : Val) (q : sized 1300 x z) : Ev E (pair (pair (pair u (num i)) w) z)
        (x, if i % 2 = 0 then s.2.1 else s.2.1 + x, if i % 2 = 0 then s.2.2 + x else s.2.2) (both (sized _) (both (sized _) (sized _))) _ _ :=
      have : Has _ x z := ⟨q⟩; inferInstance
    exact (t.keep fun z q => (more _ z (sized_le (by decide +kernel) q)).mono (r' := both (sized 1300) (both (sized 1400) (sized 1400)))
      (fun _ x => ⟨x.1, sized_le (by decide +kernel) x.2.1, sized_le (by decide +kernel) x.2.2⟩) le_rfl).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem series_made : Made 300 fun k => ∀ E (y : ℕ) u, sized 636 y u → Ev E u (series y 64) terms k 27600000 := by
  refine ⟨upTo 64 (.pair oneCode (.pair oneCode (.num 0))) term_made.code, fun E y u p => ?_, Sized.out.trans (by decide +kernel)⟩
  have hy : y ≤ 2 ^ 640 := (below (k := 635) p).le.trans (by norm_num)
  have fit (i) (hi : i ≤ 64) (s : Val) (h : both (sized 1300) (both (sized 1400) (sized 1400)) (series y i) s) : terms (series y i) s := by
    obtain ⟨a, b, d⟩ := series_le hy i
    have := Nat.mul_le_mul_right (2 ^ 640) (show i + 1 ≤ 65 by omega); have := Nat.mul_le_mul_right (2 ^ 640) hi
    exact ⟨h.1.1 ▸ held_lt (k := 641) (by omega), h.2.1.1 ▸ held_lt (k := 647) (by omega), h.2.2.1 ▸ held_lt (k := 647) (by omega)⟩
  have first : Ev E u (series y 0) terms (.pair oneCode (.pair oneCode (.num 0))) _ := (Short.ev_both ev_one (Short.ev_both ev_one (ev_num 0 1))).as fun _ h =>
    ⟨weight_sized h.1, sized_le (by decide) (weight_sized h.2.1), sized_le (by decide) h.2.2⟩
  exact (Ev.upTo (n := 64) (m := 430000) (fun i => terms (series y i)) first (fun _ => id)
    (fun i hi s h => (term_made.spec E y i _ u s p hi h).as fun _ z => fit (i + 1) hi _ z) fun _ => id).le (by decide +kernel)
theorem squared_le {e : ℕ} (h : e ≤ 2 ^ 640) : ∀ i, squared i e ≤ 2 ^ 640
  | 0 => h | i + 1 => (scaled_le (squared_le h i)).trans (squared_le h i)
theorem expNeg_le (x : ℕ) : expNeg x ≤ 2 ^ 640 := squared_le (min_le_right ..) 16
theorem square_made : Made 60 fun k => ∀ E (e : ℕ) w, weight e w → Ev E w (squared 16 e) weight k 6700000 := by
  refine ⟨upTo 16 .id (ap .shr (ap .mul .snd .snd) (.num 640)), fun E e w p => ?_, Sized.out.trans (by decide +kernel)⟩
  refine (Ev.upTo (n := 16) (m := 414000) (fun i => weight (squared i e)) (ev_id p) (fun _ => id) (fun i hi s h => ?_) fun _ => id).le (by decide +kernel)
  have : Has _ (squared i e) s := ⟨weight_sized h⟩
  exact ((inferInstance : Ev E (pair (pair w (num i)) s) (squared i e * squared i e / 2 ^ 640) (sized _) _ _).as
    fun _ z => ⟨z.1, squared_le p.2 (i + 1)⟩).le (by decide +kernel)
theorem exp_made : Made 480 fun k => ∀ E (x : ℕ) w, sized 1800 x w → Ev E w (expNeg x) weight k 34400000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have y := (inferInstance : Ev E w (min x (2 ^ 650) / 2 ^ 16) (sized _) _ _).as (r' := sized 636) (e' := min x (2 ^ 650) / 2 ^ 16)
      fun _ z => z.1 ▸ held_lt (k := 635) (by have := min_le_right x (2 ^ 650); omega)
    refine ((y.comp fun u q => (series_made.spec E _ u q).once (f := fun s => min (s.2.1 - s.2.2) (2 ^ 640)) (r' := sized _) fun _ => inferInstance).comp
      fun z q => square_made.spec E _ z ⟨q.1, min_le_right ..⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

/-! ## Lists of weights -/
theorem base_count (a d T : ℕ) : (base a d T).length = 2 * T + 1 := by simp [base]
def spot (a d T i : ℕ) : ℕ := (i - T + (T - i)) ^ 2 * d * 2 ^ 639 / a
theorem spot_made : Made 600 fun k => ∀ E (a d T i : ℕ) u, both (sized 1050) (both (sized 1050) (sized 15)) (a, d, T) u → i < 2 ^ 15 →
    Ev E (pair u (num i)) (expNeg (spot a d T i)) weight k 36300000 :=
  ⟨_, fun E a d T i u p hi => by
    have : Has (sized 16) i (num i) := ⟨held_lt hi⟩
    have : Ev E (pair u (num i)) a (sized 1050) (.comp .fst .fst) 3 := ⟨_, _, rfl, p.1, le_rfl⟩
    have : Ev E (pair u (num i)) d (sized 1050) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, p.2.1, le_rfl⟩
    have : Ev E (pair u (num i)) T (sized 15) (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, p.2.2, le_rfl⟩
    have z := (inferInstance : Ev E (pair u (num i)) ((i - T + (T - i)) * (i - T + (T - i)) * d * 2 ^ 639 / a) (sized _) _ _)
    rw [← sq] at z
    exact (z.comp fun y q => exp_made.spec E _ y (sized_le (by decide +kernel) q)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The weights, the last first. K bounds their number. -/
theorem base_made : Made 680 fun k => ∀ E (a d T K : ℕ) u, both (sized 1050) (both (sized 1050) (sized 15)) (a, d, T) u → 2 * T + 1 ≤ K → K ≤ 2 ^ 15 →
    Ev E u (base a d T).reverse (many weight K) k (K * 36400000 + 200) :=
  ⟨_, fun E a d T K u p hK hK' => by
    have : Ev E u T (sized 15) (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2.2, le_rfl⟩
    have n := ((inferInstance : Ev E u (T + T + 1) (sized _) _ _).upto (N := K) (by omega)).as (e' := 2 * T + 1) (r' := upto K) fun _ z => ⟨by rw [z.1, two_mul], hK⟩
    have s : K.size ≤ 16 := Nat.size_le.2 (by omega)
    have all := Ev.upToBy (x := ([] : List ℕ)) (e := (base a d T).reverse) (r' := many weight K) (m := 36300010) (c := .pair (.comp spot_made.code .fst) .snd)
      (fun i => many weight i ((List.range i).map fun j => expNeg (spot a d T j)).reverse) n (evNil (r := weight) (k := 0)) (fun _ => id)
      (fun i hi s h => (((evAfter (c' := .fst) (spot_made.spec E a d T i u p (by omega)) rfl).two (ev_snd h)).as fun _ ⟨_, _, e, x, y⟩ => by
        subst e; rw [List.range_succ, List.map_append, List.reverse_append]; exact many.cons x y).le (by decide)) fun _ h => h.le (by simpa using hK)
    exact all.le (by
      have := Nat.mul_le_mul_left K (show 36300010 + 2 * K.size + 17 ≤ 36400000 by omega)
      omega),
    Sized.out.trans (by decide +kernel)⟩
theorem tilted_le {F : ℕ} (h : F ≤ 2 ^ 640) : ∀ l, (tilted F l).2 ≤ 2 ^ 640
  | [] => le_rfl | _ :: l => (scaled_le h).trans (tilted_le h l)
theorem tilted_count (F : ℕ) : ∀ l, (tilted F l).1.length = l.length
  | [] => rfl | _ :: l => congrArg (· + 1) (tilted_count F l)
/-- On (the factor, the weights with the last first). -/
theorem tilt_made : Made 180 fun k => ∀ E (F K : ℕ) l u w, weight F u → many weight K l.reverse w → K ≤ 2 ^ 15 →
    Ev E (pair u w) (tilted F l).1 (many weight K) k (K * 830000 + 800) :=
  ⟨_, fun E F K l u w p p' hK => by
    have s : K.size ≤ 16 := Nat.size_le.2 (by omega)
    let I (d : List ℕ) : Val → Prop := both (many weight d.length) weight (tilted F d.reverse)
    have all := (ev_snd (E := E) (v := u) p').walk (x := ()) (s₀ := fun _ => I []) (e := tilted F l) (s₁ := both (many weight K) weight) (m'' := 829000) I
      ((Short.ev_both (evNil (r := weight) (k := 0)) ev_one).as fun _ h => h) (fun _ => id)
      (fun d y t e x s g g' => by
        let r := tilted F d.reverse; let z := pair (pair (pair u w) s) x
        have : Has _ y x := ⟨weight_sized g⟩; have : Has _ F u := ⟨weight_sized p⟩
        have : Ev E z r.2 (sized 642) (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, weight_sized g'.2, le_rfl⟩
        have a := (inferInstance : Ev E z (y * r.2 / 2 ^ 640) (sized _) _ _)
        have b := (inferInstance : Ev E z (r.2 * F / 2 ^ 640) (sized _) _ _)
        exact (((a.two (⟨_, _, rfl, g'.1, le_rfl⟩ : Ev E z r.1 (many weight d.length) (.comp .fst (.comp .snd .fst)) 5)).two b).as
          fun _ ⟨_, _, e, ⟨_, _, e', x₁, x₂⟩, x₃⟩ => by
            subst e e'
            simp only [I, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.length_append, List.length_singleton]
            exact ⟨many.cons ⟨x₁.1, (scaled_le g'.2.2).trans g.2⟩ x₂, x₃.1, (scaled_le p.2).trans g'.2.2⟩).le (by decide +kernel))
      fun s h => by
        simp only [I, List.reverse_reverse] at h
        exact ⟨h.1.le (by rw [tilted_count]; simpa using p'.1), h.2⟩
    exact (all.comp fun z q => (⟨_, _, rfl, q.1, le_rfl⟩ : Ev E z (tilted F l).1 (many weight K) .fst 1)).le (by
      have := Nat.mul_le_mul_left K (show 829000 + K.size + 23 ≤ 830000 by omega)
      omega),
    Sized.out.trans (by decide +kernel)⟩
end Cost.Leak
