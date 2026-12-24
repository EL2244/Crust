import NilasRoot.Statement.X509
/-! # The reader takes what `tlv` writes, and the civil calendar gives each date back -/
namespace NilasRoot.X509
open Common

theorem byte_val {n : ℕ} (h : n < 256) : (byte n).val = n := Nat.mod_eq_of_lt h
theorem tlv_le (t v) : (tlv t v).length ≤ v.length + 4 := by
  unfold tlv; dsimp only; split_ifs <;> simp
theorem length_tlv {v : Bytes} (h : v.length < 65536) (x : Bytes) :
    length ((if 256 ≤ v.length then [0x82, byte (v.length / 256)] else if 128 ≤ v.length then [0x81] else []) ++
      byte v.length :: x) = some (v.length, x) := by
  split_ifs with a b
  · have : 256 * (v.length / 256 % 256) + v.length % 256 = v.length := by omega
    simp [length, byte, this]
  · simp [length, byte_val (not_le.1 a)]
  · have : byte v.length < 0x80 := by rw [Fin.lt_def, byte_val (by omega)]; exact not_le.1 b
    simp [length, this, byte_val (not_le.1 a)]
theorem element_tlv (t : Fin 256) {v : Bytes} (h : v.length < 65536) (x : Bytes) : element t (tlv t v ++ x) = some (v, x) := by
  simp only [tlv, List.cons_append, List.append_assoc, element, length_tlv h]; simp
theorem element_one (t : Fin 256) {v : Bytes} (h : v.length < 65536) : element t (tlv t v) = some (v, []) := by
  simpa using element_tlv t h []
theorem value_tlv (t : Fin 256) {v : Bytes} (h : v.length < 65536) (x : Bytes) : value t (tlv t v ++ x) = some v :=
  congrArg _ (element_tlv t h x)
theorem after_tlv (t : Fin 256) {v : Bytes} (h : v.length < 65536) (x : Bytes) : after t (tlv t v ++ x) = some x :=
  congrArg _ (element_tlv t h x)
theorem value_one (t : Fin 256) {v : Bytes} (h : v.length < 65536) : value t (tlv t v) = some v := congrArg _ (element_one t h)
theorem element_ne {t t' : Fin 256} (h : t' ≠ t) (v x : Bytes) : element t (tlv t' v ++ x) = none := by
  simp only [tlv, List.cons_append, element, h, false_and, if_false]
  cases length _ <;> rfl

/-! ## Dates -/
theorem months_le (y m : ℕ) : ((months y).take m).sum + (months y).getD m 0 ≤ (if leap y then 366 else 365) ∧
    (months y).getD m 0 ≤ 31 := by
  unfold months
  rcases m with _|_|_|_|_|_|_|_|_|_|_|_|m <;> split_ifs <;> simp
theorem two_val {x : ℕ} (h : x < 100) : number (twoDigits x) = x ∧ ∀ b ∈ twoDigits x, 48 ≤ b ∧ b ≤ 57 := by
  have a := byte_val (n := 48 + x / 10) (by omega)
  have b := byte_val (n := 48 + x % 10) (by omega)
  refine ⟨by simp only [number, twoDigits, List.foldl, a, b]; omega, ?_⟩
  simp only [twoDigits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Fin.le_def, a, b]
  show (48 ≤ _ ∧ _ ≤ 57) ∧ 48 ≤ _ ∧ _ ≤ 57
  omega
theorem seconds_two {y mo d h mi s : ℕ} (a : 1970 ≤ y) (b : 1 ≤ mo ∧ mo ≤ 12) (c : 1 ≤ d ∧ d ≤ (months y).getD (mo - 1) 0)
    (e : h < 24) (f : mi < 60) (g : s < 60) :
    seconds y (twoDigits mo ++ twoDigits d ++ twoDigits h ++ twoDigits mi ++ twoDigits s ++ [0x5a]) =
      some ((dayNumber y mo d - dayNumber 1970 1 1) * 86400 + h * 3600 + mi * 60 + s) := by
  have l := (months_le y (mo - 1)).2
  have t₀ := (two_val (x := mo) (by omega)).1; have t₁ := (two_val (x := d) (by omega)).1
  have t₂ := (two_val (x := h) (by omega)).1; have t₃ := (two_val (x := mi) (by omega)).1
  have t₄ := (two_val (x := s) (by omega)).1
  simp only [twoDigits] at t₀ t₁ t₂ t₃ t₄
  simp only [seconds, twoDigits, List.cons_append, List.nil_append, Nat.mul_one, Nat.reduceMul, List.drop,
    List.take, t₀, t₁, t₂, t₃, t₄]
  rw [if_pos ⟨rfl, rfl, a, b.1, b.2, c.1, c.2, e, f, g⟩]
theorem time_le (s : ℕ) : (time s).length ≤ 19 := by
  refine (tlv_le ..).trans ?_
  split_ifs <;> simp [twoDigits]
theorem year_range {y mo d n : ℕ} (d₁ : 1 ≤ d) (d₂ : d ≤ (months y).getD (mo - 1) 0) (N : dayNumber y mo d = n)
    (a : 719528 ≤ n) (b : n ≤ 3652424) : 1970 ≤ y ∧ y < 10000 := by
  have l := (months_le y (mo - 1)).1
  unfold dayNumber at N
  refine ⟨not_lt.1 fun c => ?_, by omega⟩
  rcases show y ≤ 1968 ∨ y = 1969 by omega with e | rfl
  · have : (y + 3) / 4 ≤ 492 := by omega
    have : (y + 399) / 400 ≤ 5 := by omega
    split_ifs at l <;> omega
  · rw [if_neg (by decide)] at l; omega
/-- What each step keeps holds at the end, where the days left do not fill the period. -/
theorem countOff_keeps {span : ℕ → ℕ} (pos : ∀ n, 0 < span n) (I : ℕ → ℕ → Prop)
    (step : ∀ n l, I n l → span n ≤ l → I (n + 1) (l - span n)) (n l : ℕ) (h : I n l) :
    I (countOff span n l).1 (countOff span n l).2 ∧ (countOff span n l).2 < span (countOff span n l).1 := by
  fun_induction countOff span n l with
  | case1 n l c ih => exact ih (step n l h c.2)
  | case2 n l c => exact ⟨h, not_le.1 fun e => c ⟨pos n, e⟩⟩
theorem february_eq (y : ℕ) : february y = if leap y then 29 else 28 := by
  simp only [february, leap, decide_eq_true_eq]
  split_ifs <;> omega
theorem monthDays_pos (y m : ℕ) : 0 < monthDays y m := by
  rw [monthDays, february_eq]; split_ifs <;> omega
theorem monthDays_eq (y : ℕ) {m : ℕ} (a : 1 ≤ m) (b : m ≤ 12) : monthDays y m = (months y).getD (m - 1) 0 := by
  interval_cases m <;> simp [monthDays, months, february_eq]
theorem next_year (y : ℕ) : dayNumber (y + 1) 1 1 = dayNumber y 1 1 + (337 + february y) := by
  simp only [dayNumber, february, Nat.sub_self, List.take_zero, List.sum_nil]
  split_ifs <;> omega
theorem next_month {y m l n : ℕ} (a : 1 ≤ m) (b : m ≤ 12) (c : ((months y).take (m - 1)).sum + l = n)
    (d : n < 337 + february y) (e : monthDays y m ≤ l) :
    m + 1 ≤ 12 ∧ ((months y).take (m + 1 - 1)).sum + (l - monthDays y m) = n := by
  rw [monthDays_eq y a b] at e ⊢
  rw [months, ← february_eq] at c e ⊢
  generalize february y = f at *
  interval_cases m <;> simp at c e ⊢ <;> grind
theorem date_of (days : ℕ) : let c := date days
    dayNumber c.1 c.2.1 c.2.2 = days + 719528 ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ 12 ∧ 1 ≤ c.2.2 ∧ c.2.2 ≤ (months c.1).getD (c.2.1 - 1) 0 := by
  obtain ⟨Y, short⟩ := countOff_keeps (span := (337 + february ·)) (fun _ => by omega)
    (fun y l => dayNumber y 1 1 + l = days + 719528) (fun y l h e => by
      rw [next_year, Nat.add_assoc, Nat.add_sub_cancel' e, h]) 1970 days
    (by rw [show dayNumber 1970 1 1 = 719528 by decide]; omega)
  unfold date
  generalize countOff (337 + february ·) 1970 days = y at *
  obtain ⟨⟨a, b, c⟩, last⟩ := countOff_keeps (monthDays_pos y.1)
    (fun m l => 1 ≤ m ∧ m ≤ 12 ∧ ((months y.1).take (m - 1)).sum + l = y.2)
    (fun m l ⟨a, b, c⟩ e => ⟨by omega, next_month a b c short e⟩) 1 y.2 (by simp)
  rw [monthDays_eq _ a b] at last
  simp only [dayNumber, Nat.sub_self, List.take_zero, List.sum_nil] at Y ⊢
  omega
theorem readTime_text {s y mo d : ℕ} (h : s ≤ 253402300799) (N' : dayNumber y mo d = s / 86400 + 719528) (m₁ : 1 ≤ mo)
    (m₂ : mo ≤ 12) (d₁ : 1 ≤ d) (d₂ : d ≤ (months y).getD (mo - 1) 0) (x : Bytes) :
    readTime (tlv (if 2050 ≤ y then 0x18 else 0x17) ((if 2050 ≤ y then twoDigits (y / 100) else []) ++ twoDigits (y % 100) ++
      twoDigits mo ++ twoDigits d ++ twoDigits (s / 3600 % 24) ++ twoDigits (s / 60 % 60) ++ twoDigits (s % 60) ++ [0x5a]) ++ x) =
      some (s, x) := by
  have l := months_le y (mo - 1)
  have range := year_range d₁ d₂ N' (by omega) (by omega)
  have sec := seconds_two range.1 ⟨m₁, m₂⟩ ⟨d₁, d₂⟩ (h := s / 3600 % 24) (mi := s / 60 % 60) (s := s % 60) (by omega) (by omega)
    (by omega)
  rw [N', show dayNumber 1970 1 1 = 719528 by decide, show (s / 86400 + 719528 - 719528) * 86400 + s / 3600 % 24 * 3600 +
    s / 60 % 60 * 60 + s % 60 = s by omega] at sec
  have dg {z : ℕ} (hz : z < 100) := (two_val hz).2
  have D (p : Bytes) (hp : ∀ b ∈ p, 48 ≤ b ∧ b ≤ 57) : digits (p ++ twoDigits (y % 100) ++ twoDigits mo ++ twoDigits d ++
      twoDigits (s / 3600 % 24) ++ twoDigits (s / 60 % 60) ++ twoDigits (s % 60) ++ [0x5a]) := by
    simp only [digits, List.dropLast_concat, List.all_eq_true, List.mem_append, decide_eq_true_eq]
    rintro b ((((((u | u) | u) | u) | u) | u) | u)
    exacts [hp b u, dg (by omega) b u, dg (by omega) b u, dg (by omega) b u, dg (by omega) b u, dg (by omega) b u, dg (by omega) b u]
  have lo := (two_val (x := y % 100) (by omega)).1
  split_ifs with g
  · have hi : number (twoDigits (y / 100) ++ twoDigits (y % 100)) = y := by
      simp only [number, twoDigits, List.cons_append, List.nil_append, List.foldl, byte_val (n := 48 + y / 100 / 10) (by omega),
        byte_val (n := 48 + y / 100 % 10) (by omega), byte_val (n := 48 + y % 100 / 10) (by omega),
        byte_val (n := 48 + y % 100 % 10) (by omega)]
      omega
    rw [readTime, element_ne (by decide), element_tlv _ (by simp [twoDigits])]
    simp only [Option.bind_eq_bind, Option.bind_some, D _ (dg (z := y / 100) (by omega)), if_true]
    simp only [twoDigits, List.cons_append, List.nil_append, List.take, List.drop] at hi sec ⊢
    rw [hi, sec]; rfl
  · rw [readTime, element_tlv _ (by simp [twoDigits])]
    simp only [D [] nofun, if_true]
    simp only [twoDigits, List.cons_append, List.nil_append, List.take, List.drop] at lo sec ⊢
    rw [lo, show (y % 100 + if 50 ≤ y % 100 then 1900 else 2000) = y by split_ifs <;> omega, sec]; rfl
theorem readTime_time {s : ℕ} (h : s ≤ lastSecond) (x : Bytes) : readTime (time s ++ x) = some (s, x) := by
  obtain ⟨n, m₁, m₂, d₁, d₂⟩ := date_of (s / 86400)
  exact readTime_text h n m₁ m₂ d₁ d₂ x
end NilasRoot.X509
