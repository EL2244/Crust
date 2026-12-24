import Cost.Proof.Leak.CodePick
/-! # Code for draws around a centre, and for the rest -/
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
open Cost.Nilas (ex_bind')
open Cost.Short (ev_fst ev_ff ev_sf ev_both)
variable {E : Library} {v w : Val} {c c' : Code} {a b k m n : ℕ} {Q : Type} {R : Q → Type} {J : Port Q R}

/-- The variance, the window and the weights with the last first. -/
abbrev kit (K : ℕ) : Rep (ℕ × ℕ × ℕ × List ℕ) := both (sized 25) (both (sized 25) (both (sized 15) (many weight K)))
theorem kit_made : Made 980 fun k => ∀ E (a d K : ℕ) u w, sized 25 a u → sized 25 d w → a ≤ 2 ^ 18 * d → 2 * window a d + 1 ≤ K → K ≤ 2 ^ 15 →
    Ev E (pair u w) (a, d, window a d, (base a d (window a d)).reverse) (kit K) k (K * 36400000 + 1800000) :=
  ⟨_, fun E a d K u w p p' h hK hK' => by
    have q₁ := sized_le (show 25 ≤ 1050 by decide) p; have q₂ := sized_le (show 25 ≤ 1050 by decide) p'
    have all := (window_made.spec E a d u w q₁ q₂ h).keep fun z q => ev_both (ev_ff p) (ev_both (ev_sf p') (ev_both (ev_snd q)
      (evAfter (v := pair (pair u w) z) (c' := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (k := 9)
        (base_made.spec E a d (window a d) K (pair u (pair w z)) ⟨q₁, q₂, q⟩ hK hK') rfl)))
    exact all.le (by omega),
    Sized.out.trans (by decide +kernel)⟩
instance evBig : Ev E v ((2 : ℤ) ^ 512) (sized 517) (.pair (.num 0) (ap .shl (.num 1) (.num 512))) 545 :=
  ⟨pair (num 0) (num (1 * 2 ^ 512)), _, rfl, ⟨by rw [one_mul]; rfl, by decide +kernel⟩, by decide +kernel⟩
/-- The two parts of a centre. -/
theorem parts_made : Made 300 fun k => ∀ E (x : ℤ) w, sized 650 x w → Ev E w ((x % 2 ^ 512).toNat, x / 2 ^ 512) (both (sized 513) (sized 651)) k 1220000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have h₁ := Int.emod_nonneg x (show (2 : ℤ) ^ 512 ≠ 0 by positivity); have h₂ := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 ^ 512 by positivity)
    exact Ev.mono (r := both (sized _) (sized _)) inferInstance (fun _ q => ⟨q.1.1 ▸ held_lt (k := 512) (by
      zify; rw [Int.toNat_of_nonneg h₁]; exact h₂), q.2⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- On (the kit, the fraction of the centre). -/
theorem moved_made : Made 760 fun k => ∀ E (a d T K x : ℕ) l u w, kit K (a, d, T, l.reverse) u → sized 513 x w → K ≤ 2 ^ 15 →
    Ev E (pair u w) (moved a d l x) (many weight K) k (K * 830000 + 34500000) :=
  ⟨_, fun E a d T K x l u w p p' hK => by
    have : Has _ x w := ⟨p'⟩
    have : Ev E (pair u w) a (sized 25) (.comp .fst .fst) 3 := ⟨_, _, rfl, p.1, le_rfl⟩
    have : Ev E (pair u w) d (sized 25) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, p.2.1, le_rfl⟩
    have f := ((inferInstance : Ev E (pair u w) (x * d * 2 ^ 128 / a) (sized _) _ _).comp fun y q => exp_made.spec E _ y (sized_le (by decide +kernel) q)).le
      (show _ ≤ 34490000 by decide +kernel)
    unfold moved
    generalize expNeg (x * d * 2 ^ 128 / a) = F at f
    exact (f.via (⟨_, _, rfl, p.2.2.2, le_rfl⟩ : Ev E (pair u w) l.reverse (many weight K) (.comp .snd (.comp .snd (.comp .snd .fst))) 7)
      fun y z q q' => tilt_made.spec E F K l y z q q' hK).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem shifted_le {x : ℤ} {b i T : ℕ} (h : (code x).size ≤ b) (hb : 530 ≤ b) (hi : i ≤ 2 ^ 14) (hT : T ≤ 2 ^ 14) (e : ℤ) (he : 0 ≤ e ∧ e ≤ 4) :
    (code ((i : ℤ) + e - T + x / 2 ^ 512)).size ≤ b - 510 := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 530 := ⟨b - 530, by omega⟩
  have e₁ : x.natAbs.size ≤ 512 + (15 + n) := by have := (size_int x).1; omega
  have e₂ : 15 + n + 1 + 4 ≤ n + 530 - 510 := by omega
  have s := Nat.size_le.1 e₁
  have r : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine (code_int (b := 15 + n + 1) ?_).trans e₂
  rw [pow_add, pow_add] at s; rw [pow_succ 2 (15 + n), pow_add 2 15 n]
  generalize 2 ^ n = N at *
  omega
/-- On ((the kit, the whole part of the centre), a place): the value. -/
theorem placed_made : Made 300 fun k => ∀ E (T i : ℕ) (y : ℤ) u w, sized 15 T u.snd.snd.fst → sized 651 y w.snd → i ≤ 2 ^ 15 →
    Ev E (pair (pair u w) (num i)) ((i : ℤ) - T + y) (sized 700) k 9000 :=
  ⟨_, fun E T i y u w p p' hi => by
    have : Has (sized 17) i (num i) := ⟨held_lt (by omega)⟩
    have : Ev E (pair (pair u w) (num i)) T (sized 15) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 := ⟨_, _, rfl, p, le_rfl⟩
    have : Ev E (pair (pair u w) (num i)) y (sized 651) (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, p', le_rfl⟩
    exact Ev.mono (r := sized _) inferInstance (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- On (the kit, the centre). -/
theorem drawAt_made : Made 1900 fun k => ∀ (a d T K b : ℕ) l (x : ℤ) u w, kit K (a, d, T, l.reverse) u → sized b x w → K ≤ 2 ^ 14 → T ≤ 2 ^ 14 → 530 ≤ b → b ≤ 650 →
    Draws (pair u w) (drawAt a d T l x) (sized (b - 510)) k (K * 834300 + 35800000) :=
  ⟨_, fun a d T K b l x u w p p' hK hT h₁ h₂ Q R J => by
    have rest (z : Val) (q : both (sized 513) (sized 651) ((x % 2 ^ 512).toNat, x / 2 ^ 512) z) := ex_map (f := fun i : ℕ => (i : ℤ) - T + x / 2 ^ 512) (r' := sized (b - 510)) (c' := placed_made.code) (m' := 9000)
      (Ex.from ((evAfter (v := pair u z) (c' := .pair .fst (.comp .fst .snd)) (k := 5) (moved_made.spec lib a d T K _ l u _ p q.1 (by omega)) rfl).comp
        fun y t => sums_made.spec lib K _ y t (by omega)) fun y t => pick_made.spec K _ y t (by omega) Q R J)
      fun i => by
        rw [i.ok.1]
        exact (placed_made.spec lib T i.a _ u z p.2.2.1 q.2 (i.ok.2.trans (by omega))).tight (by
        simpa using shifted_le (p'.1 ▸ p'.2) h₁ (i.ok.2.trans hK) hT 0 (by decide))
    exact (Ex.alike (alike_map _ _) (Ex.from ((ev_fst (r := fun (_ : Unit) y => y = u) (x := ()) rfl).two
      (evAfter (v := pair u w) (c' := .snd) (k := 1) (parts_made.spec lib x w (sized_le h₂ p')) rfl)) fun _ ⟨_, z, e, e', q⟩ => e ▸ e' ▸ rest z q)).mono
        (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem small_sized {x : ℕ} (h : x < 2 ^ 24) : sized 25 x (num x) := held_lt h
/-- The entry of a table at the place of a round. -/
theorem ev_place {f : Fin n → ℤ} {i : Fin n} (hn : n ≤ 2 ^ 11) (h : Ev E (pair v (num i.val)) f (table (sized b)) c m) :
    Ev E (pair v (num i.val)) (f i) (sized b) (ap .get c .snd) (m + 1 + 1 + 2 * 12 + 1) :=
  Short.ev_at h (ev_snd (r := sized 12) (x := i) (held_lt (k := 11) (i.isLt.trans_le hn)))
/-- Two kits from the code of four numbers. -/
theorem kits_made : Made 2000 fun k => ∀ E (a₁ d₁ a₂ d₂ K : ℕ) w, a₁ < 2 ^ 24 → a₂ < 2 ^ 24 → 0 < d₁ → 4 * d₁ ≤ a₁ → 0 < d₂ → 4 * d₂ ≤ a₂ → a₁ ≤ 2 ^ 18 * d₁ → a₂ ≤ 2 ^ 18 * d₂ →
    2 * window a₁ d₁ + 1 ≤ K → 2 * window a₂ d₂ + 1 ≤ K → K ≤ 2 ^ 15 → Ev E (pair (code (a₁, d₁, a₂, d₂)) w)
      ((a₁, d₁, window a₁ d₁, (base a₁ d₁ (window a₁ d₁)).reverse), a₂, d₂, window a₂ d₂, (base a₂ d₂ (window a₂ d₂)).reverse) (both (kit K) (kit K)) k
      (K * 72800000 + 3700000) :=
  ⟨_, fun E a₁ d₁ a₂ d₂ K w h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => (ev_both
    (evAfter (c' := .pair (.comp .fst .fst) (.comp .fst (.comp .snd .fst))) (k := 9) (kit_made.spec E a₁ d₁ K _ _ (small_sized h₁) (small_sized (by omega)) h₇ h₉ h₁₁) rfl)
    (evAfter (c' := .comp (.pair .fst .snd) (.comp .snd (.comp .snd .fst))) (k := 9) (kit_made.spec E a₂ d₂ K _ _ (small_sized h₂) (small_sized (by omega)) h₈ h₁₀ h₁₁) rfl)).le
      (by omega), Sized.out.trans (by decide +kernel)⟩
theorem below_window {a d : ℕ} (h : window a d ≤ 2 ^ 12) (hd : 0 < d) : a ≤ 2 ^ 18 * d := by
  have : Nat.sqrt (a / d) < 147 := by unfold window at h; omega
  have : a / d < 147 ^ 2 := Nat.sqrt_lt'.1 this
  have := (Nat.div_lt_iff_lt_mul hd).1 this
  omega
theorem aroundCode : AroundCode :=
  ⟨_, fun a₁ d₁ a₂ d₂ T b u w h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ p Q R J => by
    have all (z : Val) (q : both (kit (2 * T + 1)) (kit (2 * T + 1)) ((a₁, d₁, window a₁ d₁, (base a₁ d₁ (window a₁ d₁)).reverse), a₂, d₂, window a₂ d₂,
        (base a₂ d₂ (window a₂ d₂)).reverse) z) := ex_indep (v := pair z w) (m := (2 * T + 1) * 834300 + 35800100) (r := sized (b - 510))
      (p := fun i => drawAt a₁ d₁ (window a₁ d₁) (base a₁ d₁ (window a₁ d₁)) (u.1 i)) (p' := fun i => drawAt a₂ d₂ (window a₂ d₂) (base a₂ d₂ (window a₂ d₂)) (u.2 i))
      (fun i => (Ex.from ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib _ () (fun _ y => y = z.fst) (.comp .fst (.comp .fst .fst)) 5).two
        (ev_place (i := i) (by decide) (⟨_, _, rfl, p.1, le_rfl⟩ : Ev lib (pair (pair z w) _) u.1 _ (.comp .fst (.comp .snd .fst)) 5))) fun _ ⟨_, y, e, e', t⟩ =>
          e ▸ e' ▸ drawAt_made.spec a₁ d₁ _ _ b _ _ _ y q.1 t (by omega) (by omega) h₁₀ h₁₁ Q R J).mono (fun _ _ => id) (by omega))
      fun x i => (Ex.from ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib _ () (fun _ y => y = z.snd) (.comp .snd (.comp .fst (.comp .fst .fst))) 7).two
        (ev_place (i := i) (by decide) (⟨_, _, rfl, p.2, le_rfl⟩ : Ev lib (pair (pair (pair z w) x) _) u.2 _ (.comp .snd (.comp .snd (.comp .fst .fst))) 7))) fun _ ⟨_, y, e, e', t⟩ =>
          e ▸ e' ▸ drawAt_made.spec a₂ d₂ _ _ b _ _ _ y q.2 t (by omega) (by omega) h₁₀ h₁₁ Q R J).mono (fun _ _ => id) (by omega)
    exact (Ex.from ((kits_made.spec lib a₁ d₁ a₂ d₂ (2 * T + 1) w h₁ h₂ h₃ h₄ h₅ h₆ (below_window (h₇.trans h₉) h₃) (below_window (h₈.trans h₉) h₅) (by omega) (by omega)
      (by omega)).two (ev_snd (r := fun (_ : Unit) y => y = w) (x := ()) rfl)) fun _ ⟨z, _, e, q, e'⟩ => e ▸ e' ▸ all z q).mono (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩
end Cost.Leak
