import Glaze.Game.Proof.Line.Shift
/-! # Code for the words -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Turn
open Common hiding Vec
open Classical Cost Cost.Val Spec
open Data (code)
open Cost.Leak (expNeg)

theorem fix_le {k : ℕ} {x : ℝ} (h : |x| ≤ 1) : (fix k x).natAbs ≤ 2 ^ k := by
  have p : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨a, b⟩ := abs_le.1 h
  zify
  refine abs_le.2 ⟨Int.le_floor.2 (by push_cast; nlinarith), Int.floor_le_iff.2 (by push_cast; nlinarith)⟩
/-- One round, at the constants C and S. -/
def turnStep (C S : ℤ) (s : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ := let q := (s.1.2 * C - s.1.1 * S) / 2 ^ 1024
  if 0 ≤ q then (((s.1.1 * C + s.1.2 * S) / 2 ^ 1024, q), 2 * s.2 + 1) else (s.1, 2 * s.2)
theorem turnBy_le {x y : ℤ} {n : ℕ} (hx : x.natAbs ≤ 2 ^ n) (hy : y.natAbs ≤ 2 ^ n) : ∀ i,
    (turnBy x y i).1.1.natAbs ≤ 2 ^ (n + i) ∧ (turnBy x y i).1.2.natAbs ≤ 2 ^ (n + i) ∧ (turnBy x y i).2 < 2 ^ i
  | 0 => ⟨hx, hy, Nat.one_pos⟩
  | i + 1 => by
    obtain ⟨a, b, d⟩ := turnBy_le hx hy i
    have C : (cosAt i).natAbs ≤ 2 ^ 1024 := fix_le (Real.abs_cos_le_one _)
    have S : (sinAt i).natAbs ≤ 2 ^ 1024 := fix_le (Real.abs_sin_le_one _)
    have e : 2 ^ (n + (i + 1) + 1024) = 2 ^ (n + i) * 2 ^ 1024 + 2 ^ (n + i) * 2 ^ 1024 := by rw [pow_add, ← add_assoc, pow_succ]; ring
    have up : 2 ^ (n + i) ≤ 2 ^ (n + (i + 1)) := Nat.pow_le_pow_right two_pos (by omega)
    rw [turnBy, pow_succ 2 i]
    split_ifs
    · refine ⟨shift_le (e ▸ (Int.natAbs_add_le ..).trans ?_), shift_le (e ▸ (Int.natAbs_sub_le ..).trans ?_), by simp only []; omega⟩ <;>
        rw [Int.natAbs_mul, Int.natAbs_mul]
      exacts [add_le_add (Nat.mul_le_mul a C) (Nat.mul_le_mul b S), add_le_add (Nat.mul_le_mul b C) (Nat.mul_le_mul a S)]
    · exact ⟨a.trans up, b.trans up, by simp only []; omega⟩
abbrev turning (a b : ℕ) : Rep ((ℤ × ℤ) × ℕ) := both (both (int a) (int a)) (sized b)
theorem turnStep_made : Cost.Made 900 fun k => ∀ E (C S : ℤ) s u u' w, int 1029 C u → int 1029 S u' → turning 1119 65 s w →
    Ev E (.pair (.pair u u') w) (turnStep C S s) (turning 1140 70) k 4760000 :=
  ⟨_, fun E C S s u u' w p p' p'' => by
    have : Has _ C u := ⟨p⟩; have : Has _ S u' := ⟨p'⟩; have : Has _ s w := ⟨p''⟩
    have q := (inferInstance : Ev E (.pair (.pair u u') w) ((s.1.2 * C - s.1.1 * S) / 2 ^ 1024) (sized _) _ _)
    have more (x : ℤ) (z : Val) (h : sized 1140 x z) : Ev E (.pair (.pair (.pair u u') w) z)
        (if 0 ≤ x then (((s.1.1 * C + s.1.2 * S) / 2 ^ 1024, x), 2 * s.2 + 1) else (s.1, 2 * s.2)) (both (both (sized _) (sized _)) (sized _)) _ _ :=
      have : Has _ x z := ⟨h⟩; inferInstance
    exact (q.keep fun z h => (more _ z (sized_le (by decide +kernel) h)).mono (r' := turning 1140 70)
      (fun _ x => ⟨⟨sized_le (by decide +kernel) x.1.1, sized_le (by decide +kernel) x.1.2⟩, sized_le (by decide +kernel) x.2⟩) le_rfl).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem cos_made : Cost.Made 66500 fun k => ∀ E i, i < 64 → Ev E (num i) (cosAt i) (int 1029) k 70500 :=
  let ⟨k, h, s⟩ := consts_made (n := 64) (k := 1025) (f := cosAt) fun _ _ => (fix_le (Real.abs_cos_le_one _)).trans_lt (by norm_num)
  ⟨k, fun E i hi => (h E i hi).le (by decide +kernel), s.trans (by decide)⟩
theorem sin_made : Cost.Made 66500 fun k => ∀ E i, i < 64 → Ev E (num i) (sinAt i) (int 1029) k 70500 :=
  let ⟨k, h, s⟩ := consts_made (n := 64) (k := 1025) (f := sinAt) fun _ _ => (fix_le (Real.abs_sin_le_one _)).trans_lt (by norm_num)
  ⟨k, fun E i hi => (h E i hi).le (by decide +kernel), s.trans (by decide)⟩
theorem turn_made : Cost.Made 134100 fun k => ∀ E (x y : ℤ) u w, int 1053 x u → int 1053 y w →
    Ev E (.pair u w) (turnBy x y 64).2 (sized 65) k 314000000 := by
  refine ⟨.comp .snd (upTo 64 (.pair .id (.num 0)) (.comp turnStep_made.code (.pair (.comp (.pair cos_made.code sin_made.code) (.comp .snd .fst)) .snd))),
    fun E x y u w p p' => ?_, Sized.out.trans (by decide +kernel)⟩
  have fit (i) (hi : i ≤ 64) (s : Val) (h : turning 1140 70 (turnBy x y i) s) : turning 1119 65 (turnBy x y i) s := by
    obtain ⟨a, b, d⟩ := turnBy_le (int_lt (k := 1050) p).le (int_lt (k := 1050) p').le i
    have l : 2 ^ (1050 + i) < 2 ^ 1115 := Nat.pow_lt_pow_right one_lt_two (by omega)
    exact ⟨⟨h.1.1.1 ▸ int_of (a.trans_lt l), h.1.2.1 ▸ int_of (b.trans_lt l)⟩, h.2.1 ▸ Leak.held_lt (d.trans_le (Nat.pow_le_pow_right two_pos hi))⟩
  have first : Ev E (.pair u w) (turnBy x y 0) (turning 1119 65) (.pair .id (.num 0)) 3 :=
    ⟨_, _, rfl, ⟨⟨sized_le (by decide) p, sized_le (by decide) p'⟩, Leak.held_lt (k := 64) (x := 0) (by decide)⟩, le_rfl⟩
  refine ((Ev.upTo (n := 64) (m := 4902000) (r' := turning 1119 65) (e := turnBy x y 64) (fun i => turning 1119 65 (turnBy x y i)) first (fun _ => id)
    (fun i hi s h => ?_) fun _ => id).comp fun z h => (⟨_, _, rfl, h.2, le_rfl⟩ : Ev E z _ (sized 65) .snd 1)).le (by decide +kernel)
  have t := evAfter (v := .pair (.pair (.pair u w) (num i)) s) (c' := .comp .snd .fst) ((cos_made.spec E i hi).two (sin_made.spec E i hi)) rfl
  refine (t.via (k := 4760000) (ev_snd h) fun _ s' ⟨a, b, e, g, g'⟩ h' => ?_).le (by decide +kernel)
  subst e; exact (turnStep_made.spec E _ _ _ a b s' g g' h').as fun _ z => fit (i + 1) hi _ z
theorem ev_word {E : Library} {v : Val} {n a m : ℕ} {c : Cost.Code} (h : Ev E v n (sized a) c m) :
    Ev E v (Fin.ofNat (2 ^ 64) n) (sized 66) (ap .low c (.num 64)) (m + a + 18) :=
  ((h.low (ev_num 64 8)).as fun _ u => u.1 ▸ Leak.held_lt (k := 65) ((Nat.mod_lt n (by positivity)).trans (by norm_num))).le (by omega)
theorem first_made : Cost.Made 900 fun k => ∀ E (x y : ℤ) u w, int 1053 x u → int 1053 y w →
    Ev E (.pair u w) (expNeg ((x ^ 2 + y ^ 2) / 2 ^ 1409).toNat / 2 ^ 576) (sized 642) k 36700000 :=
  ⟨_, fun E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have s := (inferInstance : Ev E (.pair u w) ((x ^ 2 + y ^ 2) / 2 ^ 1409).toNat (sized _) _ _).comp fun z q =>
      (Leak.exp_made.spec E _ z (sized_le (by decide +kernel) q)).mono (r' := sized 642) (fun _ => Leak.weight_sized) le_rfl
    exact (s.shr (ev_num 576 11 (by decide +kernel))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem cut_made : Cost.Made 100 fun k => ∀ E (X : ℤ) u, int (P + 24) X u → Ev E u (X / 2 ^ (P - 1024)) (int 1053) k 300000 :=
  ⟨_, fun E X u p => have : Has _ X u := ⟨p⟩
    (inferInstance : Ev E u (X / 2 ^ (P - 1024)) (sized _) _ _).mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem word_made : Cost.Made 135500 fun k => ∀ E (X Y : ℤ) u w, int (P + 24) X u → int (P + 24) Y w →
    Ev E (.pair u w) (wordBy X Y) (both (sized 66) (sized 66)) k 352000000 :=
  ⟨_, fun E X Y u w p p' => (((Short.ev_fst p).comp (cut_made.spec E X)).via ((ev_snd p').comp (cut_made.spec E Y)) fun a b g g' =>
    Short.ev_both (ev_word (first_made.spec E _ _ a b g g')) (ev_word (turn_made.spec E _ _ a b g g'))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.wordsCode : WordsCode :=
  ⟨_, fun E Y w p => by
    have : Has _ Y w := ⟨p⟩
    have one (j : Cost.Held (sized (wd 129) : Rep (Fin 129))) : Ev E (.pair w j.w) (wordsBy Y j.a) (both (sized 66) (sized 66)) _ _ :=
      have : Ev E (.pair w j.w) (⟨2 * j.a, by omega⟩ : Fin 258) (sized _) _ _ := Ev.fin inferInstance rfl
      have : Ev E (.pair w j.w) (⟨2 * j.a + 1, by omega⟩ : Fin 258) (sized _) _ _ := Ev.fin inferInstance rfl
      Ev.via inferInstance inferInstance (word_made.spec E _ _)
    exact (evTable (hn := ⟨evFixedUpto⟩) (s := fun _ => both (sized 66) (sized 66)) (h := one)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.Turn
