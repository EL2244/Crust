import Glaze.Game.Proof.Line.SpecLog
/-! # Code for cosine, sine and one pair of the specification -/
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

/-! ## Cosine and sine -/
abbrev csTerms (q : ℤ) (i : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((-Spec.times z.1 q).tdiv ((2 * i + 1) * (2 * i + 2) : ℕ), (-Spec.times z.2 q).tdiv ((2 * i + 2) * (2 * i + 3) : ℕ))
abbrev csAdd (s : ℤ × ℤ × ℤ × ℤ) (y : ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (s.1 + y.1, s.2.1 + y.2, y)
def csUp (a q : ℤ) : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (2 ^ 48, a, 2 ^ 48, a) | i + 1 => csAdd (csUp a q i) (csTerms q i (csUp a q i).2.2)
theorem csUp_eq (a : ℤ) : ∀ n, (List.range' 1 n).foldl (fun (c, s, tc, ts) (j : ℕ) =>
    let tc := (-Spec.times tc (Spec.times a a)).tdiv ((2 * j - 1) * (2 * j)); let ts := (-Spec.times ts (Spec.times a a)).tdiv (2 * j * (2 * j + 1))
    (c + tc, s + ts, tc, ts)) ((2 ^ 48, a, 2 ^ 48, a) : ℤ × ℤ × ℤ × ℤ) = csUp a (Spec.times a a) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range'_1_concat, List.foldl_append, csUp_eq a n, csUp, csAdd, csTerms,
      show (((2 * n + 1) * (2 * n + 2) : ℕ) : ℤ) = (2 * (1 + n : ℕ) - 1) * (2 * (1 + n : ℕ)) by push_cast; ring,
      show (((2 * n + 2) * (2 * n + 3) : ℕ) : ℤ) = 2 * (1 + n : ℕ) * (2 * (1 + n : ℕ) + 1) by push_cast; ring]
    rfl
theorem term_le {z q d : ℤ} (h : z.natAbs ≤ 2 ^ 48) (h' : q.natAbs ≤ 2 ^ 48) : ((-Spec.times z q).tdiv d).natAbs ≤ 2 ^ 48 :=
  (Int.natAbs_tdiv_le_natAbs ..).trans ((Int.natAbs_neg _).trans_le (times_le h h' le_rfl))
theorem csUp_le {a q : ℤ} (h : a.natAbs ≤ 2 ^ 48) (h' : q.natAbs ≤ 2 ^ 48) : ∀ i, (csUp a q i).1.natAbs ≤ (i + 1) * 2 ^ 48 ∧
    (csUp a q i).2.1.natAbs ≤ (i + 1) * 2 ^ 48 ∧ (csUp a q i).2.2.1.natAbs ≤ 2 ^ 48 ∧ (csUp a q i).2.2.2.natAbs ≤ 2 ^ 48
  | 0 => by simp only [csUp]; omega
  | i + 1 => by
    obtain ⟨l₁, l₂, l₃, l₄⟩ := csUp_le h h' i
    have t₃ := term_le (d := ((2 * i + 1) * (2 * i + 2) : ℕ)) l₃ h'; have t₄ := term_le (d := ((2 * i + 2) * (2 * i + 3) : ℕ)) l₄ h'
    simp only [csUp, csAdd, csTerms]
    exact ⟨(Int.natAbs_add_le ..).trans (by omega), (Int.natAbs_add_le ..).trans (by omega), t₃, t₄⟩
abbrev four (b : ℕ) : Rep (ℤ × ℤ × ℤ × ℤ) := both (sized b) (both (sized b) (both (sized b) (sized b)))
theorem csStep_made : Cost.Made 1500 fun g => ∀ E (q : ℤ) (i : ℕ) s z u w, sized 60 q u → i < 8 → four 60 s w →
    Ev E (.pair (.pair (.pair z u) (num i)) w) (csAdd s (csTerms q i s.2.2)) (four 90) g 40000 :=
  ⟨_, fun E q i s z u w p hi p' => by
    have : Has _ q u := ⟨p⟩; have : Has _ s w := ⟨p'⟩; have : Has (sized 4) i (num i) := ⟨held_lt (k := 3) hi⟩
    have t : Ev E (.pair (.pair (.pair z u) (num i)) w) (csTerms q i s.2.2) (both (sized _) (sized _)) _ _ := inferInstance
    have more (y : ℤ × ℤ) (o : Val) (r : both (sized 82) (sized 82) y o) : Ev E (.pair (.pair (.pair (.pair z u) (num i)) w) o) (csAdd s y)
        (both (sized _) (both (sized _) (both (sized _) (sized _)))) _ _ := have : Has _ y o := ⟨r⟩; inferInstance
    exact (t.keep fun o r => more _ o r).mono (fun _ y => ⟨sized_le (by decide +kernel) y.1, sized_le (by decide +kernel) y.2.1,
      sized_le (by decide +kernel) y.2.2.1, sized_le (by decide +kernel) y.2.2.2⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem csSum_made : Cost.Made 2100 fun g => ∀ E (a : ℤ) w, sized 60 a w → a.natAbs ≤ 2 ^ 48 →
    Ev E w (csUp a (Spec.times a a) 8) (four 60) g 340000 :=
  ⟨_, fun E a w p ha => by
    have : Has _ a w := ⟨p⟩
    have hq := times_le ha ha le_rfl
    have fit (i) (hi : i ≤ 8) (s : Val) (h : four 90 (csUp a (Spec.times a a) i) s) : four 60 (csUp a (Spec.times a a) i) s := by
      obtain ⟨l₁, l₂, l₃, l₄⟩ := csUp_le ha hq i
      exact ⟨held (k := 56) (by omega) h.1, held (k := 56) (by omega) h.2.1, held (k := 56) (by omega) h.2.2.1, held (k := 56) (by omega) h.2.2.2⟩
    exact ((inferInstance : Ev E w (Spec.times a a) _ _ _).keep fun z q =>
      Ev.upTo (n := 8) (m := 40000) (fun i => four 60 (csUp a (Spec.times a a) i))
        (inferInstance : Ev E (.pair w z) ((2 : ℤ) ^ 48, a, (2 : ℤ) ^ 48, a) _ _ _)
        (fun _ h => ⟨sized_le (by decide) h.1, h.2.1, sized_le (by decide) h.2.2.1, h.2.2.2⟩)
        (fun i hi s h => (csStep_made.spec E _ i _ w z s (held (k := 56) (by omega) q) hi h).as fun _ y => fit (i + 1) hi _ y) fun _ => id).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The angle inside its octant. -/
abbrev angle (v : ℕ) : ℤ := Spec.times (if v / 2 ^ 45 % 2 = 1 then 2 ^ 45 - v % 2 ^ 45 else v % 2 ^ 45 : ℕ) 1768559438007110
abbrev swap (o : ℕ) (r : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ := if o % 2 = 1 then (r.2.1, r.1) else (r.1, r.2.1)
abbrev turn (o : ℕ) (y : ℤ × ℤ) : ℤ × ℤ := if o = 0 then y else if o = 1 then (-y.2, y.1) else if o = 2 then (-y.1, -y.2) else (y.2, -y.1)
theorem cossin_eq (v : ℕ) : Spec.cossin v = turn (v / 2 ^ 45 / 2) (swap (v / 2 ^ 45) (csUp (angle v) (Spec.times (angle v) (angle v)) 8)) := by
  have e : ((if v / 2 ^ 45 % 2 = 1 then 2 ^ 45 - v % 2 ^ 45 else v % 2 ^ 45 : ℕ) : ℤ) =
      if v / 2 ^ 45 % 2 = 1 then (2 : ℤ) ^ 45 - (v % 2 ^ 45 : ℕ) else (v % 2 ^ 45 : ℕ) := by split_ifs <;> omega
  have t (o : ℕ) (y : ℤ × ℤ) : (match o with | 0 => (y.1, y.2) | 1 => (-y.2, y.1) | 2 => (-y.1, -y.2) | _ => (y.2, -y.1)) = turn o y := by
    unfold turn; split <;> simp_all
  rw [← t, ← csUp_eq, angle, e]; rfl
theorem angle_le (v : ℕ) : (angle v).natAbs ≤ 2 ^ 48 :=
  times_le (A := 2 ^ 45) (B := 2 ^ 51) (by rw [Int.natAbs_natCast]; split_ifs <;> omega) (by decide +kernel) (by decide +kernel)
theorem cossin_le (v : ℕ) : (Spec.cossin v).1.natAbs ≤ 2 ^ 52 ∧ (Spec.cossin v).2.natAbs ≤ 2 ^ 52 := by
  obtain ⟨l, l', -⟩ := csUp_le (angle_le v) (times_le (angle_le v) (angle_le v) le_rfl) 8
  rw [cossin_eq]; generalize csUp _ _ 8 = r at *
  unfold turn swap; split_ifs <;> simp only [Int.natAbs_neg] <;> omega
theorem cossin_made : Cost.Made 3100 fun g => ∀ E (v : ℕ) w, sized 50 v w → Ev E w (Spec.cossin v) (both (sized 60) (sized 60)) g 360000 :=
  ⟨_, fun E v w p => by
    have : Has _ v w := ⟨p⟩
    have : Fact (wd 1768559438007110 + 2 ≤ 60) := ⟨by decide +kernel⟩; have : Fact (max (45 + 2) 50 + 2 ≤ 60) := ⟨by decide +kernel⟩
    have a : Ev E w (angle v) _ _ _ := inferInstance
    have one (r : ℤ × ℤ × ℤ × ℤ) (z : Val) (q : four 60 r z) : Ev E (.pair w z) (swap (v / 2 ^ 45) r) (both (sized _) (sized _)) _ _ :=
      have : Has _ r z := ⟨q⟩; inferInstance
    have two (y : ℤ × ℤ) (z : Val) (q : both (sized 60) (sized 60) y z) : Ev E (.pair w z) (turn (v / 2 ^ 45 / 2) y) (both (sized _) (sized _)) _ _ :=
      have : Has _ y z := ⟨q⟩; inferInstance
    have all := ((a.comp fun z q => csSum_made.spec E _ z (held (k := 56) ((angle_le v).trans_lt (by norm_num)) q) (angle_le v)).keep
      fun z q => one _ z q).keep fun z q => two _ z ⟨sized_le (by decide +kernel) q.1, sized_le (by decide +kernel) q.2⟩
    rw [← cossin_eq] at all
    have := cossin_le v
    exact all.mono (fun _ q => ⟨held (k := 56) (by omega) q.1, held (k := 56) (by omega) q.2⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

/-! ## One pair -/
theorem heldNat {x : ℕ} (h : x < 2 ^ k) (u : sized a x w) : sized (k + 1) x w := u.1 ▸ held_lt h
theorem radius_eq (l : ℤ) : (-2 * l * 2 ^ 48).sqrt = ((-l).toNat * 2 ^ 49).sqrt := by
  have : (-2 * l * 2 ^ 48).toNat = (-l).toNat * 2 ^ 49 := by omega
  rw [Int.sqrt, this]
theorem radius_made : Cost.Made 2450 fun g => ∀ E (x : Fin (2 ^ 64)) w, sized 66 x w →
    Ev E w ((-Spec.lnf (x.val + 1)).toNat * 2 ^ 49).sqrt (sized 54) g 570000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have l := lnf_le (x := x.val + 1) (by omega) x.isLt
    have : Ev E w (Spec.lnf (x.val + 1)) _ _ _ := (inferInstance : Ev E w (x.val + 1) (sized _) _ _).comp fun z q =>
      lnf_made.spec E _ z (sized_le (by decide +kernel) q) (by omega) x.isLt
    exact ((inferInstance : Ev E w ((-Spec.lnf (x.val + 1)).toNat * 2 ^ 49) (sized _) _ _).comp fun z q => evAfter (c' := .pair (.num 53) .id) (k := 9)
      (root_made.spec E 53 _ z (by norm_num) (heldNat (k := 106) (by omega) q)) rfl).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem pair_le (x : Spec.Words) : (Spec.pair x).1.natAbs ≤ 2 ^ 57 ∧ (Spec.pair x).2.natAbs ≤ 2 ^ 57 := by
  have l := lnf_le (x := x.1.val + 1) (by omega) x.1.isLt
  have r : ((((-Spec.lnf (x.1.val + 1)).toNat * 2 ^ 49).sqrt : ℕ) : ℤ).natAbs ≤ 2 ^ 53 :=
    (Int.natAbs_natCast _).trans_le (Nat.sqrt_lt'.2 (by omega)).le
  simp only [Spec.pair, radius_eq]
  exact ⟨times_le r (cossin_le _).1 (by norm_num), times_le r (cossin_le _).2 (by norm_num)⟩
theorem pair_made : Cost.Made 6500 fun g => ∀ E (x : Spec.Words) w, both (sized 66) (sized 66) x w →
    Ev E w (Spec.pair x) (both (sized 62) (sized 62)) g 1000000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have r := (inferInstance : Ev E w x.1 _ _ _).comp (radius_made.spec E x.1)
    have y := (inferInstance : Ev E w (x.2.val / 2 ^ 16) (sized _) _ _).comp fun z q =>
      cossin_made.spec E _ z (heldNat (k := 49) (by have := x.2.isLt; omega) q)
    have : Fact (54 + 2 ≤ 60) := ⟨by decide⟩
    have all := (ev_both r y).once (f := fun z : ℕ × ℤ × ℤ => (Spec.times z.1 z.2.1, Spec.times z.1 z.2.2)) (r' := both (sized 80) (sized 80))
      fun _ => inferInstance
    have := pair_le x
    simp only [Spec.pair, radius_eq] at this ⊢
    exact all.mono (fun _ q => ⟨held (k := 58) (this.1.trans_lt (by norm_num)) q.1, held (k := 58) (this.2.trans_lt (by norm_num)) q.2⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.SpecCode
