import Glaze.Game.Proof.Line.Plan
/-! # Code for shifts, roots, norms and turns of vectors -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace Glaze.Game.Line.Chained
open Common hiding Vec
open Classical Cost Cost.Val JointTest
open Finset hiding image
open Cost.Leak (fits abs_lt_of abs_div_le)
open Data (code)
variable {E : Library} {v w : Val} {c c' : Cost.Code} {a b k m m' n : ℕ} {x y : ℤ}

/-! ## Shifts, the larger and the smaller of two, roots -/
def up (k : ℕ) (x : ℤ) : ℤ := x * 2 ^ k
def down (k : ℕ) (x : ℤ) : ℤ := x / 2 ^ k
theorem ev_count (k : ℕ) : Ev E (.pair v (num k)) k (sized (wd k)) .snd 1 := ⟨_, _, rfl, ⟨rfl, (wd_eq k).ge⟩, le_rfl⟩
theorem up_made : Cost.Made 40 fun g => ∀ a k E (x : ℤ) u, sized a x u →
    Ev E (.pair u (num k)) (up k x) (sized (a + k + 3)) g (a + wd k + k + 30) :=
  ⟨_, fun a k E x u p => by
    have : Has _ x u := ⟨p⟩
    have A := (inferInstance : Ev E (.pair u (num k)) x.natAbs (sized _) _ _).shl (ev_count k) le_rfl
    have h := (inferInstance : Ev E (.pair u (num k)) (Cost.signed (x < 0) (x.natAbs * 2 ^ k)) _ _ _)
    rw [show Cost.signed (x < 0) (x.natAbs * 2 ^ k) = up k x by
      unfold Cost.signed up; push_cast; split_ifs with e
      · rw [abs_of_neg e]; ring
      · rw [abs_of_nonneg (not_lt.1 e)]] at h
    exact h.le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem down_made : Cost.Made 80 fun g => ∀ a k E (x : ℤ) u, sized a x u →
    Ev E (.pair u (num k)) (down k x) (sized (a - k + 5)) g (4 * (a + wd k + k) + 80) :=
  ⟨_, fun a k E x u p => by
    have : Has _ x u := ⟨p⟩
    have T : Ev E (.pair u (num k)) (2 ^ k) (sized (2 + k)) _ _ := ((ev_num 1 2).shl (ev_count k) le_rfl).as fun _ t => by rwa [one_mul] at t
    have A := (inferInstance : Ev E (.pair u (num k)) (x.natAbs + 2 ^ k - 1) (sized _) _ _).shr (ev_count k)
    have B := (inferInstance : Ev E (.pair u (num k)) x.natAbs (sized _) _ _).shr (ev_count k)
    have h := (inferInstance : Ev E (.pair u (num k)) (Cost.signed (x < 0) (if x < 0 then (x.natAbs + 2 ^ k - 1) / 2 ^ k else x.natAbs / 2 ^ k)) _ _ _)
    rw [ediv_nat, Nat.cast_pow, Nat.cast_ofNat] at h
    refine (h.tight (fits (abs_div_le (by positivity) ?_))).le (by omega)
    have := abs_lt_of (a := a) (w := u) ⟨p.1, p.2.trans (by omega)⟩
    rw [← pow_add]; exact this.le.trans (pow_le_pow_right₀ one_le_two (by omega)), Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v x (sized a) c m] : Ev E v (up k x) (sized (a + k + 3)) (.comp up_made.code (.pair c (.num k)))
    (m + wd k + 1 + (a + wd k + k + 30) + 1) :=
  h.via (t := ()) (r' := fun _ t => t = num k) ⟨_, _, rfl, rfl, (wd_eq k).ge⟩ fun u _ p e => e ▸ up_made.spec a k E x u p
instance [h : Ev E v x (sized a) c m] : Ev E v (down k x) (sized (a - k + 5)) (.comp down_made.code (.pair c (.num k)))
    (m + wd k + 1 + (4 * (a + wd k + k) + 80) + 1) :=
  h.via (t := ()) (r' := fun _ t => t = num k) ⟨_, _, rfl, rfl, (wd_eq k).ge⟩ fun u _ p e => e ▸ down_made.spec a k E x u p
theorem larger_made : Cost.Made 100 (Binary max (fun a b => max a b) fun a b => 4 * (a + b) + 100) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (.pair u w) (if x < y then y else x) _ _ _)
    rw [show (if x < y then y else x) = max x y by split_ifs <;> omega] at h
    exact h.mono (fun _ => sized_le (by beta_reduce; omega)) (by beta_reduce; omega), Sized.out.trans (by decide +kernel)⟩
theorem smaller_made : Cost.Made 100 (Binary min (fun a b => max a b) fun a b => 4 * (a + b) + 100) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (.pair u w) (if x < y then x else y) _ _ _)
    rw [show (if x < y then x else y) = min x y by split_ifs <;> omega] at h
    exact h.mono (fun _ => sized_le (by beta_reduce; omega)) (by beta_reduce; omega), Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (max x y) (sized (max a b)) (.comp larger_made.code (.pair c c')) (m + m' + 1 + (4 * (a + b) + 100) + 1) :=
  h.via h' (larger_made.spec a b E x y)
instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (min x y) (sized (max a b)) (.comp smaller_made.code (.pair c c')) (m + m' + 1 + (4 * (a + b) + 100) + 1) :=
  h.via h' (smaller_made.spec a b E x y)
instance {i : ℕ} {l : i < n} [h : Ev E v i (sized a) c m] : Ev E v (⟨i, l⟩ : Fin n) (sized a) c m := h.fin rfl
theorem wideRoot_made : Cost.Made 450 fun g => ∀ E (x : ℤ) w, int (2 * (P + 110) + 1) x w → Ev E w x.sqrt (int (P + 113)) g 388000000000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have R := (ev_num (E := E) (v := w) (P + 110) 18 (by decide +kernel)).via (inferInstance : Ev E w x.toNat (sized _) _ _)
      fun u u' q q' => (sized_num.1 q).1 ▸ root_made.spec E (P + 110) x.toNat u' (by decide +kernel) q'
    exact (inferInstance : Ev E w ((x.toNat.sqrt : ℕ) : ℤ) _ _ _).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem le_root (h : y ^ 2 ≤ x) : |y| ≤ x.sqrt := by
  have : y.natAbs ≤ x.toNat.sqrt := Nat.le_sqrt'.2 (by
    zify; rw [sq_abs, Int.toNat_of_nonneg ((sq_nonneg y).trans h)]; exact h)
  rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 this
theorem root_le (h0 : 0 ≤ y) (h : x ≤ y ^ 2) : |x.sqrt| ≤ y := by
  have : x.toNat.sqrt ≤ y.toNat := (Nat.sqrt_le_sqrt (n := y.toNat ^ 2) (by
    rw [Int.toNat_le]; push_cast; rwa [Int.toNat_of_nonneg h0])).trans (Nat.sqrt_eq' _).le
  rw [abs_of_nonneg (Int.sqrt_nonneg x), ← Int.toNat_of_nonneg h0]; exact Int.ofNat_le.2 this
theorem abs_mul_le {s t S T : ℤ} (h : |s| ≤ S) (h' : |t| ≤ T) : |s * t| ≤ S * T := by
  rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
theorem four_pow (x : ℤ) (k : ℕ) : x * 4 ^ k = up (2 * k) x := by rw [up, pow_mul]; norm_num
theorem clip_le (x : ℤ) : |clip x| ≤ 2 ^ (P + 1) := by
  unfold clip; generalize hB : (2 : ℤ) ^ (P + 1) = B; have : 0 < B := hB ▸ by positivity
  rw [abs_le]; omega
theorem clip_made : Cost.Made 400 fun g => ∀ a E (x : ℤ) w, sized a x w → Ev E w (clip x) (int (P + 16)) g (8 * a + 3000000) :=
  ⟨_, fun a E x w p => by
    have : Has _ x w := ⟨p⟩
    have h := (inferInstance : Ev E w (max (-up (P + 1) 1) (min x (up (P + 1) 1))) _ _ _)
    rw [show max (-up (P + 1) 1) (min x (up (P + 1) 1)) = clip x by rw [up, one_mul, clip]] at h
    have : wd (P + 1) = 18 := by decide +kernel
    have : P = 98304 := rfl
    exact (h.tight ((fits (clip_le x)).trans (by decide +kernel))).le (by omega), Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v x (sized a) c m] : Ev E v (clip x) (int (P + 16)) (.comp clip_made.code c) (m + (8 * a + 3000000) + 1) :=
  h.comp (clip_made.spec a E x)
theorem signum_made : Cost.Made 200 fun g => ∀ a E (x : ℤ) w, sized a x w → Ev E w x.sign (int 5) g (4 * a + 200) :=
  ⟨_, fun a E x w p => by
    have : Has _ x w := ⟨p⟩
    have h := (inferInstance : Ev E w (if x < 0 then -1 else if 0 < x then 1 else 0 : ℤ) _ _ _)
    rw [show (if x < 0 then -1 else if 0 < x then 1 else 0 : ℤ) = x.sign by
      split_ifs with e e'
      exacts [(Int.sign_eq_neg_one_of_neg e).symm, (Int.sign_eq_one_of_pos e').symm, by rw [show x = 0 by omega]; rfl]] at h
    exact h.mono (fun _ => sized_le (by decide)) (by omega), Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v x (sized a) c m] : Ev E v x.sign (int 5) (.comp signum_made.code c) (m + (4 * a + 200) + 1) :=
  h.comp (signum_made.spec a E x)

/-! ## Norms and directions -/
abbrev wide : Rep (Ints 257) := table (int (P + 100))
theorem widen {V : Ints n} (l : a ≤ b) (h : table (int a) V w) : table (int b) V w := fun i => sized_le l (h i)
theorem len_made : Cost.Made 800 fun g => ∀ E (V : Ints 257) w, wide V w → Ev E w (len V) (int (P + 113)) g 2900000000000 :=
  ⟨_, fun E V w p => by
    have : Has _ V w := ⟨p⟩
    exact ((inferInstance : Ev E w (∑ i, V i ^ 2) (sized _) _ _).comp fun u q =>
      wideRoot_made.spec E _ u (sized_le (by decide +kernel) q)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem unit_le (V : Ints 257) (i) : |unitBy V i| ≤ 2 ^ P := by
  have l : |V i| ≤ len V := le_root (single_le_sum (f := fun i => V i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
  refine abs_div_le (lt_max_of_lt_left one_pos) ?_
  rw [mul_comm]; exact abs_mul_le (abs_of_pos (show (0 : ℤ) < 2 ^ P by positivity)).le (l.trans (le_max_right ..))
theorem unit_made : Cost.Made 1300 fun g => ∀ E (V : Ints 257) w, wide V w → Ev E w (unitBy V) (table (int (P + 5))) g 10400000000000 :=
  ⟨_, fun E V w p => by
    have : Has _ V w := ⟨p⟩
    have L := (len_made.spec E V w p).once (f := fun L => max 1 L) (r' := sized _) fun _ => inferInstance
    have more (L : ℤ) (z : Val) (q : int (P + 113) L z) : Ev E (.pair w z) (fun i => up P (V i) / L) (table (sized _)) _ _ :=
      have : Has _ L z := ⟨q⟩; inferInstance
    exact ((L.keep fun z q => more _ z (sized_le (by decide +kernel) q)).as (e' := unitBy V) (r' := table (int (P + 5)))
      fun _ h i => ⟨(h i).1, (h i).1 ▸ fits (unit_le V i)⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem toward_le {Z G : Ints 257} {u s : ℤ} (hu : |u| ≤ 2 ^ P) (hs : |s| ≤ 2 ^ P) (i) : |towardBy Z u s G i| ≤ 2 ^ (P + 1) := by
  refine abs_div_le (by positivity) ((abs_add_le ..).trans ((add_le_add (abs_mul_le hu (unit_le _ i)) (abs_mul_le hs (unit_le _ i))).trans_eq ?_))
  rw [pow_succ (2 : ℤ) P]; generalize (2 : ℤ) ^ P = S; ring
/-- The part of G off the direction z. -/
def offBy (z G : Ints 257) : Ints 257 := fun i => G i - (∑ i, z i * G i) / 2 ^ P * z i / 2 ^ P
theorem off_made : Cost.Made 800 fun g => ∀ E (z G : Ints 257) u w, table (int (P + 5)) z u → ints G w →
    Ev E (.pair u w) (offBy z G) wide g 5000000000000 :=
  ⟨_, fun E z G u w p p' => by
    have : Has _ z u := ⟨p⟩; have : Has _ G w := ⟨p'⟩
    have D := (inferInstance : Ev E (.pair u w) (down P (∑ i, z i * G i)) (sized _) _ _)
    have more (d : ℤ) (t : Val) (q : int (P + 40) d t) : Ev E (.pair (.pair u w) t) (fun i => G i - down P (d * z i)) (table (sized _)) _ _ :=
      have : Has _ d t := ⟨q⟩; inferInstance
    exact ((D.keep fun t q => more _ t (sized_le (by decide +kernel) q)).as (e' := offBy z G) (r' := wide)
      fun _ h i => sized_le (by decide +kernel) (h i)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- On ((Z, G), (u, s)). -/
theorem toward_made : Cost.Made 4000 fun g => ∀ E (Z G : Ints 257) (u s : ℤ) w, both (both wide ints) (both (int (P + 5)) (int (P + 5))) ((Z, G), u, s) w →
    |u| ≤ 2 ^ P → |s| ≤ 2 ^ P → Ev E w (towardBy Z u s G) (table (int (P + 6))) g 31000000000000 :=
  ⟨_, fun E Z G u s w p hu hs => by
    have A : Ev E w (unitBy Z) _ _ _ := (⟨_, _, rfl, p.1.1, le_rfl⟩ : Ev E w Z wide (.comp .fst .fst) 3).comp (unit_made.spec E Z)
    have B (z : Ints 257) (t : Val) (q : table (int (P + 5)) z t) : Ev E (.pair w t) (unitBy (offBy z G)) _ _ _ :=
      ((ev_snd q).via (⟨_, _, rfl, p.1.2, le_rfl⟩ : Ev E (.pair w t) G ints (.comp .snd (.comp .fst .fst)) 5) (off_made.spec E z G)).comp (unit_made.spec E _)
    have more (X : (Ints 257 × Ints 257) × ℤ × ℤ) (p : both (both wide ints) (both (int (P + 5)) (int (P + 5))) X w) (z o : Ints 257) (t t' : Val)
        (q : table (int (P + 5)) z t) (q' : table (int (P + 5)) o t') :
        Ev E (.pair (.pair w t) t') (fun i => down P (X.2.1 * z i + X.2.2 * o i)) (table (sized _)) _ _ :=
      have : Has _ X w := ⟨p⟩; have : Has _ z t := ⟨q⟩; have : Has _ o t' := ⟨q'⟩; inferInstance
    exact ((A.keep fun t q => (B _ t q).keep fun t' q' => more _ p _ _ t t' q q').as (e' := towardBy Z u s G) (r' := table (int (P + 6)))
      fun _ h i => ⟨(h i).1, (h i).1 ▸ fits (toward_le hu hs i)⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.Chained
