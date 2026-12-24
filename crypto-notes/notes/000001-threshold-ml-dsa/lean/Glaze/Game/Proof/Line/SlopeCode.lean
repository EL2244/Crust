import Glaze.Game.Proof.Line.ShapeTools
/-! # Code for the padded key and the slope -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Cheater
open Common hiding Vec
open MeasureTheory Real Classical JointTest Heavy Cost Cost.Val
open Cost.Leak (fits abs_lt_of abs_div_le held_lt below expNeg ev_pair scaled_le ex_map)
open Cost.Nilas (lib ex_bind')
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' : Cost.Code} {a b k m m' n : ℕ} {x : ℤ} {r : Rep α} {r' : Rep β}


/-! ## Bounds -/
section
variable {ρ : Row} {κ : Chal} {e : Entry}
theorem sum_key (h : 0 ≤ e.room ρ κ) : ∑ i, keyOf ρ κ e i ^ 2 ≤ ρ.b ^ 2 := by
  have s : (e.room ρ κ).sqrt ^ 2 ≤ e.room ρ κ := by
    have := Nat.sqrt_le' (e.room ρ κ).toNat
    rw [Int.sqrt]; zify at this; rwa [Int.toNat_of_nonneg h] at this
  rw [Fin.sum_univ_castSucc]
  simp only [keyOf, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Entry.room] at s ⊢
  linarith
theorem b_sq (ρ : Row) : ρ.b ^ 2 < 2 ^ 32 := by have := Argument.b_mem ρ; nlinarith
theorem key_le (h : 0 ≤ e.room ρ κ) (i) : |keyOf ρ κ e i| ≤ 2 ^ 16 := abs_le_of_sq_le_sq ((Finset.single_le_sum
  (f := fun i => keyOf ρ κ e i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ((sum_key h).trans ((b_sq ρ).le.trans (by norm_num)))) (by norm_num)
end

/-! ## The product in the ring -/
theorem adjoint_made : Cost.Made 400 fun g => ∀ E (κ : Fin 128 → ℤ) w, small κ w → Ev E w (selfAdjoint κ) (table (int 33)) g 200000 :=
  ⟨_, fun E κ w p => by
    have : Has _ κ w := ⟨p⟩
    have h := (inferInstance : Ev E w (fun t : Fin 256 => if t.val < 128 then κ (Fin.ofNat 128 t.val) else if t.val = 128 then 0 else
      -κ (Fin.ofNat 128 (256 - t.val))) (table (sized _)) _ _)
    have e : (fun t : Fin 256 => if t.val < 128 then κ (Fin.ofNat 128 t.val) else if t.val = 128 then 0 else -κ (Fin.ofNat 128 (256 - t.val))) = selfAdjoint κ :=
      funext fun t => by
        unfold selfAdjoint
        split_ifs with a b
        · exact congrArg κ (Fin.ext (Nat.mod_eq_of_lt a))
        · rfl
        · exact congrArg (-κ ·) (Fin.ext (Nat.mod_eq_of_lt (by omega)))
    rw [e] at h
    exact h.mono (fun _ y i => sized_le (by decide +kernel) (y i)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem mul_made : Cost.Made 500 fun g => ∀ E (a κ : Fin 256 → ℤ) u w, table (int 33) a u → small κ w →
    Ev E (.pair u w) (polyMul a κ) (table (int 80)) g 300000000 :=
  ⟨_, fun E a κ u w p p' => have : Has _ a u := ⟨p⟩; have : Has _ κ w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold polyMul; infer_instance) (fun _ y i => sized_le (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem squares_made (n : ℕ) : Cost.Made (wd n + 250) fun g => ∀ E (f : Fin n → ℤ) w, n ≤ 257 → small f w → Ev E w (∑ i, f i ^ 2) (int 80) g 1000000 :=
  ⟨_, fun E f w h p => by
    have : Has _ f w := ⟨p⟩
    have : Up E w n 257 (.num n) 10 := ⟨(ev_num n 10 (Nat.succ_le_succ (Nat.size_le.2 (by omega)))).upto h⟩
    exact Ev.mono (r := sized _) inferInstance (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by simp only [wd_eq, Nat.size_zero, Nat.size_one]; omega)⟩
/-- One more entry at the end of a table. -/
theorem ev_snoc {f : Fin n → α} {y : α} (h : Ev E v f (table r) c m) (h' : Ev E v y r c' m') :
    Ev E v (Fin.snoc (α := fun _ => α) f y) (table r) (ap .put c (.pair (.num n) c')) (m + (wd n + m' + 1) + 1 + 2 * wd n + 1) :=
  have : Fixed n := ⟨⟩
  h.op .put ((evFixed (n := n)).two h') fun t _ ht ⟨u, u', e, hu, hu'⟩ => by
    subst e; refine ⟨fun z => ?_, Nat.mul_le_mul_left 2 hu.2⟩
    show r _ ((t.put u.path u').get _)
    rw [hu.1, get_put]
    refine Fin.lastCases ?_ (fun i => ?_) z
    · rw [if_pos (show code (Fin.last n) = code (n, y).1 from rfl), Fin.snoc_last]; exact hu'
    · rw [if_neg (show ¬ code i.castSucc = code (n, y).1 from fun e => i.isLt.ne (Val.num.inj e)), Fin.snoc_castSucc]; exact ht i
/-- The root of an integer below 4 ^ n. -/
theorem ev_root (n : ℕ) (h : Ev E v x.toNat (sized a) c m) (l : x.toNat < 2 ^ (2 * n)) (hn : n < 2 ^ 20 := by decide) :
    Ev E v x.sqrt (int (n + 3)) (.pair (.num 0) (.comp root_made.code (.pair (.num n) c))) (m + n * (40 * n + 1000) + 1030) :=
  (ev_cast ((ev_num n 21 (Nat.succ_le_succ (Nat.size_le.2 hn))).via h fun u w q q' => by
    rw [(sized_num.1 q).1]; exact root_made.spec E n _ w hn (q'.1 ▸ held_lt l))).le (by omega)
theorem ev_sub {y : ℤ} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x - y) (sized (max a b + 2)) (.comp sub_made.code (.pair c c')) (m + m' + 1 + (12 * (a + b) + 120) + 1) := inferInstance
theorem key_made (ρ : Row) : Cost.Made 2200 fun g => ∀ E κ (e : Entry) u w, 0 ≤ e.room ρ κ → chal κ u → small e.κ w →
    Ev E (.pair u w) (keyOf ρ κ e) small g 302000000 :=
  have B := const_made (z := ρ.b ^ 2) (k := 32) (by have := b_sq ρ; have := sq_nonneg ρ.b; omega)
  ⟨_, fun E κ e u w h p p' => by
    have M := (((ev_snd (E := E) (v := u) p').comp (adjoint_made.spec E _)).via (Short.ev_fst p) (mul_made.spec E _ κ)).as
      (e' := polyMul (selfAdjoint e.κ) κ) (r' := small) fun _ y i => ⟨(y i).1, (y i).1 ▸ (fits (a := 16) (by
        have := key_le h i.castSucc; rwa [keyOf, Fin.snoc_castSucc] at this)).trans (by decide)⟩
    have l : (e.room ρ κ).toNat < 2 ^ (2 * 16) := by
      have := b_sq ρ; have := Finset.sum_nonneg (s := Finset.univ) fun t _ => sq_nonneg (polyMul (selfAdjoint e.κ) κ t)
      rw [Entry.room]; omega
    have last := fun z (q : small (polyMul (selfAdjoint e.κ) κ) z) =>
      ev_snoc (ev_id q) ((ev_root (x := e.room ρ κ) 16 (ev_toNat (ev_sub (B.spec E z) ((squares_made 256).spec E _ z (by decide) q))) l).as
        (r' := int 32) fun _ => sized_le (by decide))
    exact (M.comp last).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

/-! ## The slope -/
theorem toNat_wide (h : 0 ≤ x) : x.toNat * 2 ^ 1280 = (x * 4 ^ 640).toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [show (4 : ℤ) ^ 640 = ((2 ^ 1280 : ℕ) : ℤ) by norm_num, ← Nat.cast_mul, Int.toNat_natCast, Int.toNat_natCast]
theorem norms_made : Cost.Made 1200 fun g => ∀ E (f f' : Fin 257 → ℤ) u w, ∑ i, f i ^ 2 < 2 ^ 32 → ∑ i, f' i ^ 2 ≤ 4101 ^ 2 → small f u → small f' w →
    Ev E (.pair u w) ((∑ i, f i ^ 2) * (∑ i, f' i ^ 2) * 4 ^ 640).sqrt (int 672) g 21000000 :=
  ⟨_, fun E f f' u w h h' p p' => by
    have A := (Short.ev_fst (E := E) (b := w) p).comp fun z => (squares_made 257).spec E f z le_rfl
    have B := (ev_snd (E := E) (v := u) p').comp fun z => (squares_made 257).spec E f' z le_rfl
    have a := Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (f i)
    have b := Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (f' i)
    generalize ∑ i, f i ^ 2 = X at *
    generalize ∑ i, f' i ^ 2 = Y at *
    have D := (ev_toNat (inferInstance : Ev E (.pair u w) (X * Y) (sized _) _ _)).shl (ev_num 1280 12) le_rfl
    have l : (X * Y).toNat * 2 ^ 1280 < 2 ^ (2 * 669) := by
      have : X * Y < 2 ^ 58 := by nlinarith
      exact (Nat.mul_lt_mul_of_pos_right (show _ < 2 ^ 58 by omega) (by positivity)).trans_eq (by norm_num)
    rw [toNat_wide (mul_nonneg a b)] at D l
    exact (ev_root 669 D l).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem times_made : Cost.Made 400 fun g => ∀ E (z : (ℕ × ℤ) × ℤ) w, both (both (sized 8) (int 672)) (int 645) z w →
    Ev E w (z.1.1 * z.1.2 * z.2 / 2 ^ 652 : ℤ).toNat (sized 720) g 500000 :=
  ⟨_, fun E z w p => have : Has _ z w := ⟨p⟩
    Ev.mono (r := sized _) inferInstance (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem scale_le {ρ : Row} (h : ρ ∈ rows) : |1 / ρ.scale| ≤ 2 ^ 0 := by
  obtain ⟨-, -, -, ⟨m1, m2⟩, -⟩ := Prem.rows_nat ρ h
  have m1 : (1 : ℝ) ≤ ρ.m₀ := by exact_mod_cast m1
  have m2 : (ρ.m₀ : ℝ) ≤ 12 := by exact_mod_cast m2
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have s : 1 ≤ ρ.scale := by rw [Row.scale, le_div_iff₀ (by positivity)]; nlinarith
  rw [abs_of_pos (by positivity), pow_zero, div_le_one (by positivity)]; exact s
theorem _root_.Glaze.Game.Line.slopeCode : SlopeCode := fun ρ hρ =>
  have B := const_made (fix_lt (k := 640) (scale_le hρ))
  ⟨_, fun E κ t e w _ s _ p => by
    have K := (rd (E := E) (v := w) (.comp .fst .fst) 3 p.1.1).via (rd (.comp .fst (.comp .fst .snd)) 5 p.2.1.1)
      fun u u' => (key_made ρ).spec E κ e u u' s.2.2.2
    have last := fun z (q : small (keyOf ρ κ e) z) =>
      have N := (ev_snd (E := E) (v := w) q).via (rd (.comp .snd (.comp .fst (.comp .snd .fst))) 7 p.2.1.2)
        fun u u' => norms_made.spec E _ e.a u u' ((sum_key s.2.2.2).trans_lt (b_sq ρ)) s.2.2.1
      ev_pair (ev_snd q) ((ev_pair (ev_pair (rd (.comp .snd (.comp .fst .fst)) 5 p.1.2) N) (B.spec E _)).comp (times_made.spec E _))
    exact (K.keep last).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.Cheater
