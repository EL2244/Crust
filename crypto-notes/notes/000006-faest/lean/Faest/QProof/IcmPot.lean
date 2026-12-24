import Faest.QProof.IcmCipher
/-! How far a random transposition moves a state that depends on the cipher. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal
variable {κ n d : Nat}

abbrev CState (κ n d : Nat) := Cipher κ n → QState d
abbrev Rec (κ n : Nat) := List (BitVec κ × BitVec n)

noncomputable def nn (Ψ : CState κ n d) : Rat := icm fun E => qnorm (Ψ E)
noncomputable def dist (Ψ Φ : CState κ n d) : Rat := icm fun E => qnorm (qsub (Ψ E) (Φ E))
noncomputable def moved (T : Triple κ n) (Ψ : CState κ n d) : Rat := dist (fun E => Ψ (E.swapIn T)) Ψ
def Miss (R : Rec κ n) (T : Triple κ n) : Prop := (T.1, T.2.1) ∉ R ∧ (T.1, T.2.2) ∉ R
noncomputable def pot (R : Rec κ n) (Ψ : CState κ n d) : Rat := avg fun T : Triple κ n => ind (Miss R T) * moved T Ψ

/-- The part of the state on which call `c` is answered by `r`. -/
def part (c : CipherQ κ n) (r : BitVec n) (Ψ : CState κ n d) : CState κ n d :=
  fun E w => if E.answer c = r then Ψ E w else 0
def point (c : CipherQ κ n) (r : BitVec n) : BitVec κ × BitVec n := (c.key, if c.fwd then c.blk else r)

theorem dist_nonneg (Ψ Φ : CState κ n d) : 0 ≤ dist Ψ Φ := expect_nonneg _ fun _ => qnorm_nonneg _
theorem moved_nonneg (T : Triple κ n) (Ψ : CState κ n d) : 0 ≤ moved T Ψ := dist_nonneg _ _
theorem card_triple : (card (Triple κ n) : Rat) = 2 ^ κ * 2 ^ n * 2 ^ n := by
  simp only [card_prod, card_bitVec, Rat.natCast_mul, Rat.natCast_pow, Rat.mul_assoc]; rfl

variable {R : Rec κ n} {Ψ : CState κ n d}
theorem pot_nonneg : 0 ≤ pot R Ψ := avg_nonneg fun _ => Rat.mul_nonneg (ind_nonneg _) (moved_nonneg _ _)
theorem pot_const (ψ : QState d) : pot R (fun _ => ψ) = 0 := by
  have : qsub ψ ψ = fun _ => 0 := by funext w; unfold qsub; grind
  simp only [pot, moved, dist, this, qnorm_zero, icm, expect_const, Rat.mul_zero, avg_zero]
/-- A map that does not depend on the cipher and does not increase distances. -/
theorem pot_map {g : QState d → QState d} (h : ∀ ψ χ, qnorm (qsub (g ψ) (g χ)) ≤ qnorm (qsub ψ χ)) :
    pot R (fun E => g (Ψ E)) ≤ pot R Ψ :=
  avg_mono fun _ => Rat.mul_le_mul_of_nonneg_left (expect_mono _ fun _ => h _ _) (ind_nonneg _)
theorem gate_short {U : Fin d → Fin d → Rat} (hU : ∀ ψ, qnorm (applyGate U ψ) ≤ qnorm ψ) (ψ χ) :
    qnorm (qsub (applyGate U ψ) (applyGate U χ)) ≤ qnorm (qsub ψ χ) := by
  have : qsub (applyGate U ψ) (applyGate U χ) = applyGate U (qsub ψ χ) := by
    conv => lhs; rw [← qadd_qsub ψ χ, applyGate_add]
    funext w; unfold qsub qadd; grind
  rw [this]; exact hU _
theorem cut_sub (b v) (ψ χ : QState d) : qsub (cut b v ψ) (cut b v χ) = cut b v (qsub ψ χ) := by
  funext w; unfold qsub cut; split <;> grind
theorem pot_cut (b : Fin d → Bool) :
    pot R (fun E => cut b true (Ψ E)) + pot R (fun E => cut b false (Ψ E)) = pot R Ψ := by
  simp only [pot, moved, dist, icm, cut_sub, ← avg_add, ← Rat.mul_add, ← expect_add, qnorm_cut]

/-- The call uses the key of `T` on one of its two plaintexts. -/
def Touch (T : Triple κ n) (E : Cipher κ n) (c : CipherQ κ n) : Prop :=
  c.key = T.1 ∧ (pt E c = T.2.1 ∨ pt E c = T.2.2)

theorem swap_fix {a b z : BitVec n} (h : z ≠ a) (h' : z ≠ b) : swap a b z = z := by simp [swap, h, h']
theorem swap_mem {a b z : BitVec n} : (swap a b z = a ∨ swap a b z = b) ↔ (z = a ∨ z = b) := by
  unfold swap; grind
theorem touch_swap {T : Triple κ n} {E c} : Touch T (E.swapIn T) c ↔ Touch T E c := by
  unfold Touch pt Cipher.swapIn
  refine and_congr_right fun e => ?_
  cases c.fwd <;> simp only [e, ite_true, Bool.false_eq_true, ite_false, swap_mem]
theorem answer_swap {T : Triple κ n} {E c} (h : ¬Touch T E c) : (E.swapIn T).answer c = E.answer c := by
  unfold Touch pt at h
  unfold Cipher.answer Cipher.swapIn
  by_cases e : c.key = T.1
  · cases f : c.fwd <;> simp only [f, e, true_and, not_or, ite_true, Bool.false_eq_true, ite_false] at h ⊢ <;>
      rw [swap_fix h.1 h.2]
  · simp only [e, ite_false]

noncomputable def onT (u : SuperQ κ n d) (P : CipherQ κ n → Prop) (ψ : QState d) : Rat :=
  lsum (List.finRange d) fun w => ind (P (u.c w)) * (ψ w * ψ w)

theorem sup_diff_swap (u : SuperQ κ n d) {g g' : CipherQ κ n → BitVec n} {P : CipherQ κ n → Prop}
    (h : ∀ c, ¬P c → g' c = g c) (a b : QState d) :
    qnorm (qsub (sup u g' a) (sup u g b)) ≤ qnorm (qsub a b) + (2 * onT u P a + 2 * onT u P b) := by
  have inv (g : CipherQ κ n → BitVec n) (w) : u.put (g (u.c (u.put (g (u.c w)) w))) (u.put (g (u.c w)) w) = w := by
    rw [(u.keeps _ w).1, (u.keeps _ w).2]
  have A (g : CipherQ κ n → BitVec n) (ψ : QState d) :
      lsum (List.finRange d) (fun w => ind (P (u.c w)) * (sup u g ψ w * sup u g ψ w)) = onT u P ψ := by
    have := Faest.lsum_invol (σ := fun w => u.put (g (u.c w)) w) (inv g) fun w => ind (P (u.c w)) * (ψ w * ψ w)
    simpa only [(u.keeps _ _).1, onT, sup] using this
  rw [← A g' a, ← A g b, ← qn_sup u g (qsub a b), qnorm_eq, qnorm_eq, ← lsum_mul_left, ← lsum_mul_left, ← lsum_add,
    ← lsum_add]
  refine lsum_mono fun w _ => ?_
  simp only [qsub, sup]
  by_cases s : P (u.c w)
  · rw [ind_true s]
    have := sq_pos (a (u.put (g' (u.c w)) w) + b (u.put (g (u.c w)) w))
    have := sq_pos (a (u.put (g (u.c w)) w) - b (u.put (g (u.c w)) w))
    grind
  · rw [ind_false s, h _ s]; grind

theorem avg_pair (k : BitVec κ) (z : BitVec n) :
    avg (fun T : Triple κ n => ind (k = T.1 ∧ (z = T.2.1 ∨ z = T.2.2))) ≤ 2 / (2 ^ κ * 2 ^ n) := by
  have e (m : Nat) (v : BitVec m) : avg (fun a => ind (v = a)) = 1 / 2 ^ m := by
    rw [avg_congr fun a => ind_congr (eq_comm (a := v) (b := a)), avg_ind_eq, card_bitVec, Rat.natCast_pow]; rfl
  have h : avg (fun x : BitVec n × BitVec n => ind (z = x.1 ∨ z = x.2)) ≤ 2 / 2 ^ n := by
    refine Rat.le_trans (avg_ind_or_le _ _) ?_
    simp only [avg_prod, avg_const, e]
    grind
  rw [avg_prod]
  simp only [ind_and, avg_mul_left, avg_mul_right, e]
  have p : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have q : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (one_div_pos p))
  have e2 : (1 : Rat) / 2 ^ κ * (2 / 2 ^ n) = 2 / (2 ^ κ * 2 ^ n) := by grind
  rwa [e2] at this

theorem pot_super (u : SuperQ κ n d) :
    pot R (fun E => sup u E.answer (Ψ E)) ≤ pot R Ψ + 8 / (2 ^ κ * 2 ^ n) * nn Ψ := by
  have one (T : Triple κ n) : moved T (fun E => sup u E.answer (Ψ E)) ≤
      moved T Ψ + 4 * icm fun E => onT u (Touch T E) (Ψ E) := by
    have s := icm_swapIn T fun E => onT u (Touch T E) (Ψ E)
    simp only [show ∀ E, Touch T (E.swapIn T) = Touch T E from fun E => funext fun _ => propext touch_swap] at s
    have := expect_mono (idealCipher κ n) fun E =>
      sup_diff_swap u (P := Touch T E) (fun _ => answer_swap) (Ψ (E.swapIn T)) (Ψ E)
    rw [expect_add, expect_add, expect_mul_left, expect_mul_left] at this
    unfold icm at s
    unfold moved dist icm
    grind
  have two : avg (fun T : Triple κ n => icm fun E => onT u (Touch T E) (Ψ E)) ≤ 2 / (2 ^ κ * 2 ^ n) * nn Ψ := by
    unfold nn icm
    rw [← expect_avg_comm, ← expect_mul_left]
    refine expect_mono _ fun E => ?_
    unfold onT
    rw [avg_lsum, qnorm_eq, ← lsum_mul_left]
    refine lsum_mono fun w _ => ?_
    rw [avg_mul_right]
    exact Rat.mul_le_mul_of_nonneg_right (avg_pair _ _) (sq_pos _)
  have three : pot R (fun E => sup u E.answer (Ψ E)) ≤
      pot R Ψ + 4 * avg fun T : Triple κ n => icm fun E => onT u (Touch T E) (Ψ E) := by
    unfold pot
    rw [← avg_mul_left, ← avg_add]
    refine avg_mono fun T => ?_
    have := one T
    have z : 0 ≤ icm fun E => onT u (Touch T E) (Ψ E) :=
      expect_nonneg _ fun _ => lsum_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (sq_pos _)
    by_cases m : Miss R T
    · rw [ind_true m]; grind
    · rw [ind_false m]; grind
  grind

theorem answer_swap_iff {T : Triple κ n} {c r} (h : Miss [point c r] T) (E : Cipher κ n) :
    (E.swapIn T).answer c = r ↔ E.answer c = r := by
  simp only [Miss, point, List.mem_singleton, Prod.mk.injEq] at h
  unfold Cipher.answer Cipher.swapIn swap
  grind

theorem pot_call (c : CipherQ κ n) : lsum Enum.elems (fun r => pot (point c r :: R) (part c r Ψ)) ≤ pot R Ψ := by
  unfold pot
  rw [← avg_lsum]
  refine avg_mono fun T => ?_
  have e : moved T Ψ = lsum Enum.elems fun r =>
      icm fun E => ind (r = E.answer c) * qnorm (qsub (Ψ (E.swapIn T)) (Ψ E)) := by
    unfold moved dist icm
    rw [← expect_lsum]
    simp only [lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.one_mul]
  rw [e, ← lsum_mul_left]
  refine lsum_mono fun r _ => ?_
  by_cases m : Miss (point c r :: R) T
  · have m1 : Miss [point c r] T := by simp only [Miss, List.mem_cons] at m ⊢; grind
    have m2 : Miss R T := by simp only [Miss, List.mem_cons] at m ⊢; grind
    rw [ind_true m, ind_true m2, Rat.one_mul, Rat.one_mul]
    refine expect_mono _ fun E => ?_
    by_cases a : E.answer c = r
    · have : qsub (part c r Ψ (E.swapIn T)) (part c r Ψ E) = qsub (Ψ (E.swapIn T)) (Ψ E) := by
        funext w; simp only [qsub, part, answer_swap_iff m1, a, ite_true]
      simp only [this, ind_true a.symm, Rat.one_mul, Rat.le_refl]
    · have : qsub (part c r Ψ (E.swapIn T)) (part c r Ψ E) = fun _ => 0 := by
        funext w; simp only [qsub, part, answer_swap_iff m1, a, ite_false]; grind
      simp only [this, qnorm_zero]
      exact Rat.mul_nonneg (ind_nonneg _) (qnorm_nonneg _)
  · rw [ind_false m, Rat.zero_mul]
    exact Rat.mul_nonneg (ind_nonneg _) (expect_nonneg _ fun _ => Rat.mul_nonneg (ind_nonneg _) (qnorm_nonneg _))

/-- `U` conjugated by `T`. -/
def conj (T U : Triple κ n) : Triple κ n :=
  if U.1 = T.1 then (U.1, swap T.2.1 T.2.2 U.2.1, swap T.2.1 T.2.2 U.2.2) else U

theorem conj_conj (T U : Triple κ n) : conj T (conj T U) = U := by
  unfold conj; split <;> simp [*, swap_swap]; grind
theorem swap_conj (a b x t z : BitVec n) : swap a b (swap x t z) = swap (swap a b x) (swap a b t) (swap a b z) := by
  have inj (u v : BitVec n) : swap a b u = swap a b v ↔ u = v :=
    ⟨fun e => by rw [← swap_swap a b u, e, swap_swap], fun e => e ▸ rfl⟩
  show swap a b (if z = x then t else if z = t then x else z) =
    if swap a b z = swap a b x then _ else if swap a b z = swap a b t then _ else _
  simp only [inj]
  split
  · rfl
  · split <;> rfl
theorem swapIn_conj (E : Cipher κ n) (T U : Triple κ n) :
    (E.swapIn U).swapIn T = (E.swapIn T).swapIn (conj T U) := by
  obtain ⟨k, a, b⟩ := T
  obtain ⟨j, x, t⟩ := U
  unfold Cipher.swapIn conj
  by_cases h : j = k
  · subst h
    simp only [ite_true]
    congr 1 <;> funext i z <;> by_cases e : i = j <;> simp only [e, ite_true, ite_false]
    · rw [swap_conj a b (swap a b x), swap_swap, swap_swap]
    · exact swap_conj ..
  · simp only [h, ite_false]
    congr 1 <;> funext i z <;> by_cases e : i = k <;> by_cases e' : i = j <;>
      first | exact absurd (e'.symm.trans e) h | simp [*, Ne.symm h]
theorem miss_conj {T U : Triple κ n} (h : Miss R T) : Miss R (conj T U) ↔ Miss R U := by
  unfold Miss conj swap at *
  grind

theorem pot_swap {T} (h : Miss R T) : pot R (fun E => Ψ (E.swapIn T)) = pot R Ψ := by
  unfold pot
  rw [← avg_inj (conj T) (fun a b e => by rw [← conj_conj T a, e, conj_conj]) fun U => ind (Miss R U) * moved U Ψ]
  refine avg_congr fun U => ?_
  rw [ind_congr (miss_conj h)]
  unfold moved dist
  rw [← icm_swapIn T fun E => qnorm (qsub (Ψ (E.swapIn (conj T U))) (Ψ E))]
  simp only [← swapIn_conj]

theorem dist_foldl (l : List (Triple κ n)) :
    dist (fun E => Ψ (l.foldl Cipher.swapIn E)) Ψ ≤ l.length * lsum l fun T => moved T Ψ := by
  induction l with
  | nil =>
    have (ψ : QState d) : qsub ψ ψ = fun _ => 0 := by funext w; unfold qsub; grind
    simp [dist, this, qnorm_zero, icm, lsum]
  | cons T l ih =>
    cases l with
    | nil => simp [moved, lsum]
    | cons U l =>
      generalize hl : U :: l = l' at *
      have p : (0 : Rat) < l'.length := Rat.natCast_pos.2 (by rw [← hl]; simp)
      have t : Tri (dist (fun E => Ψ ((T :: l').foldl Cipher.swapIn E)) Ψ)
          (dist (fun E => Ψ (l'.foldl Cipher.swapIn E)) Ψ) 1 (moved T Ψ) := by
        unfold moved dist
        rw [← icm_swapIn T fun E => qnorm (qsub (Ψ (l'.foldl Cipher.swapIn E)) (Ψ E))]
        refine Tri.expect _ fun E => ?_
        have := qnorm_tri (qsub (Ψ (l'.foldl Cipher.swapIn (E.swapIn T))) (Ψ (E.swapIn T))) (qsub (Ψ (E.swapIn T)) (Ψ E))
        have e : qadd (qsub (Ψ (l'.foldl Cipher.swapIn (E.swapIn T))) (Ψ (E.swapIn T))) (qsub (Ψ (E.swapIn T)) (Ψ E)) =
            qsub (Ψ (l'.foldl Cipher.swapIn (E.swapIn T))) (Ψ E) := by funext w; unfold qadd qsub; grind
        rwa [e] at this
      have h1 := t _ (one_div_pos p)
      have h2 := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + 1 / (l'.length : Rat) by have := one_div_pos p; grind)
      simp only [List.length_cons, lsum, Rat.natCast_add, Rat.natCast_ofNat]
      generalize (l'.length : Rat) = N at *
      have e1 : 1 / (1 / N) = N := by grind
      have e2 (M : Rat) : (1 + 1 / N) * (N * M) = (N + 1) * M := by grind
      rw [e1] at h1; rw [e2] at h2
      grind

theorem expect_point {Ω : Type} (μ : Prog Sig.empty Ω) (t : Ω → Option (Triple κ n)) {K : Rat}
    (h : ∀ T, μ.expect (fun ω => ind (t ω = some T)) ≤ K / (2 ^ κ * 2 ^ n * 2 ^ n)) {g : Triple κ n → Rat}
    (hg : ∀ T, 0 ≤ g T) : μ.expect (fun ω => (t ω).elim 0 g) ≤ K * avg g := by
  have e (ω) : (t ω).elim 0 g = lsum Enum.elems fun T => ind (t ω = some T) * g T := by
    cases t ω with
    | none => simp [ind_false, lsum_zero]
    | some U =>
      rw [lsum_congr (g := fun T => ind (T = U) * g U) fun T _ => by
        by_cases e : T = U
        · simp [e]
        · simp [ind_false e, ind_false (Ne.symm e)]]
      simp [lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _)]
  simp only [e, expect_lsum]
  rw [← avg_mul_left, avg, card_triple, ← lsum_div]
  refine lsum_mono fun T _ => ?_
  simp only [Rat.mul_comm _ (g T), expect_mul_left]
  have := Rat.mul_le_mul_of_nonneg_left (h T) (hg T)
  rw [Rat.div_def] at *
  grind

/-- A triple with small point probabilities. -/
theorem expect_moved {Ω : Type} (μ : Prog Sig.empty Ω) (t : Ω → Option (Triple κ n)) {K : Rat}
    (h : ∀ T, μ.expect (fun ω => ind (t ω = some T)) ≤ K / (2 ^ κ * 2 ^ n * 2 ^ n)) :
    μ.expect (fun ω => (t ω).elim 0 fun T => ind (Miss R T) * moved T Ψ) ≤ K * pot R Ψ ∧
    μ.expect (fun ω => (t ω).elim 0 fun T => ind (¬Miss R T)) ≤ 2 * K * R.length / (2 ^ κ * 2 ^ n) := by
  refine ⟨expect_point μ t h fun _ => Rat.mul_nonneg (ind_nonneg _) (moved_nonneg _ _), ?_⟩
  refine Rat.le_trans (expect_point μ t h fun _ => ind_nonneg _) ?_
  have hK : 0 ≤ K := by
    have a := Rat.le_trans (expect_nonneg μ fun _ => ind_nonneg _) (h (0, 0, 0))
    have p : (0 : Rat) < 2 ^ κ * 2 ^ n * 2 ^ n :=
      Rat.mul_pos (Rat.mul_pos (Rat.pow_pos (by decide)) (Rat.pow_pos (by decide))) (Rat.pow_pos (by decide))
    have := Rat.mul_nonneg a (Rat.le_of_lt p)
    rwa [Rat.div_mul_cancel (by grind)] at this
  have a : avg (fun T => ind (¬Miss R T)) ≤ R.length * (2 / (2 ^ κ * 2 ^ n)) := by
    refine Rat.le_trans (avg_mono fun T => ind_mono fun m => ?_)
      (avg_ind_exists_le_mul R (fun a (T : Triple κ n) => a.1 = T.1 ∧ (a.2 = T.2.1 ∨ a.2 = T.2.2)) fun a _ => avg_pair _ _)
    by_cases e : (T.1, T.2.1) ∈ R
    · exact ⟨_, e, rfl, .inl rfl⟩
    · exact ⟨(T.1, T.2.2), Classical.byContradiction fun e' => m ⟨e, e'⟩, rfl, .inr rfl⟩
  have := Rat.mul_le_mul_of_nonneg_left a hK
  rw [Rat.div_def] at *
  grind

end Faest.QI
