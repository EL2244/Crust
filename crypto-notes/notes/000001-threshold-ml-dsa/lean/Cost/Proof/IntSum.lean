import Cost.Proof.Int
import Cost.Proof.ShapeVec
/-! # Sums, sups, powers and centred values -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
namespace Cost
open Classical Common Val Finset
open Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' g : Code} {a b d k m m' m'' n N : ℕ}

/-! ## Powers and max -/
theorem max_made : Made 12 fun g => ∀ a b E (s t : ℕ) u w, sized a s u → sized b t w →
    Ev E (pair u w) (max s t) (sized (max a b)) g (a + b + 6) :=
  ⟨.ite (ap .sub .fst .snd) .fst .snd, fun a b E s t u w p p' => by
    have S : Ev E (pair u w) s _ .fst 1 := ⟨_, _, rfl, p, le_rfl⟩; have T : Ev E (pair u w) t _ .snd 1 := ⟨_, _, rfl, p', le_rfl⟩
    have D := (inferInstance : Ev E (pair u w) (s - t) _ _ _)
    refine (D.branch (p := t < s) (m' := 1) (m'' := 1) (fun _ e => by rw [(sized_num.1 e).1]; simp; omega) (fun e => ?_) fun e => ?_).le (by omega)
    · rw [max_eq_left e.le]; exact S.mono (fun _ z => ⟨z.1, z.2.trans (le_max_left ..)⟩) le_rfl
    · rw [max_eq_right (not_lt.1 e)]; exact T.mono (fun _ z => ⟨z.1, z.2.trans (le_max_right ..)⟩) le_rfl, by decide +kernel⟩
instance {s t : ℕ} [h : Ev E v s (sized a) c m] [h' : Ev E v t (sized b) c' m'] : Ev E v (max s t) (sized (max a b))
    (.comp max_made.code (.pair c c')) (m + m' + 1 + (a + b + 6) + 1) := h.via h' (max_made.spec a b E s t)
instance {s : ℕ} [h : Ev E v s (sized a) c m] : Ev E v (s ^ 2) (sized (a + a)) (.comp (ap .mul .id .id) c) (m + (a * a + 4) + 1) :=
  h.comp fun u p => by
    have S : Ev E u s _ .id 1 := ⟨_, _, rfl, p, le_rfl⟩
    exact (sq s).symm ▸ (inferInstance : Ev E u (s * s) _ _ _).le (by omega)
instance {z : ℤ} [h : Ev E v (((z.natAbs ^ 2 : ℕ) : ℤ)) (sized a) c m] : Ev E v (z ^ 2) (sized a) c m :=
  (show ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 by push_cast; exact sq_abs z) ▸ h
/-- A power of two whose exponent is at most N. -/
instance (priority := 950) [h : Ev E v k (upto N) c m] :
    Ev E v (2 ^ k) (sized (N + 2)) (ap .shl (.num 1) c) (2 + m + 1 + (2 + wd N + N) + 1) := by
  obtain ⟨u, j, h1, ⟨rfl, h2⟩, h3⟩ := h.out
  have K : Ev E v k (sized (wd N)) c m := ⟨_, _, h1, sized_num.2 ⟨rfl, wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size h2)⟩, h3⟩
  exact (((ev_num 1 2).shl K h2).as fun _ t => by rw [one_mul] at t; exact t).tight (by
    change (2 ^ k).size + 1 ≤ _; rw [Nat.size_pow]; omega)
/-- A power of two whose exponent has a code of at most a bits. -/
instance (priority := 900) [h : Ev E v k (sized a) c m] :
    Ev E v (2 ^ k) (sized (2 + 2 ^ (a - 1))) (ap .shl (.num 1) c) (2 + m + 1 + (2 + a + 2 ^ (a - 1)) + 1) :=
  ((ev_num 1 2).shl h (lt_pow h.bound).le).as fun _ t => by rw [one_mul] at t; exact t
instance [h : Ev E v (2 ^ (8 * k)) (sized a) c m] : Ev E v (256 ^ k) (sized a) c m := pow8 k ▸ h
/-- A power of two with a fixed exponent is a constant. -/
instance (priority := 1100) [Fixed k] : Ev E v (2 ^ k) (sized (k + 2)) (.num (2 ^ k)) (k + 2) :=
  ev_num _ _ (by rw [Nat.size_pow])

/-! ## ZMod n -/
instance [NeZero n] [h : Ev E v (lit (1 % n)) (sized b) c m] : Ev E v (1 : ZMod n) (sized b) c m :=
  h.zmod (ZMod.val_one_eq_one_mod n)
instance (priority := 600) [NeZero n] [k.AtLeastTwo] [h : Ev E v (lit (k % n)) (sized b) c m] :
    Ev E v (no_index (OfNat.ofNat k : ZMod n)) (sized b) c m := h.zmod (ZMod.val_natCast n k)
instance [h : Ev E v ((2 ^ k : ℕ) : ZMod n) (sized b) c m] : Ev E v ((2 : ZMod n) ^ k) (sized b) c m := by
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h
theorem valMinAbs_eq [NeZero n] (s : ZMod n) :
    (if s.val ≤ lit (n / 2) then (s.val : ℤ) else -((lit n - s.val : ℕ) : ℤ)) = s.valMinAbs := by
  rw [ZMod.valMinAbs_def_pos]; have := (ZMod.val_lt s).le; unfold lit; split_ifs <;> omega
instance [NeZero n] {s : ZMod n} {r} [h : Ev E v s r c m] [h' : ∀ z : Held r, Ev E (under v z.w)
    (if z.a.val ≤ lit (n / 2) then (z.a.val : ℤ) else -((lit n - z.a.val : ℕ) : ℤ)) (sized b) c' m'] :
    Ev E v s.valMinAbs (sized (wd n + 3)) (.comp c' c) (m + m' + 1) := h.comp fun u p =>
  (valMinAbs_eq s ▸ h' ⟨s, u, p⟩ : Ev E u s.valMinAbs _ _ _).tight (by
    have := size_int s.valMinAbs; have := Nat.size_le_size ((ZMod.natAbs_valMinAbs_le s).trans (Nat.div_le_self n 2))
    rw [wd_eq]; omega)

/-! ## Folds over Fin n -/
/-- Each round computes f i, and g joins it to the state. -/
theorem Ev.gather {f : Fin n → β} {r : Rep β} {x : α} {r₀ : Rep α} {e : γ} {r₁ : Rep γ} (I : ℕ → Val → Prop)
    (hn : Ev E v n (Cost.upto N) c'' m'') (h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) r c m) (h₀ : Ev E v x r₀ c' m')
    (start : ∀ s, r₀ x s → I 0 s)
    (step : ∀ i (l : i < n) s t, I i s → r (f ⟨i, l⟩) t → Ev E (pair s t) () (fun _ => I (i + 1)) g k)
    (stop : ∀ s, I n s → r₁ e s) : Ev E v e r₁ (Cost.upToBy c'' c' (.comp g (.pair .snd (.comp c .fst))))
      (N * (1 + (1 + m + 1) + 1 + k + 1 + 2 * N.size + 17) + m' + m'' + 9) :=
  Ev.upToBy I hn h₀ start (fun i l s u => Ev.via (s := ()) (r := fun _ t => t = s) ⟨_, _, rfl, rfl, le_rfl⟩
    (Ev.comp (e := ()) (r := fun _ t => t = pair v (num i)) ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ t =>
      t ▸ h (index ⟨i, l⟩ hn.most)) fun _ t e p => e ▸ step i l s t u p) stop
/-- The function on ℕ that extends f by z. -/
def wide_tight (f : Fin n → β) (z : β) (j : ℕ) : β := if e : j < n then f ⟨j, e⟩ else z
theorem wide_lt {f : Fin n → β} {z : β} {j : ℕ} (e : j < n) : wide_tight f z j = f ⟨j, e⟩ := dif_pos e
theorem sum_wide [AddCommMonoid β] (f : Fin n → β) : ∑ j ∈ range n, wide_tight f 0 j = ∑ i, f i := by
  rw [sum_range]; exact sum_congr rfl fun i _ => wide_lt i.isLt
theorem size_sum {f : ℕ → ℕ} {i : ℕ} (l : i ≤ n) (h : ∀ j < i, (f j).size < b) : (∑ j ∈ range i, f j).size < wd n + b := by
  have : ∑ j ∈ range i, f j ≤ n * 2 ^ (b - 1) :=
    (sum_le_card_nsmul _ _ _ fun j e => (lt_pow (h j (mem_range.1 e))).le).trans (by
      rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ l)
  have := Nat.size_le_size this; have := size_mul n (2 ^ (b - 1)); rw [Nat.size_pow] at this
  rcases Nat.eq_zero_or_pos i with rfl | e
  · simp [wd_eq]
  · have := h 0 e; rw [wd_eq]; omega
variable {f : Fin n → ℕ} {f' : Fin n → ℤ} [hn : Up E v n N c' m']
instance evSumNat [h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (∑ i, f i) (sized (wd N + b)) (upToBy c' (.num 0) (.comp (.op .add) (.pair .snd (.comp c .fst))))
      (N * (1 + (1 + m + 1) + 1 + (wd N + b + b) + 1 + 2 * N.size + 17) + 1 + m' + 9) :=
  have all (j) (l : j < n) : (wide_tight f 0 j).size < b := by
    rw [wide_lt l]; exact (h (index ⟨j, l⟩ hn.ev.most)).bound
  Ev.gather (fun i s => s = num (∑ j ∈ range i, wide_tight f 0 j)) hn.ev h (ev_num 0 1) (fun _ u => u.1) (fun i l s t u p => by
    obtain ⟨rfl, p⟩ := (sized_num (x := f ⟨i, l⟩)).1 p; subst u
    have := size_sum (l.le.trans hn.ev.most) fun j e => all j (e.trans l)
    exact ⟨_, _, rfl, by rw [sum_range_succ, wide_lt l]; rfl, by simp [Val.nat, fst, snd]; omega⟩)
    fun s u => sized_num.2 ⟨by rw [u, sum_wide], by rw [← sum_wide]; exact size_sum hn.ev.most all⟩
instance evSumInt [h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f' i.a) (sized b) c m] :
    Ev E v (∑ i, f' i) (sized (wd N + b + 2)) (upToBy c' (.pair (.num 0) (.num 0)) (.comp add_made.code (.pair .snd (.comp c .fst))))
      (N * (1 + (1 + m + 1) + 1 + (12 * (wd N + b + 2 + b) + 120) + 1 + 2 * N.size + 17) + 3 + m' + 9) :=
  have part (i) (l : i ≤ n) : (code (∑ j ∈ range i, wide_tight f' 0 j)).size ≤ wd N + b + 2 := by
    have := size_sum (b := b - 2) (f := fun j => (wide_tight f' 0 j).natAbs) (l.trans hn.ev.most) fun j e => by
      have l' := e.trans_le l
      have := (h (index ⟨j, l'⟩ hn.ev.most)).bound; have := size_int (f' ⟨j, l'⟩)
      rw [wide_lt l']; simp only [index] at *; omega
    have := Nat.size_le_size (Int.natAbs_sum_le (range i) (wide_tight f' 0)); have := size_int (∑ j ∈ range i, wide_tight f' 0 j)
    rcases Nat.eq_zero_or_pos i with rfl | e
    · simp [code, Val.size, wd_eq]; omega
    · have l' := e.trans_le l
      have := (h (index ⟨0, l'⟩ hn.ev.most)).bound; have := size_int (f' ⟨0, l'⟩)
      simp only [index] at *; omega
  Ev.gather (x := (0 : ℤ)) (fun i s => s = code (∑ j ∈ range i, wide_tight f' 0 j)) hn.ev h inferInstance (fun _ u => u.1)
    (fun i l s t u p => (add_made.spec _ b E _ _ s t ⟨u, u ▸ part i l.le⟩ p).as fun _ z => by
      rw [z.1, sum_range_succ, wide_lt l])
    fun s u => ⟨by rw [u, sum_wide], u ▸ part n le_rfl⟩
instance evSup [h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (univ.sup f) (sized (max 1 b)) (upToBy c' (.num 0) (.comp max_made.code (.pair .snd (.comp c .fst))))
      (N * (1 + (1 + m + 1) + 1 + (max 1 b + b + 6) + 1 + 2 * N.size + 17) + 1 + m' + 9) :=
  Ev.gather (fun i s => sized (max 1 b) ((range i).sup (wide_tight f 0)) s) hn.ev h (ev_num 0 1) (fun _ u => ⟨u.1, u.2.trans (le_max_left ..)⟩)
    (fun i l s t u p => (max_made.spec _ b E _ _ s t u p).as fun _ z => by
      rw [range_add_one, sup_insert, wide_lt l]; exact ⟨z.1.trans (congrArg num (max_comm ..)), z.2.trans (by omega)⟩)
    fun s u => (show (range n).sup (wide_tight f 0) = univ.sup f from le_antisymm
      (Finset.sup_le fun j e => wide_lt (f := f) (mem_range.1 e) ▸ le_sup (f := f) (mem_univ _))
      (Finset.sup_le fun i _ => wide_lt (f := f) (z := 0) i.isLt ▸ le_sup (f := wide_tight f 0) (mem_range.2 i.isLt))) ▸ u
/-- The number of places that pass a test. -/
instance {p : Fin n → Prop} {d : ∀ i, PLift (Decidable (p i))} [h : Ev E v (∑ i, if p i then 1 else 0 : ℕ) (sized b) c m] :
    Ev E v (@Finset.filter _ p (fun i => (d i).down) univ).card (sized b) c m := by
  rw [card_filter]; convert h
end Cost
