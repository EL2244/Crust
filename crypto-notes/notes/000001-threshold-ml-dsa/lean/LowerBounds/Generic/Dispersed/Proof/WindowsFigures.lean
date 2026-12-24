import LowerBounds.Generic.Dispersed.Proof.WindowsUnit
/-! # The figures on windows -/
namespace LowerBounds.Generic.Dispersed
open Finset

theorem weight_natAbs {A : Finset ℤ} {x : ℤ} (hx : x ∈ A) : (weight A x).natAbs = clear A / (gaps A x).natAbs := by
  rw [weight, Int.natAbs_ediv_of_dvd (gaps_dvd hx), Int.natAbs_natCast]

/-- Each common multiple of the gaps bounds the weights. -/
theorem size_le {A : Finset ℤ} {L : ℕ} (hL : 0 < L) (h : ∀ x ∈ A, (gaps A x).natAbs ∣ L) :
    ∑ x ∈ A, (weight A x).natAbs ≤ ∑ x ∈ A, L / (gaps A x).natAbs :=
  sum_le_sum fun x hx => by
    rw [weight_natAbs hx]
    exact Nat.div_le_div_right (Nat.le_of_dvd hL (Finset.lcm_dvd h))

/-- A window, read through the offsets of its places from the first. -/
theorem window_eq {N f g : ℕ} (a : Fin (f + g) → Fin N) (r : Fin g) :
    window a r = univ.image fun t : Fin (f + 1) => node N (a ⟨r.val + t.val, by have := r.isLt; have := t.isLt; omega⟩) := by
  ext x
  simp only [window, places, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t.val - r.val, by omega⟩, by congr 2; exact Fin.ext (by simp only; omega)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, by have := t.isLt; simp only; omega, rfl⟩

theorem gaps_image {n : ℕ} {v : Fin n → ℤ} (hv : Function.Injective v) (t : Fin n) :
    (gaps (univ.image v) (v t)).natAbs = ∏ k, if k = t then 1 else (v t - v k).natAbs := by
  rw [gaps, ← image_erase hv, prod_image hv.injOn, ← mul_prod_erase univ _ (mem_univ t), if_pos rfl, one_mul]
  exact (map_prod Int.natAbsHom _ _).trans (prod_congr rfl fun k hk => by rw [if_neg (ne_of_mem_erase hk)]; rfl)

theorem prod_dist (f t : ℕ) (ht : t ≤ f) :
    (∏ k ∈ range (f + 1), if k = t then 1 else ((t : ℤ) - k).natAbs) = t.factorial * (f - t).factorial := by
  induction f, ht using Nat.le_induction with
  | base =>
    rw [prod_range_succ, if_pos rfl, Nat.sub_self, ← prod_range_add_one_eq_factorial, ← prod_range_reflect]
    congr 1
    exact prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [if_neg (by omega)]; omega
  | succ f hf ih =>
    rw [prod_range_succ, ih, if_neg (by omega), show f + 1 - t = f - t + 1 by omega, Nat.factorial_succ,
      show ((t : ℤ) - ((f + 1 : ℕ) : ℤ)).natAbs = f - t + 1 by omega]
    ring

theorem widest_all (f g : ℕ) : Widest (f + g) f g (2 ^ f) := fun a ha r => by
  have hid : a = id := ha.eq_id
  subst hid
  let v : Fin (f + 1) → ℤ := fun t => node (f + g) ⟨r.val + t.val, by have := r.isLt; have := t.isLt; omega⟩
  have hv : Function.Injective v := fun s t e => by simp only [v, node] at e; exact Fin.ext (by omega)
  have hg : ∀ t, (gaps (univ.image v) (v t)).natAbs = t.val.factorial * (f - t.val).factorial := fun t => by
    rw [gaps_image hv, ← prod_dist f t (by have := t.isLt; omega), ← Fin.prod_univ_eq_prod_range
      (fun k => if k = t.val then 1 else ((t.val : ℤ) - k).natAbs)]
    refine prod_congr rfl fun k _ => ?_
    simp only [Fin.ext_iff, v, node]
    split_ifs
    · rfl
    · congr 1; push_cast; ring
  rw [window_eq]
  change ∑ x ∈ univ.image v, (weight (univ.image v) x).natAbs ≤ _
  refine (size_le f.factorial_pos fun x hx => ?_).trans (le_of_eq ?_)
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hx
    rw [hg]; exact Nat.factorial_mul_factorial_dvd_factorial (by have := t.isLt; omega)
  · rw [sum_image hv.injOn, ← Nat.sum_range_choose, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun t _ => by
      rw [hg, Nat.choose_eq_factorial_div_factorial (by have := t.isLt; omega)]

/-! ## The listing at 17 of 25 -/

/-- The value `n`, computed once, passed to `k`. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl
/-- The gaps of a list of offsets, a common multiple of them, and the bound on the weights that it gives. -/
noncomputable def gapsL (l : List ℕ) (x : ℕ) : ℕ :=
  List.rec 1 (fun k _ m => bif Nat.beq k x then m else Nat.mul (Nat.add (Nat.sub x k) (Nat.sub k x)) m) l
noncomputable def lcmL (l l' : List ℕ) : ℕ :=
  List.rec 1 (fun x _ m => force (gapsL l x) fun g => force m fun m => Nat.div (Nat.mul g m) (Nat.gcd g m)) l'
noncomputable def sizeL (l : List ℕ) : ℕ :=
  force (lcmL l l) fun L => List.rec 0 (fun x _ m => Nat.add (Nat.div L (gapsL l x)) m) l
noncomputable def allUp (p : ℕ → Bool) (lo n : ℕ) : Bool :=
  Nat.rec true (fun m b => force (Nat.add lo m) fun x => and (p x) b) n
/-- The test on all rising lists of `k` more offsets from `lo` up to 16. -/
noncomputable def listed (k : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (fun _ acc => Nat.ble (sizeL acc) 10874292)
    (fun k ih lo acc => allUp (fun x => ih (Nat.succ x) (x :: acc)) lo (Nat.sub (Nat.sub 17 k) lo)) k

theorem listed_all : listed 8 1 [0] = true := by decide +kernel

theorem of_allUp {p : ℕ → Bool} {lo n : ℕ} (h : allUp p lo n = true) (x : ℕ) (h1 : lo ≤ x) (h2 : x < lo + n) : p x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : force (lo + n) (fun x => p x && allUp p lo n) = true := h
    rw [force_eq] at h'
    rw [Bool.and_eq_true] at h'
    by_cases e : x = lo + n
    exacts [e ▸ h'.1, ih h'.2 (by omega)]

theorem of_listed (k lo : ℕ) (acc : List ℕ) (h : listed k lo acc = true) (o : Fin k → ℕ) (ho : StrictMono o)
    (hlo : ∀ t, lo ≤ o t) (hhi : ∀ t, o t + (k - t.val) ≤ 17) : sizeL ((List.ofFn o).reverse ++ acc) ≤ 10874292 := by
  induction k generalizing lo acc with
  | zero => simpa using Nat.le_of_ble_eq_true h
  | succ k ih =>
    have h0 := hhi 0
    have h1 := hlo 0
    simp only [Fin.val_zero, Nat.sub_zero] at h0
    have h2 : allUp (fun x => listed k (x + 1) (x :: acc)) lo (17 - k - lo) = true := h
    have := ih _ _ (of_allUp h2 (o 0) h1 (by omega)) (fun t => o t.succ) (fun s t e => ho (Fin.succ_lt_succ_iff.2 e))
      (fun t => ho (Fin.succ_pos t)) fun t => by have := hhi t.succ; simp only [Fin.val_succ] at this; omega
    rwa [List.ofFn_succ, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem gapsL_eq (l : List ℕ) (x : ℕ) : gapsL l x = (l.map fun k => if k = x then 1 else (x - k) + (k - x)).prod := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change (bif Nat.beq k x then gapsL l x else (x - k + (k - x)) * gapsL l x) = _
    rw [List.map_cons, List.prod_cons, ← ih]
    by_cases e : k = x
    · simp [e]
    · rw [if_neg e, Bool.cond_eq_ite, if_neg (by simpa using e)]
theorem lcmL_cons (l l' : List ℕ) (x : ℕ) : lcmL l (x :: l') = Nat.lcm (gapsL l x) (lcmL l l') := by
  change force (gapsL l x) (fun g => force (lcmL l l') fun m => g * m / Nat.gcd g m) = _
  rw [force_eq, force_eq, Nat.lcm]
theorem sizeL_eq (l : List ℕ) : sizeL l = (l.map fun x => lcmL l l / gapsL l x).sum := by
  refine (force_eq _ _).trans ?_
  generalize lcmL l l = L
  generalize gapsL l = G
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

theorem dvd_lcmL (l l' : List ℕ) : (∀ x ∈ l', gapsL l x ∣ lcmL l l') ∧ ((∀ x ∈ l', 0 < gapsL l x) → 0 < lcmL l l') := by
  induction l' with
  | nil => exact ⟨by simp, fun _ => Nat.one_pos⟩
  | cons y l' ih =>
    rw [lcmL_cons]
    refine ⟨fun x hx => ?_, fun h => Nat.lcm_pos (h y List.mem_cons_self) (ih.2 fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [Nat.dvd_lcm_left _ _, (ih.1 x hx).trans (Nat.dvd_lcm_right _ _)]

theorem size_image_le {n : ℕ} (c : ℤ) (o : Fin n → ℕ) (ho : Function.Injective o) (l : List ℕ) (hl : l.Perm (List.ofFn o)) :
    ∑ x ∈ univ.image fun t => c + o t, (weight (univ.image fun t => c + o t) x).natAbs ≤ sizeL l := by
  have hv : Function.Injective fun t => c + (o t : ℤ) := fun s t e => ho (by simpa using e)
  have hg : ∀ t, (gaps (univ.image fun t => c + (o t : ℤ)) (c + o t)).natAbs = gapsL l (o t) := fun t => by
    rw [gaps_image hv t, gapsL_eq, (hl.map _).prod_eq, List.map_ofFn, List.prod_ofFn]
    refine prod_congr rfl fun k _ => ?_
    simp only [Function.comp, ho.eq_iff]
    split_ifs
    · rfl
    · omega
  have hpos : ∀ x ∈ l, 0 < gapsL l x := fun x hx => by
    obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).1 (hl.mem_iff.1 hx)
    rw [← hg, Int.natAbs_pos]
    exact_mod_cast gaps_ne_zero (K := ℚ) Int.cast_injective.injOn (mem_image_of_mem _ (mem_univ t))
  refine (size_le (L := lcmL l l) ((dvd_lcmL _ _).2 hpos) fun x hx => ?_).trans (le_of_eq ?_)
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hx
    rw [hg]; exact (dvd_lcmL _ _).1 _ (hl.mem_iff.2 ((List.mem_ofFn' _ _).2 ⟨t, rfl⟩))
  · rw [sum_image hv.injOn, sizeL_eq, (hl.map _).sum_eq, List.map_ofFn, List.sum_ofFn]
    exact sum_congr rfl fun t _ => by rw [hg]; rfl

theorem rises {n N : ℕ} {a : Fin n → Fin N} (ha : StrictMono a) (d : ℕ) : ∀ (s t : Fin n), t.val = s.val + d →
    (a s).val + d ≤ (a t).val := by
  induction d with
  | zero => intro s t e; rw [show t = s from Fin.ext e]; rfl
  | succ d ih =>
    intro s t e
    have h1 := ih s ⟨s.val + d, by have := t.isLt; omega⟩ rfl
    have h2 : a ⟨s.val + d, by have := t.isLt; omega⟩ < a t := ha (Fin.lt_def.2 (by simp only; omega))
    have := Fin.lt_def.1 h2
    omega

theorem widest_17 : Widest 25 8 9 10874292 := fun a ha r => by
  have hr := r.isLt
  let at' : Fin 9 → Fin (8 + 9) := fun t => ⟨r.val + t.val, by have := t.isLt; omega⟩
  let o : Fin 9 → ℕ := fun t => (a (at' t)).val - (a (at' 0)).val
  have up : ∀ s t : Fin 9, s.val ≤ t.val → (a (at' s)).val + (t.val - s.val) ≤ (a (at' t)).val := fun s t h =>
    rises ha _ _ _ (by simp only [at']; omega)
  have mono : StrictMono o := fun s t h => by
    have h := Fin.lt_def.1 h
    have h1 := up s t h.le; have h2 := up 0 s (Nat.zero_le _)
    simp only [o]; omega
  have e : window a r = univ.image fun t => node 25 (a (at' 0)) + o t := by
    rw [window_eq]
    congr 1; funext t
    have := up 0 t (Nat.zero_le _)
    change node 25 (a (at' t)) = _
    simp only [node, o]; omega
  rw [e]
  refine (size_image_le _ o mono.injective _ (List.reverse_perm _)).trans ?_
  have := of_listed 8 1 [0] listed_all (fun t => o t.succ) (fun s t h => mono (Fin.succ_lt_succ_iff.2 h))
    (fun t => by have := mono (Fin.succ_pos t); omega) fun t => by
      have h1 := rises ha r.val ⟨0, by omega⟩ (at' 0) (by simp [at'])
      have h2 := rises ha (8 - r.val) (at' 8) ⟨16, by omega⟩ (by simp only [at']; omega)
      have h3 := (a ⟨16, by omega⟩).isLt
      have h4 := up t.succ 8 (by have := t.isLt; simp only [Fin.val_succ]; omega)
      have h5 := t.isLt
      simp only [Fin.val_succ, o] at h4 ⊢
      omega
  rwa [List.ofFn_succ, List.reverse_cons, show o 0 = 0 from Nat.sub_self _]

theorem figures : Figures := by
  refine ⟨widest_all, fun W => ⟨fun h => ?_, fun h a ha r => (widest_17 a ha r).trans h⟩, by decide +kernel, by decide +kernel⟩
  have := h ![0, 2, 5, 8, 9, 10, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (by decide) 0
  refine le_trans (le_of_eq ?_) this
  decide +kernel

end LowerBounds.Generic.Dispersed
