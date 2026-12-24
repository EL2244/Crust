import Faest.QProof.IcmInjCubeDefs
/-! A winning list, in terms of programmed ciphers. -/
namespace Faest.QI.Cube
open Prog hiding pure bind
open Ideal Ideal.Inj
variable {κ m d b : Nat} {α : Type}

abbrev F4 (κ b : Nat) := Block → Vector Block b → BitVec κ → BitVec κ → Rat
noncomputable def A4 (f : F4 κ b) : Rat := avg fun X => avg fun v => avg fun k => avg fun k' => f X v k k'

theorem A4_mono {f g : F4 κ b} (h : ∀ X v k k', f X v k k' ≤ g X v k k') : A4 f ≤ A4 g :=
  avg_mono fun _ => avg_mono fun _ => avg_mono fun _ => avg_mono fun _ => h ..
theorem A4_add (f g : F4 κ b) : A4 (fun X v k k' => f X v k k' + g X v k k') = A4 f + A4 g := by
  simp only [A4, avg_add]
theorem A4_mul (c : Rat) (f : F4 κ b) : A4 (fun X v k k' => c * f X v k k') = c * A4 f := by
  simp only [A4, avg_mul_left]
theorem icm_A4 (f : Cipher κ 128 → F4 κ b) :
    icm (fun E => A4 (f E)) = A4 fun X v k k' => icm fun E => f E X v k k' := by
  simp only [A4, icm, expect_avg_comm]

theorem card_mul_avg {β : Type} [Enum β] [Nonempty β] (f : β → Rat) : card β * avg f = lsum Enum.elems f := by
  have := card_pos' (α := β)
  unfold avg; grind

theorem le_card_avg {β : Type} [Enum β] {f : β → Rat} (h : ∀ a, 0 ≤ f a) (a : β) : f a ≤ card β * avg f := by
  have : Nonempty β := ⟨a⟩
  rw [card_mul_avg]; exact le_lsum_of_mem (fun a _ => h a) (Enum.complete a)

theorem cB (n : Nat) : (card (BitVec n) : Rat) = 2 ^ n := by simp
theorem cV : (card (Vector Block b) : Rat) = (2 ^ 128) ^ b := by
  rw [card_vector, Rat.natCast_pow, cB]

theorem two_le {f : F4 κ b} (h : ∀ X v k k', 0 ≤ f X v k k') (X v) {k k'} (e : k ≠ k') :
    f X v k k' + f X v k' k ≤ 2 ^ 128 * 2 ^ κ * 2 ^ κ * (2 ^ 128) ^ b * A4 f := by
  have p : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have q : (0 : Rat) < (2 ^ 128) ^ b := Rat.pow_pos (Rat.pow_pos (by decide))
  have n2 (X v k) : 0 ≤ avg (f X v k) := avg_nonneg (h X v k)
  have n3 (X v) : 0 ≤ avg fun k => avg (f X v k) := avg_nonneg (n2 X v)
  have h1 := le_card_avg (h X v k) k'
  have h2 := le_card_avg (h X v k') k
  have h3 := lsum_le_of_subset (l₁ := [k, k']) (l₂ := Enum.elems) (by simp [e]) (fun a _ => Enum.complete a)
    (f := fun k => avg (f X v k)) fun a _ => n2 X v a
  rw [← card_mul_avg] at h3
  have h4 := le_card_avg (n3 X) v
  have h5 := le_card_avg (f := fun X => avg fun v => avg fun k => avg (f X v k)) (fun X => avg_nonneg (n3 X)) X
  simp only [lsum, cB, cV] at h1 h2 h3 h4 h5
  have h3' := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt p)
  have h4' := Rat.mul_le_mul_of_nonneg_left h4 (Rat.le_of_lt (Rat.mul_pos p p))
  have h5' := Rat.mul_le_mul_of_nonneg_left h5 (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos p p) q))
  show _ ≤ _ * avg fun X => avg fun v => avg fun k => avg (f X v k)
  grind

def Fits (E : Cipher κ 128) (k : BitVec κ) (l : List (Block × Block)) : Prop := ∀ xy ∈ l, E.enc k xy.1 = xy.2

theorem zip_iff {f : Block → Block} : ∀ {xs ys : List Block}, xs.length = ys.length →
    ((∀ xy ∈ xs.zip ys, f xy.1 = xy.2) ↔ xs.map f = ys)
  | [], [], _ => by simp
  | x :: xs, y :: ys, h => by
    simp only [List.zip_cons_cons, List.forall_mem_cons, List.map_cons, List.cons.injEq]
    rw [zip_iff (by simpa using h)]

variable (hb : b ≤ 4)
theorem win_len (X) (v : Vector Block b) : ((counter b hb).win X).length = v.toList.length := by
  rw [Win.len, Vector.length_toList]; rfl
theorem fits_iff (E : Cipher κ 128) (k X v) : Fits E k (prs hb X v) ↔ gE hb E k X = v.toList := zip_iff (win_len hb X v)
theorem prs_fst (X v) : (prs hb X v).map (·.1) = (counter b hb).win X :=
  List.map_fst_zip (Nat.le_of_eq (win_len hb X v))
theorem prs_snd (X v) : (prs hb X v).map (·.2) = v.toList := List.map_snd_zip (Nat.le_of_eq (win_len hb X v).symm)
theorem prs_len (X v) : (prs hb X v).length = b := by
  rw [← List.length_map (·.2), prs_snd, Vector.length_toList]

theorem prog1 (k : BitVec κ) (X) {v} (hv : v.toList.Nodup) (f : Cipher κ 128 → Rat) :
    icm (fun E => ind (Fits E k (prs hb X v)) * f E) * ff (2 ^ 128) b = icm fun E => f (program E k (prs hb X v)) := by
  have := icm_program k (l := prs hb X v) (by rw [prs_fst]; exact Win.nodup ..) (by rwa [prs_snd]) f
  rwa [prs_len] at this

theorem prog2 {k k' : BitVec κ} (e : k ≠ k') (X v) (g : Cipher κ 128 → Rat) :
    icm (fun E => ind (Fits E k' (prs hb X v)) * (ind (Fits E k (prs hb X v)) * g E)) * ff (2 ^ 128) b * ff (2 ^ 128) b =
      ind v.toList.Nodup * icm fun E => g (program (program E k (prs hb X v)) k' (prs hb X v)) := by
  by_cases hv : v.toList.Nodup
  · rw [prog1 hb k' X hv, ind_true hv, Rat.one_mul, ← prog1 hb k X hv fun E => g (program E k' _)]
    simp only [Fits, (program_other _ _ e).1]
  · rw [ind_false hv, icm_congr (g := fun _ => 0)]
    · simp [icm]
    · intro E hE
      rw [ind_false, Rat.zero_mul]
      intro h
      rw [fits_iff] at h
      exact hv (h ▸ nodup_map_of_inj (Win.nodup ..) fun _ _ => hE.inj)

theorem sq4 {η : Rat} (hη : 0 < η) (a x y z : Rat) :
    a * a ≤ (1 + η) * (2.02 * (x * x) + 2.02 * (y * y) + 101 * (z * z)) +
      (1 + 1 / η) * ((a - x - y + z) * (a - x - y + z)) := by
  have h := Tri.sq (x + y - z) (a - x - y + z) η hη
  have h1 := sq_pos (x - y)
  have h2 := sq_pos (x + y + 100 * z)
  have h3 : (x + y - z) ^ 2 ≤ 2.02 * (x * x) + 2.02 * (y * y) + 101 * (z * z) := by grind
  have := Rat.mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + η by grind)
  grind

theorem icm4 {η : Rat} (hη : 0 < η) (l k k') (Φ : CState κ 128 d) :
    icm (fun E => qnorm (Φ (program (program E k l) k' l))) ≤
      (1 + η) * (2.02 * icm (fun E => qnorm (Φ (program E k l))) + 2.02 * icm (fun E => qnorm (Φ (program E k' l))) +
        101 * nn Φ) + (1 + 1 / η) * icm fun E => qnorm (dd l k k' Φ E) := by
  simp only [nn, icm, ← expect_mul_left, ← expect_add]
  refine expect_mono _ fun E => ?_
  simp only [H3.qn_eq, ← lsum_mul_left, ← lsum_add]
  exact lsum_mono fun w _ => sq4 hη ..

abbrev Has (L : Nat) (l : Pairs) (X : Block) (y : List Block) : Prop := l.length ≤ L ∧ (X, y) ∈ l

theorem term1 (L : Nat) (l : Pairs) (Φ : CState κ 128 d) :
    (2 ^ 128) ^ b * avg (fun X => avg fun v : Vector Block b => avg fun k : BitVec κ =>
      ind (Has L l X v.toList) * (ind v.toList.Nodup * icm fun E => qnorm (Φ (program E k (prs hb X v))))) ≤
      ff (2 ^ 128) b * hon hb L l Φ := by
  have q : (0 : Rat) < (2 ^ 128) ^ b := Rat.pow_pos (Rat.pow_pos (by decide))
  have hM : (0 : Rat) ≤ ff (2 ^ 128) b := by
    match b, hb with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [ff]; decide +kernel
  simp only [hon, icm, expect_avg_comm, ← avg_mul_left]
  refine avg_mono fun X => ?_
  rw [avg_comm]
  refine avg_mono fun k => ?_
  have s1 (v : Vector Block b) : (2 ^ 128) ^ b * (ind (Has L l X v.toList) *
      (ind v.toList.Nodup * icm fun E => qnorm (Φ (program E k (prs hb X v))))) ≤
      ff (2 ^ 128) b * icm fun E => (2 ^ 128) ^ b * (ind (Has L l X (gE hb E k X)) * qnorm (Φ E)) *
        ind (gE hb E k X = v.toList) := by
    by_cases h : Has L l X v.toList ∧ v.toList.Nodup
    · rw [ind_true h.1, ind_true h.2, ← prog1 hb k X h.2 fun E => qnorm (Φ E)]
      have : icm (fun E => (2 ^ 128) ^ b * (ind (Has L l X (gE hb E k X)) * qnorm (Φ E)) * ind (gE hb E k X = v.toList)) =
          (2 ^ 128) ^ b * icm fun E => ind (Fits E k (prs hb X v)) * qnorm (Φ E) := by
        unfold icm; rw [← expect_mul_left]
        congr 1; funext E
        by_cases e : gE hb E k X = v.toList
        · rw [ind_true e, ind_true ((fits_iff ..).2 e), ind_true (e ▸ h.1)]; grind
        · rw [ind_false e, ind_false (mt (fits_iff ..).1 e)]; grind
      rw [this]; grind
    · have z : ind (Has L l X v.toList) * ind v.toList.Nodup = 0 := by rw [← ind_and, ind_false h]
      rw [← Rat.mul_assoc (ind _), z, Rat.zero_mul, Rat.mul_zero]
      exact Rat.mul_nonneg hM (expect_nonneg _ fun E => Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt q)
        (Rat.mul_nonneg (ind_nonneg _) (H3.qn_nonneg _))) (ind_nonneg _))
  refine Rat.le_trans (avg_mono s1) ?_
  rw [avg_mul_left]
  refine Rat.mul_le_mul_of_nonneg_left ?_ hM
  unfold icm
  rw [← expect_avg_comm]
  refine expect_mono _ fun E => ?_
  rw [avg_mul_left]
  have u := avg_ind_le_of_unique (p := fun v : Vector Block b => gE hb E k X = v.toList)
    fun a a' h h' => Vector.toList_inj.1 (h.symm.trans h')
  rw [cV] at u
  have n := Rat.mul_nonneg (ind_nonneg (Has L l X (gE hb E k X))) (H3.qn_nonneg (Φ E))
  have := Rat.mul_le_mul_of_nonneg_left u (Rat.mul_nonneg (Rat.le_of_lt q) n)
  refine Rat.le_trans this (Std.le_of_eq ?_)
  have : (2 ^ 128 : Rat) ^ b ≠ 0 := by grind
  grind

theorem term0 (L : Nat) (l : Pairs) :
    2 ^ 128 * (2 ^ 128) ^ b * avg (fun X => avg fun v : Vector Block b => ind (Has L l X v.toList)) ≤ L := by
  have q : (0 : Rat) < 2 ^ 128 * (2 ^ 128) ^ b := Rat.mul_pos (by decide +kernel) (Rat.pow_pos (Rat.pow_pos (by decide)))
  rw [← avg_prod fun a : Block × Vector Block b => ind (Has L l a.1 a.2.toList)]
  by_cases hl : l.length ≤ L
  · have h := avg_ind_exists_le_mul l (fun c (a : Block × Vector Block b) => (a.1, a.2.toList) = c)
      (ε := 1 / card (Block × Vector Block b)) fun c _ => avg_ind_le_of_unique fun a a' h h' => by
        have := Prod.mk.inj (h.trans h'.symm)
        exact Prod.ext this.1 (Vector.toList_inj.1 this.2)
    have h' := Rat.le_trans (avg_mono fun a => ind_mono (p := Has L l a.1 a.2.toList) fun e => ⟨_, e.2, rfl⟩) h
    rw [card_prod, Rat.natCast_mul, cB, cV] at h'
    have := Rat.mul_le_mul_of_nonneg_left h' (Rat.le_of_lt q)
    have hl' : (l.length : Rat) ≤ L := Rat.natCast_le_natCast.2 hl
    refine Rat.le_trans this (Rat.le_trans (Std.le_of_eq ?_) hl')
    generalize (2 ^ 128 * (2 ^ 128) ^ b : Rat) = T at q
    have : T ≠ 0 := by grind
    grind
  · simp only [ind_false fun h : Has L l _ _ => hl h.1, avg_zero, Rat.mul_zero]
    exact Rat.natCast_nonneg

theorem wit (L : Nat) (l : Pairs) (E : Cipher κ 128) {c : Rat} (hc : 0 ≤ c) :
    2 * (ind (Wins hb L E l) * c) ≤ 2 ^ 128 * 2 ^ κ * 2 ^ κ * (2 ^ 128) ^ b * A4 fun X v k k' =>
      ind (k ≠ k' ∧ Has L l X v.toList) * (ind (Fits E k' (prs hb X v)) * (ind (Fits E k (prs hb X v)) * c)) := by
  have n : ∀ (X : Block) (v : Vector Block b) (k k' : BitVec κ), 0 ≤ ind (k ≠ k' ∧ Has L l X v.toList) *
      (ind (Fits E k' (prs hb X v)) * (ind (Fits E k (prs hb X v)) * c)) := fun _ _ _ _ =>
    Rat.mul_nonneg (ind_nonneg _) (Rat.mul_nonneg (ind_nonneg _) (Rat.mul_nonneg (ind_nonneg _) hc))
  by_cases h : Wins hb L E l
  · obtain ⟨hl, ⟨X, y⟩, hm, k, k', e, h1, h2⟩ := id h
    have len : y.toArray.size = b := by
      have : y = gE hb E k X := h1.symm
      rw [this, List.size_toArray]; unfold gE Inj.val; rw [List.length_map, Win.len]; rfl
    have t := two_le n X ⟨y.toArray, len⟩ e
    have f1 := (fits_iff hb E k X ⟨y.toArray, len⟩).2 h1
    have f2 := (fits_iff hb E k' X ⟨y.toArray, len⟩).2 h2
    rw [ind_true f1, ind_true f2, ind_true (p := k ≠ k' ∧ _) ⟨e, hl, hm⟩, ind_true (p := k' ≠ k ∧ _) ⟨e.symm, hl, hm⟩] at t
    rw [ind_true h]
    refine Rat.le_trans (Std.le_of_eq ?_) t
    grind
  · rw [ind_false h, Rat.zero_mul, Rat.mul_zero]
    have p : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
    exact Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide +kernel) p) p)
      (Rat.pow_pos (by decide +kernel))))
      (avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => n ..)

omit hb in
theorem leaf (hb : b ≤ 4) (L : Nat) (l : Pairs) (Φ : CState κ 128 d) {η : Rat} (hη : 0 < η) :
    icm (fun E => ind (Wins hb L E l) * qnorm (Φ E)) * (2 * ff (2 ^ 128) b * ff (2 ^ 128) b) ≤
      (1 + η) * (4.04 * (2 ^ 128 * 2 ^ κ * 2 ^ κ * ff (2 ^ 128) b) * hon hb L l Φ + 101 * L * (2 ^ κ * 2 ^ κ) * nn Φ) +
      (1 + 1 / η) * ((2 ^ 128 * 2 ^ κ * 2 ^ κ * (2 ^ 128) ^ b) * DD hb Φ) := by
  have p : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have pN : (0 : Rat) < 2 ^ 128 := Rat.pow_pos (by decide)
  have pT : (0 : Rat) ≤ 2 ^ 128 * 2 ^ κ * 2 ^ κ * (2 ^ 128) ^ b :=
    Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos pN p) p) (Rat.pow_pos pN))
  have n0 : 0 ≤ nn Φ := expect_nonneg _ fun _ => H3.qn_nonneg _
  have e1 : 0 ≤ 1 + η := by grind
  have e2 : 0 ≤ 1 + 1 / η := by have := one_div_pos hη; grind
  have s1 := expect_mono (idealCipher κ 128) fun E => wit hb L l E (H3.qn_nonneg (Φ E))
  rw [expect_mul_left, expect_mul_left] at s1
  change 2 * icm _ ≤ _ * icm _ at s1
  rw [icm_A4] at s1
  let t (X) (v : Vector Block b) (k : BitVec κ) :=
    ind (Has L l X v.toList) * (ind v.toList.Nodup * icm fun E => qnorm (Φ (program E k (prs hb X v))))
  have s2 := A4_mono (κ := κ) (b := b)
    (f := fun X v k k' => ff (2 ^ 128) b * ff (2 ^ 128) b * icm fun E => ind (k ≠ k' ∧ Has L l X v.toList) *
      (ind (Fits E k' (prs hb X v)) * (ind (Fits E k (prs hb X v)) * qnorm (Φ E))))
    (g := fun X v k k' => (1 + η) * (2.02 * t X v k + 2.02 * t X v k' + 101 * nn Φ * ind (Has L l X v.toList)) +
      (1 + 1 / η) * (ind (k ≠ k') * icm fun E => qnorm (dd (prs hb X v) k k' Φ E))) fun X v k k' => by
      have nt (k) : 0 ≤ t X v k := Rat.mul_nonneg (ind_nonneg _) (Rat.mul_nonneg (ind_nonneg _)
        (expect_nonneg _ fun _ => H3.qn_nonneg _))
      have z : 0 ≤ (1 + η) * (2.02 * t X v k + 2.02 * t X v k' + 101 * nn Φ * ind (Has L l X v.toList)) +
          (1 + 1 / η) * (ind (k ≠ k') * icm fun E => qnorm (dd (prs hb X v) k k' Φ E)) := by
        have := nt k; have := nt k'; have := Rat.mul_nonneg n0 (ind_nonneg (Has L l X v.toList))
        exact Rat.add_nonneg (Rat.mul_nonneg e1 (by grind)) (Rat.mul_nonneg e2 (Rat.mul_nonneg (ind_nonneg _)
          (expect_nonneg _ fun _ => H3.qn_nonneg _)))
      by_cases h : k ≠ k' ∧ Has L l X v.toList
      · have := prog2 hb h.1 X v fun E => qnorm (Φ E)
        simp only [ind_true h, Rat.one_mul]
        rw [Rat.mul_comm, ← Rat.mul_assoc, this]
        by_cases hv : v.toList.Nodup
        · simp only [t, ind_true hv, ind_true h.1, ind_true h.2, Rat.one_mul, Rat.mul_one]
          exact icm4 hη ..
        · rw [ind_false hv, Rat.zero_mul]; exact z
      · simp only [ind_false h, Rat.zero_mul, icm, expect_const, Rat.mul_zero]; exact z
  simp only [A4_add, A4_mul] at s2
  have a1 : A4 (fun X v k (_ : BitVec κ) => t X v k) = avg fun X => avg fun v => avg (t X v) := by
    simp only [A4, avg_const]
  have a2 : A4 (fun X v (_ : BitVec κ) k' => t X v k') = avg fun X => avg fun v => avg (t X v) := by
    simp only [A4, avg_const]
  have a3 : A4 (fun X (v : Vector Block b) (_ _ : BitVec κ) => ind (Has L l X v.toList)) =
      avg fun X => avg fun v : Vector Block b => ind (Has L l X v.toList) := by simp only [A4, avg_const]
  rw [a1, a2, a3] at s2
  change _ ≤ _ + _ * DD hb Φ at s2
  have b1 := Rat.mul_le_mul_of_nonneg_left (term1 hb L l Φ)
    (Rat.mul_nonneg e1 (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos pN p) p)))
  have b0 := Rat.mul_le_mul_of_nonneg_left (term0 (b := b) L l)
    (Rat.mul_nonneg e1 (Rat.mul_nonneg n0 (Rat.le_of_lt (Rat.mul_pos p p))))
  change _ * (_ * avg fun X => avg fun v => avg (t X v)) ≤ _ at b1
  have c1 := Rat.mul_le_mul_of_nonneg_left s1 (sq_pos (ff (2 ^ 128) b))
  have c2 := Rat.mul_le_mul_of_nonneg_left s2 pT
  generalize (2 ^ 128 : Rat) ^ b = P at *
  generalize ff (2 ^ 128) b = M at *
  generalize (2 ^ 128 : Rat) = N at *
  generalize (1 / η : Rat) = η' at *
  grind

end Faest.QI.Cube
