import AllLive.Proof.Plan.Facts
/-! # Sums over the challenge set: sign changes and counts of places -/
noncomputable section
namespace AllLive.Proof.Rate
open Classical Common Function
open Finset hiding image
abbrev Pl := Fin 256
abbrev Ch := Pl → ℤ
theorem mem_iff (c : Ch) : c ∈ Common.Ball ↔ (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ #{i | c i ≠ 0} = 49 := by
  simp [Common.Ball, Fintype.mem_piFinset]
/-- The challenge set, known by its members alone. -/
def Sphere : Finset Ch := Classical.choose (⟨Common.Ball, mem_iff⟩ :
  ∃ B : Finset Ch, ∀ c, c ∈ B ↔ (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ #{i | c i ≠ 0} = 49)
theorem mem_Ball {c : Ch} : c ∈ Sphere ↔ (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ #{i | c i ≠ 0} = 49 :=
  Classical.choose_spec (⟨Common.Ball, mem_iff⟩ :
    ∃ B : Finset Ch, ∀ c, c ∈ B ↔ (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ #{i | c i ≠ 0} = 49) c
theorem sphere_eq : Sphere = Common.Ball := Finset.ext fun c => mem_Ball.trans (mem_iff c).symm
attribute [irreducible] Sphere
/-- The sum of `f` over the challenge set. -/
def S (f : Ch → ℤ) : ℤ := ∑ c ∈ Sphere, f c
theorem S_congr {f g : Ch → ℤ} (h : ∀ c ∈ Sphere, f c = g c) : S f = S g := sum_congr rfl h
theorem S_add (f g : Ch → ℤ) : S (fun c => f c + g c) = S f + S g := sum_add_distrib
theorem S_sub (f g : Ch → ℤ) : S (fun c => f c - g c) = S f - S g := sum_sub_distrib ..
theorem S_mul (k : ℤ) (f : Ch → ℤ) : S (fun c => k * f c) = k * S f := (mul_sum ..).symm
theorem S_sum {ι : Type} (s : Finset ι) (f : ι → Ch → ℤ) : S (fun c => ∑ i ∈ s, f i c) = ∑ i ∈ s, S (f i) := sum_comm
theorem S_const (k : ℤ) : S (fun _ => k) = #Sphere * k := by simp [S]

/-- The sign at place `p` is changed. -/
def flip (p : Pl) (c : Ch) : Ch := update c p (-c p)
theorem flip_self (p : Pl) (c : Ch) : flip p c p = -c p := update_self ..
theorem flip_ne {p q : Pl} (h : q ≠ p) (c : Ch) : flip p c q = c q := update_of_ne h ..
theorem flip_sq (p q : Pl) (c : Ch) : flip p c q ^ 2 = c q ^ 2 := by
  by_cases h : q = p
  · subst h; rw [flip_self, neg_sq]
  · rw [flip_ne h]
theorem flip_flip (p : Pl) (c : Ch) : flip p (flip p c) = c := by
  funext q
  by_cases h : q = p
  · subst h; rw [flip_self, flip_self, neg_neg]
  · rw [flip_ne h, flip_ne h]
theorem flip_mem {p : Pl} {c : Ch} (h : c ∈ Sphere) : flip p c ∈ Sphere := by
  rw [mem_Ball] at h ⊢
  refine ⟨fun i => ?_, Eq.trans (congrArg card (filter_congr fun i _ => ?_)) h.2⟩
  · by_cases e : i = p
    · subst e; rw [flip_self]; have := h.1 i; omega
    · rw [flip_ne e]; exact h.1 i
  · by_cases e : i = p
    · subst e; rw [flip_self]; omega
    · rw [flip_ne e]
theorem S_flip (p : Pl) (f : Ch → ℤ) : S (fun c => f (flip p c)) = S f :=
  sum_nbij' (flip p) (flip p) (fun _ => flip_mem) (fun _ => flip_mem) (fun c _ => flip_flip p c) (fun c _ => flip_flip p c)
    fun _ _ => rfl
theorem S_odd (p : Pl) {f : Ch → ℤ} (h : ∀ c, f (flip p c) = -f c) : S f = 0 := by
  have := S_flip p f
  simp only [h] at this
  have e : S (fun c => -f c) = -S f := sum_neg_distrib ..
  omega
/-- The part of `f` that is odd at the place `p`, doubled. -/
def odd (p : Pl) (f : Ch → ℤ) (c : Ch) : ℤ := f c - f (flip p c)
theorem S_odd_mul (p : Pl) {g : Ch → ℤ} (h : ∀ c, g (flip p c) = -g c) (f : Ch → ℤ) :
    S (fun c => g c * odd p f c) = 2 * S (fun c => g c * f c) := by
  have := S_flip p fun c => g c * f (flip p c)
  simp only [h, flip_flip] at this
  have e : S (fun c => -g c * f c) = -S (fun c => g c * f c) := by
    rw [← neg_one_mul, ← S_mul]; exact S_congr fun c _ => by ring
  simp only [odd, mul_sub, S_sub]; omega

/-! ## Places that all carry a term -/
def N (T : Finset Pl) : ℤ := S fun c => ∏ i ∈ T, c i ^ 2
theorem sq_cases {c : Ch} (h : c ∈ Sphere) (i : Pl) : c i ^ 2 = if c i ≠ 0 then 1 else 0 := by
  rcases (mem_Ball.1 h).1 i with e | e | e <;> simp [e]
theorem sum_sq {c : Ch} (h : c ∈ Sphere) : ∑ i, c i ^ 2 = 49 := by
  simp only [sq_cases h, sum_boole, (mem_Ball.1 h).2]; rfl
theorem sq_sq {c : Ch} (h : c ∈ Sphere) (i : Pl) : c i ^ 2 * c i ^ 2 = c i ^ 2 := by
  rcases (mem_Ball.1 h).1 i with e | e | e <;> simp [e]
theorem swap_mem {c : Ch} (e : Pl ≃ Pl) (h : c ∈ Sphere) : c ∘ e ∈ Sphere := by
  rw [mem_Ball] at h ⊢
  refine ⟨fun i => h.1 _, Eq.trans ?_ h.2⟩
  exact card_equiv e fun i => by simp
theorem N_insert {T : Finset Pl} {i j : Pl} (hi : i ∉ T) (hj : j ∉ T) : N (insert i T) = N (insert j T) := by
  unfold N S
  refine sum_nbij' (· ∘ Equiv.swap i j) (· ∘ Equiv.swap i j) (fun _ => swap_mem _) (fun _ => swap_mem _)
    (fun c _ => by funext k; simp) (fun c _ => by funext k; simp) fun c _ => ?_
  rw [prod_insert hi, prod_insert hj]
  congr 1
  · simp
  · refine prod_congr rfl fun k hk => ?_
    simp only [comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (show k ≠ i from fun e => hi (e ▸ hk)) (show k ≠ j from fun e => hj (e ▸ hk))]
theorem N_step {T : Finset Pl} {i : Pl} (hi : i ∉ T) : (256 - #T) * N (insert i T) = (49 - #T) * N T := by
  have e1 : ∑ j ∈ Tᶜ, N (insert j T) = (256 - #T) * N (insert i T) := by
    rw [sum_congr rfl fun j hj => N_insert (mem_compl.1 hj) hi, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by simpa using card_le_univ T)]; rfl
  rw [← e1, N, ← S_mul]
  simp only [N]
  rw [← S_sum]
  refine S_congr fun c hc => ?_
  rw [sum_congr rfl fun j hj => prod_insert (mem_compl.1 hj), ← sum_mul]
  have t := sum_add_sum_compl T fun j => c j ^ 2
  rw [sum_sq hc] at t
  by_cases z : ∃ k ∈ T, c k = 0
  · obtain ⟨k, hk, z⟩ := z
    rw [prod_eq_zero hk (by simp [z])]; simp
  · have : ∑ j ∈ T, c j ^ 2 = #T := by
      rw [sum_congr rfl fun j hj => (sq_cases hc j).trans (if_pos fun e => z ⟨j, hj, e⟩)]; simp
    congr 1; omega
theorem N_empty : N ∅ = #Sphere := by simp [N, S]
/-- The counts for two, three and four places. -/
def n2 : ℤ := N {0, 1}
def n3 : ℤ := N {0, 1, 2}
def n4 : ℤ := N {0, 1, 2, 3}
theorem N_one (a : Pl) : 256 * N {a} = 49 * #Sphere := by
  have := N_step (T := ∅) (i := a) (by simp); simpa [N_empty] using this
theorem N_two {a b : Pl} (h : a ≠ b) : 255 * (256 * N {a, b}) = 48 * (49 * #Sphere) := by
  have := N_step (T := {b}) (i := a) (by simpa using h); have := N_one b; simp at *; omega
theorem N_three {a b c : Pl} (h : a ≠ b) (h' : a ≠ c) (h'' : b ≠ c) : 254 * N {a, b, c} = 47 * n2 := by
  have := N_step (T := {b, c}) (i := a) (by simp [h, h'])
  rw [card_pair h''] at this
  have := N_two h''; have := N_two (show (0 : Pl) ≠ 1 by decide); unfold n2; push_cast at *; omega
theorem N_four {a b c d : Pl} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    253 * N {a, b, c, d} = 46 * n3 := by
  have := N_step (T := {b, c, d}) (i := a) (by simp [ab, ac, ad])
  rw [card_insert_of_notMem (by simp [bc, bd]), card_pair cd] at this
  have := N_three bc bd cd; have := N_three (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  unfold n3; push_cast at *; omega
theorem n2_eq : 255 * (256 * n2) = 48 * (49 * #Sphere) := N_two (by decide)
theorem n3_eq : 254 * n3 = 47 * n2 := N_three (by decide) (by decide) (by decide)
theorem n4_eq : 253 * n4 = 46 * n3 := N_four (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem S_two {a b : Pl} (h : a ≠ b) : S (fun c => c a ^ 2 * c b ^ 2) = n2 := by
  have := N_two h; have := n2_eq
  have e : N {a, b} = S fun c => c a ^ 2 * c b ^ 2 := by simp only [N, prod_pair h]
  omega
theorem S_three {a b c : Pl} (h : a ≠ b) (h' : a ≠ c) (h'' : b ≠ c) : S (fun x => x a ^ 2 * x b ^ 2 * x c ^ 2) = n3 := by
  have := N_three h h' h''; have := n3_eq
  have e : N {a, b, c} = S fun x => x a ^ 2 * x b ^ 2 * x c ^ 2 := by
    simp only [N, prod_insert (show a ∉ ({b, c} : Finset Pl) by simp [h, h']), prod_pair h'', mul_assoc]
  omega
theorem S_four {a b c d : Pl} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    S (fun x => x a ^ 2 * x b ^ 2 * x c ^ 2 * x d ^ 2) = n4 := by
  have := N_four ab ac ad bc bd cd; have := n4_eq
  have e : N {a, b, c, d} = S fun x => x a ^ 2 * x b ^ 2 * x c ^ 2 * x d ^ 2 := by
    simp only [N, prod_insert (show a ∉ ({b, c, d} : Finset Pl) by simp [ab, ac, ad]),
      prod_insert (show b ∉ ({c, d} : Finset Pl) by simp [bc, bd]), prod_pair cd, mul_assoc]
  omega
end AllLive.Proof.Rate
