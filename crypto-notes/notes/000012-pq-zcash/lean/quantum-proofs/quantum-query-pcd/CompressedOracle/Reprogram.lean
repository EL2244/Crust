import CompressedOracle.Steps
/-! Lemma 15: reprogramming. -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι Ω : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype Ω] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {M M' Z : Type} [Fintype M] [Fintype M'] [Fintype Z]
/-- the exchange of the cells of X with their spare registers -/
def exch (X : Finset ι) : Equiv.Perm (DB cl Y × DB cl Y) :=
  Function.Involutive.toPerm (fun x => (fun i => if i ∈ X then x.2 i else x.1 i, fun i => if i ∈ X then x.1 i else x.2 i)) fun x => by
    ext i <;> simp only <;> split_ifs <;> rfl
/-- a permutation of the cells and of spare registers Z, controlled on c and the memory -/
def act (σ : C → M → Equiv.Perm (DB cl Y × Z)) (v : Ix C cl Y (M × Z) → ℂ) : Ix C cl Y (M × Z) → ℂ :=
  fun x => v (x.1, (σ x.1 x.2.2.1 (x.2.1, x.2.2.2)).1, x.2.2.1, (σ x.1 x.2.2.1 (x.2.1, x.2.2.2)).2)
/-- the state u beside spare registers in the state s -/
def ten (u : Ix C cl Y M → ℂ) (s : M → Z → ℂ) : Ix C cl Y (M × Z) → ℂ := fun x => u (x.1, x.2.1, x.2.2.1) * s x.2.2.1 x.2.2.2
/-- a step that leaves the spare registers alone -/
def aside (Z : Type) (G : F → Matrix M' M ℂ) : F → Matrix (M' × Z) (M × Z) ℂ := fun f x y => if x.2 = y.2 then G f x.1 y.1 else 0
/-- the cells of X that avoid the points T -/
def avoid (cl : Cu → ι) (X : Finset ι) (T : Finset Cu) : Finset ι := X.filter fun i => ∀ p ∈ T, cl p ≠ i
lemma nn_act (σ : C → M → Equiv.Perm (DB cl Y × Z)) (v) : nn (act σ v) = nn v := by
  have : ∀ w : Ix C cl Y (M × Z) → ℂ, nn w = ∑ c, ∑ m, ∑ p : DB cl Y × Z, ‖w (c, p.1, m, p.2)‖ ^ 2 := fun w => by
    simp only [nn, Fintype.sum_prod_type]; exact sum_congr rfl fun _ _ => sum_comm
  rw [this, this]
  exact sum_congr rfl fun c _ => sum_congr rfl fun m _ => Equiv.sum_comp (σ c m) fun p => ‖v (c, p.1, m, p.2)‖ ^ 2
lemma act_sub (σ : C → M → Equiv.Perm (DB cl Y × Z)) (u v) : act σ (u - v) = act σ u - act σ v := rfl
lemma act_cut (σ : C → M → Equiv.Perm (DB cl Y × Z)) (E : C → M → Prop) (v) :
    cut (fun x => E x.1 x.2.2.1) (act σ v) = act σ (cut (fun x => E x.1 x.2.2.1) v) := rfl
lemma act_close {σ σ' : C → M → Equiv.Perm (DB cl Y × Z)} (E : C → M → Prop) (h : ∀ c m, ¬ E c m → σ c m = σ' c m) (v) :
    nn (act σ v - act σ' v) ≤ 4 * nn (cut (fun x => E x.1 x.2.2.1) v) := by
  have : act σ v - act σ' v = act σ (cut (fun x => E x.1 x.2.2.1) v) - act σ' (cut (fun x => E x.1 x.2.2.1) v) := by
    funext x; simp only [act, cut, Pi.sub_apply]; split_ifs with e <;> simp [h _ _, *]
  have t := nr_sub (act σ (cut (fun x => E x.1 x.2.2.1) v)) (act σ' (cut (fun x => E x.1 x.2.2.1) v))
  rw [← this, nr, nr, nr, nn_act, nn_act, ← two_mul] at t
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) t 2
  rwa [mul_pow, Real.sq_sqrt (nn0 _), Real.sq_sqrt (nn0 _), show (2:ℝ) ^ 2 = 4 by norm_num] at this
lemma hat_row (G : F → Matrix M' M ℂ) (v : Ix C cl Y M → ℂ) (c' D m') :
    (π.hat G *ᵥ v) (c', D, m') = ∑ c, ∑ m, π.hat G (c', D, m') (c, D, m) * v (c, D, m) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  exact sum_congr rfl fun c _ => sum_eq_single D (fun D' _ n => by simp [Pic.hat, n.symm]) (by simp)
lemma hat_aside (G : F → Matrix M' M ℂ) (v : Ix C cl Y (M × Z) → ℂ) (c' D m' z) :
    (π.hat (aside Z G) *ᵥ v) (c', D, m', z) = ∑ c, ∑ m, π.hat G (c', D, m') (c, D, m) * v (c, D, m, z) := by
  rw [hat_row]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun m _ => ?_
  rw [sum_eq_single z (fun z' _ n => by simp [Pic.hat, aside, n.symm]) (by simp)]
  simp [Pic.hat, aside]
lemma aside_iso {G : F → Matrix M' M ℂ} (iso : ∀ f, (G f)ᴴ * G f = 1) (f) : (aside Z G f)ᴴ * aside Z G f = 1 := by
  ext ⟨m, z⟩ ⟨m', z'⟩
  have := congrFun (congrFun (iso f) m) m'
  simp only [mul_apply, conjTranspose_apply, aside, Fintype.sum_prod_type, one_apply, Prod.mk.injEq] at this ⊢
  by_cases e : z = z'
  · subst e; simpa [apply_ite star] using this
  · rw [if_neg fun k => e k.2]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun y _ => by by_cases a : y = z <;> simp [a, e]
variable {G : F → Matrix M' M ℂ} {J S J' S'}
lemma hat_ten {s : M → Z → ℂ} {s' : M' → Z → ℂ} (rd : π.Reads G J S J' S') (k : ∀ f m' m, G f m' m ≠ 0 → s' m' = s m) (u : Ix C cl Y M → ℂ) :
    π.hat (aside Z G) *ᵥ ten u s = ten (π.hat G *ᵥ u) s' := by
  funext ⟨c', D, m', z⟩
  rw [hat_aside]
  simp only [ten, hat_row, sum_mul]
  refine sum_congr rfl fun c _ => sum_congr rfl fun m _ => ?_
  by_cases n : π.hat G (c', D, m') (c, D, m) = 0
  · simp [n]
  · obtain ⟨-, -, f, gf⟩ := π.hat_ne rd n
    rw [k f _ _ gf, mul_assoc]
lemma act_hat {σ : C → M → Equiv.Perm (DB cl Y × Z)} {σ' : C → M' → Equiv.Perm (DB cl Y × Z)} (rd : π.Reads G J S J' S')
    (k : ∀ f c c' m' m, G f m' m ≠ 0 → π.Near (J m) c c' → σ' c' m' = σ c m)
    (fx : ∀ c m D z, ∀ p ∈ π.Bp (J m) c ∪ S m, (σ c m (D, z)).1 (cl p) = D (cl p))
    (fx' : ∀ c m D z, ∀ p ∈ π.Bp (J' m) c ∪ S' m, (σ' c m (D, z)).1 (cl p) = D (cl p)) (v) :
    act σ' (π.hat (aside Z G) *ᵥ v) = π.hat (aside Z G) *ᵥ act σ v := by
  funext ⟨c', D, m', z⟩
  simp only [act, hat_aside]
  refine sum_congr rfl fun c _ => sum_congr rfl fun m _ => ?_
  by_cases h : π.Near (J m) c c' ∧ ∃ f, G f m' m ≠ 0
  · obtain ⟨n, f, gf⟩ := h
    rw [k f c c' m' m gf n, π.hat_local rd c' c m' m (D' := D) fun p hp => by simp only [tab, fx c m D z p hp]]
  · have : ∀ D : DB cl Y, π.hat G (c', D, m') (c, D, m) = 0 := fun D => by_contra fun n => h (π.hat_ne rd n).2
    simp [this]
/-- X ω holds any cell with probability at most η, the probability of ω being the squared norm of s ω -/
def Rare (X : Ω → M → Finset ι) (s : Ω → M → Z → ℂ) (η : ℝ) : Prop := ∀ m i, ∑ ω, (if i ∈ X ω m then nn (s ω m) else 0) ≤ η
lemma hits {X : Ω → M → Finset ι} {s : Ω → M → Z → ℂ} {η : ℝ} (h : Rare X s η) (η0 : 0 ≤ η) (T : Ix C cl Y M → Finset ι) {b : ℕ}
    (u : Ix C cl Y M → ℂ) (hT : ∀ x, u x ≠ 0 → #(T x) ≤ b) :
    ∑ ω, nn (cut (fun x => ∃ i ∈ X ω x.2.2.1, i ∈ T (x.1, x.2.1, x.2.2.1)) (ten u (s ω))) ≤ b * η * nn u := by
  have : ∀ ω, nn (cut (fun x => ∃ i ∈ X ω x.2.2.1, i ∈ T (x.1, x.2.1, x.2.2.1)) (ten u (s ω))) =
      ∑ x, ‖u x‖ ^ 2 * if ∃ i ∈ X ω x.2.2, i ∈ T x then nn (s ω x.2.2) else 0 := fun ω => by
    simp only [nn, cut, ten, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => sum_congr rfl fun D _ => sum_congr rfl fun m _ => ?_
    split_ifs <;> simp [mul_pow, mul_sum]
  simp only [this]
  rw [sum_comm, nn, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, mul_comm]
  by_cases z : u x = 0
  · simp [z]
  refine mul_le_mul_of_nonneg_right (le_trans (sum_le_sum (g := fun ω => ∑ i ∈ T x, if i ∈ X ω x.2.2 then nn (s ω x.2.2) else 0)
    fun ω _ => ?_) ?_) (by positivity)
  · split_ifs with e
    · obtain ⟨i, a, c⟩ := e
      exact le_trans (by rw [if_pos a]) (single_le_sum (f := fun i => if i ∈ X ω x.2.2 then nn (s ω x.2.2) else 0)
        (fun j _ => by split_ifs <;> simp [nn0]) c)
    · exact sum_nonneg fun j _ => by split_ifs <;> simp [nn0]
  · rw [sum_comm]
    refine (sum_le_card_nsmul _ _ η fun i _ => h _ i).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT x z) η0
lemma nf_le_two {T I : Type} [Fintype T] [Fintype I] {a : T → I → ℂ} {b r : ℝ} (b0 : 0 ≤ b) (r0 : 0 ≤ r) (h : ∑ t, nn (a t) ≤ 4 * (b * r)) :
    nf a ≤ 2 * √b * √r := nf_le_of_sq (by positivity) (by rw [mul_pow, mul_pow, Real.sq_sqrt b0, Real.sq_sqrt r0]; linarith)
/-- σ T programs the cells of X that lie in T -/
structure Acts (X : Finset ι) (σ : Finset ι → Equiv.Perm (DB cl Y × Z)) : Prop where
  same : ∀ T T', (∀ i ∈ X, i ∈ T ↔ i ∈ T') → σ T = σ T'
  fix : ∀ T D z i, i ∉ T → (σ T (D, z)).1 i = D i
lemma acts_exch (X : Finset ι) : Acts (cl := cl) (Y := Y) X fun T => exch (X ∩ T) where
  same T T' h := by congr 1; ext i; simp only [mem_inter]; exact and_congr_right (h i)
  fix T D z i h := if_neg fun k => h (mem_inter.1 k).2
/-- the cells that avoid the points T -/
def apart (cl : Cu → ι) (T : Finset Cu) : Finset ι := univ.filter fun i => ∀ p ∈ T, cl p ≠ i
lemma mem_apart {T : Finset Cu} {i} : i ∈ apart cl T ↔ ∀ p ∈ T, cl p ≠ i := by simp [apart]
/-- u is a real state whose labels use at most j points off the cube and whose database, with out not conjugated, has at most j
entries outside a -/
structure Small (π : Pic F Cu Y C Pt) (a : ι) (out : M → Finset ι) (j : ℕ) (u : Ix C cl Y M → ℂ) : Prop where
  real : ∀ x, u x ≠ 0 → ∀ i, x.2.1 i ≠ none
  sup : ∀ x, (π.comp out *ᵥ u) x ≠ 0 → π.uses j x.1 ∧ #(dom a x.2.1) ≤ j
variable {a : ι} {out : M → Finset ι} {j : ℕ} {u : Ix C cl Y M → ℂ}
lemma Small.re (h : Small π a out j u) : π.Real out (π.comp out *ᵥ u) := fun x n => h.real x (by rwa [π.comp_comp] at n)
lemma Small.tied (h : Small π a out j u) (x) (n : u x ≠ 0) : π.uses j x.1 ∧ #(((π.B x.1).image cl).erase a) ≤ j := by
  rw [← π.comp_comp out u] at n
  obtain ⟨y, p, q⟩ := mulVec_ne n
  rw [(ctl_ne p).1]
  refine ⟨(h.sup y q).1, (card_le_card fun i hi => ?_).trans (h.sup y q).2⟩
  obtain ⟨w, b, e⟩ := mem_image.1 (mem_erase.1 hi).2
  exact mem_filter.2 ⟨mem_univ _, (mem_erase.1 hi).1, h.re.fil y q i fun k => (π.mem_free.1 k).2 w b e⟩
section
variable {X : Ω → M → Finset ι} {s : Ω → M → Z → ℂ} {η : ℝ} {σ : Ω → M → Finset ι → Equiv.Perm (DB cl Y × Z)}
/-- Lemma 15(c), first part -/
theorem prog_untied (hu : ∀ x, u x ≠ 0 → #(((π.B x.1).image cl).erase a) ≤ j) (ac : ∀ ω m, Acts (X ω m) (σ ω m)) (xa : ∀ ω m, a ∉ X ω m)
    (h : Rare X s η) (η0 : 0 ≤ η) :
    nf (fun ω => act (fun _ m => σ ω m univ) (ten u (s ω)) - act (fun c m => σ ω m (apart cl (π.B c))) (ten u (s ω))) ≤
      2 * √(j * η) * nr u := by
  refine nf_le_two (by positivity) (nn0 u) (le_trans (sum_le_sum fun ω _ => act_close
    (fun c m => ∃ i ∈ X ω m, i ∈ ((π.B c).image cl).erase a) (fun c m n => (ac ω m).same _ _ fun i hi => ?_) _) ?_)
  · simp only [mem_univ, true_iff, mem_apart]
    exact fun p hp e => n ⟨i, hi, mem_erase.2 ⟨fun k => xa ω m (k ▸ hi), mem_image.2 ⟨p, hp, e⟩⟩⟩
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hits h η0 (fun x => ((π.B x.1).image cl).erase a) u hu) (by norm_num)
lemma untied_far {J : M → Finset Pt} {S : M → Finset Cu} {k : ℕ} (hu : ∀ x, u x ≠ 0 → #(π.K cl {a} (J x.2.2) (S x.2.2) x.1) ≤ k)
    (ac : ∀ ω m, Acts (X ω m) (σ ω m)) (xa : ∀ ω m, a ∉ X ω m) (h : Rare X s η) (η0 : 0 ≤ η) :
    nf (fun ω => act (fun c m => σ ω m (apart cl (π.B c))) (ten u (s ω)) -
      act (fun c m => σ ω m (apart cl (π.Bp (J m) c ∪ S m))) (ten u (s ω))) ≤ 2 * √(k * η) * nr u := by
  refine nf_le_two (by positivity) (nn0 u) (le_trans (sum_le_sum fun ω _ => act_close
    (fun c m => ∃ i ∈ X ω m, i ∈ π.K cl {a} (J m) (S m) c) (fun c m n => (ac ω m).same _ _ fun i hi => ?_) _) ?_)
  · simp only [mem_apart]
    exact ⟨fun f p hp e => n ⟨i, hi, π.mem_K.2 ⟨π.mem_free.2 ⟨fun k => xa ω m (mem_singleton.1 k ▸ hi), f⟩, p, hp, e⟩⟩,
      fun f p hp => f p (mem_union_left _ (π.sub _ _ hp))⟩
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hits h η0 (fun x => π.K cl {a} (J x.2.2) (S x.2.2) x.1) u hu) (by norm_num)
variable {X' : Ω → M' → Finset ι} {s' : Ω → M' → Z → ℂ} {σ' : Ω → M' → Finset ι → Equiv.Perm (DB cl Y × Z)}
lemma far_hat (rd : π.Reads G J S J' S') {ω} (ac : ∀ m, Acts (X ω m) (σ ω m)) (ac' : ∀ m, Acts (X' ω m) (σ' ω m))
    (kp : ∀ f m' m, G f m' m ≠ 0 → σ' ω m' = σ ω m) (v) :
    act (fun c m => σ' ω m (apart cl (π.Bp (J' m) c ∪ S' m))) (π.hat (aside Z G) *ᵥ v) =
      π.hat (aside Z G) *ᵥ act (fun c m => σ ω m (apart cl (π.Bp (J m) c ∪ S m))) v :=
  act_hat rd (fun f c c' m' m gf n => by rw [kp f _ _ gf, (rd.keep f _ _ gf).1, (rd.keep f _ _ gf).2, π.Bp_eq _ _ _ n])
    (fun c m D z p hp => (ac m).fix _ _ _ _ fun k => mem_apart.1 k p hp rfl)
    (fun c m D z p hp => (ac' m).fix _ _ _ _ fun k => mem_apart.1 k p hp rfl) v
/-- Lemma 15(c), second part -/
theorem prog_step (rd : π.Reads G J S J' S') (iso : ∀ f, (G f)ᴴ * G f = 1) {k : ℕ} (hu : ∀ x, u x ≠ 0 → π.uses j x.1)
    (wt : ∀ m, π.weight cl {a} (J m) (S m) ≤ k) (room : j + k ≤ π.n0)
    (ac : ∀ ω m, Acts (X ω m) (σ ω m)) (ac' : ∀ ω m, Acts (X' ω m) (σ' ω m)) (xa : ∀ ω m, a ∉ X ω m) (xa' : ∀ ω m, a ∉ X' ω m)
    (kp : ∀ ω f m' m, G f m' m ≠ 0 → σ' ω m' = σ ω m ∧ s' ω m' = s ω m) (h : Rare X s η) (h' : Rare X' s' η) (η0 : 0 ≤ η) :
    nf (fun ω => act (fun c m => σ' ω m (apart cl (π.B c))) (π.hat (aside Z G) *ᵥ ten u (s ω)) -
      π.hat (aside Z G) *ᵥ act (fun c m => σ ω m (apart cl (π.B c))) (ten u (s ω))) ≤ 4 * √(k * η) * nr u := by
  have r : ∀ m, j + #(J m) ≤ π.n0 := fun m => by
    have := wt m; have := Nat.le_mul_of_pos_left (#(J m)) π.iota_pos
    unfold Pic.weight at *; omega
  have b1 := untied_far (π := π) (J := J) (S := S) (fun x n => (Pic.K_card (hu x n) (r _) fun _ _ _ => rfl).trans (wt _)) ac xa h η0
  have b2 := untied_far (π := π) (u := π.hat G *ᵥ u) (J := J') (S := S') (k := k) (fun x n => by
    obtain ⟨y, p, q⟩ := mulVec_ne n
    obtain ⟨-, nr, f, gf⟩ := π.hat_ne rd p
    rw [(rd.keep f _ _ gf).1, (rd.keep f _ _ gf).2]
    exact (Pic.K_card (hu y q) (r _) nr).trans (wt _)) ac' xa' h' η0
  rw [nr, π.nn_hat iso, ← nr] at b2
  have b3 := (nf_le fun ω => (π.nn_hat (G := aside Z G) (fun f => by convert aside_iso iso f) _).le).trans b1
  refine le_trans (le_of_eq ?_) ((nf_sub _ _).trans ((add_le_add b2 b3).trans_eq (by ring)))
  congr 1; funext ω
  rw [← hat_ten (s := s ω) rd fun f m' m g => (kp ω f m' m g).2, far_hat rd (ac ω) (ac' ω) fun f m' m g => (kp ω f m' m g).1, mulVec_sub]
  abel
lemma dg_aside (Q : M → F → Prop) : aside Z (Pic.dg Q) = Pic.dg fun x : M × Z => Q x.1 := by
  funext f; ext ⟨m, z⟩ ⟨m', z'⟩
  simp only [aside, Pic.dg, diagonal_apply, Prod.mk.injEq]
  by_cases m = m' <;> by_cases z = z' <;> simp [*]
lemma calls_norm {H : Type} [Fintype H] (hist : M → F → H) (v : Ix C cl Y M → ℂ) :
    ∑ h, nn (π.hat (Pic.dg fun m f => hist m f = h) *ᵥ v) = nn v := by
  rw [← π.nn_un v, ← cut_fibres (fun x => hist x.2.2 x.2.1) (π.un v)]
  exact sum_congr rfl fun h _ => by rw [← π.nn_un, π.un_dg]
lemma nn_cut_not {I : Type} [Fintype I] (E : I → Prop) (v : I → ℂ) : nn (cut E v) + nn (cut (fun i => ¬ E i) v) = nn v := by
  simp only [nn_cut, nn, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases e : E i <;> simp [cut, e]
/-- Lemma 15(b). The run of calls ends with the history hist m f, and the history h asked the points J m h and S m h. -/
theorem prog_calls {H : Type} [Fintype H] (hist : M → F → H) (J : M → H → Finset Pt) (S : M → H → Finset Cu)
    (inv : ∀ m f g, g ∈ π.van (J m (hist m f)) → (∀ p ∈ S m (hist m f), π.r g p = 0) → hist m (f + g) = hist m f) {k : ℕ}
    (hu : ∀ x, u x ≠ 0 → π.uses j x.1 ∧ #(((π.B x.1).image cl).erase a) ≤ j)
    (wt : ∀ m h, π.weight cl {a} (J m h) (S m h) ≤ k) (room : j + k ≤ π.n0)
    (ac : ∀ ω m, Acts (X ω m) (σ ω m)) (xa : ∀ ω m, a ∉ X ω m) (h : Rare X s η) (η0 : 0 ≤ η) :
    nf (fun x : Ω × H => act (fun _ m => σ x.1 m univ) (π.hat (aside Z (Pic.dg fun m f => hist m f = x.2)) *ᵥ ten u (s x.1)) -
      π.hat (aside Z (Pic.dg fun m f => hist m f = x.2)) *ᵥ act (fun _ m => σ x.1 m univ) (ten u (s x.1))) ≤
      2 * √((j + k : ℕ) * η) * nr u := by
  let O := fun h : H => Pic.dg (F := F) fun m f => hist m f = h
  have rd : ∀ h, π.Reads (O h) (J · h) (S · h) (J · h) (S · h) := fun h => π.dg_reads fun m f g x y e => by
    subst e; exact inv m f g x y
  let T : H → C → M → Finset ι := fun h c m => ((π.Bp (J m h) c ∪ S m h).image cl).erase a
  let E : Ω × H → Ix C cl Y (M × Z) → Prop := fun x y => ∃ i ∈ X x.1 y.2.2.1, i ∈ T x.2 y.1 y.2.2.1
  let A := fun x : Ω × H => act (fun _ m => σ x.1 m univ) (π.hat (aside Z (O x.2)) *ᵥ ten u (s x.1))
  let B := fun x : Ω × H => π.hat (aside Z (O x.2)) *ᵥ act (fun _ m => σ x.1 m univ) (ten u (s x.1))
  have sw : ∀ (x : Ω × H) v, cut (fun y => ¬ E x y) (act (fun _ m => σ x.1 m univ) v) =
      cut (fun y => ¬ E x y) (act (fun c m => σ x.1 m (apart cl (π.Bp (J m x.2) c ∪ S m x.2))) v) := fun x v => by
    funext y; simp only [cut, act]
    split_ifs with n
    · rfl
    · rw [(ac x.1 y.2.2.1).same univ (apart cl (π.Bp (J y.2.2.1 x.2) y.1 ∪ S y.2.2.1 x.2)) fun i hi => by
        simp only [mem_univ, true_iff, mem_apart]
        exact fun p hp e => n ⟨i, hi, mem_erase.2 ⟨fun k => xa _ _ (k ▸ hi), mem_image.2 ⟨p, hp, e⟩⟩⟩]
  have cm : ∀ (x : Ω × H) v, cut (fun y => ¬ E x y) (π.hat (aside Z (O x.2)) *ᵥ v) = π.hat (aside Z (O x.2)) *ᵥ cut (fun y => ¬ E x y) v :=
    fun x v => cut_mulVec fun y y' n _ => by
      rw [dg_aside] at n
      obtain ⟨-, nr, f, gf⟩ := π.hat_ne (π.dg_reads (J := fun y : M × Z => J y.1 x.2) (S := fun y => S y.1 x.2) fun m f g p q e => by
        rw [← e] at p q ⊢; exact inv _ f g p q) n
      simp only [E, T, Pic.dg_ne gf, π.Bp_eq _ _ _ nr]
  have ag : ∀ x, cut (fun y => ¬ E x y) (A x) = cut (fun y => ¬ E x y) (B x) := fun x => by
    rw [sw, far_hat (rd x.2) (ac x.1) (ac x.1) fun f m' m g => by rw [Pic.dg_ne g], cm, cm, sw]
  have nA : ∑ x, nn (A x) = ∑ x, nn (B x) := by
    simp only [A, B, O, Fintype.sum_prod_type, nn_act, dg_aside]
    exact sum_congr rfl fun ω _ => by
      rw [calls_norm fun x : M × Z => hist x.1, calls_norm fun x : M × Z => hist x.1, nn_act]
  have eAB : ∑ x, nn (cut (E x) (B x)) = ∑ x, nn (cut (E x) (A x)) := by
    rw [sum_congr rfl fun x _ => (nn_cut_not (E x) (A x)).symm, sum_congr rfl fun x _ => (nn_cut_not (E x) (B x)).symm] at nA
    simp only [sum_add_distrib, ag] at nA
    linarith
  have pA : ∑ x, nn (cut (E x) (A x)) ≤ (j + k : ℕ) * η * nn u := by
    rw [Fintype.sum_prod_type, sum_comm, ← calls_norm (π := π) hist u, mul_sum]
    refine sum_le_sum fun t _ => le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) (hits h η0 (fun x => T t x.1 x.2.2) _ fun x n => ?_)
    · rw [← hat_ten (s := s ω) (rd t) fun f m' m g => by rw [Pic.dg_ne g]]
      exact (congrArg nn (act_cut _ (fun c m => ∃ i ∈ X ω m, i ∈ T t c m) _)).trans (nn_act _ _)
    · obtain ⟨y, p, q⟩ := mulVec_ne n
      obtain ⟨-, nr, f, gf⟩ := π.hat_ne (rd t) p
      have w := wt y.2.2 t
      have := Nat.le_mul_of_pos_left (#(J y.2.2 t)) π.iota_pos
      have kc := (Pic.K_card (cl := cl) (out := {a}) (S := S y.2.2 t) (hu y q).1 (show j + #(J y.2.2 t) ≤ _ by unfold Pic.weight at w; omega)
        fun _ _ _ => rfl).trans w
      refine (card_le_card (t := ((π.B y.1).image cl).erase a ∪ π.K cl {a} (J y.2.2 t) (S y.2.2 t) y.1) fun i hi => ?_).trans
        ((card_union_le _ _).trans (add_le_add (hu y q).2 kc))
      simp only [T, Pic.dg_ne gf, ← π.Bp_eq _ _ _ nr, mem_erase, mem_image] at hi
      by_cases b : ∃ p ∈ π.B y.1, cl p = i
      · exact mem_union_left _ (mem_erase.2 ⟨hi.1, mem_image.2 b⟩)
      · exact mem_union_right _ (π.mem_K.2 ⟨π.mem_free.2 ⟨by simpa using hi.1, fun p x e => b ⟨p, x, e⟩⟩, hi.2⟩)
  have := nf_sub (fun x => cut (E x) (A x)) fun x => cut (E x) (B x)
  rw [show (fun x => cut (E x) (A x) - cut (E x) (B x)) = fun x => A x - B x from funext fun x => by
    rw [eq_sub_of_add_eq (cut_add_not (E x) (A x)),
      eq_sub_of_add_eq (cut_add_not (E x) (B x)), ag]; abel] at this
  refine this.trans ?_
  rw [nf, nf, eAB, ← two_mul, mul_assoc, nr, ← Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt pA) zero_le_two
end
/-- all spare registers in uniform superposition -/
def unif (z : DB cl Y) : ℂ := ∏ i, (z i).elim 0 fun _ => (((√(Fintype.card (Val cl Y i)))⁻¹ : ℝ) : ℂ)
lemma unif_update (z : DB cl Y) (i) (o) : unif (Function.update z i o) =
    (o.elim 0 fun _ => (((√(Fintype.card (Val cl Y i)))⁻¹ : ℝ) : ℂ)) * ∏ j ∈ univ.erase i, (z j).elim 0 fun _ => (((√(Fintype.card (Val cl Y j)))⁻¹ : ℝ) : ℂ) := by
  rw [unif, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
lemma exch_flat (X : Finset ι) (w : DB cl Y → ℂ) (h : ∀ i ∈ X, ∀ D, ∃ ρ, ∀ o, w (Function.update D i o) =
    (o.elim 0 fun _ => (((√(Fintype.card (Val cl Y i)))⁻¹ : ℝ) : ℂ)) * ρ) (D z) :
    w (exch X (D, z)).1 * unif (exch X (D, z)).2 = w D * unif z := by
  induction X using Finset.induction_on with
  | empty => rfl
  | insert i X n ih =>
    rw [← ih fun j hj => h j (mem_insert_of_mem hj)]
    obtain ⟨ρ, e⟩ := h i (mem_insert_self _ _) (exch X (D, z)).1
    have a : (exch (insert i X) (D, z)).1 = Function.update (exch X (D, z)).1 i (z i) := funext fun j => by
      by_cases k : j = i
      · subst k; simp [exch, Function.Involutive.toPerm]
      · simp [exch, Function.Involutive.toPerm, k]
    have b : (exch (insert i X) (D, z)).2 = Function.update (exch X (D, z)).2 i (D i) := funext fun j => by
      by_cases k : j = i
      · subst k; simp [exch, Function.Involutive.toPerm]
      · simp [exch, Function.Involutive.toPerm, k]
    have a' : (exch X (D, z)).1 = Function.update (exch X (D, z)).1 i (D i) := by
      rw [← show (exch X (D, z)).1 i = D i from if_neg n, Function.update_eq_self]
    have b' : (exch X (D, z)).2 = Function.update (exch X (D, z)).2 i (z i) := by
      rw [← show (exch X (D, z)).2 i = z i from if_neg n, Function.update_eq_self]
    rw [a, b, e, unif_update]
    conv_rhs => rw [a', e, b', unif_update]
    ring
lemma ten_add (u v : Ix C cl Y M → ℂ) (s : M → Z → ℂ) : ten (u + v) s = ten u s + ten v s := funext fun _ => add_mul ..
lemma nn_ten (u : Ix C cl Y M → ℂ) (s : M → Z → ℂ) : nn (ten u s) = ∑ m, (∑ c, nn fun D => u (c, D, m)) * nn (s m) := by
  simp only [nn, ten, Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum, sum_mul]
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
/-- Lemma 15(a) -/
theorem prog_fresh (hu : Small π a out j u) {X : Ω → M → Finset ι} (am : Ω → M → ℂ) {η : ℝ} (xa : ∀ ω m, a ∉ X ω m)
    (h : Rare X (fun ω m (z : DB cl Y) => am ω m * unif z) η) (η0 : 0 ≤ η) :
    nf (fun ω => act (fun _ m => exch (X ω m)) (ten u fun m z => am ω m * unif z) - ten u fun m z => am ω m * unif z) ≤
      2 * √(j * η) * nr u := by
  set χ := π.comp out *ᵥ u with hχ
  let E : Ω → Ix C cl Y M → Prop := fun ω x => ∃ i ∈ X ω x.2.2, i ∈ dom a x.2.1
  have k := hits h η0 (fun x => dom a x.2.1) χ fun x n => (hu.sup x n).2
  rw [hχ, π.nn_comp, ← hχ] at k
  refine nf_le_two (by positivity) (nn0 u) (le_trans (sum_le_sum fun ω _ => ?_) (by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left k (by norm_num)))
  have sp : u = π.comp out *ᵥ cut (E ω) χ + π.comp out *ᵥ cut (fun x => ¬ E ω x) χ := by
    rw [← mulVec_add, cut_add_not, hχ, π.comp_comp]
  have fx : act (fun _ m => exch (X ω m)) (ten (π.comp out *ᵥ cut (fun x => ¬ E ω x) χ) fun m z => am ω m * unif z) =
      ten (π.comp out *ᵥ cut (fun x => ¬ E ω x) χ) fun m z => am ω m * unif z := by
    funext ⟨c, D, m, z⟩
    simp only [act, ten, mul_left_comm _ (am ω m)]
    congr 1
    refine exch_flat (X ω m) (fun D => (π.comp out *ᵥ cut (fun x => ¬ E ω x) χ) (c, D, m)) (fun i hi D => ?_) D z
    have e : ∀ D, (π.comp out *ᵥ cut (fun x => ¬ E ω x) χ) (c, D, m) =
        (π.comp out *ᵥ cut (fun x => x.2.2 = m) (cut (fun x => ¬ E ω x) χ)) (c, D, m) := fun D => by
      simp only [Pic.comp, ctl_apply]; congr 1; funext D; simp [cut]
    simp only [e]
    rcases comp_empty (π := π) out i (cut (fun x => x.2.2 = m) (cut (fun x => ¬ E ω x) χ)) (fun x n => by
      obtain ⟨e, n1⟩ := cut_ne (E := fun x : Ix C cl Y M => x.2.2 = m) n
      clear n
      subst e
      obtain ⟨q, n⟩ := cut_ne (E := fun x => ¬ E ω x) n1
      have z : x.2.1 i = none := by_contra fun k => q ⟨i, hi, mem_filter.2 ⟨mem_univ _, fun e => xa ω _ (e ▸ hi), k⟩⟩
      exact ⟨by_contra fun f => hu.re.fil x n i f z, z⟩) c m with ⟨-, q⟩ | ⟨-, q⟩
    · exact ⟨0, fun o => by rw [q, mul_zero]⟩
    · exact ⟨_, fun o => by rw [q]; cases o <;> simp only [Option.elim, zero_mul] <;> rfl⟩
  have t := act_close (σ := fun _ m => exch (X ω m)) (σ' := fun _ _ => 1) (fun _ _ => True) (fun _ _ n => absurd trivial n)
    (ten (π.comp out *ᵥ cut (E ω) χ) fun m z => am ω m * unif z)
  rw [cut_true] at t
  refine le_trans (le_of_eq ?_) (t.trans (le_of_eq ?_))
  · congr 1
    conv_lhs => rw [sp, ten_add]
    funext x
    have := congrFun fx x
    simp only [act, Pi.sub_apply, Pi.add_apply, Equiv.Perm.coe_one, id] at this ⊢
    rw [this]; ring
  · congr 1
    rw [show cut (fun x => ∃ i ∈ X ω x.2.2.1, i ∈ dom a x.2.1) (ten χ fun m z => am ω m * unif z) =
      ten (cut (E ω) χ) fun m z => am ω m * unif z from funext fun x => by simp only [cut, ten, E]; split_ifs <;> simp, nn_ten, nn_ten]
    simp only [Pic.comp, ctl_apply, nn_swS]
end QueryPcd
