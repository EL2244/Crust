import CompressedOracle.Swaps
import CompressedOracle.Functions
/-! Functions of the oracle in the compressed picture: G = Λ Ĝ Λ. -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd.Pic
variable {F Cu Y C Pt ι T : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype T] {cl : Cu → ι} (π : Pic F Cu Y C Pt) {M M' : Type} [Fintype M] [Fintype M']
def cmp (G : F → Matrix M' M ℂ) (out : M → Finset ι) (out' : M' → Finset ι) (v : Ix C cl Y M → ℂ) : Ix C cl Y M' → ℂ :=
  π.comp out' *ᵥ (π.hat G *ᵥ (π.comp out *ᵥ v))
def lam (out : M → Finset ι) (J : M → Finset Pt) (S : M → Finset Cu) : Matrix (Ix C cl Y M) (Ix C cl Y M) ℂ :=
  ctl fun c m => π.K cl (out m) (J m) (S m) c
def rest (cl : Cu → ι) (out : Finset ι) (J : Finset Pt) (S : Finset Cu) (c : C) : Finset ι :=
  univ.filter fun i => i ∉ out ∧ ∀ p ∈ π.Bp J c ∪ S, cl p ≠ i
lemma comp_comp (out : M → Finset ι) (v : Ix C cl Y M → ℂ) : π.comp out *ᵥ (π.comp out *ᵥ v) = v := ctl_self _ v
lemma nn_comp (out : M → Finset ι) (v : Ix C cl Y M → ℂ) : nn (π.comp out *ᵥ v) = nn v := nn_ctl _ v
lemma lam_lam (out : M → Finset ι) (J S) (v : Ix C cl Y M → ℂ) : π.lam out J S *ᵥ (π.lam out J S *ᵥ v) = v := ctl_self _ v
lemma nn_lam (out : M → Finset ι) (J S) (v : Ix C cl Y M → ℂ) : nn (π.lam out J S *ᵥ v) = nn v := nn_ctl _ v
lemma mem_free {out : Finset ι} {c i} : i ∈ π.free cl out c ↔ i ∉ out ∧ ∀ p ∈ π.B c, cl p ≠ i := by simp [free]
lemma mem_K {out : Finset ι} {J S c i} : i ∈ π.K cl out J S c ↔ i ∈ π.free cl out c ∧ ∃ p ∈ π.Bp J c ∪ S, cl p = i := mem_filter
lemma mem_rest {out : Finset ι} {J S c i} : i ∈ π.rest cl out J S c ↔ i ∉ out ∧ ∀ p ∈ π.Bp J c ∪ S, cl p ≠ i := by
  simp only [rest, mem_filter, mem_univ, true_and]
lemma split (out : Finset ι) (J S c) : symmDiff (π.rest cl out J S c) (π.K cl out J S c) = π.free cl out c := by
  ext i
  simp only [mem_symmDiff, mem_rest, mem_K, mem_free]
  by_cases h : ∃ p ∈ π.Bp J c ∪ S, cl p = i
  · have : ¬ ∀ p ∈ π.Bp J c ∪ S, cl p ≠ i := fun a => let ⟨p, b, c⟩ := h; a p b c
    simp only [h, this, and_false, false_and, and_true, not_false_eq_true, false_or]
  · have a : ∀ p ∈ π.Bp J c ∪ S, cl p ≠ i := fun p b c => h ⟨p, b, c⟩
    have b : ∀ p ∈ π.B c, cl p ≠ i := fun p b => a p (mem_union_left _ (π.sub J c b))
    simp only [h, eq_true a, eq_true b, and_false, false_and, and_true, not_false_eq_true, or_false]
lemma comp_split (out : M → Finset ι) (J : M → Finset Pt) (S : M → Finset Cu) (v : Ix C cl Y M → ℂ) :
    π.comp out *ᵥ v = ctl (fun c m => π.rest cl (out m) (J m) (S m) c) *ᵥ (π.lam out J S *ᵥ v) ∧
    π.comp out *ᵥ v = π.lam out J S *ᵥ (ctl (fun c m => π.rest cl (out m) (J m) (S m) c) *ᵥ v) := by
  simp only [lam, ctl_ctl, symmDiff_comm (π.K _ _ _ _ _), split, comp, and_self]
variable {G : F → Matrix M' M ℂ} {J : M → Finset Pt} {S : M → Finset Cu} {J' : M' → Finset Pt} {S' : M' → Finset Cu} {out : M → Finset ι} {out' : M' → Finset ι}
lemma rest_hat (h : π.Reads G J S J' S') (ko : ∀ f m' m, G f m' m ≠ 0 → out' m' = out m) :
    (ctl (cl := cl) (Y := Y) fun c m => π.rest cl (out' m) (J' m) (S' m) c) * π.hat (cl := cl) G =
      π.hat (cl := cl) G * ctl (cl := cl) (Y := Y) fun c m => π.rest cl (out m) (J m) (S m) c := by
  ext ⟨c', D', m'⟩ ⟨c, D, m⟩
  have z : ∀ D1 D2 : DB cl Y, π.hat G (c', D1, m') (c, D1, m) ≠ 0 →
      swS (π.rest cl (out' m') (J' m') (S' m') c') D1 D2 * π.hat G (c', D2, m') (c, D2, m) =
        π.hat G (c', D1, m') (c, D1, m) * swS (π.rest cl (out m) (J m) (S m) c) D1 D2 ∧
      swS (π.rest cl (out' m') (J' m') (S' m') c') D2 D1 * π.hat G (c', D1, m') (c, D1, m) =
        π.hat G (c', D2, m') (c, D2, m) * swS (π.rest cl (out m) (J m) (S m) c) D2 D1 := fun D1 D2 n => by
    obtain ⟨-, nr, f, g⟩ := π.hat_ne h n
    have e : π.rest cl (out' m') (J' m') (S' m') c' = π.rest cl (out m) (J m) (S m) c := by
      simp only [rest, ko f _ _ g, (h.keep f _ _ g).1, (h.keep f _ _ g).2, π.Bp_eq _ _ _ nr]
    have k : ∀ D1 D2 : DB cl Y, swS (π.rest cl (out m) (J m) (S m) c) D1 D2 * π.hat G (c', D2, m') (c, D2, m) =
        π.hat G (c', D1, m') (c, D1, m) * swS (π.rest cl (out m) (J m) (S m) c) D1 D2 := fun D1 D2 => by
      by_cases s : swS (π.rest cl (out m) (J m) (S m) c) D1 D2 = 0
      · simp [s]
      rw [mul_comm, π.hat_local h c' c m' m (D := D2) (D' := D1) fun p hp => by
        unfold tab; rw [swS_ne s (cl p) fun a => (π.mem_rest.1 a).2 p hp rfl]]
    rw [e]; exact ⟨k _ _, k _ _⟩
  rw [mul_apply, mul_apply, sum_eq_single (c', D, m'), sum_eq_single (c, D', m)]
  · simp only [ctl, and_self, if_true]
    by_cases a : π.hat G (c', D', m') (c, D', m) = 0
    · by_cases b : π.hat G (c', D, m') (c, D, m) = 0
      · simp [a, b]
      · exact (z D D' b).2
    · exact (z D' D a).1
  · rintro ⟨c1, D1, m1⟩ _ n
    by_contra x
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 x
    have := (π.hat_ne h a).1; have := ctl_ne b
    simp_all
  · simp
  · rintro ⟨c1, D1, m1⟩ _ n
    by_contra x
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 x
    have := (π.hat_ne h b).1; have := ctl_ne a
    simp_all
  · simp
theorem cmp_eq (h : π.Reads G J S J' S') (ko : ∀ f m' m, G f m' m ≠ 0 → out' m' = out m) (v : Ix C cl Y M → ℂ) :
    π.cmp G out out' v = π.lam out' J' S' *ᵥ (π.hat G *ᵥ (π.lam out J S *ᵥ v)) := by
  rw [cmp, (π.comp_split out' J' S' _).2, (π.comp_split out J S v).1, mulVec_mulVec _ _ (π.hat G), π.rest_hat h ko,
    ← mulVec_mulVec, ctl_self]
lemma nn_hat (iso : ∀ f, (G f)ᴴ * G f = 1) (v : Ix C cl Y M → ℂ) : nn (π.hat G *ᵥ v) = nn v :=
  nn_iso (A := π.hat (cl := cl) G) (by rw [π.hat_star, π.hat_mul]; simp only [iso]; exact π.hat_one) v
lemma nn_dg (Q : M → F → Prop) (v : Ix C cl Y M → ℂ) : nn (π.hat (dg Q) *ᵥ v) ≤ nn v := by
  rw [← π.nn_un (π.hat (dg Q) *ᵥ v), π.un_dg, ← π.nn_un v]; exact cut_le _ _
lemma dg_ne {Q : M → F → Prop} {f m' m} (h : dg Q f m' m ≠ 0) : m' = m := by
  by_contra n; exact h (diagonal_apply_ne _ n)
lemma dg_reads {Q : M → F → Prop} (h : ∀ m f g, g ∈ π.van (J m) → (∀ p ∈ S m, π.r g p = 0) → Q m f → Q m (f + g)) :
    π.Reads (dg Q) J S J S := by
  refine ⟨fun f g m' m a b => ?_, fun f m' m n => by rw [dg_ne n]; exact ⟨rfl, rfl⟩⟩
  by_cases e : m' = m
  · subst e
    have : Q m' (f + g) ↔ Q m' f := ⟨fun q => by simpa using h m' _ (-g) (neg_mem a) (fun p hp => by simp [b p hp]) q, h m' f g a b⟩
    simp [dg, this]
  · simp [dg, diagonal_apply_ne _ e]

/-- few cells are filled or about to be uncompressed -/
def Good (a : ι) (out : M → Finset ι) (J : M → Finset Pt) (S : M → Finset Cu) (b k : ℕ) (x : Ix C cl Y M) : Prop :=
  a ∈ out x.2.2 ∧ #(dom a x.2.1 ∪ π.K cl (out x.2.2) (J x.2.2) (S x.2.2) x.1) ≤ b ∧ #(π.K cl (out x.2.2) (J x.2.2) (S x.2.2) x.1) ≤ k
/-- the cells that are not conjugated are filled -/
def Fil (out : M → Finset ι) (x : Ix C cl Y M) : Prop := ∀ i ∉ π.free cl (out x.2.2) x.1, x.2.1 i ≠ none
def Pre (a : ι) (out : M → Finset ι) (J : M → Finset Pt) (S : M → Finset Cu) (b k : ℕ) (x : Ix C cl Y M) : Prop :=
  π.Good a out J S b k x ∧ π.Fil out x ∧ π.weight cl (out x.2.2) (J x.2.2) (S x.2.2) ≤ k ∧
    ∃ j, π.uses j x.1 ∧ j + #(J x.2.2) ≤ π.n0
variable {π} {a : ι} {b k : ℕ}
lemma Good.move {x y : Ix C cl Y M} (g : π.Good a out J S b k x) (e1 : y.1 = x.1) (e2 : y.2.2 = x.2.2)
    (e : ∀ i ∉ π.K cl (out y.2.2) (J y.2.2) (S y.2.2) y.1, y.2.1 i = x.2.1 i) : π.Good a out J S b k y := by
  unfold Good at *
  rw [e1, e2] at *
  refine ⟨g.1, le_trans (card_le_card fun i hi => ?_) g.2.1, g.2.2⟩
  by_cases c : i ∈ π.K cl (out x.2.2) (J x.2.2) (S x.2.2) x.1
  · exact mem_union_right _ c
  · have := (mem_union.1 hi).resolve_right c
    simp only [dom, mem_filter, e i c] at this
    exact mem_union_left _ (mem_filter.2 this)
lemma Pre.move {x y : Ix C cl Y M} (g : π.Pre a out J S b k x) (e1 : y.1 = x.1) (e2 : y.2.2 = x.2.2)
    (e : ∀ i ∉ π.K cl (out y.2.2) (J y.2.2) (S y.2.2) y.1, y.2.1 i = x.2.1 i) : π.Pre a out J S b k y :=
  ⟨g.1.move e1 e2 e, fun i hi => by
    rw [e i fun c => hi (π.mem_K.1 c).1]; exact g.2.1 i (by rwa [← e1, ← e2]), by rw [e2]; exact g.2.2.1, by rw [e1, e2]; exact g.2.2.2⟩
lemma Good.upd {x : Ix C cl Y M} (g : π.Good a out J S b k x) {i} (hi : i ∈ π.K cl (out x.2.2) (J x.2.2) (S x.2.2) x.1) (o) :
    π.Good a out J S b k (upd x i o) := g.move rfl rfl fun j hj => Function.update_of_ne (fun e : j = i => hj (by rw [e]; exact hi)) _ _
lemma Good.ins {x : Ix C cl Y M} (g : π.Good a out J S b k x) {i} (hi : i ∈ π.K cl (out x.2.2) (J x.2.2) (S x.2.2) x.1) :
    i ∉ out x.2.2 ∧ #(insert i (dom a x.2.1)) ≤ b :=
  ⟨(π.mem_free.1 (π.mem_K.1 hi).1).1, (card_le_card (insert_subset (mem_union_right _ hi) subset_union_left)).trans g.2.1⟩
lemma K_card {out : Finset ι} {J S j c c'} (u : π.uses j c) (r : j + #J ≤ π.n0) (nr : π.Near J c c') :
    #(π.K cl out J S c') ≤ π.weight cl out J S := by
  refine le_trans (card_le_card (t := (π.Bp J c' \ π.B c').image cl ∪ (S.image cl \ out)) fun i hi => ?_)
    ((card_union_le _ _).trans (add_le_add (card_image_le.trans (π.few J j c c' u r nr)) le_rfl))
  obtain ⟨f, p, hp, rfl⟩ := π.mem_K.1 hi
  obtain ⟨f1, f2⟩ := π.mem_free.1 f
  rcases mem_union.1 hp with h | h
  · exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.2 ⟨h, fun m => f2 p m rfl⟩))
  · exact mem_union_right _ (mem_sdiff.2 ⟨mem_image_of_mem _ h, f1⟩)
lemma pre_of {x : Ix C cl Y M} {j j' : ℕ} (ap : a ∈ out x.2.2) (fil : π.Fil out x) (u : π.uses j x.1) (d : #(dom a x.2.1) ≤ j')
    (r : j + #(J x.2.2) ≤ π.n0) (w : π.weight cl (out x.2.2) (J x.2.2) (S x.2.2) ≤ k) (hb : j' + k ≤ b) : π.Pre a out J S b k x :=
  have := (K_card (cl := cl) (S := S x.2.2) (out := out x.2.2) u r fun _ _ _ => rfl).trans w
  ⟨⟨ap, (card_union_le _ _).trans (by omega), this⟩, fil, w, j, u, r⟩
lemma Pre.post (h : π.Reads G J S J' S') (ko : ∀ f m' m, G f m' m ≠ 0 → out' m' = out m) {x : Ix C cl Y M} {x'}
    (g : π.Pre a out J S b k x) (n : π.hat G x' x ≠ 0) : π.Good a out' J' S' b k x' := by
  obtain ⟨e, nr, f, gf⟩ := π.hat_ne h n
  obtain ⟨⟨g1, g2, g3⟩, fil, w, j, u, r⟩ := g
  unfold Good
  rw [ko f _ _ gf, (h.keep f _ _ gf).1, (h.keep f _ _ gf).2, e]
  refine ⟨g1, le_trans (card_le_card (union_subset subset_union_left fun i hi => ?_)) g2, (K_card u r nr).trans w⟩
  obtain ⟨fr, m⟩ := π.mem_K.1 hi
  rw [← π.Bp_eq _ _ _ nr] at m
  by_cases c : i ∈ π.free cl (out x.2.2) x.1
  · exact mem_union_right _ (π.mem_K.2 ⟨c, m⟩)
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, fun e => (π.mem_free.1 fr).1 (e ▸ g1), fil i c⟩)
lemma lam_pre {v : Ix C cl Y M → ℂ} (hv : ∀ x, v x ≠ 0 → π.Pre a out J S b k x) :
    ∀ x, (π.lam out J S *ᵥ v) x ≠ 0 → π.Pre a out J S b k x := fun x n => by
  obtain ⟨y, a, b⟩ := mulVec_ne n
  have := ctl_ne a
  exact (hv y b).move this.1 this.2.1 this.2.2
lemma cmp_good (h : π.Reads G J S J' S') (ko : ∀ f m' m, G f m' m ≠ 0 → out' m' = out m) {v : Ix C cl Y M → ℂ}
    (hv : ∀ x, v x ≠ 0 → π.Pre a out J S b k x) :
    (∀ x, (π.hat G *ᵥ (π.lam out J S *ᵥ v)) x ≠ 0 → π.Good a out' J' S' b k x) ∧
    ∀ x, π.cmp G out out' v x ≠ 0 → π.Good a out' J' S' b k x := by
  have g : ∀ x, (π.hat G *ᵥ (π.lam out J S *ᵥ v)) x ≠ 0 → π.Good a out' J' S' b k x := fun x n => by
    obtain ⟨y, a, b⟩ := mulVec_ne n
    exact (lam_pre hv y b).post h ko a
  refine ⟨g, fun x n => ?_⟩
  rw [π.cmp_eq h ko] at n
  obtain ⟨y, a, b⟩ := mulVec_ne n
  have := ctl_ne a
  exact (g y b).move this.1 this.2.1 this.2.2
/-- A function of f of weight k commutes with a family of events of the database up to 2 k α. -/
theorem comm_cmp (h : π.Reads G J S J' S') (ko : ∀ f m' m, G f m' m ≠ 0 → out' m' = out m)
    (con : ∀ u : Ix C cl Y M → ℂ, nn (π.hat G *ᵥ u) ≤ nn u) (P : T → M → DB cl Y → Prop) (P' : T → M' → DB cl Y → Prop)
    (kp : ∀ f m' m, G f m' m ≠ 0 → ∀ t, P' t m' = P t m) {α : ℝ} (α0 : 0 ≤ α)
    (o : ∀ m D i, a ∈ out m → i ∉ out m → #(insert i (dom a D)) ≤ b → One (fun t o => P t m (Function.update D i o)) α)
    (o' : ∀ m D i, a ∈ out' m → i ∉ out' m → #(insert i (dom a D)) ≤ b → One (fun t o => P' t m (Function.update D i o)) α)
    (v : Ix C cl Y M → ℂ) (hv : ∀ x, v x ≠ 0 → π.Pre a out J S b k x) :
    nf (fun t => cut (fun x => P' t x.2.2 x.2.1) (π.cmp G out out' v) - π.cmp G out out' (cut (fun x => P t x.2.2 x.2.1) v))
      ≤ 2 * k * α * nr v := by
  have b1 := comm_ctl (fun c m => π.K cl (out' m) (J' m) (S' m) c) (fun t x => P' t x.2.2 x.2.1) α0 (π.Good a out' J' S' b k)
    (fun x g => ⟨g.2.2, fun i hi => ⟨g.upd hi, o' _ _ _ g.1 (g.ins hi).1 (g.ins hi).2⟩⟩) _ (cmp_good h ko hv).1
  have b2 := comm_ctl (fun c m => π.K cl (out m) (J m) (S m) c) (fun t x => P t x.2.2 x.2.1) α0 (π.Good a out J S b k)
    (fun x g => ⟨g.2.2, fun i hi => ⟨g.upd hi, o _ _ _ g.1 (g.ins hi).1 (g.ins hi).2⟩⟩) v fun x n => (hv x n).1
  have p0 : 0 ≤ k * α * nr v := mul_nonneg (by positivity) (nr0 v)
  have c1 := nf_le_of_sq p0 (b1.trans (by
    rw [mul_pow _ (nr v), nr_sq]; exact mul_le_mul_of_nonneg_left ((con _).trans_eq (π.nn_lam ..)) (by positivity)))
  have c2 : nf (fun t => π.lam out' J' S' *ᵥ (π.hat G *ᵥ (cut (fun x => P t x.2.2 x.2.1) (π.lam out J S *ᵥ v) -
      π.lam out J S *ᵥ cut (fun x => P t x.2.2 x.2.1) v))) ≤ k * α * nr v :=
    nf_le_of_sq p0 ((sum_le_sum fun t _ => (π.nn_lam ..).trans_le (con _)).trans (b2.trans_eq (by rw [mul_pow _ (nr v), nr_sq])))
  refine le_trans (le_of_eq ?_) ((nf_add _ _).trans ((add_le_add c1 c2).trans_eq (by ring)))
  congr 1; funext t
  rw [π.cmp_eq h ko, π.cmp_eq h ko, mulVec_sub, mulVec_sub, ← cut_mulVec (A := π.hat G) (E' := fun x => P' t x.2.2 x.2.1)
    fun x y n _ => by
      obtain ⟨e, -, f, gf⟩ := π.hat_ne h n
      rw [e, kp f _ _ gf]]
  simp only [lam]; abel
end QueryPcd.Pic
