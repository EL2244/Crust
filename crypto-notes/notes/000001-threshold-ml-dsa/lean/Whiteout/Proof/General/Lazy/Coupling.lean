import Whiteout.Proof.General.Lazy.Tools
/-! # Lazy commitments: the coupling -/

open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Lazy
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)
def whr (kc : τ.Kc) (r : τ.Z) : τ.Wh := P.Trunc kc (P.Abar r)
noncomputable def pickOr (p : τ.Cm → Prop) (d : τ.Cm) : τ.Cm := if h : ∃ c, p c then h.choose else d
lemma pickOr_none {p : τ.Cm → Prop} (h : ¬ ∃ c, p c) (d : τ.Cm) : pickOr p d = d := dif_neg h

lemma pickOr_unique {p : τ.Cm → Prop} {c : τ.Cm} (h : p c) (u : ∀ c', p c' → c' = c) (d : τ.Cm) :
    pickOr p d = c := by
  unfold pickOr; rw [dif_pos ⟨c, h⟩]; exact u _ (Exists.choose_spec (⟨c, h⟩ : ∃ c, p c))
abbrev Nn (τ : Ty) := τ.Pa × τ.Cm → τ.Kc → τ.Z

def pend (b : Base τ) (R : Nn τ) (y : τ.Pa × τ.Wh) (c : τ.Cm) : Prop :=
  ∃ kc, b.fr y.1 c = some kc ∧ whr P kc (R (y.1, c) kc) = y.2

noncomputable def HcOf (b : Base τ) (R : Nn τ) (g : τ.Pa × τ.Wh → τ.Cm)
    (y : τ.Pa × τ.Wh) : τ.Cm := (b.tc y).getD (pickOr (pend P b R y) (g y))

noncomputable def tokOf (b : Base τ) (R : Nn τ) (i : τ.Pa) (c : τ.Cm) : Option (τ.Kc × τ.Z) :=
  (b.fr i c).map fun kc => (kc, R (i, c) kc)

noncomputable def build (s : S1 τ) (R : Nn τ) (g : τ.Pa × τ.Wh → τ.Cm) : S0 τ :=
  ⟨s.b.view, s.sh, HcOf P s.b R g, s.H, s.u, tokOf s.b R, s.b.opn, s.b.led⟩

noncomputable def DK : PMF (τ.Kc → τ.Z) :=
  iid (fun kc => P.Dm kc 1) 0 (Finset.univ : Finset τ.Kc).toList

noncomputable def mu : PMF (Nn τ) :=
  iid (fun _ => DK P) 0 (Finset.univ : Finset (τ.Pa × τ.Cm)).toList
noncomputable abbrev UG (τ : Ty) := unif (τ.Pa × τ.Wh → τ.Cm)
noncomputable def phi (s : S1 τ) : PMF (S0 τ) := (mu P).bind fun R => (UG τ).map (build P s R)

lemma Ex_phi (s : S1 τ) (f : S0 τ → ℝ≥0∞) :
    Ex (phi P s) f = Ex (mu P) fun R => Ex (UG τ) fun g => f (build P s R g) := by
  simp only [phi, Ex_bind, Ex_map]

lemma Ex_DK (kc : τ.Kc) (f : τ.Z → ℝ≥0∞) : (Ex (DK P) fun r => f (r kc)) = Ex (P.Dm kc 1) f := by
  have := Ex_iid_update (fun kc => P.Dm kc 1) 0 (Finset.univ : Finset τ.Kc).toList kc (by simp)
    fun r => f (r kc)
  unfold DK
  refine this.trans ?_
  simp only [Function.update_self]
  exact Ex_const _ _

lemma Ex_mu_update (k : τ.Pa × τ.Cm) (f : Nn τ → ℝ≥0∞) :
    Ex (mu P) f = Ex (mu P) fun R => Ex (DK P) fun r => f (Function.update R k r) := by
  have := Ex_iid_update (fun _ => DK P) 0 (Finset.univ : Finset (τ.Pa × τ.Cm)).toList k (by simp) f
  unfold mu
  convert this
noncomputable def defd (b : Base τ) : Finset (τ.Pa × τ.Wh) := Finset.univ.filter fun y => (b.tc y).isSome

noncomputable def frs (b : Base τ) : Finset (τ.Pa × τ.Cm) :=
  Finset.univ.filter fun y => (b.fr y.1 y.2).isSome

structure Inv (k : ℕ) (b : Base τ) : Prop where
  seen : b.seen.card ≤ k * (Fintype.card τ.Pa + 1)
  defd : (defd b).card ≤ k
  frs : (frs b).card ≤ k
  sub : ∀ i c, (b.fr i c).isSome → c ∈ b.seen

variable {P} {p1 p2 : ℝ≥0∞}

lemma wh_le (hE : Entropy P p1 p2) (kc : τ.Kc) (w : τ.Wh) :
    (Ex (DK P) fun r => ind (whr P kc (r kc) = w)) ≤ p1 := by
  have := hE.wh kc w
  rw [Pr_eq] at this
  exact (Ex_DK P kc fun r => ind (whr P kc r = w)).le.trans this

lemma hit_fixed (hE : Entropy P p1 p2) {k : ℕ} {b : Base τ} (hI : Inv k b) (y : τ.Pa × τ.Wh) :
    (Ex (mu P) fun R => ind (∃ c, pend P b R y c)) ≤ k * p1 := by
  have h := Ex_exists_le (mu P) (frs b)
    (fun x R => ∃ kc, b.fr x.1 x.2 = some kc ∧ whr P kc (R x kc) = y.2) p1 fun x _ => by
    rw [Ex_mu_update P x]
    simp only [Function.update_self]
    rw [Ex_const]
    cases hx : b.fr x.1 x.2 with
    | none => simp [ind, Ex_const]
    | some kc => simpa using wh_le hE kc y.2
  refine le_trans (Ex_mono fun R => ?_) (h.trans (mul_le_mul_left (by exact_mod_cast hI.frs) _))
  by_cases hx : ∃ c, pend P b R y c
  · obtain ⟨c, kc, h1, h2⟩ := hx
    refine (ind_le_one _).trans (ind_true ?_).ge
    exact ⟨(y.1, c), by simp [frs, h1], kc, h1, h2⟩
  · simp [ind, hx]

def badR (P : Par τ) (b : Base τ) (R : Nn τ) (i : τ.Pa) (w : τ.Wh) : Prop :=
  (b.tc (i, w)).isSome ∨ ∃ c, pend P b R (i, w) c

lemma hit_new (hE : Entropy P p1 p2) {k : ℕ} {b : Base τ} (hI : Inv k b) (R : Nn τ)
    (i : τ.Pa) (kc : τ.Kc) :
    (Ex (DK P) fun r => ind (badR P b R i (whr P kc (r kc)))) ≤ 2 * k * p1 := by
  have h1 := Ex_exists_le (DK P) (defd b) (fun x r => whr P kc (r kc) = x.2) p1
    fun x _ => wh_le hE _ _
  let pt : τ.Pa × τ.Cm → τ.Wh := fun x => whr P ((b.fr x.1 x.2).getD kc) (R x ((b.fr x.1 x.2).getD kc))
  have h2 := Ex_exists_le (DK P) (frs b) (fun x r => whr P kc (r kc) = pt x) p1 fun x _ => wh_le hE _ _
  calc _ ≤ Ex (DK P) (fun r => ind (∃ x ∈ defd b, whr P kc (r kc) = x.2) +
          ind (∃ x ∈ frs b, whr P kc (r kc) = pt x)) := Ex_mono fun r => by
        by_cases hx : badR P b R i (whr P kc (r kc))
        · refine (ind_le_one _).trans ?_
          rcases hx with hx | ⟨c, kc', h1, h2⟩
          · rw [ind_true ⟨(i, whr P kc (r kc)), by simpa [defd] using hx, rfl⟩]; exact le_self_add
          · have h1' : b.fr i c = some kc' := h1
            rw [ind_true (b := ∃ x ∈ frs b, whr P kc (r kc) = pt x)
              ⟨(i, c), by simp [frs, h1'], by simp only [pt, h1', Option.getD_some]; exact h2.symm⟩]
            exact le_add_self
        · simp [ind, hx]
    _ ≤ k * p1 + k * p1 := by
        rw [Ex_add]
        exact add_le_add (h1.trans (mul_le_mul_left (by exact_mod_cast hI.defd) _))
          (h2.trans (mul_le_mul_left (by exact_mod_cast hI.frs) _))
    _ = _ := by ring

lemma seen_le {k : ℕ} {b : Base τ} (hI : Inv k b) :
    (Ex (unif τ.Cm) fun c => ind (c ∈ b.seen)) ≤ k * (Fintype.card τ.Pa + 1) * (Fintype.card τ.Cm : ℝ≥0∞)⁻¹ :=
  (Ex_unif_mem _ _).trans (mul_le_mul_left (by exact_mod_cast hI.seen) _)

lemma upd2_apply {A B X : Type} (f : A → B → X) (a : A) (b : B) (x : X) (a' : A) (b' : B) :
    upd2 f a b x a' b' = if a' = a ∧ b' = b then x else f a' b' := by
  unfold upd2
  by_cases h : a' = a
  · subst h
    by_cases h' : b' = b
    · subst h'; simp
    · simp [h']
  · simp [h]

lemma Inv.step {k : ℕ} {b b' : Base τ} (h : Inv k b) (h1 : b'.seen = b.seen) (h2 : b'.tc = b.tc)
    (h3 : b'.fr = b.fr) : Inv (k + 1) b' where
  seen := by rw [h1]; exact h.seen.trans (Nat.mul_le_mul_right _ (by omega))
  defd := by unfold Lazy.defd; rw [h2]; exact h.defd.trans (by omega)
  frs := by unfold Lazy.frs; rw [h3]; exact h.frs.trans (by omega)
  sub := by rw [h1, h3]; exact h.sub

lemma defd_update {b b' : Base τ} {y : τ.Pa × τ.Wh} (h : ∀ x, x ≠ y → b'.tc x = b.tc x) :
    (defd b').card ≤ (defd b).card + 1 := by
  refine le_trans (Finset.card_le_card (t := insert y (defd b)) fun x hx => ?_) (Finset.card_insert_le _ _)
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [defd, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [defd, hxy, ← h x hxy, hx]

lemma frs_update {b b' : Base τ} {y : τ.Pa × τ.Cm} (h : ∀ x : τ.Pa × τ.Cm, x ≠ y →
    (b'.fr x.1 x.2).isSome → (b.fr x.1 x.2).isSome) :
    (frs b').card ≤ (frs b).card + 1 := by
  refine le_trans (Finset.card_le_card (t := insert y (frs b)) fun x hx => ?_) (Finset.card_insert_le _ _)
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [frs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [frs, hxy, h x hxy hx]

lemma Inv.hcm {k : ℕ} {b : Base τ} (h : Inv k b) (i : τ.Pa) (wh : τ.Wh) :
    ∀ b' ∈ (b.hcm i wh).support, Inv (k + 1) b' := by
  intro b' hb
  unfold Base.hcm at hb
  split at hb
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hb; subst hb; exact h.step rfl rfl rfl
  · rw [PMF.mem_support_map_iff] at hb
    obtain ⟨c, -, rfl⟩ := hb
    split_ifs
    · exact h.step rfl rfl rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have := Finset.card_insert_le c b.seen; have := h.seen
        show (insert c b.seen).card ≤ _; nlinarith
      · exact (defd_update (b := b) (y := (i, wh)) fun x hx => Function.update_of_ne hx _ _).trans
          (by have := h.defd; omega)
      · exact h.frs.trans (by omega)
      · intro j c' hc; exact Finset.mem_insert_of_mem (h.sub j c' hc)

lemma Inv.s1 {k : ℕ} {b : Base τ} (h : Inv k b) (i : τ.Pa) (kc : τ.Kc) :
    ∀ b' ∈ (b.s1 P i kc).support, Inv (k + 1) b' := by
  intro b' hb
  unfold Base.s1 at hb
  split_ifs at hb
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hb; subst hb; exact h.step rfl rfl rfl
  · rw [PMF.mem_support_map_iff] at hb
    obtain ⟨c, -, rfl⟩ := hb
    split_ifs
    · exact h.step rfl rfl rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have := Finset.card_insert_le c b.seen; have := h.seen
        show (insert c b.seen).card ≤ _; nlinarith
      · exact h.defd.trans (by omega)
      · refine (frs_update (b := b) (y := (i, c)) fun x hx hf => ?_).trans (by have := h.frs; omega)
        have hf' : (upd2 b.fr i c (some kc) x.1 x.2).isSome := hf
        rw [upd2_apply, if_neg (fun hh => hx (Prod.ext hh.1 hh.2))] at hf'
        exact hf'
      · intro j c' hc
        have hf' : (upd2 b.fr i c (some kc) j c').isSome := hc
        rw [upd2_apply] at hf'
        show c' ∈ insert c b.seen
        split_ifs at hf' with hh
        · simp [hh.2]
        · exact Finset.mem_insert_of_mem (h.sub j c' hf')

lemma fr_bind2 {b : Base τ} {i : τ.Pa} {ct : τ.Ct} {wh : τ.Wh} {r : τ.Z} {j : τ.Pa} {c : τ.Cm} :
    (b.bind2 P i ct wh r).fr j c = if j = i ∧ c = ct.2.2 i then none else b.fr j c := by
  show upd2 b.fr i (ct.2.2 i) none j c = _
  rw [upd2_apply]; split_ifs <;> rfl

lemma fr_bind2_some {b : Base τ} {i : τ.Pa} {ct : τ.Ct} {wh : τ.Wh} {r : τ.Z} {j : τ.Pa} {c : τ.Cm}
    (h : ((b.bind2 P i ct wh r).fr j c).isSome) : (b.fr j c).isSome := by
  rw [fr_bind2] at h; split_ifs at h
  · simp at h
  · exact h

lemma Inv.bind2 {k : ℕ} {b : Base τ} (h : Inv k b) (i : τ.Pa) (ct : τ.Ct)
    (wh : τ.Wh) (r : τ.Z) : Inv (k + 1) (b.bind2 P i ct wh r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := Finset.card_union_le b.seen (ct.2.1.image ct.2.2)
    have h2 : (ct.2.1.image ct.2.2).card ≤ ct.2.1.card := Finset.card_image_le
    have h3 : ct.2.1.card ≤ Fintype.card τ.Pa := Finset.card_le_univ _
    have := h.seen
    show (b.seen ∪ ct.2.1.image ct.2.2).card ≤ _; nlinarith
  · exact (defd_update (b := b) (y := (i, wh)) fun x hx => Function.update_of_ne hx _ _).trans
      (by have := h.defd; omega)
  · exact (frs_update (b := b) (y := (i, ct.2.2 i)) fun x _ hf => (fr_bind2_some hf)).trans
      (by have := h.frs; omega)
  · intro j c hf; exact Finset.mem_union_left _ (h.sub j c (fr_bind2_some hf))

lemma Inv.ex {k : ℕ} {b : Base τ} (h : Inv k b) (i : τ.Pa) (ct : τ.Ct) : Inv (k + 1) (b.ex P i ct) := by
  unfold Base.ex; split <;> exact h.step rfl rfl rfl

lemma inv_step1 (k : ℕ) (s : S1 τ) (h : Inv k s.b) :
    ∀ s' ∈ (step1 P 𝒜 s).support, Inv (k + 1) s'.b := by
  intro s' hs
  unfold step1 at hs
  simp only at hs
  split at hs
  · rw [PMF.mem_support_map_iff] at hs; obtain ⟨b, hb, rfl⟩ := hs; exact h.hcm _ _ b hb
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hs; subst hs; exact h.step rfl rfl rfl
  · rw [PMF.mem_support_map_iff] at hs; obtain ⟨b, hb, rfl⟩ := hs; exact h.s1 _ _ b hb
  · split_ifs at hs with hc
    · rw [PMF.mem_support_map_iff] at hs; obtain ⟨r, -, rfl⟩ := hs; exact h.bind2 _ _ _ _
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hs; subst hs; exact h.step rfl rfl rfl
  · split at hs
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hs; subst hs; exact h.step rfl rfl rfl
    · split_ifs at hs <;>
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hs; subst hs; exact h.step rfl rfl rfl
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hs; subst hs; exact h.ex _ _

end Whiteout.General.Lazy
