import Mathlib
/-! Theorem 2. M is the space of functionals, with basis e_g. The prover's answers on S are given as a linear
form on M, of which only the restriction to S is read. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Module Classical
namespace HiddenReadGame

/-- An expectation on all real functions of a challenge (any law on a finite set is one). -/
structure Ex (Ω : Type*) where
  E : (Ω → ℝ) → ℝ
  add : ∀ f g, E (fun c => f c + g c) = E f + E g
  mono : ∀ f g, (∀ c, f c ≤ g c) → E f ≤ E g
  const : ∀ r, E (fun _ => r) = r

noncomputable def Ex.Pr {Ω} (P : Ex Ω) (A : Ω → Prop) : ℝ := P.E (fun c => if A c then 1 else 0)

/-- Every probability vector on a finite set gives an Ex. -/
noncomputable def Ex.ofWeights {Ω} [Fintype Ω] (p : Ω → ℝ) (h0 : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1) :
    Ex Ω where
  E f := ∑ c, p c * f c
  add f g := by simp [mul_add, Finset.sum_add_distrib]
  mono f g h := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (h0 c)
  const r := by rw [← Finset.sum_mul, h1, one_mul]

lemma Ex.Pr_mono {Ω} (P : Ex Ω) {A B : Ω → Prop} (h : ∀ c, A c → B c) : P.Pr A ≤ P.Pr B := by
  refine P.mono _ _ fun c => ?_
  by_cases ha : A c
  · simp [ha, h c ha]
  · by_cases hb : B c <;> simp [ha, hb]

lemma Ex.Pr_not {Ω} (P : Ex Ω) (A : Ω → Prop) : P.Pr (fun c => ¬ A c) = 1 - P.Pr A := by
  have h := P.add (fun c => if ¬ A c then 1 else 0) (fun c => if A c then 1 else 0)
  have e : (fun c => (if ¬ A c then (1:ℝ) else 0) + (if A c then 1 else 0)) = fun _ => 1 := by
    funext c; by_cases ha : A c <;> simp [ha]
  rw [e, P.const] at h
  unfold Ex.Pr
  have e2 : (fun c => if ¬ A c then (1:ℝ) else 0) = (fun c => @ite ℝ (¬ A c) (Classical.propDecidable _) 1 0) := by
    funext c; by_cases ha : A c <;> simp [ha]
  rw [← e2]; linarith

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- v vanishes on S ∩ V. -/
def Van (S V : Submodule F M) (v : Dual F M) : Prop := ∀ x, x ∈ S → x ∈ V → v x = 0

/-- Extension step: v vanishing on S ∩ V extends from S to a form killing all of V. -/
theorem extend (S V : Submodule F M) (v : Dual F M) (h : Van S V v) :
    ∃ v' : Dual F M, (∀ x ∈ S, v' x = v x) ∧ ∀ x ∈ V, v' x = 0 := by
  have : v ∈ (S ⊓ V).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]; exact fun x hx => h x hx.1 hx.2
  rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at this
  obtain ⟨a, ha, b, hb, rfl⟩ := this
  rw [Submodule.mem_dualAnnihilator] at ha hb
  exact ⟨b, fun x hx => by simp [ha x hx], hb⟩

variable {C : Type*} (law : List C → Ex C) (Rows : List C → Submodule F M) (ε : ℝ)

/-- The game of Section 7: the state (h, S, v) is alive, with budgets ks for the remaining challenges. Whatever
extension S' we ask for, the prover extends v and survives the next challenge with probability above ε. -/
def Alive : List ℕ → List C → Submodule F M → Dual F M → Prop
  | [], h, S, v => Van S (Rows h) v
  | k :: ks, h, S, v => ∀ S' : Submodule F M, S ≤ S' → finrank F S' ≤ finrank F S + k →
      ∃ v' : Dual F M, (∀ x ∈ S, v' x = v x) ∧ ε < (law h).Pr (fun c => Alive ks (c :: h) S' v')

def Tot : List (Submodule F M × Dual F M) → Submodule F M
  | [] => ⊥
  | x :: l => x.1 ⊔ Tot l

def IsFlag : List (Submodule F M × Dual F M) → Prop
  | [] => True
  | x :: l => Van x.1 (Tot l) x.2 ∧ IsFlag l

lemma flag_filter (p : Submodule F M × Dual F M → Bool) (l : List (Submodule F M × Dual F M))
    (h : IsFlag l) : IsFlag (l.filter p) ∧ Tot (l.filter p) ≤ Tot l := by
  induction l with
  | nil => exact ⟨h, le_rfl⟩
  | cons x l ih =>
    obtain ⟨a, b⟩ := ih h.2
    rw [List.filter_cons]
    split_ifs
    · exact ⟨⟨fun y h1 h2 => h.1 y h1 (b h2), a⟩, sup_le_sup_left b _⟩
    · exact ⟨a, b.trans le_sup_right⟩

lemma jump {V T T' : Submodule F M} (hT : T ≤ T') {n : M} (h1 : n ∈ V) (h2 : n ∈ T') (h3 : n ∉ T) :
    finrank F (V ⊓ T : Submodule F M) < finrank F (V ⊓ T' : Submodule F M) := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_inf_left _ hT) fun e => h3 ?_)
  have : n ∈ V ⊓ T := by rw [e]; exact ⟨h1, h2⟩
  exact this.2

lemma flag_base (V : Submodule F M) (l : List (Submodule F M × Dual F M)) (h : IsFlag l)
    (hd : ∀ x ∈ l, ¬ Van x.1 V x.2) : l.length ≤ finrank F (V ⊓ Tot l : Submodule F M) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := ih h.2 fun y hy => hd y (List.mem_cons_of_mem _ hy)
    have h2 := hd x List.mem_cons_self
    unfold Van at h2
    push Not at h2
    obtain ⟨y, a, b, c⟩ := h2
    have h3 := jump (V := V) (T := Tot l) (T' := Tot (x :: l)) le_sup_right b
      (Submodule.mem_sup_left a) (fun e => c (h.1 y a e))
    rw [List.length_cons]; omega

lemma compl_part {S S' : Submodule F M} {k : ℕ} (h : S ≤ S') (hk : finrank F S' ≤ finrank F S + k) :
    ∃ N : Submodule F M, finrank F N ≤ k ∧ S' = S ⊔ N := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  have e : S ⊔ (W ⊓ S') = S' := by
    rw [← sup_inf_assoc_of_le W h, hW.sup_eq_top, top_inf_eq]
  have z : S ⊓ (W ⊓ S') = ⊥ := by rw [← inf_assoc, hW.inf_eq_bot, bot_inf_eq]
  have := Submodule.finrank_sup_add_finrank_inf_eq S (W ⊓ S')
  rw [e, z, finrank_bot] at this
  exact ⟨W ⊓ S', by omega, e.symm⟩

lemma scan (Q : Submodule F M → Dual F M → Prop) (k : ℕ) (l : List (Submodule F M × Dual F M))
    (h : IsFlag l) (hd : ∀ x ∈ l, ∃ N : Submodule F M, finrank F N ≤ k ∧
      ∀ v' : Dual F M, (∀ y ∈ x.1, v' y = x.2 y) → Q (x.1 ⊔ N) v') :
    ∃ (l' : List (Submodule F M × Dual F M)) (N : Submodule F M), IsFlag l' ∧ (∀ x ∈ l', Q x.1 x.2) ∧
      Tot l' ≤ Tot l ⊔ N ∧ finrank F N ≤ k * l'.length ∧
      l.length ≤ l'.length + finrank F (N ⊓ Tot l : Submodule F M) := by
  induction l with
  | nil => exact ⟨[], ⊥, trivial, by simp, le_sup_left, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨l', N, f1, f2, f3, f4, f5⟩ := ih h.2 fun y hy => hd y (List.mem_cons_of_mem _ hy)
    obtain ⟨Nx, g1, g2⟩ := hd x List.mem_cons_self
    by_cases hv : Van x.1 (Tot l ⊔ N) x.2
    · obtain ⟨v', e1, e2⟩ := extend _ _ _ hv
      refine ⟨(x.1 ⊔ Nx, v') :: l', N ⊔ Nx, ⟨fun y _ hy => e2 y (f3 hy), f1⟩, ?_, ?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact g2 v' e1
        · exact f2 y hy
      · show (x.1 ⊔ Nx) ⊔ Tot l' ≤ (x.1 ⊔ Tot l) ⊔ (N ⊔ Nx)
        exact sup_le (sup_le_sup le_sup_left le_sup_right)
          (f3.trans (sup_le_sup le_sup_right le_sup_left))
      · have := Submodule.finrank_add_le_finrank_add_finrank N Nx
        rw [List.length_cons, mul_add]; omega
      · have : finrank F (N ⊓ Tot l : Submodule F M) ≤
            finrank F ((N ⊔ Nx) ⊓ Tot (x :: l) : Submodule F M) :=
          Submodule.finrank_mono (inf_le_inf le_sup_left le_sup_right)
        simp only [List.length_cons]; omega
    · refine ⟨l', N, f1, f2, f3.trans (sup_le_sup_right le_sup_right _), f4, ?_⟩
      unfold Van at hv
      push Not at hv
      obtain ⟨s, a, b, c⟩ := hv
      obtain ⟨t, ht, n, hn, rfl⟩ := Submodule.mem_sup.1 b
      have h3 := jump (V := N) (T := Tot l) (T' := Tot (x :: l)) le_sup_right hn
        (by
          have : n = (t + n) - t := by abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left a) (Submodule.mem_sup_right ht))
        (fun e => c (h.1 _ a (Submodule.add_mem _ ht e)))
      rw [List.length_cons]; omega

lemma coin {Ω X : Type*} (P : Ex Ω) (A : X → Ω → Prop) (ε : ℝ) (l : List X)
    (h : ∀ x ∈ l, P.Pr (A x) ≤ ε) :
    (1 - ε) * l.length ≤ P.E (fun c => ((l.filter fun x => decide (¬ A x c)).length : ℝ)) := by
  induction l with
  | nil => simp [P.const]
  | cons x l ih =>
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 := h x List.mem_cons_self
    have h3 := P.Pr_not (A x)
    have h4 : P.E (fun c => ((l.filter fun x => decide (¬ A x c)).length : ℝ)) + P.Pr (fun c => ¬ A x c)
        ≤ P.E (fun c => (((x :: l).filter fun x => decide (¬ A x c)).length : ℝ)) := by
      unfold Ex.Pr
      rw [← P.add]
      refine P.mono _ _ fun c => ?_
      by_cases hc : A x c <;> simp [hc]
    rw [List.length_cons]; push_cast; nlinarith

theorem flag_bound (L : ℕ) (hε : ε < 1) (hL : ∀ h, finrank F (Rows h) ≤ L) (ks : List ℕ) :
    ∀ h (l : List (Submodule F M × Dual F M)), IsFlag l → (∀ x ∈ l, ¬ Alive law Rows ε ks h x.1 x.2) →
      (1 - ε) ^ ks.length * l.length ≤ L * ((ks.map (· + 1)).prod : ℕ) := by
  induction ks with
  | nil =>
    intro h l hf hd
    have := (flag_base (Rows h) l hf hd).trans ((Submodule.finrank_mono inf_le_left).trans (hL h))
    simpa using this
  | cons k ks ih =>
    intro h l hf hd
    obtain ⟨l', N, f1, f2, -, f4, f5⟩ := scan
      (fun S v => (law h).Pr (fun c => Alive law Rows ε ks (c :: h) S v) ≤ ε) k l hf (by
        intro x hx
        have := hd x hx
        unfold Alive at this
        push Not at this
        obtain ⟨S', a, b, c⟩ := this
        obtain ⟨N, n1, rfl⟩ := compl_part a b
        exact ⟨N, n1, c⟩)
    have hp : 0 < (1 - ε) ^ ks.length := pow_pos (by linarith) _
    have h1 := coin (law h) (fun (x : Submodule F M × Dual F M) c => Alive law Rows ε ks (c :: h) x.1 x.2) ε l' f2
    have h2 : (1 - ε) * l'.length ≤ L * ((ks.map (· + 1)).prod : ℕ) / (1 - ε) ^ ks.length := by
      refine h1.trans (((law h).mono _ _ fun c => ?_).trans_eq ((law h).const _))
      rw [le_div_iff₀ hp, mul_comm]
      refine ih (c :: h) _ (flag_filter _ l' f1).1 fun x hx => ?_
      simpa using (List.mem_filter.1 hx).2
    have h3 : l.length ≤ (k + 1) * l'.length := by
      have : finrank F (N ⊓ Tot l : Submodule F M) ≤ finrank F N := Submodule.finrank_mono inf_le_left
      rw [add_mul]; omega
    have h4 : (l.length : ℝ) ≤ (k + 1) * l'.length := by exact_mod_cast h3
    rw [le_div_iff₀ hp] at h2
    rw [List.length_cons, List.map_cons, List.prod_cons, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h5 : 0 < (1 - ε) ^ ks.length * (1 - ε) := mul_pos hp (by linarith)
    have h6 : (0:ℝ) ≤ k + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 h5.le, mul_le_mul_of_nonneg_left h2 h6]

lemma flag_start {ι : Type*} (e : Basis ι F M) (v : ι → Dual F M) (l : List ι) (hl : l.Nodup) :
    IsFlag (l.map fun g => (F ∙ e g, v g)) ∧
      Tot (l.map fun g => (F ∙ e g, v g)) ≤ Submodule.span F (e '' {g | g ∈ l}) := by
  induction l with
  | nil => exact ⟨trivial, bot_le⟩
  | cons g l ih =>
    obtain ⟨hg, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨a, b⟩ := ih hl
    refine ⟨⟨fun x hx hT => ?_, a⟩, sup_le ?_ (b.trans (Submodule.span_mono ?_))⟩
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      by_cases hr : r = 0
      · simp [hr]
      · exact absurd ((Submodule.smul_mem_iff _ hr).1 (b hT))
          (e.linearIndependent.notMem_span_image (s := {g | g ∈ l}) hg)
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨g, List.mem_cons_self, rfl⟩)
    · exact Set.image_mono fun y hy => List.mem_cons_of_mem _ hy

/-- Theorem 2(a). -/
theorem locality_law_increments {ι : Type*} [Fintype ι] (e : Basis ι F M) (L : ℕ) (hε : ε < 1)
    (hL : ∀ h, finrank F (Rows h) ≤ L) (ks : List ℕ)
    (hm : (L : ℝ) * ((ks.map (· + 1)).prod : ℕ) < (1 - ε) ^ ks.length * Fintype.card ι) :
    ∃ g, ∀ v : Dual F M, Alive law Rows ε ks [] (F ∙ e g) v := by
  by_contra hc
  push Not at hc
  choose v hv using hc
  have := flag_bound law Rows ε L hε hL ks [] _
    (flag_start e v Finset.univ.toList (Finset.nodup_toList _)).1 (by
      intro x hx
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
      exact hv g)
  rw [List.length_map, Finset.length_toList, Finset.card_univ] at this
  exact absurd hm (not_lt.2 this)

/-! ### Part (b) -/

theorem lose {A : Type*} [AddCommGroup A] [Module F A]
    (law : List A → Ex A) (Rows : List A → Submodule F M) (ε : ℝ) (μ : ℕ) (k : ℕ → ℕ)
    (u : List A → M) (hP : ∀ h, h.length = μ → u h ∈ Rows h)
    (hu : ∀ h, h.length < μ → ∃ φ : A →ₗ[F] M, finrank F (LinearMap.range φ) ≤ k h.length + 1 ∧
      (∃ c, φ c = u h) ∧ ∀ c, u (c :: h) = φ c)
    (hlaw : ∀ h (w : Dual F A), w ≠ 0 → (law h).Pr (fun c => w c = 0) ≤ ε) (n : ℕ) :
    ∀ (h : List A) (S : Submodule F M) (v : Dual F M), h.length + n = μ → u h ∈ S → v (u h) ≠ 0 →
      ¬ Alive law Rows ε ((List.range' h.length n).map k) h S v := by
  induction n with
  | zero => intro h S v hl hS hv hw; exact hv (hw _ hS (hP h hl))
  | succ n ih =>
    intro h S v hl hS hv hw
    obtain ⟨φ, h2, ⟨c0, hc0⟩, hφ⟩ := hu h (by omega)
    have hu0 : u h ≠ 0 := fun e => hv (by rw [e, map_zero])
    have hdim : finrank F (S ⊔ LinearMap.range φ : Submodule F M) ≤ finrank F S + k h.length := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.range φ)
      have h3 : (⊥ : Submodule F M) < S ⊓ LinearMap.range φ :=
        bot_lt_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨u h, ⟨hS, c0, hc0⟩, hu0⟩)
      have h4 := Submodule.finrank_lt_finrank_of_lt h3
      rw [finrank_bot] at h4
      omega
    obtain ⟨v', h1, h2⟩ := hw _ le_sup_left hdim
    have hw0 : v'.comp φ ≠ 0 := fun e => hv (by
      have := LinearMap.congr_fun e c0
      rw [← h1 _ hS, ← hc0]; simpa using this)
    refine absurd (h2.trans_le (((law h).Pr_mono fun c hc => ?_).trans (hlaw h _ hw0))) (lt_irrefl _)
    by_contra hne
    refine ih (c :: h) _ v' (by simp; omega) ?_ ?_ hc
    · rw [hφ]; exact Submodule.mem_sup_right ⟨c, rfl⟩
    · rw [hφ]; exact hne

/-- The uniform law meets the hypothesis of lose with ε = 1/|F|. -/
theorem unif_hyper {A : Type*} [AddCommGroup A] [Module F A] [Fintype A] [Fintype F]
    (w : Dual F A) (hw : w ≠ 0) :
    (Ex.ofWeights (fun _ : A => (Fintype.card A : ℝ)⁻¹) (fun _ => by positivity)
      (by simp)).Pr (fun c => w c = 0) = (Fintype.card F : ℝ)⁻¹ := by
  have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hw
  have h2 : Fintype.card A = Fintype.card F ^ finrank F A := Module.card_eq_pow_finrank
  have h3 : Fintype.card (LinearMap.ker w) = Fintype.card F ^ finrank F (LinearMap.ker w) :=
    Module.card_eq_pow_finrank
  have h4 : (Finset.univ.filter fun c : A => w c = 0).card = Fintype.card (LinearMap.ker w) := by
    rw [Fintype.card_subtype]; congr 1
  have h5 : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  simp only [Ex.Pr, Ex.ofWeights]
  rw [← Finset.mul_sum, Finset.sum_boole]
  have h6 : ((Finset.univ.filter fun c : A => w c = 0).card : ℝ) = (Fintype.card F : ℝ) ^ finrank F (LinearMap.ker w) := by
    rw [h4, h3]; simp
  rw [h6, h2, ← h1]
  push_cast
  field_simp
  ring

section tensor
variable (L μ : ℕ) (k : ℕ → ℕ)

/-- A cell is a copy l < L and an index g_i ≤ k_i for each challenge. -/
abbrev Cell := Fin L × ∀ i : Fin μ, Fin (k i + 1)
/-- A challenge lists a vector for each round, of which round i reads the i-th. -/
abbrev Chal (F : Type*) := ∀ i : Fin μ, Fin (k i + 1) → F

theorem card_cell : Fintype.card (Cell L μ k) = L * (((List.range μ).map k).map (· + 1)).prod := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, List.map_map]
  simp only [Fintype.card_fin]
  rw [← Finset.prod_range fun i => k i + 1]; rfl

variable {L μ k}

/-- factor i of u: the challenge of round i once it is drawn, and e_(g_i) before -/
noncomputable def fac (g : Cell L μ k) : List (Chal μ k F) → ∀ i : Fin μ, Fin (k i + 1) → F
  | [], i => Pi.single (g.2 i) 1
  | c :: h, i => if i.val = h.length then c i else fac g h i

/-- the tensor product of the factors, in the copy of g -/
noncomputable def path (g : Cell L μ k) (h : List (Chal μ k F)) : Cell L μ k → F :=
  fun x => if x.1 = g.1 then ∏ i, fac g h i (x.2 i) else 0

/-- the checks: ρ_1 ⊗ ... ⊗ ρ_μ in each copy -/
noncomputable def checks (h : List (Chal μ k F)) : Submodule F (Cell L μ k → F) :=
  Submodule.span F (Set.range fun l : Fin L => path (l, fun _ => 0) h)

lemma fac_indep (g g' : Cell L μ k) (h : List (Chal μ k F)) (i : Fin μ)
    (hi : i.val < h.length) : fac g h i = fac g' h i := by
  induction h with
  | nil => simp at hi
  | cons c h ih =>
    simp only [fac]
    split_ifs with e
    · rfl
    · exact ih (by simp at hi; omega)

lemma path_nil (g : Cell L μ k) : path g ([] : List (Chal μ k F)) = Pi.single g 1 := by
  funext x
  by_cases e : x = g
  · subst e; simp [path, fac]
  · rw [Pi.single_eq_of_ne e, path]
    split_ifs with e1
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e2 => e (Prod.ext e1 e2)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [fac, hi])
    · rfl

/-- uniform challenges -/
noncomputable def unif (A : Type*) [Fintype A] [Nonempty A] : Ex A :=
  Ex.ofWeights (fun _ => (Fintype.card A : ℝ)⁻¹) (fun _ => by positivity) (by simp)

/-- Theorem 2(b): with m = L ∏ (k_i + 1) cells (card_cell), uniform challenges and L checks catch every lie. -/
theorem tight_increments [Fintype F] (ε : ℝ) (hε : (Fintype.card F : ℝ)⁻¹ ≤ ε) :
    (∀ h, finrank F (checks (L := L) (μ := μ) (k := k) (F := F) h) ≤ L) ∧
    ∀ (g : Cell L μ k) (v : Dual F (Cell L μ k → F)), v (Pi.single g 1) ≠ 0 →
      ¬ Alive (fun _ => unif (Chal μ k F)) checks ε ((List.range μ).map k) [] (F ∙ Pi.single g 1) v := by
  refine ⟨fun h => (finrank_range_le_card _).trans (by simp), fun g v hv => ?_⟩
  rw [List.range_eq_range']
  refine lose _ _ ε μ k (path g) ?_ ?_ (fun _ w hw => (unif_hyper w hw).le.trans hε) μ [] _ v (by simp) ?_ ?_
  · intro h hl
    refine Submodule.subset_span ⟨g.1, funext fun x => ?_⟩
    simp only [path]
    exact if_congr Iff.rfl (Finset.prod_congr rfl fun i _ => by rw [fac_indep _ g h i (by omega)]) rfl
  · intro h hl
    let j : Fin μ := ⟨h.length, hl⟩
    let ψ : (Fin (k j + 1) → F) →ₗ[F] (Cell L μ k → F) :=
      { toFun := fun c x => if x.1 = g.1 then c (x.2 j) * ∏ i ∈ Finset.univ.erase j, fac g h i (x.2 i) else 0
        map_add' := fun a b => by funext x; by_cases e : x.1 = g.1 <;> simp [e, add_mul]
        map_smul' := fun a b => by funext x; by_cases e : x.1 = g.1 <;> simp [e, mul_assoc] }
    refine ⟨ψ.comp (LinearMap.proj j), ?_, ⟨fac g h, ?_⟩, fun c => ?_⟩
    · exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
        (ψ.finrank_range_le.trans (by simp [j]))
    · funext x
      exact if_congr Iff.rfl
        (Finset.mul_prod_erase Finset.univ (fun i => fac g h i (x.2 i)) (Finset.mem_univ j)) rfl
    · funext x
      refine if_congr Iff.rfl ?_ rfl
      show ∏ i, fac g (c :: h) i (x.2 i) = c j (x.2 j) * ∏ i ∈ Finset.univ.erase j, fac g h i (x.2 i)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp [fac, j]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have : i.val ≠ h.length := fun e => (Finset.mem_erase.1 hi).1 (Fin.ext e)
        simp [fac, this]
  · rw [path_nil]; exact Submodule.mem_span_singleton_self _
  · rw [path_nil]; exact hv
end tensor

/-! ### Part (c) -/

/-- Joint law of the next n challenges. -/
def iter : ℕ → List C → Ex (List C)
  | 0, h => ⟨fun f => f h, fun _ _ => rfl, fun _ _ hh => hh h, fun _ => rfl⟩
  | n + 1, h =>
    { E := fun f => (law h).E (fun c => (iter n (c :: h)).E f)
      add := fun f g => by simp only [(iter n _).add, (law h).add]
      mono := fun f g hh => (law h).mono _ _ fun c => (iter n (c :: h)).mono _ _ hh
      const := fun r => by simp only [(iter n _).const, (law h).const] }

/-- From a dead state, a prover that answers by one form W has W = 0 on the checks with probability at most
ε for each remaining challenge. -/
theorem doomed (h0 : 0 ≤ ε) (W : Dual F M) (ks : List ℕ) :
    ∀ h S, ¬ Alive law Rows ε ks h S W →
      (iter law ks.length h).Pr (fun t => W ∈ (Rows t).dualAnnihilator) ≤ ks.length * ε := by
  induction ks with
  | nil =>
    intro h S hw
    have : W ∉ (Rows h).dualAnnihilator := fun e =>
      hw fun x _ hx => (Submodule.mem_dualAnnihilator _).1 e x hx
    simp only [iter, Ex.Pr, List.length_nil, if_neg this]; simp
  | cons k ks ih =>
    intro h S hw
    unfold Alive at hw
    push Not at hw
    obtain ⟨S', -, -, hw⟩ := hw
    have hw := hw W fun _ _ => rfl
    have : (iter law (ks.length + 1) h).Pr (fun t => W ∈ (Rows t).dualAnnihilator) ≤
        (law h).E (fun c => (if Alive law Rows ε ks (c :: h) S' W then 1 else 0) + ks.length * ε) := by
      refine (law h).mono _ _ fun c => ?_
      by_cases hc : Alive law Rows ε ks (c :: h) S' W
      · rw [if_pos hc]
        have h1 : (iter law ks.length (c :: h)).E
            (fun t => if W ∈ (Rows t).dualAnnihilator then 1 else 0) ≤ 1 :=
          (Ex.mono _ _ _ fun t => by split_ifs <;> norm_num).trans_eq (Ex.const _ 1)
        have : (0:ℝ) ≤ ks.length * ε := by positivity
        linarith
      · rw [if_neg hc, zero_add]; exact ih _ _ hc
    rw [(law h).add, (law h).const] at this
    unfold Ex.Pr at hw
    rw [List.length_cons]; push_cast
    linarith

lemma Ex.sum {Ω X : Type*} (P : Ex Ω) (s : Finset X) (f : X → Ω → ℝ) :
    P.E (fun c => ∑ x ∈ s, f x c) = ∑ x ∈ s, P.E (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [P.const]
  | insert x s hx ih => simp only [Finset.sum_insert hx, P.add, ih]

lemma fibre [Fintype F] {U : Type*} [AddCommGroup U] [Module F U] [Fintype U] (w : Dual F U) (hw : w ≠ 0) :
    (Finset.univ.filter fun u => w u = 1).card * Fintype.card F = Fintype.card F ^ finrank F U := by
  have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hw
  have h3 : Fintype.card (LinearMap.ker w) = Fintype.card F ^ finrank F (LinearMap.ker w) :=
    Module.card_eq_pow_finrank
  have h4 := AddMonoidHom.card_fiber_eq_of_mem_range w
    (LinearMap.range_eq_top.1 (Module.Dual.range_eq_top_of_ne_zero hw) 1) ⟨0, map_zero w⟩
  have h6 : (Finset.univ.filter fun u => w u = 0).card = Fintype.card (LinearMap.ker w) := by
    rw [Fintype.card_subtype]; congr 1
  rw [h4, h6, h3, ← pow_succ, h1]

/-- the forms that vanish on V and are 1 at x ∉ V -/
lemma count_forms [Fintype F] [Fintype (Dual F M)] (V : Submodule F M) (x : M) (hx : x ∉ V) :
    (Finset.univ.filter fun W : Dual F M => W x = 1 ∧ W ∈ V.dualAnnihilator).card *
      Fintype.card F ^ (finrank F V + 1) = Fintype.card F ^ finrank F M := by
  have h1 := fibre (U := V.dualAnnihilator) ((Dual.eval F M x).comp V.dualAnnihilator.subtype)
    fun e => hx ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V x).1
      fun W hW => LinearMap.congr_fun e ⟨W, hW⟩)
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  have h5 : (Finset.univ.filter fun W : V.dualAnnihilator =>
      (Dual.eval F M x).comp V.dualAnnihilator.subtype W = 1).card =
      (Finset.univ.filter fun W : Dual F M => W x = 1 ∧ W ∈ V.dualAnnihilator).card := by
    refine Finset.card_bij (fun W _ => W.1) (fun W hW => ?_) (fun _ _ _ _ e => Subtype.ext e)
      fun W hW => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hW).2, W.2⟩
    · have hW := (Finset.mem_filter.1 hW).2
      exact ⟨⟨W, hW.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hW.1⟩, rfl⟩
  rw [← h5, ← h2, pow_succ', ← mul_assoc, h1, pow_add, mul_comm]

/-- Theorem 2(c). -/
theorem small_field [Fintype F] {ι : Type*} [Fintype ι] [Nonempty ι] (e : Basis ι F M) (L : ℕ) (h0 : 0 ≤ ε)
    (hL : ∀ h, finrank F (Rows h) ≤ L) (ks : List ℕ)
    (dead : ∀ g (v : Dual F M), v (e g) = 1 → ¬ Alive law Rows ε ks [] (F ∙ e g) v) :
    ((Fintype.card F : ℝ) ^ L)⁻¹ * (1 - L / Fintype.card ι) ≤ ks.length * ε := by
  haveI : Finite (Dual F M) := Module.finite_of_finite F
  letI := Fintype.ofFinite (Dual F M)
  set q : ℝ := (Fintype.card F : ℝ) with hq
  have q1 : 1 ≤ q := by rw [hq]; exact_mod_cast Fintype.card_pos
  set T : ℝ := q ^ finrank F M / q with hT
  have Tpos : 0 < T := by positivity
  have cnt : ∀ (V : Submodule F M) x, x ∉ V →
      ((Finset.univ.filter fun W : Dual F M => W x = 1 ∧ W ∈ V.dualAnnihilator).card : ℝ) =
        T / q ^ finrank F V := fun V x hx => by
    have := congrArg (Nat.cast : ℕ → ℝ) (count_forms V x hx)
    push_cast at this
    rw [← hq] at this
    rw [hT, ← this, pow_succ]; field_simp
  let ind : List C → ι → Dual F M → ℝ := fun t g W =>
    if W (e g) = 1 ∧ W ∈ (Rows t).dualAnnihilator then 1 else 0
  have up : (iter law ks.length []).E (fun t => ∑ g, ∑ W, ind t g W) ≤
      Fintype.card ι * (T * (ks.length * ε)) := by
    rw [Ex.sum, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun g _ => ?_
    have c := cnt ⊥ (e g) (by simpa using e.ne_zero g)
    simp only [Submodule.dualAnnihilator_bot, Submodule.mem_top, and_true, finrank_bot, pow_zero,
      div_one] at c
    rw [Ex.sum, ← c, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_le_sum fun W _ => ?_
    by_cases hW : W (e g) = 1
    · simp only [ind, hW, true_and, if_true]
      convert doomed law Rows ε h0 W ks [] _ (dead g W hW) using 1
      unfold Ex.Pr; congr
    · simp only [ind, hW, false_and, if_false, Ex.const, le_refl]
  have lo : ∀ t, (Fintype.card ι - L) * (T / q ^ L) ≤ ∑ g, ∑ W, ind t g W := fun t => by
    have hI : (Finset.univ.filter fun g => e g ∈ Rows t).card ≤ L := by
      have li : LinearIndependent F fun g : Finset.univ.filter fun g => e g ∈ Rows t =>
          (⟨e g, (Finset.mem_filter.1 g.2).2⟩ : Rows t) :=
        LinearIndependent.of_comp (Rows t).subtype (e.linearIndependent.comp _ Subtype.val_injective)
      exact (Fintype.card_coe _).symm.trans_le (li.fintype_card_le_finrank.trans (hL t))
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun g => e g ∈ Rows t
    rw [Finset.card_univ] at hc
    calc _ ≤ ((Finset.univ.filter fun g => e g ∉ Rows t).card : ℝ) * (T / q ^ L) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [sub_le_iff_le_add]; exact_mod_cast (by omega :
            Fintype.card ι ≤ (Finset.univ.filter fun g => e g ∉ Rows t).card + L)
      _ = ∑ _g ∈ Finset.univ.filter fun g => e g ∉ Rows t, T / q ^ L := by simp
      _ ≤ ∑ g ∈ Finset.univ.filter fun g => e g ∉ Rows t, ∑ W, ind t g W := by
          refine Finset.sum_le_sum fun g hg => ?_
          rw [Finset.sum_boole, cnt _ _ (Finset.mem_filter.1 hg).2]
          exact div_le_div_of_nonneg_left Tpos.le (by positivity) (pow_le_pow_right₀ q1 (hL t))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g _ _ =>
          Finset.sum_nonneg fun W _ => by simp only [ind]; split_ifs <;> norm_num
  have key := ((Ex.const _ _).symm.trans_le (Ex.mono _ _ _ lo)).trans up
  have mpos : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have : (q ^ L)⁻¹ * (1 - L / Fintype.card ι) =
      (Fintype.card ι - L) * (T / q ^ L) / (Fintype.card ι * T) := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  linarith

end HiddenReadGame
#print axioms HiddenReadGame.locality_law_increments
#print axioms HiddenReadGame.card_cell
#print axioms HiddenReadGame.tight_increments
#print axioms HiddenReadGame.small_field
