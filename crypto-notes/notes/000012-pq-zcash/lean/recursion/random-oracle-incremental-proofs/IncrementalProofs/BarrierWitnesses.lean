import IncrementalProofs.DesignFrame
import IncrementalProofs.SmallClaims
/-! The hypotheses of Lemmas 10 and 11 and Theorem D hold together, for schemes that use the oracle. -/
open Classical
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
namespace IncrementalProofs
open Law Real

/-- answers of b bits -/
abbrev Wd (b : ℕ) := Fin b → Bool
/-- points: a slot and a word -/
def SPt (K b : ℕ) := Fin K × Wd b
instance (K b) : Fintype (SPt K b) := inferInstanceAs (Fintype (Fin K × Wd b))
theorem Loc.tree_ask {D Ω α : Type} (y : D) (f : Ω → α) {t} (ht : 1 ≤ t) :
    ((Loc.ask y).bind fun w => .ret (f w)).Tree t :=
  ⟨.ask y fun _ => .ret (), Alg.Depth.mono (q := 1) (fun _ => trivial) ht, fun O p h => by
    simpa [Loc.bind, Loc.ask, Loc.ret, Alg.trace] using h⟩
/-- Maker i sends the answer at its own point. V checks the first maker's answer and the list,
and also accepts any point whose answer is zero, so its soundness rests on the oracle. -/
noncomputable def sample {X : Type} (b K t : ℕ) [NeZero K] (ht : 1 ≤ t) (ok : (Fin K → X) → Prop) :
    Mrg X Unit (Wd b) Unit Unit ((SPt K b) × (Wd b)) (SPt K b) (Wd b) K 1 t 1 where
  mak i _ _ O := O (i, 0)
  glue μ _ := .ret ((0, 0), (μ 0).2)
  V xs z _ := (Loc.ask z.1).bind fun w => .ret ((ok xs ∧ w = z.2) ∨ w = 0)
  hm i _ _ := ⟨.ask (i, 0) .ret, fun _ => trivial, fun _ => rfl⟩
  hg _ _ := Cov.none (by simp [Loc.ret])
  hV _ _ _ := Loc.tree_ask _ _ ht
  hr μ _ xs _ := (Loc.tree_ask (D := SPt K b) (0, 0) (fun w => (ok xs ∧ w = (μ 0).2) ∨ w = 0) ht).mono le_rfl
    fun _ _ h => by simpa [Loc.bind, Loc.ret] using h
  hv _ _ _ _ := by simp [Loc.bind, Loc.ask, Loc.ret]
def trueLaw : Law Bool := ⟨fun b => if b then 1 else 0, fun b => by cases b <;> simp, by simp⟩
theorem sample_sound {X : Type} (b K t : ℕ) [NeZero K] (ht ok) (xs : Fin K → X) (hx : ¬ ok xs) (q : ℕ)
    (A : Alg (SPt K b) (fun _ => Wd b) (SPt K b × Wd b)) (hA : A.Depth q) :
    ((unif Unit).prod (RO (SPt K b) (Wd b))).pr
      (fun y => ((sample b K t ht ok).V xs (A.run y.2) y.1).run y.2) ≤ (q + 1 : ℕ) * (1 / 2 ^ b) := by
  refine pr_prod_le _ _ _ fun _ => ?_
  rw [pr_unif]
  refine le_trans ?_ (hit_bound (by positivity) (fun _ w => w = 0) (fun _ => ?_)
    (A.bind fun z => .ask z.1 fun _ => .ret ()) (q + 1) (Alg.Depth.bind (v := 1) (by exact fun _ _ => trivial) hA))
  · convert dens_mono (fun O h => ?_) using 2
    refine ⟨(A.run O).1, by rw [Alg.trace_bind]; simp [Alg.trace], ?_⟩
    exact h.resolve_left fun x => hx x.1
  · simpa using dens_le_card (p := fun w : (Wd b) => w = 0) {0} (by simp)

set_option exponentiation.threshold 300 in
/-- Lemma 10 at the sizes of Section 9: K = 2^18, p = 2^20, t = Kp, δ = 1/72, answers of 256 bits,
and q about 2^124 -/
theorem value_gap_at_size {b K t M n : ℕ} [NeZero K] [NeZero M] (t1 : 1 ≤ t) {F : Type} [Field F] [Fintype F]
    (e : F ≃ (Fin (M * t) → Wd b)) (ι : Fin (2 ^ n) ↪ F) (hb : b = 256) (hK : K = 2 ^ 18)
    (ht : t = K * 2 ^ 20) (hM : M = 72 ^ 2 * (2 ^ 20 + 1)) (hn : n = 2 ^ 34) :
    let P := ((sample b K t t1 fun xs => ∀ i, xs i = true).frm trueLaw (unif Unit) (unif Unit) (unif Unit) {false}
      (Finset.singleton_nonempty _) M).cfg e ι
    7 / 8 ≤ P.val (2 * K * M) true ∧ P.val (2 * K * M) false < 1 / 8 := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 2 ^ 20 := ⟨_, rfl⟩
  have l : logb 2 (1 / (1 / 72)) ≤ 7 := by
    rw [logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
  have := (sample b K t t1 fun xs => ∀ i, xs i = true).value_gap trueLaw (unif Unit) (unif Unit) (unif Unit) {false}
    (Finset.singleton_nonempty _) M e ι (p := p)
    (δ := 1 / 72) (g := 0) (ε := 1 / 16) (by norm_num) (by norm_num) (by rw [hp, hM]; norm_num)
    (by omega) (by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos (by omega))
    ((add_le_add le_rfl l).trans (by rw [hp, hn]; norm_num)) (by
      refine le_of_eq (Finset.sum_eq_zero fun z _ => ?_)
      split_ifs with h
      · have : ∃ i, (z.2.1 i).1 = false := by
          by_contra hc
          exact h (.inl ⟨fun i => Bool.of_not_eq_false (not_exists.1 hc i), rfl⟩)
        obtain ⟨i, hi⟩ := this
        simp only [Law.prod, Law.pi]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [trueLaw, hi])]; simp
      · rfl) (by norm_num) fun xs j hj A hA =>
      (sample_sound b K t t1 _ xs (fun h => by simpa [h j] using hj) _ A hA).trans (by rw [ht, hK, hM, hb]; norm_num)
  intro P
  obtain ⟨a, c⟩ := this
  simp only [trueLaw, Fintype.sum_bool, if_true, one_mul, Bool.false_eq_true, if_false, zero_mul,
    add_zero] at a
  refine ⟨le_trans (by rw [hK]; norm_num) a, (c false (by simp)).trans_lt (by norm_num)⟩

/-- the field and the index set exist at these sizes -/
example {b K t M n : ℕ} (hb : b = 256) (hK : K = 2 ^ 18) (ht : t = K * 2 ^ 20)
    (hM : M = 72 ^ 2 * (2 ^ 20 + 1)) (hn : n = 2 ^ 34) :
    Nonempty (GaloisField 2 (M * t * b) ≃ (Fin (M * t) → Wd b)) ∧
      Nonempty (Fin (2 ^ n) ↪ GaloisField 2 (M * t * b)) :=
  strings_exist (by rw [ht, hK, hM, hb]; norm_num) (by rw [ht, hK, hM, hn, hb]; norm_num)

/-- the law of (x, f x) -/
noncomputable def graphLaw {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (f : A → B) : Law (A × B) :=
  ⟨fun z => if z.2 = f z.1 then μ.w z.1 else 0, fun z => by split_ifs; exacts [μ.nn _, le_rfl],
    by simp [Fintype.sum_prod_type, μ.one]⟩
theorem graphLaw_push {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (f : A → B) :
    Push μ (graphLaw μ f) fun x => (x, f x) := fun p => by
  unfold Law.pr graphLaw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (f x) (fun y _ h => by simp [h]) (by simp)]
  simp
set_option exponentiation.threshold 300 in
/-- Theorem D at the same sizes, for every f and every design with d = 2: q is about 2^239 -/
theorem design_gap_at_size {b K t M N n n' : ℕ} [NeZero K] [NeZero M] (t1 : 1 ≤ t) {F S Fq : Type} [Field F]
    [Fintype F] [Fintype S] [Fintype Fq] [AddCommGroup Fq] (e : F ≃ (Fin (M * t) → Wd b)) (ι : Fin (2 ^ n') ↪ F)
    (T : Dsg S K n 2) (f : (Fin n → Bool) → Fq) (Fl : Finset ((Fin n → Bool) × Fq)) (ne : Fl.Nonempty)
    (hF : ∀ x ∈ Fl, x.2 ≠ f x.1) (hb : b = 256) (hK : K = 2 ^ 18) (ht : t = K * 2 ^ 20)
    (hM : M = 72 ^ 2 * (2 ^ 20 + 1)) (hN : N = 72 * K * M * t) (hn : n' = 2 ^ 34) :
    let ξ := graphLaw (Law.pi fun _ => unif Bool) f
    let P := ((sample b K t t1 fun xs => ∑ i, (xs i).2 = ∑ i, f (xs i).1).frmD T f ξ (unif Unit) (unif Unit)
      (unif Unit) Fl ne M N).cfg e ι
    7 / 8 ≤ ∑ x, ξ.w x * P.val (8 * K ^ 2 * N * M) x ∧ ∀ x ∈ Fl, P.val (8 * K ^ 2 * N * M) x < 1 / 8 := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 2 ^ 20 := ⟨_, rfl⟩
  have l : logb 2 (1 / (1 / 72)) ≤ 7 := by
    rw [logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
  intro ξ
  have := (sample b K t t1 fun xs => ∑ i, (xs i).2 = ∑ i, f (xs i).1).design_frame_bound T f ξ (unif Unit)
    (unif Unit) (unif Unit) Fl ne M N e ι (p := p) (δ := 1 / 72) (g := 0) (ε := 1 / 16) (by norm_num)
    (by norm_num) (by rw [hp, hM]; norm_num) (by omega) (by omega) (by rw [hN]; push_cast; exact le_of_eq (by ring))
    (by rw [hN, ht, hK, hM]; norm_num) (by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos (by omega))
    ((add_le_add le_rfl l).trans (by rw [hp, hn]; norm_num)) (graphLaw_push _ f) hF
    (fun Y => le_of_eq (Finset.sum_eq_zero fun z _ => if_neg fun h => h (.inl ⟨rfl, rfl⟩)))
    (by norm_num) (S0 := 8 * K ^ 2 * N * M) (by norm_num) fun Y ys hy A hA =>
      (sample_sound b K t t1 _ _ hy _ A hA).trans (by rw [hN, ht, hK, hM, hb]; norm_num)
  intro P
  exact ⟨le_trans (by rw [hK]; norm_num) this.1, fun x hx => (this.2 x hx).trans_lt (by norm_num)⟩

/-- the design of Theorem D: slot i reads the graph of the i-th polynomial on n arguments -/
theorem dsg_poly {F : Type} [Field F] [Fintype F] {K n d : ℕ} (u : Fin n ↪ F) (q : Fin K ↪ (Fin (d+1) → F)) :
    ∃ T : Dsg (F × F) K n d, ∀ i a, T.pos i a = (u a, ev (q i) (u a)) := by
  obtain ⟨T, h⟩ := dsg_exists (d := d) (fun i => (⟨fun a => (u a, ev (q i) (u a)),
    fun _ _ e => u.injective (Prod.mk.inj e).1⟩ : Fin n ↪ F × F)) fun j k hk => by
      refine le_trans (Finset.card_le_card fun z hz => ?_)
        (design (Finset.univ.map u) (q.injective.ne hk.symm)).2
      simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨⟨a, rfl⟩, b, e⟩ := hz
      exact ⟨⟨_, ⟨a, rfl⟩, rfl⟩, _, ⟨b, rfl⟩, e⟩
  exact ⟨T, fun i a => by rw [h]; rfl⟩

/-- such a design with K = 2^18 and d = 2, over the field of 67 elements -/
example {K : ℕ} (hK : K = 2 ^ 18) : Nonempty (Dsg (ZMod 67 × ZMod 67) K 64 2) := by
  haveI := Fact.mk (by norm_num : Nat.Prime 67)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 64) (β := ZMod 67) (by simp)
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := Fin K) (β := Fin (2+1) → ZMod 67) (by simp [hK])
  exact ⟨(dsg_poly u q).choose⟩

def Two := Bool
instance : Fintype Two := inferInstanceAs (Fintype Bool)
/-- two parts; part j sends the answer at point j, and V checks the last one -/
noncomputable def chain2 (b : ℕ) : Script Two (Wd b) (Wd b) (Wd b) Unit Unit Unit ((Fin 2 → Unit) × (Fin 2 → Unit)) where
  K := 2
  z0 := 0
  part j _ _ := .ask (decide (j = 1))
  glue _ _ mu _ := .ret mu
  ver z _ := (Loc.ask (D := Two) true).bind fun w => .ret (w = z)
  u _ _ := ()
  g _ _ := ()
instance (b) : NeZero (chain2 b).K := ⟨two_ne_zero⟩
abbrev Om2 := (Fin 2 → Unit) × (Fin 2 → Unit)
noncomputable def law2 : Law Om2 := (Law.pi fun _ => unif Unit).prod (Law.pi fun _ => unif Unit)
def decoy2 (x : Fin 2 → Fin 1 → Om2) (i : ℕ) : Fin 1 → Om2 := if h : i < 2 then x ⟨i, h⟩ else default
attribute [local irreducible] Law.pr Law.prod Law.unif Law.pi Law.iid in
/-- Lemma 11(a) with γ = 0, K = 2v and N = m, the choice made after Theorem E -/
theorem replay_at_choice (b : ℕ) :
    1 - (0 + (1 : ℕ) / (chain2 b).K + (1 : ℕ) / (exp 1 * (1 : ℕ))) ≤
    ((unif (Fin (chain2 b).K)).prod (((law2.prod law2).prod ((Law.pi fun _ : Fin 2 => law2.iid 1).prod (unif Unit))).prod
      (((RO Two (Wd b)).prod (RO Two (Wd b))).prod (RO Two (Wd b))))).pr fun x =>
      (chain2 b).accepts x.1 x.2.1.1.1 x.2.1.1.2 (decoy2 x.2.1.2.1) x.2.1.2.2 x.2.2.1.1 (id x.2.2.1.2) x.2.2.2 := by
  have hI : (chain2 b).Indep law2 := (chain2 b).indep_pi () () (fun _ _ => rfl) (fun _ _ => rfl) _ _
  have hd : ∀ j < (chain2 b).K, Push (Law.pi fun _ : Fin 2 => law2.iid 1) (law2.iid 1) (fun x => decoy2 x j) :=
    fun j hj => Script.fresh_decoys law2 2 default j hj
  have hg : ∀ a c O, ((chain2 b).ver (((chain2 b).whole a).run O) c).run O := fun _ _ _ => rfl
  refine (chain2 b).replay_indep (m := 1) (t := 2) (v := 1) law2 (unif Unit) _ decoy2 (RO Two (Wd b)) id
    one_pos hI hd (tw_unif _) (fun _ _ _ _ => (Finset.card_singleton _).le)
    (fun _ _ _ _ _ => Finset.card_le_univ _) (fun _ _ _ => (Finset.card_union_le _ _).trans (by rfl)) ?_
  rw [pr_congr _ (q := fun _ => False) fun x => by simp [hg]]
  unfold Law.pr; simp

/-- at these sizes the frame has the costs that Theorem C(b) asks for, and the gap holds with this field -/
theorem value_gap_closed : ∃ (b K t M n : ℕ) (_ : NeZero K) (_ : NeZero M) (t1 : 1 ≤ t) (F : Type) (_ : Field F)
    (_ : Fintype F) (e : F ≃ (Fin (M * t) → Wd b)) (ι : Fin (2 ^ n) ↪ F) (Fr : Frm _ _ _ _ _ _ _ _ _ _ M t),
    Fr.Cost (2 * K * M) 1 ∧ b = 256 ∧ K = 2 ^ 18 ∧ t = K * 2 ^ 20 ∧ M = 72 ^ 2 * (2 ^ 20 + 1) ∧ n = 2 ^ 34 ∧
    Fr = (sample b K t t1 fun xs => ∀ i, xs i = true).frm trueLaw (unif Unit) (unif Unit) (unif Unit) {false}
      (Finset.singleton_nonempty _) M ∧
    7 / 8 ≤ (Fr.cfg e ι).val (2 * K * M) true ∧ (Fr.cfg e ι).val (2 * K * M) false < 1 / 8 := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 256 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ 18 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = K * 2 ^ 20 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 72 ^ 2 * (2 ^ 20 + 1) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ 34 := ⟨_, rfl⟩
  haveI : NeZero K := ⟨by omega⟩
  haveI : NeZero M := ⟨by omega⟩
  have t1 : 1 ≤ t := by omega
  obtain ⟨⟨e⟩, ⟨ι⟩⟩ := strings_exist (N := M * t) (b := b) (n := n) (by rw [ht, hK, hM, hb]; norm_num)
    (by rw [ht, hK, hM, hn, hb]; norm_num)
  letI := Fintype.ofFinite (GaloisField 2 (M * t * b))
  exact ⟨b, K, t, M, n, inferInstance, inferInstance, t1, _, _, _, e, ι, _, Mrg.cost .., hb, hK, ht, hM, hn, rfl,
    value_gap_at_size t1 e ι hb hK ht hM hn⟩
#print axioms value_gap_at_size
#print axioms value_gap_closed
#print axioms design_gap_at_size
#print axioms dsg_poly
#print axioms replay_at_choice
end IncrementalProofs
