import LowDegreePcd.LocatorProperty
/-! Located runs, opened cells, and the charging lemmas of the compiler with cells. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
variable {F Φ Y W Pt Dig : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
  [Fintype Y]
def Locator.e (Lc : Locator F Φ W Pt) (w : W) : Φ := Lc.ev (Lc.cube w)

lemma Free.not_mem {e : W → Φ} {V U : Submodule F Φ} {w} (h : Free e V w) (A : Set W) (hA : w ∉ A)
    (hU : U ≤ V ⊔ Submodule.span F (e '' A)) : e w ∉ U := fun m =>
  h (SetLike.le_def.1 (sup_le_sup_left (Submodule.span_mono
    (Set.image_mono fun x hx (c : x = w) => hA (c ▸ hx))) _) (hU m))
lemma Free.indep {e : W → Φ} {V : Submodule F Φ} {ι} [Fintype ι] (b : ι → W) (hb : Function.Injective b)
    (h : ∀ i, Free e V (b i)) (A : Set W) (hA : ∀ i, b i ∉ A) :
    IndepMod (V ⊔ Submodule.span F (e '' A)) (fun i => e (b i)) := by
  intro c hc
  funext k
  by_contra ne
  apply h k
  refine (Submodule.smul_mem_iff _ ne).1 ?_
  rw [← add_sum_erase univ _ (mem_univ k)] at hc
  have a := sup_le_sup_left (Submodule.span_mono (R := F) (Set.image_mono (f := e)
    (t := {x | x ≠ b k}) fun x hx (c : x = b k) => hA k (c ▸ hx))) V hc
  have s : ∑ i ∈ univ.erase k, c i • e (b i) ∈ V ⊔ Submodule.span F (e '' {x | x ≠ b k}) :=
    sum_mem fun i hi => Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span
      ⟨b i, fun c => ne_of_mem_erase hi (hb c), rfl⟩))
  simpa using sub_mem a s

/-- **Lemma 1(b).** The values at cube points b i outside R(Q) and R'(J) are jointly uniform, given that f agrees
with g on Q, on J and at all other cube points. -/
theorem Locator.uniform [Fintype (Φ →ₗ[F] Y)] (Lc : Locator F Φ W Pt) (Q J : Finset Pt) {ι} [Fintype ι] (b : ι → W)
    (hb : Function.Injective b) (h : ∀ i, b i ∉ Lc.R Q ∧ b i ∉ Lc.R' J) (g : Φ →ₗ[F] Y) (y : ι → Y) :
    let U := spanPts F Lc.ev Q ⊔ spanPts F Lc.ev J ⊔ Submodule.span F (Lc.e '' (Set.range b)ᶜ)
    P (fun f => Agree U g f ∧ (fun i => f (Lc.e (b i))) = y) = P (Agree U g) / Fintype.card (ι → Y) := by
  intro U
  convert joint_uniform (Agree U g) (fun _ => U) (fun _ i => Lc.e (b i))
    (fun _ _ a c => ⟨fun u m => (a u m).trans (c u m), rfl, rfl⟩)
    (fun _ _ => Free.indep b hb (fun i => Lc.free Q J _ (h i).1 (h i).2) (Set.range b)ᶜ fun i c => c ⟨i, rfl⟩) y

/-- a run whose steps ask points; a Program is at one cube point -/
structure LRun (Y : Type*) [AddCommGroup Y] [Module F Y] [Fintype Y] (Lc : Locator F Φ W Pt)
    extends PRun F Φ Y where
  Q : ℕ → (Φ →ₗ[F] Y) → Finset Pt
  S_eq : ∀ j f, S j f = spanPts F Lc.ev (Q j f)
  Q0 : ∀ f, Q 0 f = ∅
  Q_mono : ∀ j f, Q j f ⊆ Q (j+1) f
  Q_meas : ∀ j f g, Agree (S j f) f g → Q (j+1) g = Q (j+1) f
  Q_card : ∀ f, (Q n f).card ≤ T
  pt : ℕ → (Φ →ₗ[F] Y) → W
  pt_meas : ∀ j f g, Agree (S j f) f g → pt j g = pt j f
  pt_eq : ∀ j f, (prog j f).isSome → toPRun.pφ j f = Lc.e (pt j f) ∧ Q (j+1) f = insert (Lc.cube (pt j f)) (Q j f)

variable [Fintype (Φ →ₗ[F] Y)]
lemma PRun.M_wt (R : PRun F Φ Y) (j A) :
    R.M j A = ∑ c ∈ univ.image (R.wt j), c * P (fun f => A f ∧ R.wt j f = c) := by
  simp only [P_eq_sum, PRun.M_eq, ← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  rw [sum_eq_single (R.wt j f)]
  · simp
  · intro r _ h; simp [h.symm]
  · intro h; exact absurd (mem_image_of_mem _ (mem_univ f)) h
theorem PRun.masterV (R : PRun F Φ Y) (j) {ι : Type*} [Fintype ι] [DecidableEq ι] (G : (Φ →ₗ[F] Y) → Prop)
    (U : (Φ →ₗ[F] Y) → Submodule F Φ) (φ : ι → Φ) (Bad : (Φ →ₗ[F] Y) → (ι → Y) → Prop) (ε : ℝ)
    (meas : ∀ f g, G f → Agree (U f) f g → G g ∧ U g = U f ∧ ∀ y, Bad f y → Bad g y)
    (le : ∀ f, G f → R.S j f ≤ U f) (ind : ∀ f, G f → IndepMod (U f) φ) (den : ∀ f, G f → P (Bad f) ≤ ε) :
    R.M j (fun f => G f ∧ Bad f (fun i => f (φ i))) ≤ ε * R.M j G := by
  rw [R.M_wt, R.M_wt j G, mul_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨f0, _, rfl⟩ := mem_image.1 hc
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans (P_mono fun f x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩)
    (master (fun f => G f ∧ R.wt j f = R.wt j f0) U (fun _ => φ) Bad ε (fun f g a b =>
      ⟨⟨(meas f g a.1 b).1, by rw [R.wt_meas j f g (b.mono (le f a.1)), a.2]⟩, (meas f g a.1 b).2.1, rfl,
        (meas f g a.1 b).2.2⟩) (fun f a => ind f a.1) fun f a => den f a.1)) (R.wt_nonneg j f0)
theorem PRun.masterPU (R : PRun F Φ Y) (j) (G : (Φ →ₗ[F] Y) → Prop) (U : (Φ →ₗ[F] Y) → Submodule F Φ)
    (Bad : (Φ →ₗ[F] Y) → Y → Prop) (ε : ℝ)
    (meas : ∀ f g, G f → Agree (U f) f g → G g ∧ U g = U f ∧ Bad g = Bad f) (le : ∀ f, G f → R.S j f ≤ U f)
    (fr : ∀ f, G f → (R.prog j f).isSome ∧ R.pφ j f ∉ U f)
    (den : ∀ f, G f → (mean fun y => R.pν j f y * if Bad f y then 1 else 0) ≤ ε) :
    R.M (j+1) (fun f => G f ∧ Bad f (f (R.pφ j f))) ≤ ε * R.M j G := by
  have := R.prog_step j G U (fun f g a b => ⟨(meas f g a b).1, (meas f g a b).2.1⟩) le fr
    (fun f y => if Bad f y then 1 else 0) (fun f g a b => by rw [(meas f g a b).2.2])
  unfold PRun.M
  rw [← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [mul_ite, mul_one, mul_zero] at this den
  rw [← sum_filter, filter_filter] at this
  refine le_trans (le_of_eq (by convert this)) (sum_le_sum fun f hf => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (den f (mem_filter.1 hf).2) (R.wt_nonneg j f)

namespace LRun
variable {Lc : Locator F Φ W Pt} (R : LRun Y Lc) (hd : W → W) (X : ℕ → (Φ →ₗ[F] Y) → W → Finset Pt)
def loc (j : ℕ) (f : Φ →ₗ[F] Y) : Finset W := Lc.R (R.Q j f)
/-- the cell with head a meets R(Q j) -/
def Open (j : ℕ) (f : Φ →ₗ[F] Y) (a : W) : Prop := ∃ x ∈ R.loc j f, hd x = a
def NewO (j : ℕ) (f : Φ →ₗ[F] Y) (a : W) : Prop := R.Open hd (j+1) f a ∧ ¬ R.Open hd j f a
/-- <Q*_j> -/
def Ss (j : ℕ) (f : Φ →ₗ[F] Y) : Submodule F Φ :=
  R.S j f ⊔ Submodule.span F (Lc.e '' {x | R.Open hd j f (hd x)})
def FrAt (i : ℕ) (f : Φ →ₗ[F] Y) : Prop :=
  (R.prog i f).isSome → R.pt i f ∉ R.loc i f ∧ ∀ j < i, ¬ (R.prog j f).isSome →
    ¬ R.Open hd (j+1) f (hd (R.pt i f)) ∧ ∀ a, R.NewO hd j f a → R.pt i f ∉ Lc.R' (X j f a)
def Fr (f : Φ →ₗ[F] Y) : Prop := ∀ i < R.n, R.FrAt hd X i f
def Progd (f : Φ →ₗ[F] Y) (x : W) : Prop := ∃ i < R.n, (R.prog i f).isSome ∧ R.pt i f = x
def ProgdBy (t : ℕ) (f : Φ →ₗ[F] Y) (x : W) : Prop := ∃ i < t, (R.prog i f).isSome ∧ R.pt i f = x
/-- the head of a cell is programmed first -/
def HeadFirst : Prop := ∀ i f, (R.prog i f).isSome → hd (R.pt i f) = R.pt i f ∨ hd (R.pt i f) ∈ R.loc i f

variable {R hd X}
lemma Q_meas0 {j f g} (b : Agree (R.S j f) f g) : R.Q j g = R.Q j f := by
  cases j with
  | zero => rw [R.Q0, R.Q0]
  | succ j => exact R.Q_meas j f g (b.mono (R.mono j f))
lemma Q_mono' (f) {i j} (h : i ≤ j) : R.Q i f ⊆ R.Q j f :=
  monotone_nat_of_le_succ (f := fun j => R.Q j f) (fun j => R.Q_mono j f) h
lemma loc_mono (f) {i j} (h : i ≤ j) : R.loc i f ⊆ R.loc j f := Lc.R_mono _ _ (Q_mono' f h)
lemma Open.mono {f i j a} (o : R.Open hd i f a) (h : i ≤ j) : R.Open hd j f a :=
  let ⟨x, a, b⟩ := o; ⟨x, loc_mono f h a, b⟩
lemma open_meas {j f g} (b : Agree (R.S j f) f g) :
    R.Open hd (j+1) g = R.Open hd (j+1) f ∧ R.Open hd j g = R.Open hd j f := by
  constructor <;> funext a <;> simp only [Open, loc, R.Q_meas j f g b, Q_meas0 b]
lemma NewO.meas {j f g a} (h : R.NewO hd j f a) (b : Agree (R.S j f) f g) : R.NewO hd j g a := by
  unfold NewO; rw [(open_meas b).1, (open_meas b).2]; exact h
lemma Ss_meas {j f g} (b : Agree (R.S j f) f g) : R.Ss hd j g = R.Ss hd j f ∧ R.Ss hd (j+1) g = R.Ss hd (j+1) f := by
  unfold Ss; rw [(open_meas b).1, (open_meas b).2, R.meas0 j f g b, R.meas j f g b]; exact ⟨rfl, rfl⟩
lemma Ss_mono (f) {i j} (h : i ≤ j) : R.Ss hd i f ≤ R.Ss hd j f :=
  sup_le_sup (R.mono' f h) (Submodule.span_mono (Set.image_mono fun _ o => Open.mono o h))
lemma mem_Ss {j f x} (o : R.Open hd j f (hd x)) : Lc.e x ∈ R.Ss hd j f :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨x, o, rfl⟩)
lemma not_open0 (f a) : ¬ R.Open hd 0 f a := by
  rintro ⟨x, m, _⟩
  have := Lc.R_card ∅ (by simp)
  unfold loc at m
  rw [R.Q0, card_eq_zero.1 (Nat.le_zero.1 this)] at m; simp at m
lemma R'_empty (w) : w ∉ Lc.R' ∅ := by
  have := Lc.R'_card ∅ (by simp)
  rw [card_eq_zero.1 (Nat.le_zero.1 this)]; simp
lemma free {j f w J} (a : w ∉ R.loc j f) (b : w ∉ Lc.R' J) : Free Lc.e (R.S j f ⊔ spanPts F Lc.ev J) w := by
  rw [R.S_eq]; exact Lc.free _ _ _ a b
lemma miss {j f w} (a : w ∉ R.loc j f) (A : Set W) (hA : w ∉ A) {U : Submodule F Φ}
    (hU : U ≤ R.S j f ⊔ Submodule.span F (Lc.e '' A)) : Lc.e w ∉ U :=
  (free a (R'_empty w)).not_mem A hA (hU.trans (sup_le_sup_right le_sup_left _))
lemma loc_of_mem {j f w} (m : Lc.e w ∈ R.S j f) : w ∈ R.loc j f := by
  by_contra c; exact miss c ∅ (by simp) le_sup_left m
lemma open_of_mem {j f w} (m : Lc.e w ∈ R.Ss hd j f) : R.Open hd j f (hd w) := by
  by_contra c
  exact miss (fun l => c ⟨w, l, rfl⟩) _ c le_rfl m
lemma loc_prog {j f} (s : (R.prog j f).isSome) : R.loc (j+1) f = insert (R.pt j f) (R.loc j f) := by
  unfold loc; rw [(R.pt_eq j f s).2, Lc.R_cube]
lemma new_prog (hf : R.HeadFirst hd) (ii : ∀ x, hd (hd x) = hd x) {j f a} (s : (R.prog j f).isSome)
    (nw : R.NewO hd j f a) : R.pt j f = a := by
  obtain ⟨⟨x, m, rfl⟩, n⟩ := nw
  rw [loc_prog s] at m
  rcases mem_insert.1 m with rfl | m
  · exact ((hf j f s).resolve_right fun l => n ⟨_, l, ii _⟩).symm
  · exact absurd ⟨x, m, rfl⟩ n
/-- the head of an opened cell is not programmed later -/
lemma Fr.safe {f} (h : R.Fr hd X f) (hf : R.HeadFirst hd) (ii : ∀ x, hd (hd x) = hd x) {j a}
    (o : R.Open hd j f a) {i} (ji : j ≤ i) (hi : i < R.n) (s : (R.prog i f).isSome) : R.pt i f ≠ a := by
  rintro rfl
  obtain ⟨k, hk, nw⟩ := first_time (A := fun j => R.Open hd j f (R.pt i f)) (not_open0 f _) o
  by_cases c : (R.prog k f).isSome
  · refine (h i hi s).1 (loc_mono f (show k + 1 ≤ i by omega) ?_)
    rw [loc_prog c, new_prog hf ii c nw]; exact mem_insert_self _ _
  · refine ((h i hi s).2 k (by omega) c).1 ?_
    obtain ⟨x, m, ex⟩ := nw.1
    exact ⟨x, m, by rw [← ex, ii]⟩

/-- insertion after a Query step: all opened cells and one J+ -/
lemma insQ {j} (hj : j < R.n) (a : W) (A : (Φ →ₗ[F] Y) → Prop) (U : (Φ →ₗ[F] Y) → Submodule F Φ)
    (meas : ∀ f g, A f → Agree (U f) f g → A g ∧ U g = U f) (B : (Φ →ₗ[F] Y) → Prop)
    (h : ∀ f, B f → A f ∧ R.Fr hd X f ∧ ¬ (R.prog j f).isSome ∧ R.NewO hd j f a ∧
      U f ≤ R.Ss hd (j+1) f ⊔ spanPts F Lc.ev (X j f a)) : R.M R.n B ≤ R.M j A := by
  refine le_trans (R.M_mono fun f b => ?_) (R.ins hj.le A U meas)
  obtain ⟨x, fr, np, nw, d⟩ := h f b
  refine ⟨x, fun i ji y s => ?_⟩
  rcases ji.eq_or_lt with rfl | ji
  · exact absurd s np
  obtain ⟨p1, p2⟩ := fr i y s
  rw [(R.pt_eq i f s).1]
  refine (free p1 ((p2 j ji np).2 a nw)).not_mem _ (p2 j ji np).1 (sup_le (le_sup_of_le_left le_sup_left)
    (d.trans (sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left (R.mono' f ji))) le_sup_right)
      (le_sup_of_le_left le_sup_right))))

variable {h : W → Y → Dig} {η : ℝ}
/-- E1, E2: an opened head w, not determined by the view and the opened heads A, hits a digest fixed by them -/
theorem headhit (hf : R.HeadFirst hd) (ii : ∀ x, hd (hd x) = hd x) (hη : ∀ x σ, P (fun y => h x y = σ) ≤ η)
    (hν : R.NuFresh Lc.e h η) {j} (hj : j < R.n) (w : W) (A : Set W) (G : (Φ →ₗ[F] Y) → Prop)
    (σ : (Φ →ₗ[F] Y) → Dig) (mG : ∀ f g, G f → Agree (R.S j f) f g → G g)
    (mσ : ∀ f g, Agree (Submodule.span F (Lc.e '' A)) f g → σ g = σ f)
    (hG : ∀ f, G f → Lc.e w ∉ R.S j f ⊔ Submodule.span F (Lc.e '' A) ∧ R.Open hd (j+1) f w ∧
      (∀ x ∈ A, R.Open hd (j+1) f x) ∧ ((R.prog j f).isSome → R.pt j f ∉ A)) :
    R.M R.n (fun f => R.Fr hd X f ∧ G f ∧ h w (f (Lc.e w)) = σ f) ≤ η * R.M R.n G := by
  let c : (Φ →ₗ[F] Y) → Prop := fun f => (R.prog j f).isSome ∧ R.pt j f = w
  have mc : ∀ f g, Agree (R.S j f) f g → (c g ↔ c f) := fun f g b => by
    simp only [c, R.prog_meas j f g b, R.pt_meas j f g b]
  have later : ∀ f, R.Fr hd X f → G f → ∀ i, j ≤ i → (i = j → ¬ c f) → i < R.n → (R.prog i f).isSome →
      R.pφ i f ∉ R.S i f ⊔ (R.S j f ⊔ Submodule.span F (Lc.e '' insert w A)) := by
    intro f fr g i ji ne hi s
    obtain ⟨_, g2, g3, g4⟩ := hG f g
    rw [(R.pt_eq i f s).1]
    refine miss (fr i hi s).1 (insert w A) ?_ (sup_le le_sup_left (sup_le_sup_right (R.mono' f ji) _))
    rcases ji.eq_or_lt with rfl | ji
    · rintro (m | m)
      · exact ne rfl ⟨s, m⟩
      · exact g4 s m
    · rintro (m | m)
      · exact fr.safe hf ii g2 ji hi s m
      · exact fr.safe hf ii (g3 _ m) ji hi s rfl
  have ms : ∀ (D : (Φ →ₗ[F] Y) → Prop), (∀ f g, D f → Agree (R.S j f) f g → D g) → ∀ f g,
      D f ∧ h w (f (Lc.e w)) = σ f → Agree (R.S j f ⊔ Submodule.span F (Lc.e '' insert w A)) f g →
      (D g ∧ h w (g (Lc.e w)) = σ g) ∧ R.S j g ⊔ Submodule.span F (Lc.e '' insert w A) =
        R.S j f ⊔ Submodule.span F (Lc.e '' insert w A) := by
    intro D hD f g x b
    have b0 := b.mono le_sup_left
    rw [R.meas0 j f g b0, ← b _ (Submodule.mem_sup_right (Submodule.subset_span ⟨w, Set.mem_insert _ _, rfl⟩)),
      mσ f g (b.mono (le_sup_of_le_right (Submodule.span_mono (Set.image_mono (Set.subset_insert _ _)))))]
    exact ⟨⟨hD f g x.1 b0, x.2⟩, rfl⟩
  have m1 : ∀ f g, G f ∧ c f → Agree (R.S j f) f g → G g ∧ c g := fun f g x b => ⟨mG f g x.1 b, (mc f g b).2 x.2⟩
  have m2 : ∀ f g, G f ∧ ¬ c f → Agree (R.S j f) f g → G g ∧ ¬ c g :=
    fun f g x b => ⟨mG f g x.1 b, fun y => x.2 ((mc f g b).1 y)⟩
  rw [R.mart hj.le G mG, R.M_split j G c, R.M_split _ _ c, mul_add]
  refine add_le_add ?_ ?_
  · refine le_trans (R.M_mono fun f x => ⟨⟨⟨x.1.2.1, x.2⟩, x.1.2.2⟩, fun i a b s =>
      later f x.1.1 x.1.2.1 i (by omega) (by omega) b s⟩) ((R.ins (j := j+1) hj _ _ (ms _ m1)).trans ?_)
    refine le_trans (R.M_mono fun f x => ⟨x.1, by rw [(R.pt_eq j f x.1.2.1).1, x.1.2.2]; exact x.2⟩)
      (R.masterPU j _ (fun f => R.S j f ⊔ Submodule.span F (Lc.e '' A)) (fun f y => h w y = σ f) η ?_
        (fun _ _ => le_sup_left) (fun f x => ⟨x.2.1, by rw [(R.pt_eq j f x.2.1).1, x.2.2]; exact (hG f x.1).1⟩)
        fun f x => by convert hν j f w (σ f) x.2.1 (by rw [(R.pt_eq j f x.2.1).1, x.2.2]))
    intro f g x b
    exact ⟨m1 f g x (b.mono le_sup_left), by simp only [R.meas0 j f g (b.mono le_sup_left)],
      by simp only [mσ f g (b.mono le_sup_right)]⟩
  · refine le_trans (R.M_mono fun f x => ⟨⟨⟨x.1.2.1, x.2⟩, x.1.2.2⟩, fun i a b s =>
      later f x.1.1 x.1.2.1 i a (fun _ => x.2) b s⟩) ((R.ins hj.le _ _ (ms _ m2)).trans ?_)
    refine R.masterM j _ (fun f => R.S j f ⊔ Submodule.span F (Lc.e '' A)) (fun _ => Lc.e w)
      (fun f y => h w y = σ f) η ?_ (fun _ _ => le_sup_left) (fun f x => (hG f x.1).1) fun f _ => hη _ _
    intro f g x b
    exact ⟨m2 f g x (b.mono le_sup_left), by simp only [R.meas0 j f g (b.mono le_sup_left)], rfl,
      by simp only [mσ f g (b.mono le_sup_right)]⟩

variable [Fintype W]
lemma loc_card (hB : R.T ≤ Lc.B) (f) {j} (hj : j ≤ R.n) : (R.loc j f).card ≤ R.T :=
  (card_le_card (loc_mono f hj)).trans ((Lc.R_card _ ((R.Q_card f).trans hB)).trans (R.Q_card f))
lemma open_card (hB : R.T ≤ Lc.B) (f) {j} (hj : j ≤ R.n) : (univ.filter (R.Open hd j f)).card ≤ R.T :=
  le_trans (card_le_card fun a ha => mem_image.2 (mem_filter.1 ha).2) (card_image_le.trans (loc_card hB f hj))
theorem charge_cells (hB : R.T ≤ Lc.B) (ε : ℝ) (hε : 0 ≤ ε) (E : ℕ → W → (Φ →ₗ[F] Y) → Prop)
    (h : ∀ j < R.n, ∀ a, R.M R.n (E j a) ≤ ε * R.M j (fun f => R.NewO hd j f a)) :
    R.M R.n (fun f => ∃ j < R.n, ∃ a, E j a f) ≤ ε * R.T := by
  refine le_trans (R.M_mono fun f ⟨j, hj, a, x⟩ => ⟨(⟨j, hj⟩, a), x⟩) (R.chargeM (ι := Fin R.n × W) R.n R.T ε hε
    (fun i f => R.NewO hd i.1 f i.2) (fun i => E i.1 i.2) (fun f => ?_) fun i => ?_)
  · refine le_trans ?_ (open_card (hd := hd) hB f le_rfl)
    apply card_le_card_of_injOn Prod.snd
    · intro q hq
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (of_filter (mem_coe.1 hq)).1.mono q.1.2⟩)
    · rintro ⟨j, a⟩ hq ⟨j', a'⟩ hq' (rfl : a = a')
      exact Prod.ext (Fin.ext (time_uniq (A := fun j => R.Open hd j f a) (fun _ _ l o => o.mono l)
        (mem_filter.1 (mem_coe.1 hq)).2 (mem_filter.1 (mem_coe.1 hq')).2)) rfl
  · rw [R.mart i.1.2.le (fun f => R.NewO hd i.1 f i.2) fun f g x b => x.meas b]; exact h _ i.1.2 _
end LRun

lemma asym_card (D : Finset W) (Q : Finset (W × W)) (hD : ∀ q ∈ Q, q.1 ∈ D ∧ q.2 ∈ D)
    (asym : ∀ q ∈ Q, q.swap ∉ Q) : Q.card ≤ D.card.choose 2 := by
  have h4 : 2 * Q.card ≤ D.card * D.card - D.card := by
    rw [← offDiag_card, two_mul]
    nth_rewrite 2 [← card_image_of_injective Q Prod.swap_injective]
    rw [← card_union_of_disjoint]
    · apply card_le_card
      have m : ∀ q ∈ Q, q ∈ D.offDiag ∧ q.swap ∈ D.offDiag := by
        intro q a
        have ne : q.1 ≠ q.2 := fun h => asym q a (by
          have : q.swap = q := Prod.ext h.symm h
          rwa [this])
        simp [mem_offDiag, hD q a, ne, ne.symm]
      intro q hq
      rcases mem_union.1 hq with h | h
      · exact (m q h).1
      · obtain ⟨q', h', rfl⟩ := mem_image.1 h; exact (m q' h').2
    · refine disjoint_left.2 fun q a b => ?_
      obtain ⟨q', h', rfl⟩ := mem_image.1 b
      exact asym q' h' a
  rw [Nat.choose_two_right, Nat.mul_sub_one]
  omega
end LowDegreeOracle
#print axioms LowDegreeOracle.LRun.headhit
#print axioms LowDegreeOracle.LRun.charge_cells
#print axioms LowDegreeOracle.Locator.uniform
