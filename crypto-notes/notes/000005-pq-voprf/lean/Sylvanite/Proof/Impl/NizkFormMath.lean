import Sylvanite.Proof.Impl.NizkWf
import Sylvanite.Proof.Impl.NizkKAcc
import Sylvanite.Spec.Lemmas.Math.Nizk.KeyFlat
import Sylvanite.Proof.Math.Projection.Front
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Nizk.KeyFlat
/-! The form, the target and the projections of tail A as sums over flat vectors. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ}

theorem gatherF_add (gs : List nizk_proj.Seg) (a b : ℕ → ZMod q) (j : ℕ) :
    gatherF gs a j + gatherF gs b j = gatherF gs (fun i => a i + b i) j := by
  induction gs generalizing j with
  | nil => simp [gatherF]
  | cons g gs ih => simp only [gatherF]; split_ifs; · ring
                    · exact ih _

theorem gatherF_congr {gs : List nizk_proj.Seg} {n : ℕ} (h : ∀ g ∈ gs, g.off.val + g.len.val ≤ n)
    {a b : ℕ → ZMod q} (hab : ∀ i < n, a i = b i) (j : ℕ) : gatherF gs a j = gatherF gs b j := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih =>
    simp only [gatherF]; split_ifs with hj
    · rw [hab _ (by have := h g (by simp); omega)]
    · exact ih (fun g hg => h g (by simp [hg])) _

theorem ext0_val {β : Type} [Zero β] {n : ℕ} (f : Fin n → β) (i : Fin n) : ext0 f i = f i := by simp [ext0]

theorem ext0_lt {β : Type} [Zero β] {n i : ℕ} (f : Fin n → β) (h : i < n) : ext0 f i = f ⟨i, h⟩ := by simp [ext0, h]

variable [Fact q.Prime]

theorem sum_glue (a b : ℕ) (G f g : ℕ → ZMod q) :
    ∑ i ∈ range (a + b), G i * glue a f g i = ∑ i ∈ range a, G i * f i + ∑ j ∈ range b, G (a + j) * g j := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [glue, mem_range.1 hi]
  · exact sum_congr rfl fun i _ => by simp [glue]

theorem unroll_single {m k : ℕ} (i : Fin m) (c : Fin k) (n : ℕ) :
    unroll m k (Pi.single i (Pi.single c 1) : Fin m → Fin k → ZMod q) n = if n = i * k + c then 1 else 0 := by
  by_cases hn : n < m * k
  · obtain ⟨i', c', rfl⟩ := exists_row hn
    rw [unroll_row]
    have key : (i' * k + c' : ℕ) = i * k + c ↔ i' = i ∧ c' = c := by
      constructor
      · intro h
        have := (finProdFinEquiv (m := m) (n := k)).injective (a₁ := (i', c')) (a₂ := (i, c))
          (Fin.ext (by simp only [finProdFinEquiv_apply_val]; rw [mul_comm k, mul_comm k]; omega))
        simpa using this
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [key]
    by_cases h1 : i' = i <;> by_cases h2 : c' = c <;> simp [h1, h2]
  · have : (i * k + c : ℕ) < m * k := by
      have := i.2; have := c.2
      calc (i * k + c : ℕ) < (i + 1) * k := by rw [add_mul]; omega
        _ ≤ m * k := Nat.mul_le_mul_right _ (by omega)
    rw [if_neg (by omega)]
    have hk : 0 < k := c.pos
    exact dif_neg fun h => hn ((Nat.div_lt_iff_lt_mul hk).1 h.1)

theorem cell_eq {m k : ℕ} (a : Fin m × Fin k) (i : Fin m) (c : Fin k) :
    a = (i, c) ↔ a.1.val * k + a.2.val = i * k + c := by
  constructor
  · rintro rfl; rfl
  · intro h
    exact (finProdFinEquiv (m := m) (n := k)).injective
      (Fin.ext (by simp only [finProdFinEquiv_apply_val]; rw [mul_comm k, mul_comm k]; omega))

variable {e : ℕ} [NeZero e] {β : ZMod q}

theorem kco_mul_alg (x : Kx e β) (a : ZMod q) (c : ℕ) : kco (x * algebraMap _ _ a) c = kco x c * a := by
  rw [mul_comm, ← Algebra.smul_def, kco_smul, mul_comm]

theorem kco_equivFun (v : Fin e → ZMod q) (c : Fin e) : kco ((Kx.basis e β).equivFun.symm v) c = v c := by
  simp only [kco, c.2, dif_pos]
  exact congrFun ((Kx.basis e β).equivFun.apply_symm_apply v) c

variable {z : zq.Zq} {B : ℕ} {p : nizk_a.ParamsA}
variable {St : Type} {s : St} {p₀ : Nizk.Proj q St p.m.val p.k.val p.p1.rows.val p.p1.cols.val}
  {p₁ : Nizk.Proj q St p.m.val p.k.val p.p2.rows.val p.p2.cols.val}
  {t : ntt.Ntt} {key : Slice (alloc.vec.Vec VecU)} {st : nizk_a.Stmt} {M : ℕ → ℕ → ZMod q} {ct : ℕ → ZMod q}

/-- `G` is `γᵀ R` for a vector `γ` over `ZMod q`, pulled back through the segments. -/
def Pulled (p : nizk_a.ParamsA) (G : ℕ → ZMod q) (x : Raw B) (γ : ℕ → ZMod q) : Prop :=
  ∀ s : ℕ → ZMod q, ∑ i ∈ range (p.nw.val + p.ne.val), G i * s i =
    ∑ r ∈ range p.p1.rows.val, γ r *
      ∑ j ∈ range p.p1.cols.val, x.bin q p.p1.cols.val 0 r j * gatherF p.p1.segs.val s j +
    ∑ r ∈ range p.p2.rows.val, γ (p.p1.rows.val + r) *
      ∑ j ∈ range p.p2.cols.val, x.bin q p.p2.cols.val 1 r j * gatherF p.p2.segs.val s j

theorem sum_front (γ : ℕ → ZMod q) (f : Fin p.p1.rows.val → ZMod q) (g : Fin p.p2.rows.val → ZMod q) :
    ∑ r : Fin (p.p1.rows.val + p.p2.rows.val), γ r * Fin.addCases (motive := fun _ => ZMod q) f g r =
      ∑ r : Fin p.p1.rows.val, γ r * f r + ∑ r : Fin p.p2.rows.val, γ (p.p1.rows.val + r) * g r := by
  rw [Fin.sum_univ_add]; simp

theorem form_plane (hs : StmtRep z t p key st s p₀ p₁ M ct) {x : Raw B} {G γ} (hG : Pulled p G x γ)
    (i : Fin p.m.val) (c : Fin p.k.val) :
    ∑ r : Fin (p.p1.rows.val + p.p2.rows.val), γ r * (Front.ofProj p₀ p₁).A s x r i c =
      glue p.nw.val (fun n => G n - ∑ j ∈ range p.ne.val, G (p.nw.val + j) * M j n)
        (glue (p.p1.rows.val + p.p2.rows.val) γ 0) (i * p.k.val + c) := by
  generalize hn : (i * p.k.val + c : ℕ) = n
  have hA : ∀ r, (Front.ofProj p₀ p₁).A s x r i c =
      Fin.addCases (motive := fun _ => ZMod q) (fun r => p₀.A 0 s x r i c) (fun r => p₁.A 1 s x r i c) r := by
    intro r; refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;> simp [Front.ofProj]
  have := hG (glue p.nw.val (unroll _ _ (Pi.single i (Pi.single c 1) : Fin p.m.val → Fin p.k.val → ZMod q))
    fun a => -∑ i' ∈ range p.nw.val, M a i' * unroll _ _ (Pi.single i (Pi.single c 1) : Fin p.m.val → Fin p.k.val → ZMod q) i')
  simp only [hA, sum_front, Nizk.Proj.A, hs.lin₀, hs.lin₁, mul_add, sum_add_distrib, cell_eq, hs.mask₀, hs.mask₁, hn]
  rw [← Fin.sum_univ_eq_sum_range (fun r => γ r * ∑ j ∈ range _, x.bin q _ 0 r j * gatherF _ _ j),
    ← Fin.sum_univ_eq_sum_range (fun r => γ (_ + r) * ∑ j ∈ range _, x.bin q _ 1 r j * gatherF _ _ j)] at this
  simp only [← Fin.sum_univ_eq_sum_range (fun j => x.bin q _ _ _ j * gatherF _ _ j)] at this
  rw [add_add_add_comm, ← this, sum_glue,
    Fin.sum_univ_eq_sum_range (fun r => γ r * if p.nw.val + r = n then 1 else 0),
    Fin.sum_univ_eq_sum_range (fun r => γ (p.p1.rows.val + r) * if p.nw.val + p.p1.rows.val + r = n then 1 else 0)]
  simp only [unroll_single, hn, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, glue]
  by_cases h1 : n < p.nw.val
  · rw [sum_eq_zero (s := range p.p1.rows.val) fun r _ => if_neg (by omega),
      sum_eq_zero (s := range p.p2.rows.val) fun r _ => if_neg (by omega)]
    simp [h1, sub_eq_add_neg]
  · simp only [h1, if_false, neg_zero, mul_zero, sum_const_zero, zero_add]
    by_cases h2 : n - p.nw.val < p.p1.rows.val
    · rw [sum_eq_single (n - p.nw.val) (fun r _ hr => if_neg (by omega)) (fun h => absurd (mem_range.2 h2) h),
        sum_eq_zero (s := range p.p2.rows.val) fun r _ => if_neg (by omega), if_pos (by omega), if_pos (by omega),
        add_zero]
    · rw [sum_eq_zero (s := range p.p1.rows.val) fun r hr => if_neg (by have := mem_range.1 hr; omega), zero_add]
      by_cases h3 : n - p.nw.val < p.p1.rows.val + p.p2.rows.val
      · rw [sum_eq_single (n - p.nw.val - p.p1.rows.val) (fun r _ hr => if_neg (by omega))
          (fun h => absurd (mem_range.2 (by omega)) h), if_pos (by omega), if_pos h3]
        congr 1; omega
      · rw [sum_eq_zero fun r hr => if_neg (by have := mem_range.1 hr; omega), if_neg h3]; rfl

theorem target_plane (hs : StmtRep z t p key st s p₀ p₁ M ct) {x : Raw B} {G γ} (hG : Pulled p G x γ) :
    ∑ r : Fin (p.p1.rows.val + p.p2.rows.val), γ r * (Front.ofProj p₀ p₁).b s x r =
      ∑ j ∈ range p.ne.val, G (p.nw.val + j) * ct j := by
  have := hG (glue p.nw.val 0 ct)
  rw [sum_glue] at this
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add] at this
  rw [this]
  simp only [Front.ofProj, sum_front, Nizk.Proj.b, hs.off₀, hs.off₁]
  rw [← Fin.sum_univ_eq_sum_range (fun r => γ r * ∑ j ∈ range _, x.bin q _ 0 r j * gatherF _ _ j),
    ← Fin.sum_univ_eq_sum_range (fun r => γ (_ + r) * ∑ j ∈ range _, x.bin q _ 1 r j * gatherF _ _ j)]
  simp only [← Fin.sum_univ_eq_sum_range (fun j => x.bin q _ _ _ j * gatherF _ _ j)]

/-- The projections of the honest table. -/
theorem proj_honest (hp : ParamsA.WF q p B) (hs : StmtRep z t p key st s p₀ p₁ M ct) (x : Raw B) {fw fe fy : ℕ → ZMod q}
    (he : ∀ a < p.ne.val, fe a = ct a - ∑ i ∈ range p.nw.val, M a i * fw i) :
    (Front.ofProj p₀ p₁).proj s x (tableOf _ _ (glue p.nw.val fw (glue (p.p1.rows.val + p.p2.rows.val) fy 0))) =
      Fin.addCases (motive := fun _ => ZMod q)
        (fun r => ∑ j ∈ range p.p1.cols.val, x.bin q p.p1.cols.val 0 r j *
          gatherF p.p1.segs.val (glue p.nw.val fw fe) j + fy r)
        (fun r => ∑ j ∈ range p.p2.cols.val, x.bin q p.p2.cols.val 1 r j *
          gatherF p.p2.segs.val (glue p.nw.val fw fe) j + fy (p.p1.rows.val + r)) := by
  have hf := hp.fits
  generalize hF : glue p.nw.val fw (glue (p.p1.rows.val + p.p2.rows.val) fy 0) = F
  have hw : ∀ i < p.nw.val, unroll p.m.val p.k.val (tableOf _ _ F) i = fw i := fun i hi => by
    rw [unroll_tableOf _ (by omega), ← hF]; simp [glue, hi]
  have key : ∀ i < p.nw.val + p.ne.val, glue p.nw.val (unroll p.m.val p.k.val (tableOf _ _ F))
      (fun a => -∑ i ∈ range p.nw.val, M a i * unroll p.m.val p.k.val (tableOf _ _ F) i) i + glue p.nw.val 0 ct i =
      glue p.nw.val fw fe i := fun i hi => by
    simp only [glue]; split_ifs with h
    · simp [hw i h]
    · rw [he _ (by omega), sum_congr rfl fun j hj => by rw [hw j (mem_range.1 hj)]]; ring
  rw [Front.ofProj_proj]
  funext r
  refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;> simp only [Fin.addCases_left, Fin.addCases_right]
  · simp only [Nizk.Proj.s, Pi.add_apply, hs.lin₀, hs.off₀, gatherF_add, tableOf, hs.mask₀,
      gatherF_congr (fun g hg => (hp.s1.inside g hg).1) key]
    rw [Fin.sum_univ_eq_sum_range (fun j => x.bin q _ 0 r j * gatherF _ _ j), ← hF]
    have := r.2
    simp [glue, show r.val < p.p1.rows.val + p.p2.rows.val by omega]
  · simp only [Nizk.Proj.s, Pi.add_apply, hs.lin₁, hs.off₁, gatherF_add, tableOf, hs.mask₁,
      gatherF_congr (fun g hg => (hp.s2.inside g hg).1) key]
    rw [Fin.sum_univ_eq_sum_range (fun j => x.bin q _ 1 r j * gatherF _ _ j), ← hF]
    simp [glue, add_assoc]

end Sylvanite.Impl
