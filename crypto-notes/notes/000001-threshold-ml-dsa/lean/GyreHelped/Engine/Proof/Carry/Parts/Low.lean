import GyreHelped.Engine.Proof.Deal.Maps
import GyreHelped.Statement.Layer
/-! # Functions of low degree, read through the helpers' points

A function from `ℤ/q` to a module is *of degree at most `d`* (`Low d f`) if it is `∑ₖ xᵏ cₖ` over `k ≤ d`. The values of a
polynomial are such a function, and so are vectors of them, their images under linear maps, their sums and differences, and
products of two of them in a ring, with the degrees added. A function of degree below the count of helpers `J` is read at any
point by the Lagrange weights of `J` on its values at their points (`Low.sum_weight`). -/
noncomputable section
namespace GyreHelped.Engine.Parts
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {V W : Type} [AddCommGroup V] [Module Fq V] [AddCommGroup W] [Module Fq W] {d e : ℕ}

/-- The function `f` is a polynomial function of degree at most `d`. -/
def Low (d : ℕ) (f : Fq → V) : Prop := ∃ c : ℕ → V, ∀ x, f x = ∑ k ∈ range (d + 1), x ^ k • c k

theorem Low.eval {P : Fq[X]} (h : P.natDegree ≤ d) : Low d fun x => P.eval x :=
  ⟨P.coeff, fun x => by
    dsimp only
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le h)]
    exact sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]⟩
theorem Low.zero : Low d fun _ : Fq => (0 : V) := ⟨0, fun x => by simp⟩
theorem Low.monomial {k : ℕ} (hk : k ≤ d) (w : V) : Low d fun x => x ^ k • w :=
  ⟨fun m => if m = k then w else 0, fun x => by
    rw [sum_eq_single k (fun m _ hm => by simp [hm]) fun h => absurd (mem_range.2 (by omega)) h]
    simp⟩
theorem Low.add {f g : Fq → V} (hf : Low d f) (hg : Low d g) : Low d fun x => f x + g x := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  exact ⟨c + c', fun x => by simp only [hc, hc', Pi.add_apply, smul_add, sum_add_distrib]⟩
theorem Low.sub {f g : Fq → V} (hf : Low d f) (hg : Low d g) : Low d fun x => f x - g x := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  exact ⟨c - c', fun x => by simp only [hc, hc', Pi.sub_apply, smul_sub, sum_sub_distrib]⟩
theorem Low.sum {ι : Type} (s : Finset ι) {f : ι → Fq → V} (h : ∀ i ∈ s, Low d (f i)) : Low d fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using Low.zero
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
theorem Low.mono {f : Fq → V} (hf : Low d f) (h : d ≤ e) : Low e f := by
  obtain ⟨c, hc⟩ := hf
  rw [funext hc]
  exact Low.sum _ fun k hk => Low.monomial (by have := mem_range.1 hk; omega) _
theorem Low.map {f : Fq → V} (hf : Low d f) (φ : V →ₗ[Fq] W) : Low d fun x => φ (f x) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun k => φ (c k), fun x => by simp only [hc, map_sum, map_smul]⟩
theorem Low.pi {ι : Type} {f : ι → Fq → V} (h : ∀ i, Low d (f i)) : Low d fun x i => f i x := by
  choose c hc using h
  exact ⟨fun k i => c i k, fun x => funext fun i => by simp only [hc, Finset.sum_apply, Pi.smul_apply]⟩
theorem Low.prod {f : Fq → V} {g : Fq → W} (hf : Low d f) (hg : Low d g) : Low d fun x => (f x, g x) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  exact ⟨fun k => (c k, c' k), fun x => Prod.ext (by simp only [hc, Prod.fst_sum, Prod.smul_fst])
    (by simp only [hc', Prod.snd_sum, Prod.smul_snd])⟩
theorem Low.mul {F : Type} [CommRing F] [Algebra Fq F] {f g : Fq → F} (hf : Low d f) (hg : Low e g) :
    Low (d + e) fun x => f x * g x := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  have : (fun x => f x * g x) = fun x => ∑ k ∈ range (d + 1), ∑ l ∈ range (e + 1), x ^ (k + l) • (c k * c' l) := by
    funext x
    rw [hc, hc', sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, pow_add]
  rw [this]
  exact Low.sum _ fun k hk => Low.sum _ fun l hl => Low.monomial (by have := mem_range.1 hk; have := mem_range.1 hl; omega) _

/-- A function of degree below the count of the helpers `J` is read at any point by their weights. -/
theorem Low.sum_weight {M : ℕ} (hM : M ≤ q) {J : Finset (Fin M)} {f : Fq → V} (hf : Low d f) (hd : d < #J) (pt : Fq) :
    ∑ b ∈ J, helperWeight J b pt • f (helperPt b) = f pt := by
  obtain ⟨c, hc⟩ := hf
  simp only [hc, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_smul, sum_helperWeight_of_fit hM (P := X ^ k) ?_ (fun j _ => by simp) pt, eval_pow, eval_X]
  rw [degree_X_pow]
  have := mem_range.1 hk
  exact_mod_cast (by omega : k < #J)

/-! ## The packings of a share -/

/-- The packing of digits, as a linear map. -/
def packEL : Vec 6 Fq →ₗ[Fq] (Fin 308 → Fq) where
  toFun := Layer.packE
  map_add' a b := funext fun j => by
    simp only [Layer.packE, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> ring
  map_smul' t a := funext fun j => by
    simp only [Layer.packE, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ => by split_ifs <;> ring
/-- The packing of the mask, as a linear map. -/
def packMaskL : Vec 5 Fq →ₗ[Fq] (Fin 640 → Fq) where
  toFun := Layer.packMask
  map_add' a b := funext fun j => by simp only [Layer.packMask, Pi.add_apply]; ring
  map_smul' t a := funext fun j => by simp only [Layer.packMask, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- What a sender hands off for the signers `S`, from its values `ξ`, `x`, `E` and `m` and the holders' keys `K`. -/
def shareOfVals (L : Layer.LockField) {N : ℕ} (S : Finset (Fin N)) (xi : Vec 5 Fq) (x e : Vec 6 Fq) (m : Vec 5 Fq)
    (K : Fin N → Fin L.ℓ → L.F) : Layer.Share L N :=
  (xi, x, Layer.packE e, Layer.packMask m, fun i => if i ∈ S then Layer.dot L (K i) (L.pack (Layer.packE e, xi, x)) else 0)

/-- With values of degree `d₁` (the mask of degree `d`) and the signers' keys of degree `d₂`, what is handed off has degree `d` if
`d₁ + d₂ ≤ d`. -/
theorem low_share (L : Layer.LockField) {N : ℕ} (S : Finset (Fin N)) {xi : Fq → Vec 5 Fq} {x e : Fq → Vec 6 Fq}
    {m : Fq → Vec 5 Fq} {K : Fq → Fin N → Fin L.ℓ → L.F} {d₁ d₂ : ℕ} (h1 : Low d₁ xi) (h2 : Low d₁ x) (h3 : Low d₁ e)
    (h4 : Low d m) (h5 : ∀ i ∈ S, ∀ a, Low d₂ fun y => K y i a) (hd : d₂ + d₁ ≤ d) :
    Low d fun y => shareOfVals L S (xi y) (x y) (e y) (m y) (K y) := by
  have hp : Low d₁ fun y => L.pack (Layer.packE (e y), xi y, x y) := ((h3.map packEL).prod (h1.prod h2)).map L.pack
  refine (h1.mono (by omega)).prod ((h2.mono (by omega)).prod (((h3.map packEL).mono (by omega)).prod
    ((h4.map packMaskL).prod (Low.pi fun i => ?_))))
  by_cases hi : i ∈ S
  · simp only [if_pos hi, Layer.dot]
    exact Low.sum _ fun a _ => ((h5 i hi a).mul (hp.map (LinearMap.proj a))).mono hd
  · simp only [if_neg hi]
    exact Low.zero
end GyreHelped.Engine.Parts
