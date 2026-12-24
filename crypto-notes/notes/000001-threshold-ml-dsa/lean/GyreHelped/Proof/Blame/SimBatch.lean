import GyreHelped.Proof.Blame.SimStep
import GyreHelped.Proof.Blame.SimAff
/-! # Public blame, simulation: the step that makes a batch

The true run computes a new batch's public values from the honest signers' key masks and key tags; `hEngine`'s run draws
them uniformly, and `kappa1` then solves the masks and draws the tags among those that the public values fix. The two
give one law of the batch: a change of variables on uniform values. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open Layer (weight)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Coins
/-- Taking each part of a value from one of two uniform values keeps the uniform law, if the parts left over make up the
rest. -/
theorem mean_mix_pair {α : Type} [Fintype α] [Nonempty α] (m : α → α → α) (hm : ∀ a b, m (m a b) (m b a) = a)
    (G : α → ℝ≥0∞) : mean (unif α) (fun a => mean (unif α) fun b => G (m a b)) = mean (unif α) G := by
  let e : α × α ≃ α × α := ⟨fun p => (m p.1 p.2, m p.2 p.1), fun p => (m p.1 p.2, m p.2 p.1),
    fun p => Prod.ext (hm _ _) (hm _ _), fun p => Prod.ext (hm _ _) (hm _ _)⟩
  have e1 := mean_unif_equiv e fun p => G p.1
  rw [mean_unif_prod, mean_unif_prod] at e1
  simp only [mean_const] at e1
  exact e1

theorem mean_comm_in {α β γ : Type} (p : PMF α) (p' : PMF β) (p'' : PMF γ) (g : α → β → γ → ℝ≥0∞) :
    mean p (fun a => mean p' fun b => mean p'' fun c => g a b c) =
      mean p'' fun c => mean p fun a => mean p' fun b => g a b c := by
  rw [mean_congr _ fun a _ => mean_comm p' p'' (g a), mean_comm]

/-- The key tags of all signers. -/
abbrev KTags (N r : ℕ) := Fin N → Fin 256 → (Fin N → Tag r) × Tag r

/-- The key tags `t` with those of the signers of `U` replaced: on the checkers of `S` by `y`, and for the coordinator by
`w`. -/
def putTags (U S : Finset (Fin N)) (t : KTags N r) (y : Fin N → Fin 256 → Fin N → Tag r) (w : Fin N → Fin 256 → Tag r) :
    KTags N r := fun j => if j ∈ U then fun k => (fun i => if i ∈ S then y j k i else (t j k).1 i, w j k) else t j

/-- Uniform tags put over uniform tags are uniform. -/
theorem mean_putTags (U S : Finset (Fin N)) (G : KTags N r → ℝ≥0∞) :
    mean (unif (KTags N r)) (fun t => mean (unif (Fin N → Fin 256 → Fin N → Tag r)) fun y =>
      mean (unif (Fin N → Fin 256 → Tag r)) fun w => G (putTags U S t y w)) = mean (unif (KTags N r)) G := by
  let e : (Fin N → Fin 256 → Fin N → Tag r) × (Fin N → Fin 256 → Tag r) ≃ KTags N r :=
    ⟨fun p j k => (p.1 j k, p.2 j k), fun t => (fun j k => (t j k).1, fun j k => (t j k).2), fun _ => rfl, fun _ => rfl⟩
  have e1 : ∀ t : KTags N r, (mean (unif (Fin N → Fin 256 → Fin N → Tag r)) fun y =>
      mean (unif (Fin N → Fin 256 → Tag r)) fun w => G (putTags U S t y w)) =
      mean (unif (KTags N r)) fun u => G (putTags U S t (fun j k => (u j k).1) fun j k => (u j k).2) := fun t => by
    rw [← mean_unif_congr e, mean_unif_prod]; rfl
  simp only [e1]
  refine mean_mix_pair (fun t u => putTags U S t (fun j k => (u j k).1) fun j k => (u j k).2) (fun t u => ?_) G
  funext j
  by_cases hj : j ∈ U
  · funext k
    simp only [putTags, if_pos hj]
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases hi : i ∈ S <;> simp only [hi, if_true, if_false]
  · simp only [putTags, if_neg hj]

/-- Tags with a given sum, under a uniform correction of that sum on the checkers of `S`, are uniform on `S`. -/
theorem mean_affU_corr {U S : Finset (Fin N)} (hU : U.card < q) (hne : U.Nonempty) (a : Fin 256 → Fin N → Tag r)
    (s : (Fin N → Fin 256 → Tag r) → Fin 256 → Fin N → Tag r) (hs : ∀ g k, ∀ i ∈ S, s g k i = a k i - g i k)
    (Φ : (Fin N → Fin 256 → Fin N → Tag r) → ℝ≥0∞)
    (hΦ : ∀ y y', (∀ j ∈ U, ∀ k, ∀ i ∈ S, y j k i = y' j k i) → Φ y = Φ y') :
    mean (unif (Fin N → Fin 256 → Tag r)) (fun g => mean (affU U (s g)) Φ) =
      mean (unif (Fin N → Fin 256 → Fin N → Tag r)) Φ := by
  let e : (Fin N → Fin 256 → Tag r) ≃ (Fin 256 → Fin N → Tag r) :=
    ⟨fun g k i => a k i - g i k, fun u i k => a k i - u k i, fun g => by funext i k; simp, fun u => by funext k i; simp⟩
  have e1 : ∀ g, mean (affU U (s g)) Φ = mean (affU U (e g)) Φ := fun g => by
    rw [mean_affU, mean_affU]
    refine mean_congr _ fun x _ => hΦ _ _ fun j hj k i hi => ?_
    simp only [if_pos hj, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hs g k i hi]
    rfl
  simp only [e1]
  rw [mean_unif_congr e fun u => mean (affU U u) Φ, ← mean_unif_sum hU hne fun y _ => Φ y]
  exact mean_congr _ fun R _ => hΦ _ _ fun j hj k i _ => by rw [if_pos hj]

theorem putTags_congr {U S : Finset (Fin N)} (t : KTags N r) {y y' : Fin N → Fin 256 → Fin N → Tag r}
    (h : ∀ j ∈ U, ∀ k, ∀ i ∈ S, y j k i = y' j k i) (w : Fin N → Fin 256 → Tag r) :
    putTags U S t y w = putTags U S t y' w := by
  funext j
  by_cases hj : j ∈ U
  · funext k
    simp only [putTags, if_pos hj]
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases hi : i ∈ S
    · simp only [if_pos hi, h j hj k i hi]
    · simp only [if_neg hi]
  · simp only [putTags, if_neg hj]

/-- **The change of variables of a new batch.** Uniform loaded shares and corrections, with the masks of `U` solved from
the shares and the tags drawn among those that the corrections fix, give uniform masks and tags. -/
theorem mean_newCoins {U S : Finset (Fin N)} (hU : U.card < q) (hne : U.Nonempty) (sh : Fin N → Vec 5 Fq)
    (a : (Fin N → Vec 5 Fq) → KTags N r → (Fin N → Vec 5 Fq) → Fin 256 → Fin N → Tag r)
    (s : (Fin N → Vec 5 Fq) → KTags N r → (Fin N → Vec 5 Fq) → (Fin N → Fin 256 → Tag r) → Fin 256 → Fin N → Tag r)
    (hs : ∀ ρ t δ g k, ∀ i ∈ S, s ρ t δ g k i = a ρ t δ k i - g i k)
    (b : (Fin N → Vec 5 Fq) → KTags N r → (Fin N → Vec 5 Fq) → (Fin N → Fin 256 → Fin N → Tag r) → Fin N → Fin 256 → Tag r)
    (G : (Fin N → Vec 5 Fq) → KTags N r → ℝ≥0∞) :
    (mean (unif (Fin N → Vec 5 Fq)) fun ρ => mean (unif (KTags N r)) fun t => mean (unif (Fin N → Vec 5 Fq)) fun δ =>
      mean (unif (Fin N → Fin 256 → Tag r)) fun g => mean (unif (Fin N → Fin 256 → Tag r)) fun g₀ =>
        mean (affU U (s ρ t δ g)) fun y =>
          G (fun j => if j ∈ U then sh j - δ j else ρ j) (putTags U S t y (b ρ t δ y - g₀))) =
      mean (unif (Fin N → Vec 5 Fq)) fun ρ => mean (unif (KTags N r)) fun t => G ρ t := by
  have e1 : ∀ (ρ : Fin N → Vec 5 Fq) (t : KTags N r) (δ : Fin N → Vec 5 Fq),
      (mean (unif (Fin N → Fin 256 → Tag r)) fun g => mean (unif (Fin N → Fin 256 → Tag r)) fun g₀ =>
        mean (affU U (s ρ t δ g)) fun y =>
          G (fun j => if j ∈ U then sh j - δ j else ρ j) (putTags U S t y (b ρ t δ y - g₀))) =
      mean (unif (Fin N → Fin 256 → Fin N → Tag r)) fun y => mean (unif (Fin N → Fin 256 → Tag r)) fun w =>
        G (fun j => if j ∈ U then sh j - δ j else ρ j) (putTags U S t y w) := fun ρ t δ => by
    rw [← mean_affU_corr hU hne (a ρ t δ) (s ρ t δ) (hs ρ t δ) _ fun y y' h => by simp only [putTags_congr t h]]
    refine mean_congr _ fun g _ => ?_
    rw [mean_comm]
    refine mean_congr _ fun y _ => ?_
    exact mean_unif_equiv (Equiv.subLeft (b ρ t δ y)) fun w =>
      G (fun j => if j ∈ U then sh j - δ j else ρ j) (putTags U S t y w)
  simp only [e1]
  have e2 : ∀ ρ : Fin N → Vec 5 Fq, (mean (unif (KTags N r)) fun t => mean (unif (Fin N → Vec 5 Fq)) fun δ =>
      mean (unif (Fin N → Fin 256 → Fin N → Tag r)) fun y => mean (unif (Fin N → Fin 256 → Tag r)) fun w =>
        G (fun j => if j ∈ U then sh j - δ j else ρ j) (putTags U S t y w)) =
      mean (unif (Fin N → Vec 5 Fq)) fun δ => mean (unif (KTags N r)) fun t =>
        G (fun j => if j ∈ U then δ j else ρ j) t := fun ρ => by
    rw [mean_comm, ← mean_unif_equiv (Equiv.subLeft sh) fun δ => mean (unif (KTags N r)) fun t =>
      G (fun j => if j ∈ U then δ j else ρ j) t]
    exact mean_congr _ fun δ _ => mean_putTags U S _
  simp only [e2]
  exact mean_mix (fun j => j ∈ U) fun ρ => mean (unif (KTags N r)) fun t => G ρ t
end Coins


section NewBatch
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- The public values of a new batch as `hEngine` draws them, from uniform `δ`, `g` and `g₀`. -/
def hPub (S : Finset (Fin N)) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) (δ : Fin N → Vec 5 Fq)
    (g g₀ : Fin N → Fin 256 → Tag r) : BatchPub N r :=
  ⟨fun j => if j ∈ S \ Γ.C then δ j else (loadPub S sg co sh).delta j, fun i => if i ∈ S then g i else 0,
    fun j => if j ∈ S \ Γ.C then g₀ j else (loadPub S sg co sh).keyCorr0 j⟩

/-- The batch that `hEngine`'s run makes from the coins that it draws. -/
def newH (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r)
    (sg₀ : Fin N → SignerBatch N r) (co₀ : CoordBatch N r) (δ : Fin N → Vec 5 Fq) (g g₀ : Fin N → Fin 256 → Tag r) :
    Batch N r :=
  ⟨S, honest, fun j => if j ∈ Γ.C then sg j else sg₀ j, if honest then co₀ else co,
    hPub Γ sh S (fun j => if j ∈ Γ.C then sg j else sg₀ j) (if honest then co₀ else co) δ g g₀, [], [], fun _ => [], 0,
    fun _ => none⟩

/-- `hEngine`'s public values are the true ones of coins whose masks are solved from the shares and whose tags meet the
corrections. -/
theorem hPub_eq (S : Finset (Fin N)) (sg sg' : Fin N → SignerBatch N r) (co : CoordBatch N r) (δ : Fin N → Vec 5 Fq)
    (g g₀ : Fin N → Fin 256 → Tag r) (y : Fin N → Fin 256 → Fin N → Tag r)
    (hoff : ∀ j, j ∉ S \ Γ.C → sg' j = sg j) (hrho : ∀ j ∈ S \ Γ.C, (sg' j).rho = sh j - δ j)
    (hkey : ∀ j, (sg' j).key = (sg j).key) (hpads : ∀ j, (sg' j).keyPads = (sg j).keyPads)
    (htag : ∀ j ∈ S \ Γ.C, ∀ k, ∀ i ∈ S, ((sg' j).keyTags k).1 i = y j k i)
    (hsum : ∀ k, ∀ i ∈ S, ∑ j ∈ S \ Γ.C, y j k i =
      mac (sg i).key (toRow (scale (Pi.single k 1) (∑ j ∈ S, weight S j • (sg' j).rho))) + (sg i).keyPads k - g i k -
        ∑ j ∈ S ∩ Γ.C, ((sg j).keyTags k).1 i)
    (htag0 : ∀ j ∈ S \ Γ.C, ∀ k, ((sg' j).keyTags k).2 =
      mac co.key (toRow (scale (Pi.single k 1) (weight S j • (sg' j).rho))) + macTags co.tagKey S (y j k) +
        co.keyPads j k - g₀ j k) :
    hPub Γ sh S sg co δ g g₀ = loadPub S sg' co sh := by
  refine BatchPub.ext' (funext fun j => ?_) (funext fun i => funext fun k => ?_) (funext fun j => funext fun k => ?_)
  · show (if j ∈ S \ Γ.C then δ j else if j ∈ S then sh j - (sg j).rho else 0) = if j ∈ S then sh j - (sg' j).rho else 0
    by_cases hj : j ∈ S \ Γ.C
    · rw [if_pos hj, if_pos (mem_sdiff.1 hj).1, hrho j hj, sub_sub_cancel]
    · rw [if_neg hj, hoff j hj]
  · show (if i ∈ S then g i else 0) k = if i ∈ S then
      mac (sg' i).key (toRow (scale (Pi.single k 1) (∑ j ∈ S, weight S j • (sg' j).rho))) + (sg' i).keyPads k -
        ∑ j ∈ S, ((sg' j).keyTags k).1 i else 0
    by_cases hi : i ∈ S
    · have e1 : ∑ j ∈ S, ((sg' j).keyTags k).1 i =
          ∑ j ∈ S \ Γ.C, y j k i + ∑ j ∈ S ∩ Γ.C, ((sg j).keyTags k).1 i := by
        rw [← sum_sdiff (inter_subset_left (s₁ := S) (s₂ := Γ.C)), sdiff_inter_self_left]
        congr 1
        · exact sum_congr rfl fun j hj => htag j hj k i hi
        · exact sum_congr rfl fun j hj => by rw [hoff j fun h => (mem_sdiff.1 h).2 (mem_inter.1 hj).2]
      rw [if_pos hi, if_pos hi, e1, hsum k i hi, hkey, hpads]
      abel
    · rw [if_neg hi, if_neg hi]; rfl
  · show (if j ∈ S \ Γ.C then g₀ j else (loadPub S sg co sh).keyCorr0 j) k = if j ∈ S then
      mac co.key (toRow (scale (Pi.single k 1) (weight S j • (sg' j).rho))) + macTags co.tagKey S ((sg' j).keyTags k).1 +
        co.keyPads j k - ((sg' j).keyTags k).2 else 0
    by_cases hj : j ∈ S \ Γ.C
    · rw [if_pos hj, if_pos (mem_sdiff.1 hj).1, htag0 j hj k,
        macTags_congr co.tagKey (u := y j k) fun i hi => htag j hj k i hi]
      abel
    · rw [if_neg hj, hoff j hj]; rfl
end NewBatch

section Behind
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- The sum of the honest key tags that the key corrections fix. -/
def ktSum (B : Batch N r) : Fin 256 → Fin N → Tag r := fun k i =>
  mac (B.sg i).key (toRow (scale (Pi.single k 1) (∑ j ∈ B.S, weight B.S j • rhoOf Γ sh B j))) + (B.sg i).keyPads k -
    B.pub.keyCorr i k - ∑ j ∈ B.S ∩ Γ.C, ((B.sg j).keyTags k).1 i

/-- The coordinator's test on the key tags `y`, before its correction. -/
def ktCo (B : Batch N r) (y : Fin N → Fin 256 → Fin N → Tag r) : Fin N → Fin 256 → Tag r := fun j k =>
  mac B.co.key (toRow (scale (Pi.single k 1) (weight B.S j • rhoOf Γ sh B j))) + macTags B.co.tagKey B.S (y j k) +
    B.co.keyPads j k

/-- The key tags with the honest ones `y` and the coordinator's part solved. -/
def ktFill (B : Batch N r) (y : Fin N → Fin 256 → Fin N → Tag r) : KTags N r := fun j =>
  if j ∈ B.S \ Γ.C then fun k => (y j k, ktCo Γ sh B y j k - B.pub.keyCorr0 j k) else (B.sg j).keyTags

theorem ktDraw_eq (B : Batch N r) : ktDraw Γ sh B = (affU (B.S \ Γ.C) (ktSum Γ sh B)).map (ktFill Γ sh B) := rfl

theorem mean_kBat_nil (B : Batch N r) (hB : B.attempts = []) (Xb : ℕ → Row → Vec 6 Fq) (F : Batch N r → ℝ≥0∞) :
    mean (kBat Γ sh B Xb) F = mean (affU (B.S \ Γ.C) (ktSum Γ sh B)) fun y => F (withKt Γ sh B (ktFill Γ sh B y)) := by
  unfold kBat
  rw [mean_bind, ktDraw_eq, mean_map]
  refine mean_congr _ fun y _ => ?_
  have e : (withKt Γ sh B (ktFill Γ sh B y)).attempts = [] := hB
  rw [e, List.zipIdx_nil, Layer.mapM_nil', PMF.pure_map, mean_pure]
  exact congrArg F (Batch.ext' rfl rfl rfl rfl rfl e.symm rfl rfl rfl rfl)

/-- The signers' coins from their parts. -/
def mkSg (ρ : Fin N → Vec 5 Fq) (t : KTags N r) (key : Fin N → Key r) (pads : Fin N → Fin 256 → Tag r) :
    Fin N → SignerBatch N r := fun j => ⟨ρ j, t j, key j, pads j⟩

/-- **The true batch behind `hEngine`'s new batch** is the true run's batch of the solved masks and the drawn tags. -/
theorem withKt_newH (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co co₀ : CoordBatch N r)
    (ρ δ : Fin N → Vec 5 Fq) (t : KTags N r) (key : Fin N → Key r) (pads g g₀ : Fin N → Fin 256 → Tag r)
    (y : Fin N → Fin 256 → Fin N → Tag r) (B : Batch N r)
    (hB : B = newH Γ sh S honest sg co (mkSg ρ t key pads) co₀ δ g g₀) (hy : ∑ j ∈ S \ Γ.C, y j = ktSum Γ sh B) :
    withKt Γ sh B (ktFill Γ sh B y) = newB Γ sh S honest sg co
      (mkSg (fun j => if j ∈ S \ Γ.C then sh j - δ j else ρ j) (putTags (S \ Γ.C) S t y (ktCo Γ sh B y - g₀)) key pads)
      co₀ := by
  have hS : B.S = S := by rw [hB]; rfl
  have hsg : ∀ j, B.sg j = if j ∈ Γ.C then sg j else mkSg ρ t key pads j := fun j => by rw [hB]; rfl
  have hdel : ∀ j ∈ S \ Γ.C, B.pub.delta j = δ j := fun j hj => by rw [hB]; exact if_pos hj
  have hcorr : ∀ i ∈ S, B.pub.keyCorr i = g i := fun i hi => by rw [hB]; exact if_pos hi
  have hcorr0 : ∀ j ∈ S \ Γ.C, B.pub.keyCorr0 j = g₀ j := fun j hj => by rw [hB]; exact if_pos hj
  have hco : B.co = if honest then co₀ else co := by rw [hB]; rfl
  have hw : ∀ j, (withKt Γ sh B (ktFill Γ sh B y)).sg j = if j ∈ Γ.C then sg j else
      mkSg (fun j => if j ∈ S \ Γ.C then sh j - δ j else ρ j) (putTags (S \ Γ.C) S t y (ktCo Γ sh B y - g₀)) key pads
        j := fun j => by
    by_cases hj : j ∈ S \ Γ.C
    · have hjC : j ∉ Γ.C := (mem_sdiff.1 hj).2
      simp only [withKt, hS, if_pos hj, if_neg hjC, mkSg, rhoOf, ktFill, putTags, hsg, hdel j hj, hcorr0 j hj]
      rfl
    · simp only [withKt, hS, if_neg hj, hsg, mkSg, putTags]
  have hrho : ∀ j, ((withKt Γ sh B (ktFill Γ sh B y)).sg j).rho = rhoOf Γ sh B j := fun j => by
    unfold withKt rhoOf
    by_cases hj : j ∈ B.S \ Γ.C
    · simp only [if_pos hj]
    · simp only [if_neg hj]
  have hpub : B.pub = loadPub S (withKt Γ sh B (ktFill Γ sh B y)).sg B.co sh := by
    have e : B.pub = hPub Γ sh S B.sg B.co δ g g₀ := by rw [hB]; rfl
    rw [e]
    refine hPub_eq Γ sh S B.sg _ B.co δ g g₀ y (fun j hj => ?_) (fun j hj => ?_) (fun j => ?_) (fun j => ?_)
      (fun j hj k i hi => ?_) (fun k i hi => ?_) (fun j hj k => ?_)
    · simp only [withKt, hS, if_neg hj]
    · rw [hrho, rhoOf, hS, if_pos hj, hdel j hj]
    · simp only [withKt]; split <;> rfl
    · simp only [withKt]; split <;> rfl
    · simp only [withKt, ktFill, hS, if_pos hj, if_pos hi]
    · have e1 := congrFun (congrFun hy k) i
      rw [Finset.sum_apply, Finset.sum_apply] at e1
      rw [e1, ktSum, hS, hcorr i hi]
      simp only [hrho]
    · simp only [withKt, ktFill, ktCo, hS, if_pos hj, hcorr0 j hj]
  refine Batch.ext' hS (by rw [hB]; rfl) (funext hw) hco ?_ (by rw [hB]; rfl) (by rw [hB]; rfl) (by rw [hB]; rfl)
    (by rw [hB]; rfl) (by rw [hB]; rfl)
  show B.pub = _
  rw [hpub, hco, show (withKt Γ sh B (ktFill Γ sh B y)).sg = _ from funext hw]
  rfl
end Behind

section Law
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- The law of the true run's new batch. -/
def drawO (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) : PMF (Batch N r) :=
  (SignerBatch.draw N r).bind fun sg₀ => (CoordBatch.draw N r).map fun co₀ => newB Γ sh S honest sg co sg₀ co₀

/-- The law of `hEngine`'s new batch. -/
def drawH (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) : PMF (Batch N r) :=
  (SignerBatch.draw N r).bind fun sg₀ => (CoordBatch.draw N r).bind fun co₀ => (unif (Fin N → Vec 5 Fq)).bind fun δ =>
    (unif (Fin N → Fin 256 → Tag r)).bind fun g => (unif (Fin N → Fin 256 → Tag r)).map fun g₀ =>
      newH Γ sh S honest sg co sg₀ co₀ δ g g₀

theorem mean_signerBatch (co : PMF (CoordBatch N r)) (F : (Fin N → SignerBatch N r) → CoordBatch N r → ℝ≥0∞) :
    mean (SignerBatch.draw N r) (fun sg₀ => mean co fun co₀ => F sg₀ co₀) =
      mean (unif (Fin N → Key r)) fun key => mean (unif (Fin N → Fin 256 → Tag r)) fun pads => mean co fun co₀ =>
        mean (unif (Fin N → Vec 5 Fq)) fun ρ => mean (unif (KTags N r)) fun t => F (mkSg ρ t key pads) co₀ := by
  unfold SignerBatch.draw
  simp only [mean_bind', mean_pure']
  rw [mean_comm_in (unif (Fin N → Vec 5 Fq)) (unif (KTags N r)) (unif (Fin N → Key r))
    fun ρ t key => mean (unif (Fin N → Fin 256 → Tag r)) fun pads => mean co fun co₀ =>
      F (fun j => ⟨ρ j, t j, key j, pads j⟩) co₀]
  refine mean_congr _ fun key _ => ?_
  rw [mean_comm_in (unif (Fin N → Vec 5 Fq)) (unif (KTags N r)) (unif (Fin N → Fin 256 → Tag r))
    fun ρ t pads => mean co fun co₀ => F (fun j => ⟨ρ j, t j, key j, pads j⟩) co₀]
  refine mean_congr _ fun pads _ => ?_
  exact mean_comm_in (unif (Fin N → Vec 5 Fq)) (unif (KTags N r)) co
    fun ρ t co₀ => F (fun j => ⟨ρ j, t j, key j, pads j⟩) co₀

/-- **The true coins behind `hEngine`'s new batch give the true run's new batch**, with its public values. -/
theorem mean_drawH (hN : N < q) (hT : Γ.C.card < Γ.T) {S : Finset (Fin N)} (hS : S.card = Γ.T) (honest : Bool)
    (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) (Xb : ℕ → Row → Vec 6 Fq)
    (F : BatchPub N r → Batch N r → ℝ≥0∞) :
    mean (drawH Γ sh S honest sg co) (fun B => mean (kBat Γ sh B Xb) (F B.pub)) =
      mean (drawO Γ sh S honest sg co) fun B => F B.pub B := by
  have hU : (S \ Γ.C).card < q := (card_le_univ _).trans_lt (by rwa [Fintype.card_fin])
  have hne : (S \ Γ.C).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h => absurd (card_le_card h) (by omega)
  unfold drawH drawO
  simp only [mean_bind, mean_map]
  rw [mean_signerBatch, mean_signerBatch]
  refine mean_congr _ fun key _ => mean_congr _ fun pads _ => mean_congr _ fun co₀ _ => ?_
  rw [← mean_newCoins (S := S) hU hne sh
    (fun ρ t δ k i => ktSum Γ sh (newH Γ sh S honest sg co (mkSg ρ t key pads) co₀ δ 0 0) k i)
    (fun ρ t δ g => ktSum Γ sh (newH Γ sh S honest sg co (mkSg ρ t key pads) co₀ δ g 0)) ?_
    (fun ρ t δ y => ktCo Γ sh (newH Γ sh S honest sg co (mkSg ρ t key pads) co₀ δ 0 0) y)
    fun ρ t => F (newB Γ sh S honest sg co (mkSg ρ t key pads) co₀).pub (newB Γ sh S honest sg co (mkSg ρ t key pads) co₀)]
  · refine mean_congr _ fun ρ _ => mean_congr _ fun t _ => mean_congr _ fun δ _ => mean_congr _ fun g _ =>
      mean_congr _ fun g₀ _ => ?_
    rw [mean_kBat_nil Γ sh _ rfl]
    refine mean_congr _ fun y hy => ?_
    have e := withKt_newH Γ sh S honest sg co co₀ ρ δ t key pads g g₀ y _ rfl ((affU_support hU hy).2 hne)
    have e' := congrArg Batch.pub e
    change (newH Γ sh S honest sg co (mkSg ρ t key pads) co₀ δ g g₀).pub = _ at e'
    rw [e, e']
    rfl
  · intro ρ t δ g k i hi
    have e0 : (newH Γ sh S honest sg co (mkSg ρ t key pads) co₀ δ 0 0).pub.keyCorr i k = 0 := by
      show (if i ∈ S then (0 : Fin N → Fin 256 → Tag r) i else 0) k = 0
      rw [if_pos hi]; rfl
    have e1 : (newH Γ sh S honest sg co (mkSg ρ t key pads) co₀ δ g 0).pub.keyCorr i k = g i k := by
      show (if i ∈ S then g i else 0) k = g i k
      rw [if_pos hi]
    unfold ktSum
    rw [e0, e1, sub_zero, sub_right_comm]
    rfl
end Law

section Step
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

theorem law_batchO {Q₀ : Type} {R₀ : Q₀ → Type} (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)
    (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) (hS : S.card = Γ.T)
    (z : State N r × (Hidden × Opened)) :
    law (parties up Γ (oEngine Γ A sh s₁) (.inr (.batch S honest sg co)) z) =
      (drawO Γ sh S honest sg co).map fun B => (some B.pub, z.1 ++ [B], z.2) := by
  unfold drawO
  simp only [parties, hS, ne_eq, not_true_eq_false, if_false, oEngine]
  simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_pure, LowerBounds.Exact.law_sample, PMF.pure_bind, PMF.map_bind,
    PMF.map_comp]
  rfl

theorem law_batchH {Q₀ : Type} {R₀ : Q₀ → Type} (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)
    (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) (hS : S.card = Γ.T)
    (z : State N r × (Hidden × Opened)) :
    law (parties up Γ (hEngine Γ A sh s₁) (.inr (.batch S honest sg co)) z) =
      (drawH Γ sh S honest sg co).map fun B => (some B.pub, z.1 ++ [B], z.2) := by
  unfold drawH
  simp only [parties, hS, ne_eq, not_true_eq_false, if_false, hEngine]
  simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_pure, LowerBounds.Exact.law_sample, PMF.bind_bind, PMF.pure_bind,
    PMF.map_bind, PMF.map_comp]
  rfl

theorem hostO_batch (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r)
    (hS : S.card = Γ.T) (z : State N r × (Hidden × Opened)) :
    hostO H expandA Γ sh s₁ (.inr (.batch S honest sg co)) z =
      (drawO Γ sh S honest sg co).map fun B => (some B.pub, z.1 ++ [B], z.2) :=
  law_batchO Γ sh s₁ (R₀ := (W H expandA).R) (fun y => call y) Γ.a.2 S honest sg co hS z

theorem hostH_batch (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r)
    (hS : S.card = Γ.T) (z : State N r × (Hidden × Opened)) :
    hostH H expandA Γ sh s₁ (.inr (.batch S honest sg co)) z =
      (drawH Γ sh S honest sg co).map fun B => (some B.pub, z.1 ++ [B], z.2) :=
  law_batchH Γ sh s₁ (R₀ := (W H expandA).R) (fun y => call y) Γ.a.2 S honest sg co hS z

/-- With one more batch, `kappa1` draws the others as before and then the new one. -/
theorem mean_kappa1_append (st : State N r) (σ : Hidden × Opened) (B : Batch N r)
    (G : State N r × (Hidden × Opened) → ℝ≥0∞) :
    mean (kappa1 Γ sh (st ++ [B], σ)) G = mean (kappa1 Γ sh (st, σ)) fun w =>
      mean (kBat Γ sh B fun a => σ.1 (st.length, a)) fun B' => G (w.1 ++ [B'], σ) := by
  unfold kappa1
  simp only [List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, zero_add, Layer.mapM_concat, mean_map, mean_bind]

/-- **The step that makes a batch is shared.** -/
theorem stepOK1_batch (hN : N < q) (hT : Γ.C.card < Γ.T) (S : Finset (Fin N)) (honest : Bool)
    (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) (z : State N r × (Hidden × Opened)) :
    StepOK1 H expandA Γ sh s₁ (.inr (.batch S honest sg co)) z := by
  obtain ⟨st, σ⟩ := z
  unfold StepOK1
  by_cases hS : S.card = Γ.T
  · refine Layer.kernel_step_of_mean fun F => ?_
    simp only [hostO_batch H expandA Γ sh s₁ S honest sg co hS, hostH_batch H expandA Γ sh s₁ S honest sg co hS,
      mean_map, mean_kappa1_append]
    rw [mean_comm (drawH Γ sh S honest sg co)]
    refine mean_congr _ fun w hw => ?_
    have hw2 : w.2 = σ := by
      unfold kappa1 at hw
      obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
      rfl
    rw [hw2]
    exact (mean_drawH Γ sh hN hT hS honest sg co _ fun p B' => F (some p, w.1 ++ [B'], σ)).symm
  · have eO : ∀ w : State N r × (Hidden × Opened),
        hostO H expandA Γ sh s₁ (.inr (.batch S honest sg co)) w = PMF.pure (none, w) := fun w => by
      unfold hostO
      simp only [parties, hS, ne_eq, not_false_eq_true, if_true]
      exact LowerBounds.Exact.law_pure _
    have eH : hostH H expandA Γ sh s₁ (.inr (.batch S honest sg co)) (st, σ) = PMF.pure (none, st, σ) := by
      unfold hostH
      simp only [parties, hS, ne_eq, not_false_eq_true, if_true]
      exact LowerBounds.Exact.law_pure _
    rw [eH, PMF.pure_bind, funext eO]
    rfl
end Step

end GyreHelped.Blame
