import Nunatak.Engine.Proof.Bound.PartStep
import Nunatak.Engine.Proof.Bound.Game
import Nunatak.Engine.Proof.Bound.Budget
/-! # Parts: the fourth kind of slip

Under private tables each part has one chance in `2^256` to be the first slip (`part_one_mean`, `part_two_mean`), while every
step keeps what live states hold. A potential that counts the parts still to come gives `parts / 2^256` under private
tables, and `first_apart` adds the step from the real game, whose term is `keyTerm`. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Slips
open scoped ENNReal

section Run
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption)
  (Fpr : PairKey → Sid → Seed F M) (a : Rho × Mat) (sk : Pair) (piece : Party → ModPair) (keys : Party → PairKey)

/-- **Every step** keeps what live states hold. -/
theorem held_step (x : FAsk F M (Wp H E)) (z : RState F M) (s : Protocol.State M × Sid) (t : PSt F M) (hz : Held c z t) :
    ∀ res ∈ (lawWith (apart (hiddenKey c) (knownSeed Fpr keys)) (labelledEngine H E c a sk piece x (z, s)) t).support,
      res.1.2.1.slips = [] → Held c res.1.2.1 res.2 := by
  by_cases hd : ∃ rq t₁ t₂, x = Sum.inr (RAsk.deal rq t₁ t₂)
  · obtain ⟨rq, t₁, t₂, rfl⟩ := hd
    exact held_deal H E c Fpr a sk piece keys rq t₁ t₂ z s t hz
  by_cases hp : ∃ i y mac, x = Sum.inr (RAsk.part i y mac)
  · obtain ⟨i, y, mac, rfl⟩ := hp
    rcases y with p | p
    · exact held_part_one H E c Fpr a sk piece keys i p mac z s t hz
    · exact held_part_two H E c Fpr a sk piece keys i p mac z s t hz
  push_neg at hd hp
  exact held_other H E c Fpr a sk piece keys x hd hp z s t hz

/-- The potential of parts: a first slip of kind part so far, and on a live state one chance in `2^256` for each part to come. -/
def partPot (n : ℕ) (u : ApartSt F M) : ℝ≥0∞ :=
  ind (u.1.1.slips.head? = some .part) + ind (u.1.1.slips = []) * ((n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)

theorem partPot_step (x : FAsk F M (Wp H E)) (u : ApartSt F M) (hu : u.1.1.slips = [] → Held c u.1.1 u.2) (n : ℕ)
    (hn : (FAsk.isPart x).toNat ≤ n) :
    mean (apartHost H E c Fpr a sk piece keys x u) (fun r => partPot (n - (FAsk.isPart x).toNat) r.2) ≤ partPot n u := by
  obtain ⟨⟨z, s⟩, t⟩ := u
  unfold apartHost under
  rw [mean_map]
  have hgrow : ∀ res ∈ (lawWith (apart (hiddenKey c) (knownSeed Fpr keys)) (labelledEngine H E c a sk piece x (z, s)) t).support,
      z.slips <+: res.1.2.1.slips := fun res hres =>
    lawWith_leaves (engine_slips _ a.2 c piece x z s) t res hres
  by_cases hl : z.slips = []
  · have hz := hu hl
    by_cases hx : ∃ i y mac, x = Sum.inr (RAsk.part i y mac)
    · obtain ⟨i, y, mac, rfl⟩ := hx
      have hn1 : 1 ≤ n := by simpa [FAsk.isPart] using hn
      simp only [FAsk.isPart, Bool.toNat_true]
      calc _ ≤ mean (lawWith (apart (hiddenKey c) (knownSeed Fpr keys))
              (labelledEngine H E c a sk piece (Sum.inr (RAsk.part i y mac)) (z, s)) t)
              (fun res => ind (res.1.2.1.slips.head? = some .part) + ((n - 1 : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
            refine mean_mono _ fun res _ => ?_
            unfold partPot
            exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (ind_le_one _))
        _ ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ + ((n - 1 : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
            rw [mean_add, mean_const]
            gcongr
            rcases y with p | p
            · exact part_one_mean H E c Fpr a sk piece keys z s t hl hz.good hz.dealt hz.one i p mac
            · exact part_two_mean H E c Fpr a sk piece keys z s t hl hz.good hz.dealt hz.two i p mac
        _ = partPot n ((z, s), t) := by
            unfold partPot
            dsimp only
            rw [hl, ind_neg (by simp), ind_pos rfl, zero_add, one_mul]
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            rw [add_comm]
    · push_neg at hx
      have hx0 : FAsk.isPart x = false := by
        rcases x with y | x
        · rfl
        · cases x <;> first | rfl | exact absurd rfl (hx _ _ _)
      simp only [hx0, Bool.toNat_false, Nat.sub_zero]
      refine mean_le _ fun res hres => ?_
      have hnp := lawWith_leaves (engine_keeps_all noPartOps _ a.2 c piece x
        (fun i y mac e => absurd e (hx i y mac)) (fun _ _ _ _ z d => id) z s) t res hres
      have h0 : ¬ res.1.2.1.slips.head? = some .part := fun h => by
        have := hnp (List.mem_of_mem_head? h)
        rw [hl] at this; cases this
      unfold partPot
      dsimp only
      rw [ind_neg h0, zero_add, ind_pos hl, one_mul]
      exact (mul_le_of_le_one_left (by positivity) (ind_le_one _)).trans le_add_self
  · refine mean_le _ fun res hres => ?_
    obtain ⟨l, hl'⟩ := hgrow res hres
    have hne : res.1.2.1.slips ≠ [] := by rw [← hl']; simp [hl]
    unfold partPot
    dsimp only
    rw [ind_neg hne, ind_neg hl, zero_mul, zero_mul, add_zero, add_zero, ← hl']
    obtain ⟨k, ks, hk⟩ := List.exists_cons_of_ne_nil hl
    rw [hk]
    simp

theorem held_start : Held c (RState.init F M) (PSt.init (F := F) (M := M)) where
  good := RState.good_init c
  dealt d hd := by simp [RState.init] at hd
  one p sd x w _ hw := by simp [PSt.init] at hw
  two p sd x w _ hw := by simp [PSt.init] at hw

/-- Under private tables, the first slip of a run of the forger's second stage is of kind part with chance at most `n / 2^256`
for `n` parts. -/
theorem apart_part {α : Type}
    (p : Prog (FAsk F M (Wp H E)) (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M)) α) {n : ℕ}
    (hp : p.Calls FAsk.isPart n) :
    mean (lawWith (apartHost H E c Fpr a sk piece keys) p apartStart) (fun r => ind (r.2.1.1.slips.head? = some .part)) ≤
      (n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine (mean_lawWith_le_budget _ FAsk.isPart (fun u : ApartSt F M => u.1.1.slips = [] → Held c u.1.1 u.2) partPot
    (fun u => ind (u.1.1.slips.head? = some .part)) (fun n u _ => le_self_add) ?_
    (fun x u n hu hn => partPot_step H E c Fpr a sk piece keys x u hu n hn) p hp.law
    (fun _ => held_start c)).trans ?_
  · intro x u hu r hr hl
    unfold apartHost under at hr
    obtain ⟨res, hres, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨l, hl'⟩ := lawWith_leaves (engine_slips _ a.2 c piece x u.1.1 u.1.2) u.2 res hres
    have hu0 : u.1.1.slips = [] := by
      have : u.1.1.slips ++ l = [] := by rw [hl']; exact hl
      exact (List.append_eq_nil_iff.1 this).1
    exact held_step H E c Fpr a sk piece keys x u.1.1 u.1.2 u.2 (hu hu0) res hres hl
  · unfold partPot apartStart
    simp [RState.init]
end Run

/-- **Parts**: the first slip is of kind part with chance at most `parts / 2^256` plus `keyTerm`, the chance that a key of a
hidden seed meets another before the step to private tables. -/
theorem firstPart : FirstSlip .part := by
  intro _ H E F M Fpr c B b hB
  show (Wp H E).Pr (slipGame (Wp H E) c Fpr B .part) ≤ kindBound F b .part
  rw [pr_slipGame]
  have key : outer H E c Fpr (fun z => z.slips.head? = some .part) B ≤
      (b.parts : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ + ((5 * b.requests * (5 * b.requests + b.keys) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
    unfold outer
    refine mean_le _ fun a _ => mean_le _ fun s _ => mean_le _ fun y _ => ?_
    unfold inner
    refine (first_apart H E c Fpr a s (pieceOfNamed c s y.1) y.2.1 (k := .part) (by decide) (B.rest y.2.2)
      (hB y.2.2).2.2.2.2.2.2.2.2.2 (hB y.2.2).2.2.2.1).trans ?_
    gcongr
    exact apart_part H E c Fpr a s (pieceOfNamed c s y.1) y.2.1 (B.rest y.2.2) (hB y.2.2).2.2.2.2.2.1
  have hne : (b.parts : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
      ((5 * b.requests * (5 * b.requests + b.keys) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp),
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)⟩
  refine (ENNReal.toReal_mono hne key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp))
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  simp only [kindBound, keyTerm]
  push_cast
  ring
end Nunatak.Engine.Bound
