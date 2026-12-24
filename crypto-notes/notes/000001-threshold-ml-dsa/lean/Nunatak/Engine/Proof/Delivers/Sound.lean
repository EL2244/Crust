import Nunatak.Engine.Proof.Delivers.Dealer
import Nunatak.Engine.Proof.Slips.DealerTable
import Nunatak.Engine.Proof.Check.Sound
/-! # One proof of the dealer on false relations, under random oracles

A dealer that runs its proof once calls the coin oracle at six new points, so its weights and points are uniform, and each
level reads the points before it alone. The test then passes with the chance of the check with hidden coins. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit)
open scoped ENNReal

section Weights
open Check
variable {E K : Type} [Field E] [CommRing K] (φ : K →+* E) (nd : ℕ → E)
theorem rel_lt : ∀ (pr : List ℕ) (s : ℕ), s < pr.sum → rel pr s < pr.length
  | [], s, h => absurd h (by simp)
  | a :: pr, s, h => by
    rw [rel]
    split
    · simp
    · have := rel_lt pr (s - a) (by rw [List.sum_cons] at h; omega)
      simpa using this
theorem vecAt_weights (pr : List ℕ) {c c' : ℕ → E} (h : ∀ s < pr.sum, c s = c' s) (tab : ℕ → K) (pts : Fin 5 → E) :
    ∀ k, vecAt φ nd pr c tab pts k = vecAt φ nd pr c' tab pts k
  | 0 => rfl
  | 1 => by
    refine Prod.ext (funext fun s => ?_) rfl
    simp only [vecAt, fold₁]
    split
    · next hs => rw [h s hs]
    · rfl
  | k + 2 => by simp only [vecAt, vecAt_weights pr h tab pts (k + 1)]
theorem claimAt_weights (pr : List ℕ) (l : ℕ → K) {w w' : ℕ → E} (h : ∀ j < pr.length, w j = w' j) (g : ℕ → ℕ → E)
    (pts : Fin 5 → E) : ∀ k, claimAt φ nd pr l w g pts k = claimAt φ nd pr l w' g pts k
  | 0 => rfl
  | 1 => by
    have : shares₀ φ pr l w (g 0) = shares₀ φ pr l w' (g 0) := by
      funext y
      unfold shares₀
      rw [sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]]
    simp only [claimAt, this]
  | k + 2 => by simp only [claimAt, claimAt_weights pr l h g pts (k + 1)]
variable (pr : List ℕ) {w w' : ℕ → E} (h : ∀ j < pr.length, w j = w' j)
include h
theorem pair₁_weights (u l₁ : ℕ → K) (st₁ : ℕ → E) (pts : Fin 5 → E) :
    pair₁ φ nd pr u l₁ w st₁ pts = pair₁ φ nd pr u l₁ w' st₁ pts := by
  simp only [pair₁, pairOf, claimAt_weights φ nd pr l₁ h,
    vecAt_weights φ nd pr (c := fun s => w (rel pr s)) (c' := fun s => w' (rel pr s)) fun s hs => h _ (rel_lt pr s hs)]
theorem pair₂_weights (v l₂ : ℕ → K) (msgs : Fin 5 → ℕ → E) (pv : E) (pts : Fin 5 → E) :
    pair₂ φ nd pr v l₂ w msgs pv pts = pair₂ φ nd pr v l₂ w' msgs pv pts := by
  simp only [pair₂, pairOf, claimAt_weights φ nd pr l₂ h]
theorem level_weights (u v l₁ l₂ : ℕ → K) (st₁ : ℕ → E) (pv : E) (pts : Fin 5 → E) :
    level φ nd pr u v l₁ l₂ w st₁ pv pts = level φ nd pr u v l₁ l₂ w' st₁ pv pts := by
  funext i p
  have e : ∀ a : ℕ → E, ∑ s ∈ range pr.sum, w (rel pr s) * a s = ∑ s ∈ range pr.sum, w' (rel pr s) * a s :=
    fun a => sum_congr rfl fun s hs => by rw [h _ (rel_lt pr s (mem_range.1 hs))]
  simp only [level, value, mul_assoc, e,
    vecAt_weights φ nd pr (c := fun s => w (rel pr s)) (c' := fun s => w' (rel pr s)) fun s hs => h _ (rel_lt pr s hs)]
end Weights

variable {F : Field₂} {M : EtaMac}
/-- The table holds no coin on `n` or more digests. -/
def NoCoin (n : ℕ) (T : Tab (Call.Reply F M)) : Prop := ∀ s gs cs, n ≤ gs.length → T (.coin s gs cs) = none
theorem NoCoin.other {n : ℕ} {T : Tab (Call.Reply F M)} (h : NoCoin n T) {x : Call F M} (hx : ∀ s gs cs, x ≠ .coin s gs cs)
    {r : Call.Reply F M x × Tab (Call.Reply F M)} (hr : r ∈ (ro (ν F M) x T).support) : NoCoin n r.2 := by
  intro s gs cs hl
  rw [(mem_ro _ hr).1, update_of_ne (hx s gs cs).symm]
  exact h s gs cs hl
theorem coin_step {α : Type} {n : ℕ} {T : Tab (Call.Reply F M)} (h : NoCoin n T) (s : Sid) (gs : List B64) (cs : List F.E)
    (hl : gs.length = n) (k : Weights F × F.Point → Ask F M α) (φ : α × Tab (Call.Reply F M) → ℝ≥0∞)
    (B : Weights F × F.Point → ℝ≥0∞) (hk : ∀ v T', NoCoin (n + 1) T' → mean (lawWith (ro (ν F M)) (k v) T') φ ≤ B v) :
    mean (lawWith (ro (ν F M)) (ask' (.coin s gs cs) >>= k) T) φ ≤ mean (unif (Weights F × F.Point)) B := by
  refine (mean_lawWith_call_seq (ro (ν F M)) φ (Call.coin s gs cs) k T).trans_le ?_
  rw [ro_none _ (h s gs cs hl.ge), mean_map]
  refine mean_mono _ fun v _ => hk v _ fun s' gs' cs' hl' => ?_
  have ne : (Call.coin s' gs' cs' : Call F M) ≠ .coin s gs cs := fun e => by rw [(Call.coin.inj e).2.1] at hl'; omega
  exact (update_of_ne ne _ T).trans (h s' gs' cs' (by omega))
theorem digest_step {α : Type} {n : ℕ} {T : Tab (Call.Reply F M)} (h : NoCoin n T) (salt : B32) (s : Sid) (x : DigestIn F)
    (k : B64 → Ask F M α) (φ : α × Tab (Call.Reply F M) → ℝ≥0∞) (B : ℝ≥0∞)
    (hk : ∀ v T', NoCoin n T' → mean (lawWith (ro (ν F M)) (k v) T') φ ≤ B) :
    mean (lawWith (ro (ν F M)) (ask' (.digest salt s x) >>= k) T) φ ≤ B :=
  (mean_lawWith_call_seq (ro (ν F M)) φ (Call.digest salt s x) k T).trans_le
    (mean_le _ fun r hr => hk r.1 r.2 (h.other (fun _ _ _ e => by cases e) hr))

/-- The test on honest levels, at the weights `w` and the points `pts`. -/
def PassesAt (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (st₁ : Stream F) (pv : F.E) (w : ℕ → F.E) (pts : Fin 5 → F.E) : Prop :=
  Check.Field.test F (Check.Field.pair₁ F pr u l₁ w st₁ pts)
    (Check.Field.pair₂ F pr v l₂ w (Check.Field.level F pr u v l₁ l₂ w st₁ pv pts) pv pts)
theorem mean_snd_point (g : F.E → ℝ≥0∞) :
    mean (unif (Weights F × F.Point)) (fun a => g a.2.1) = mean (Check.coin (Check.Field.nodes F)) g := by
  rw [mean_unif_prod]
  simp only [mean_const]
  exact Slips.Dealer.mean_point F g
theorem passes_le (pr : List ℕ) (fit : Check.Fits pr.sum) (len : pr.length ≤ relCap) (u v l₁ l₂ : ℕ → Bit)
    (hf : ¬ Check.Holds pr u v l₁ l₂) (st₁ : Stream F) (pv : F.E) :
    (mean (unif (Weights F × F.Point)) fun a₀ => mean (unif (Weights F × F.Point)) fun a₁ =>
      mean (unif (Weights F × F.Point)) fun a₂ => mean (unif (Weights F × F.Point)) fun a₃ =>
      mean (unif (Weights F × F.Point)) fun a₄ => mean (unif (Weights F × F.Point)) fun a₅ =>
        ind (PassesAt pr u v l₁ l₂ st₁ pv (Check.weights a₀.1) ![a₁.2.1, a₂.2.1, a₃.2.1, a₄.2.1, a₅.2.1])) ≤
      Check.soundBound F.E pr.sum := by
  have key := Check.sound (Check.Field.ofBit F) (Check.Field.ofBit F).injective (Check.Field.nodes F)
    (Slips.Dealer.nodes_injOn F) (Slips.Dealer.card_field F) pr fit u v l₁ l₂ hf (Check.Field.stream F st₁) pv (PMF.pure ())
    fun _ i w pts => Check.Field.vals F (Check.Field.level F pr u v l₁ l₂ w st₁ pv
      (fun k => if h : k.val < i.val then pts ⟨k.val, h⟩ else 0) i)
  refine le_trans (le_of_eq ?_) key
  unfold Check.accepts
  rw [mean_pure, ← Slips.Dealer.mean_unif_comp (Fin.castLE_injective len), mean_unif_prod]
  refine congrArg _ (funext fun w => ?_)
  have hw : ∀ j < pr.length, Check.weights w j = Check.weights (w ∘ Fin.castLE len) j := fun j hj => by
    simp only [Check.weights, dif_pos hj, dif_pos (hj.trans_le len)]
    rfl
  have e (pts : Fin 5 → F.E) : PassesAt pr u v l₁ l₂ st₁ pv (Check.weights w) pts ↔
      Check.test (Check.pair₁ (Check.Field.ofBit F) (Check.Field.nodes F) pr u l₁ (Check.weights (w ∘ Fin.castLE len))
        (Check.Field.stream F st₁) pts) (Check.pair₂ (Check.Field.ofBit F) (Check.Field.nodes F) pr v l₂
        (Check.weights (w ∘ Fin.castLE len)) (Check.Prover.run (fun i w pts => Check.Field.vals F
          (Check.Field.level F pr u v l₁ l₂ w st₁ pv (fun k => if h : k.val < i.val then pts ⟨k.val, h⟩ else 0) i))
          (Check.weights (w ∘ Fin.castLE len)) pts) pv pts) := by
    unfold PassesAt Check.Field.test Check.Field.pair₁ Check.Field.pair₂
    rw [pair₁_weights _ _ pr hw, pair₂_weights _ _ pr hw]
    refine iff_of_eq (congrArg (fun m => Check.test _ (Check.pair₂ _ _ pr v l₂ _ m pv pts)) (funext fun i => ?_))
    refine congrArg (Check.Field.vals F) (Eq.trans ?_ (field_levelReads F pr u v l₁ l₂ _ st₁ pv pts _ i fun k hk => ?_))
    · unfold Check.Field.level
      rw [level_weights _ _ pr hw]
    · rw [dif_pos (show k.val < i.val from hk)]; rfl
  simp only [mean_const, e, each, mean_bind', mean_pure']
  simp only [← mean_snd_point]
  rfl

/-- One proof on false relations, from a table with no coin, passes its test with the chance of the check. -/
theorem proof_le (pr : List ℕ) (fit : Check.Fits pr.sum) (len : pr.length ≤ relCap) (u v l₁ l₂ : ℕ → Bit)
    (hf : ¬ Check.Holds pr u v l₁ l₂) (st₁ : Stream F) (pv : F.E) (salt : B32) (s : Sid) (g0 : B64)
    {T : Tab (Call.Reply F M)} (hT : NoCoin 1 T) :
    mean (lawWith (ro (ν F M)) (proveFS pr u v l₁ l₂ st₁ pv salt s g0) T)
      (fun r => ind (Check.Field.test F (Check.Field.pair₁ F pr u l₁ r.1.2.2.2 st₁ r.1.2.2.1)
        (Check.Field.pair₂ F pr v l₂ r.1.2.2.2 r.1.1 pv r.1.2.2.1))) ≤ Check.soundBound F.E pr.sum := by
  refine le_trans ?_ (passes_le pr fit len u v l₁ l₂ hf st₁ pv)
  unfold proveFS
  refine coin_step hT _ _ _ rfl _ _ _ fun a₀ T hT => digest_step hT _ _ _ _ _ _ fun g₁ T hT => ?_
  refine coin_step hT _ _ _ rfl _ _ _ fun a₁ T hT => digest_step hT _ _ _ _ _ _ fun g₂ T hT => ?_
  refine coin_step hT _ _ _ rfl _ _ _ fun a₂ T hT => digest_step hT _ _ _ _ _ _ fun g₃ T hT => ?_
  refine coin_step hT _ _ _ rfl _ _ _ fun a₃ T hT => digest_step hT _ _ _ _ _ _ fun g₄ T hT => ?_
  refine coin_step hT _ _ _ rfl _ _ _ fun a₄ T hT => digest_step hT _ _ _ _ _ _ fun g₅ T hT => ?_
  refine coin_step hT _ _ _ rfl _ _ _ fun a₅ T hT => ?_
  rw [mean_lawWith_pure]
  have hp : update (update (update (update (update (fun _ => (0 : F.E)) (0 : Fin 5) a₁.2.1) 1 a₂.2.1) 2 a₃.2.1) 3 a₄.2.1) 4 a₅.2.1 =
      ![a₁.2.1, a₂.2.1, a₃.2.1, a₄.2.1, a₅.2.1] := by
    funext k; fin_cases k <;> simp
  refine ind_mono fun h => ?_
  dsimp only at h
  rw [hp] at h
  unfold PassesAt
  refine (congrArg (fun m => Check.Field.test F _ (Check.Field.pair₂ F pr v l₂ _ m pv _)) (funext fun i => ?_)).mp h
  fin_cases i <;> refine field_levelReads F _ _ _ _ _ _ _ _ _ _ _ fun k hk => ?_ <;> fin_cases k <;> simp_all
end Nunatak.Engine.Delivery
