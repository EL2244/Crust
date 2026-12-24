import Nunatak.Engine.Proof.SimHop.Fill
import Nunatak.Engine.Proof.Laws.Unread
import Nunatak.Engine.Proof.Posterior.Table
import Common.Ladder.Proof.LowPart
/-! # Planting, slot by slot

Planting draws the waiting values of a batch and fits the hidden seed to them. Once the keys of the batch are drawn, each slot
of a nonce and then each slot of an attempt is drawn apart from the others. This file writes the law of planting in that form
(`slots`). -/
noncomputable section
namespace Nunatak.Engine.Assemble
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws Nunatak.Engine.SimHop
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## Vectors of independent draws -/
section Vectors
variable {α β γ : Type} {n : ℕ}
/-- Two vectors, the second drawn slot by slot given the first, read slot by slot, are one vector of independent draws. -/
theorem mean_each_mix (ν : Fin n → PMF α) (μ : Fin n → α → PMF β) (f : Fin n → α → β → γ) (ψ : (Fin n → γ) → ℝ≥0∞) :
    (mean (each n ν) fun v => mean (each n fun k => μ k (v k)) fun b => ψ fun k => f k (v k) (b k)) =
      mean (each n fun k => (ν k).bind fun y => (μ k y).map (f k y)) ψ := by
  rw [Ladder.each_bind, mean_bind]
  refine mean_congr _ fun v _ => ?_
  rw [Ladder.each_map n (fun k => μ k (v k)) fun k => f k (v k), mean_map]
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
/-- The same for two uniform vectors. -/
theorem mean_unif_mix (f : Fin n → α → β → γ) (ψ : (Fin n → γ) → ℝ≥0∞) :
    (mean (unif (Fin n → α)) fun v => mean (unif (Fin n → β)) fun b => ψ fun k => f k (v k) (b k)) =
      mean (each n fun k => (unif α).bind fun y => (unif β).map (f k y)) ψ := by
  rw [← Ladder.each_unif, ← Ladder.each_unif]
  exact mean_each_mix (fun _ => unif α) (fun _ _ => unif β) f ψ
/-- A uniform vector given a test of each slot is a vector of independent draws, each given its test. -/
theorem given_each (T : Fin n → α → Prop) (h : ∀ k, ∃ y, T k y) :
    given (unif (Fin n → α)) (fun x => ∀ k, T k (x k)) = each n fun k => given (unif α) (T k) := by
  have ne (k : Fin n) : (unif α).toOuterMeasure {y | T k y} ≠ 0 :=
    event_ne_zero_iff.2 ⟨(h k).choose, (h k).choose_spec, by simp⟩
  refine eq_given_unif _ _ ⟨fun k => (h k).choose, fun k => (h k).choose_spec⟩ (fun y hy => ?_) fun y y' hy hy' => ?_
  · obtain ⟨k, hk⟩ := not_forall.1 hy
    rw [each_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [given_apply (ne k), if_neg hk, zero_mul])
  · rw [each_apply, each_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [given_apply (ne k), given_apply (ne k), if_pos (hy k), if_pos (hy' k), unif_apply, unif_apply]
/-- One slot of a uniform vector is uniform. -/
theorem mean_unif_slot (i : Fin n) (g : α → ℝ≥0∞) : mean (unif (Fin n → α)) (fun u => g (u i)) = mean (unif α) g := by
  rw [← Ladder.each_unif, mean_each_update _ i]
  simp only [update_self, mean_const]
/-- A uniform vector of pairs is two uniform vectors. -/
theorem mean_unif_zip (g : (Fin n → α × β) → ℝ≥0∞) : mean (unif (Fin n → α × β)) g =
    mean (unif (Fin n → α)) fun u => mean (unif (Fin n → β)) fun v => g fun k => (u k, v k) := by
  rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow _ (fun _ => α) fun _ => β).symm g, mean_unif_prod]
  rfl
end Vectors

variable {F : Field₂} {M : EtaMac}
/-- The values of one slot of an attempt: its piece, its `η` and its one-time key. -/
abbrev Trip (M : EtaMac) := AttemptPiece × Eta × AttemptKey M
instance : Fintype (Trip M) := inferInstance
/-- Signing fields from the pieces of the nonces, the key of the batch and the slots of the attempts. -/
def fieldsOf (x : Fin cap → NoncePiece) (b : BatchKey) (t : Fin cap → Trip M) : Fields M :=
  ⟨x, fun a => (t a).1, fun a => (t a).2.1, b, fun a => (t a).2.2⟩
theorem mean_unif_fieldsOf (Φ : Fields M → ℝ≥0∞) : mean (unif (Fields M)) Φ =
    mean (unif BatchKey) fun b => mean (unif (Fin cap → NoncePiece)) fun x => mean (unif (Fin cap → Trip M)) fun t =>
      Φ (fieldsOf x b t) := by
  let e : BatchKey × (Fin cap → NoncePiece) × (Fin cap → Trip M) ≃ Fields M :=
    ⟨fun y => fieldsOf y.2.1 y.1 y.2.2, fun f => (f.batchKey, f.nonce, fun a => (f.attempt a, f.eta a, f.attemptKey a)),
      fun _ => rfl, fun _ => rfl⟩
  rw [← mean_unif_congr e Φ, mean_unif_prod]
  refine mean_congr _ fun b _ => ?_
  rw [mean_unif_prod]
  rfl

/-- The attempt in slot `a` is one of the plan, and its nonce has a record. -/
def Recorded (planted : Sid → Option Request) (rq : Request) (a : Fin cap) : Prop :=
  a.val < rq.plan.attempts.length ∧ HasRecord planted rq (rq.plan.placeOf a.val)

section Slots
variable (S : Setting F M) (o : Sid → Seed F M) (planted : Sid → Option Request)
/-- The rounding of fresh nonce `k` with the hidden piece `y`. -/
def gAt (k : Fin cap) (y : NoncePiece) : Vec 5 (ZMod 8) := Nunatak.gOf (S.freshPieces (fun _ => y) k)
/-- The high bits of attempt `a` with the hidden piece `p`, on the hidden nonce pieces `x`. -/
def wAt (x : Fin cap → NoncePiece) (a : Fin cap) (p : AttemptPiece) : Eta := S.w1At (shell x fun _ => p) a
/-- One slot of a nonce: the waiting piece and the seed's piece, which give one rounding if the slot is a fresh nonce. -/
def nonceSlot (k : Fin cap) : PMF (NoncePiece × NoncePiece) :=
  if k.val < S.rq.plan.fresh then
    (unif NoncePiece).bind fun x => (given (unif NoncePiece) fun y => gAt S k y = gAt S k x).map (x, ·)
  else (unif NoncePiece).map (0, ·)
/-- The seed's values of attempt `a`, fitted to the waiting values `t`: the piece `p`, the `η` that gives the same masked high
bits, and the key with the value `Δ` that gives the same tags. -/
def fitted (b : BatchKey) (χ : Chi) (xw xs : Fin cap → NoncePiece) (a : Fin cap) (t : Trip M) (p : AttemptPiece) (Δ : M.F) :
    Trip M :=
  (p, wAt S xw a t.1 + t.2.1 - wAt ({ S with old := o } : Setting F M) xs a p,
    keyFor χ (S.tagValue a) (S.ownEta a) (attemptTags b.1 t.2.2 (S.tagValue a) (S.ownEta a)) Δ)
/-- One slot of an attempt: the waiting values and the seed's values, fitted to them if the attempt has a record. -/
def attemptSlot (b : BatchKey) (χ : Chi) (xw xs : Fin cap → NoncePiece) (a : Fin cap) : PMF (Trip M × Trip M) :=
  if Recorded planted S.rq a then
    (unif (Trip M)).bind fun t => (unif (AttemptPiece × M.F)).map fun y => (t, fitted S o b χ xw xs a t y.1 y.2)
  else (unif (Trip M)).map (0, ·)
/-- The planted seed and the waiting values, from the slots. -/
def fromSlots (b : BatchKey) (χ : Chi) (base : Seed F M) (m : Fin cap → NoncePiece × NoncePiece)
    (t : Fin cap → Trip M × Trip M) : Seed F M × Fields M :=
  (base.withFields (fieldsOf (fun k => (m k).2) (χ, keyMasks χ S.key (keyTags b S.key)) fun a => (t a).2),
    fieldsOf (fun k => (m k).1) b fun a => (t a).1)
/-- **The mean of a test of the planted seed and the waiting values, slot by slot.** -/
def slots (φ : Seed F M × Fields M → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif BatchKey) fun b => mean (unif Chi) fun χ => mean (unif (Seed F M)) fun base =>
    mean (each cap (nonceSlot S)) fun m =>
      mean (each cap (attemptSlot S o planted b χ (fun k => (m k).1) fun k => (m k).2)) fun t =>
        φ (fromSlots S b χ base m t)

theorem freshPieces_at (x : Fin cap → NoncePiece) (k : Fin cap) : S.freshPieces x k = S.freshPieces (fun _ => x k) k := by
  funext L
  unfold Setting.freshPieces Setting.seeds
  split
  · rfl
  · split
    · rfl
    · rw [Setting.hidden_nonce, Setting.hidden_nonce]; rfl
theorem w1At_at (hOk : S.Ok) {x x' : Fin cap → NoncePiece} (hx : ∀ k : Fin cap, k.val < S.rq.plan.fresh → x k = x' k)
    (p : Fin cap → AttemptPiece) {a : Fin cap} (ha : a.val < S.rq.plan.attempts.length) :
    S.w1At (shell x p) a = wAt S x' a (p a) := Setting.Agree.w1At hOk hx ha rfl

/-- A uniform one-time key, fitted under another matrix to its own tags with a uniform `Δ`, is uniform. -/
theorem mean_refit (χ χ' : Chi) (v : ModPair) (η : Eta) (g : AttemptKey M → ℝ≥0∞) :
    (mean (unif (AttemptKey M)) fun κ => mean (unif M.F) fun Δ => g (keyFor χ v η (attemptTags χ' κ v η) Δ)) =
      mean (unif (AttemptKey M)) g := by
  have h := congrArg (mean · fun T => mean (unif M.F) fun Δ => g (keyFor χ v η T Δ)) (attemptTagsUniform M χ' v η)
  simp only [mean_map] at h
  refine h.trans ((mean_comm _ _ _).trans ?_)
  exact ((mean_unif_congr (attemptEquiv M χ v η).symm g).symm.trans
    (mean_unif_prod fun z : M.F × AttemptTags M => g (keyFor χ v η z.2 z.1))).symm

/-- The kernel's values of one slot of an attempt, from the waiting values `t` and the kernel's draws `d`. -/
def kernelSlot (b : BatchKey) (χ : Chi) (xw xs : Fin cap → NoncePiece) (a : Fin cap) (t : Trip M)
    (d : AttemptPiece × M.F × Eta × AttemptKey M) : Trip M × Trip M :=
  (if Recorded planted S.rq a then t else 0,
    if a.val < S.rq.plan.attempts.length then fitted S o b χ xw xs a t d.1 d.2.1 else (d.1, d.2.2))
theorem kernelSlot_law (b : BatchKey) (χ : Chi) (xw xs : Fin cap → NoncePiece) (a : Fin cap) :
    ((unif (Trip M)).bind fun t => (unif (AttemptPiece × M.F × Eta × AttemptKey M)).map
      (kernelSlot S o planted b χ xw xs a t)) = attemptSlot S o planted b χ xw xs a := by
  refine ext_mean fun φ => ?_
  unfold kernelSlot attemptSlot
  by_cases hr : Recorded planted S.rq a
  · simp only [if_pos hr, if_pos hr.1, mean_bind, mean_map, mean_unif_prod, mean_const]
  · by_cases ha : a.val < S.rq.plan.attempts.length
    · simp only [if_neg hr, if_pos ha, mean_bind, mean_map, mean_unif_prod, mean_const, fitted]
      have e (P : AttemptPiece) : (mean (unif Eta) fun e => mean (unif (AttemptKey M)) fun κ => mean (unif AttemptPiece) fun p =>
          mean (unif M.F) fun Δ => φ (0, p, wAt S xw a P + e - wAt ({ S with old := o } : Setting F M) xs a p,
            keyFor χ (S.tagValue a) (S.ownEta a) (attemptTags b.1 κ (S.tagValue a) (S.ownEta a)) Δ)) =
          mean (unif AttemptPiece) fun p => mean (unif Eta) fun e => mean (unif (AttemptKey M)) fun κ => φ (0, p, e, κ) := by
        refine (mean_congr _ fun e _ => mean_comm _ _ _).trans ((mean_comm _ _ _).trans (mean_congr _ fun p _ => ?_))
        refine (mean_congr _ fun e _ => mean_refit χ b.1 _ _ fun κ =>
          φ (0, p, wAt S xw a P + e - wAt ({ S with old := o } : Setting F M) xs a p, κ)).trans ?_
        exact mean_unif_equiv ((Equiv.addLeft (wAt S xw a P)).trans
          (Equiv.subRight (wAt ({ S with old := o } : Setting F M) xs a p)))
          fun e => mean (unif (AttemptKey M)) fun κ => φ (0, p, e, κ)
      simp only [mean_unif_prod] at e
      simp only [e, mean_const]
    · simp only [if_neg hr, if_neg ha, mean_bind, mean_map, mean_unif_prod, mean_const]

theorem nonceSlot_law (k : Fin cap) : ((unif NoncePiece).bind fun x =>
    (given (unif NoncePiece) fun y => k.val < S.rq.plan.fresh → gAt S k y = gAt S k x).map
      fun y => (if k.val < S.rq.plan.fresh then x else 0, y)) = nonceSlot S k := by
  unfold nonceSlot
  by_cases hk : k.val < S.rq.plan.fresh
  · simp only [if_pos hk, hk, forall_const, if_true]
  · simp only [if_neg hk, Posterior.given_true (unif NoncePiece) fun _ h => absurd h hk, PMF.bind_const]

theorem mean_kernel_zip (g : Fin cap → Vec 5 (ZMod 8)) (U : Tags M) (w : Fin cap → Eta) (ψ : Fields M → ℝ≥0∞) :
    mean (S.kernel g U w) ψ = mean (unif Chi) fun χ => mean (given (unif (Fin cap → NoncePiece)) (S.FreshFits g)) fun x =>
      mean (unif (Fin cap → AttemptPiece × M.F × Eta × AttemptKey M)) fun d =>
        ψ ⟨x, fun a => (d a).1, S.kernelEta w x (fun a => (d a).1) fun a => (d a).2.2.1,
          (S.fitKeys U (χ, fun a => (d a).2.1, fun a => (d a).2.2.2)).1,
          (S.fitKeys U (χ, fun a => (d a).2.1, fun a => (d a).2.2.2)).2⟩ := by
  simp only [Setting.kernel, mean_bind', mean_pure']
  refine mean_congr _ fun χ _ => mean_congr _ fun x _ => Eq.symm ?_
  exact (mean_unif_zip _).trans (mean_congr _ fun p _ => (mean_unif_zip _).trans
    (mean_congr _ fun Δ _ => (mean_unif_zip _).trans rfl))

theorem mean_rotate {α β γ δ ε : Type} (p₁ : PMF α) (p₂ : PMF β) (p₃ : PMF γ) (p₄ : PMF δ) (p₅ : PMF ε)
    (G : α → β → γ → δ → ε → ℝ≥0∞) :
    (mean p₁ fun a => mean p₂ fun b => mean p₃ fun c => mean p₄ fun d => mean p₅ fun e => G a b c d e) =
      mean p₂ fun b => mean p₅ fun e => mean p₃ fun c => mean p₁ fun a => mean p₄ fun d => G a b c d e := by
  refine (mean_comm _ _ _).trans (mean_congr _ fun b _ => (mean_comm _ _ _).trans ?_)
  refine Eq.trans (mean_congr _ fun c _ => (mean_congr _ fun a _ => mean_comm _ _ _).trans (mean_comm _ _ _)) ?_
  exact mean_comm _ _ _

/-- The fields that the kernel gives at the view of the waiting values, slot by slot. -/
theorem kernel_fields (hOk : S.Ok) (b : BatchKey) (χ : Chi) (xw xs : Fin cap → NoncePiece) (t : Fin cap → Trip M)
    (d : Fin cap → AttemptPiece × M.F × Eta × AttemptKey M) :
    (⟨xs, fun a => (d a).1, ({ S with old := o } : Setting F M).kernelEta (fieldView S (fieldsOf xw b t)).2.2 xs
        (fun a => (d a).1) fun a => (d a).2.2.1,
      (({ S with old := o } : Setting F M).fitKeys (fieldView S (fieldsOf xw b t)).2.1
        (χ, fun a => (d a).2.1, fun a => (d a).2.2.2)).1,
      (({ S with old := o } : Setting F M).fitKeys (fieldView S (fieldsOf xw b t)).2.1
        (χ, fun a => (d a).2.1, fun a => (d a).2.2.2)).2⟩ : Fields M) =
    fieldsOf xs (χ, keyMasks χ S.key (keyTags b S.key)) fun a =>
      (kernelSlot S o planted b χ (fun k => if k.val < S.rq.plan.fresh then xw k else 0) xs a (t a) (d a)).2 := by
  rw [fieldView_eq, Setting.tags_eq]
  unfold fieldsOf kernelSlot
  dsimp only
  congr 1
  · funext a
    split <;> rfl
  · funext a
    by_cases ha : a.val < S.rq.plan.attempts.length
    · refine (if_pos ha).trans ?_
      beta_reduce
      rw [if_pos ha, if_pos ha, w1At_at S hOk (x' := fun k => if k.val < S.rq.plan.fresh then xw k else 0)
        (fun k hk => (if_pos hk).symm) _ ha, w1At_at ({ S with old := o } : Setting F M) hOk (fun _ _ => rfl) _ ha]
      show _ + (t a).2.1 + S.ownEta a - _ - S.ownEta a = _ + (t a).2.1 - _
      abel
    · refine (if_neg ha).trans ?_
      rw [if_neg ha]
  · funext a
    by_cases ha : a.val < S.rq.plan.attempts.length
    · refine (if_pos ha).trans ?_
      rw [if_pos ha]
      exact congrArg (fun T => keyFor χ (S.tagValue a) (S.ownEta a) T (d a).2.1) (if_pos ha)
    · refine (if_neg ha).trans ?_
      rw [if_neg ha]

theorem trim_fieldsOf (rq : Request) (x : Fin cap → NoncePiece) (b : BatchKey) (t : Fin cap → Trip M) :
    trim planted rq (fieldsOf x b t) =
      fieldsOf (fun k => if k.val < rq.plan.fresh then x k else 0) b fun a => if Recorded planted rq a then t a else 0 := by
  unfold trim fieldsOf Recorded
  dsimp only
  congr 1 <;> funext a <;> split <;> rfl

/-- **The law of planting, slot by slot.** -/
theorem plant_slots (hOk : S.Ok) (φ : Seed F M × Fields M → ℝ≥0∞) :
    mean ((unif (Fields M)).bind fun ω => (({ S with old := o } : Setting F M).kernel (fieldView S ω).1 (fieldView S ω).2.1
      (fieldView S ω).2.2).bind fun θ => (unif (Seed F M)).map fun base => (base.withFields θ, trim planted S.rq ω)) φ =
      slots S o planted φ := by
  simp only [mean_bind, mean_map, mean_kernel_zip]
  rw [mean_unif_fieldsOf]
  refine mean_congr _ fun b _ => ?_
  have fits (xw : Fin cap → NoncePiece) (t : Fin cap → Trip M) :
      given (unif (Fin cap → NoncePiece)) (({ S with old := o } : Setting F M).FreshFits (fieldView S (fieldsOf xw b t)).1) =
        each cap fun k => given (unif NoncePiece) fun y => k.val < S.rq.plan.fresh → gAt S k y = gAt S k (xw k) := by
    rw [← given_each _ fun k => ⟨xw k, fun _ => rfl⟩]
    refine congrArg _ (funext fun x => propext (forall_congr' fun k => forall_congr' fun hk => ?_))
    have e₁ : Nunatak.gOf (({ S with old := o } : Setting F M).freshPieces x k) = gAt S k (x k) :=
      congrArg _ ((freshPieces_old S o x k).trans (freshPieces_at S x k))
    have e₂ : (fieldView S (fieldsOf xw b t)).1 k = gAt S k (xw k) := by
      rw [fieldView_eq]
      exact (if_pos hk).trans (congrArg _ (freshPieces_at S xw k))
    rw [e₁, e₂]
  simp only [fits, kernel_fields S o planted hOk, trim_fieldsOf]
  refine (mean_congr _ fun xw _ => mean_rotate _ _ _ _ _ _).trans ?_
  refine (mean_comm _ _ _).trans (mean_congr _ fun χ _ => (mean_comm _ _ _).trans (mean_congr _ fun base _ => ?_))
  rw [← funext (nonceSlot_law S), ← mean_each_mix, Ladder.each_unif]
  refine mean_congr _ fun xw _ => mean_congr _ fun xs _ => ?_
  rw [← funext (kernelSlot_law S o planted b χ _ _), ← mean_unif_mix]
  rfl
end Slots
end Nunatak.Engine.Assemble
