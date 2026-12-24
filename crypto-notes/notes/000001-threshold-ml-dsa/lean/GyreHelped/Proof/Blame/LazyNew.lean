import GyreHelped.Proof.Blame.LazySteps
/-! # Public blame: new attempts and new batches under the kernel

A new attempt draws pads; a new batch draws keys and pads. Refilling the keys changes the pads that the kernel solves, by a
shift that depends on the keys and the rows, and a uniform pad absorbs the shift. So these steps too are mixtures of
refills. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (shamir weight)
open scoped BigOperators

variable {N r : ℕ}

/-- The rows that a new attempt draws, as the true preprocessing computes them. -/
def rowsAt (A : Mat) (d : Vec 6 Fq) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (e : Pair) : Row → Vec 6 Fq
  | .digits => digits d (rounded d (scaled A xi (image A e) u) u)
  | .nonce => toRow xi
  | .rounding => scaled A xi (image A e) u - 2 • A.app xi
  | .mask => toRow (modq e.1)

section Append
variable {Γ : Setting N}

theorem hidS_append {B : Batch N r} {t : Attempt N r} (ht : ∀ i row, t.took i row = none) (i : Fin N) :
    HidS Γ { B with attempts := B.attempts ++ [t] } i ↔ HidS Γ B i := by
  unfold HidS
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h a t₀ h₀ => ?_, fun h a t₀ h₀ => ?_⟩
  · exact h a t₀ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₀).1]; exact h₀)
  · rw [List.getElem?_append] at h₀
    split at h₀
    · exact h a t₀ h₀
    · rw [List.getElem?_singleton] at h₀
      split at h₀
      · cases h₀; intro row M hM; simp [ht] at hM
      · simp at h₀

theorem hidC_append {B : Batch N r} {t : Attempt N r} (ht : ∀ j row, t.got j row = none) :
    HidC Γ { B with attempts := B.attempts ++ [t] } ↔ HidC Γ B := by
  unfold HidC
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h a t₀ h₀ => ?_, fun h a t₀ h₀ => ?_⟩
  · exact h a t₀ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₀).1]; exact h₀)
  · rw [List.getElem?_append] at h₀
    split at h₀
    · exact h a t₀ h₀
    · rw [List.getElem?_singleton] at h₀
      split at h₀
      · cases h₀; intro j row m hm; simp [ht] at hm
      · simp at h₀

theorem fillB_append {B : Batch N r} {K K' : BKeys N r} {t : Attempt N r} (ht : ∀ i row, t.took i row = none)
    (hg : ∀ j row, t.got j row = none) :
    fillB Γ { fillB Γ B K with attempts := (fillB Γ B K).attempts ++ [t] } K' =
      { fillB Γ B K' with attempts := (fillB Γ B K').attempts ++ [fillA Γ B K' t] } := by
  have hs : ∀ i, HidS Γ { fillB Γ B K with attempts := (fillB Γ B K).attempts ++ [t] } i ↔ HidS Γ (fillB Γ B K) i :=
    hidS_append ht
  have hc : HidC Γ { fillB Γ B K with attempts := (fillB Γ B K).attempts ++ [t] } ↔ HidC Γ (fillB Γ B K) :=
    hidC_append hg
  rw [fillB_update (B := fillB Γ B K) (B' := { fillB Γ B K with attempts := (fillB Γ B K).attempts ++ [t] }) K' rfl rfl
    rfl rfl hs hc, fillB_fillB]
  simp only [List.map_append, List.map_singleton, fillB_attempts, List.map_map]
  congr 1
  congr 1
  · refine List.map_congr_left fun t₀ _ => ?_
    simp only [Function.comp]
    exact fillA_fillA
  · rw [fillA_congr (B := fillB Γ B K) (B' := B) rfl (fun i => (hidS_fill i).symm) hidC_fill.symm]

theorem fillB_append' {B Bk Bk' : Batch N r} {K K' : BKeys N r} (hBk : Bk = fillB Γ B K) (hBk' : Bk' = fillB Γ B K')
    {t : Attempt N r} (ht : ∀ i row, t.took i row = none) (hg : ∀ j row, t.got j row = none) :
    fillB Γ { Bk with attempts := Bk.attempts ++ [t] } K' = { Bk' with attempts := Bk'.attempts ++ [fillA Γ B K' t] } := by
  subst hBk hBk'; exact fillB_append ht hg
end Append


section Shift
variable (Γ : Setting N)

/-- The pads of a new attempt moved so that its corrections under the keys `K'` are those under `K`. -/
def shiftS (B : Batch N r) (K K' : BKeys N r) (rows : Row → Vec 6 Fq) (sg : Fin N → SignerAtt N r) :
    Fin N → SignerAtt N r := fun i =>
  if HidS Γ B i then ⟨(sg i).dealt, fun row => (sg i).pads row + mac (K.1 i) (rows row) - mac (K'.1 i) (rows row)⟩
  else sg i

/-- The coordinator's pads of a new attempt moved in the same way. -/
def shiftC (B : Batch N r) (K K' : BKeys N r) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) : CoordAtt N r :=
  if HidC Γ B then fun j row => if j ∈ B.S then co j row +
      (mac K.2.1 ((sg j).dealt row).1 + macTags K.2.2 B.S ((sg j).dealt row).2.1) -
      (mac K'.2.1 ((sg j).dealt row).1 + macTags K'.2.2 B.S ((sg j).dealt row).2.1) else co j row
  else co

/-- A new attempt with no records. -/
def newAtt (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (pub : AttPub N r) : Attempt N r :=
  ⟨d, sg, co, pub, none, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩

theorem shiftS_dealt (B : Batch N r) (K K' : BKeys N r) (rows : Row → Vec 6 Fq) (sg : Fin N → SignerAtt N r) (j : Fin N) :
    (shiftS Γ B K K' rows sg j).dealt = (sg j).dealt := by
  unfold shiftS; split <;> rfl

theorem AttPub.ext' {p p' : AttPub N r} (h1 : p.handed = p'.handed) (h2 : p.corr = p'.corr) (h3 : p.corr0 = p'.corr0) :
    p = p' := by
  cases p; cases p'; simp_all

theorem attPub_corr (B : Batch N r) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (X : Row → Vec 6 Fq) (i : Fin N)
    (row : Row) : (attPub B sg co X).corr i row =
      if i ∈ B.S then mac (B.sg i).key (X row) + (sg i).pads row - ∑ j ∈ B.S, ((sg j).dealt row).2.1 i else 0 := rfl
theorem attPub_corr0 (B : Batch N r) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (X : Row → Vec 6 Fq) (j : Fin N)
    (row : Row) : (attPub B sg co X).corr0 j row =
      if j ∈ B.S then mac B.co.key ((sg j).dealt row).1 + macTags B.co.tagKey B.S ((sg j).dealt row).2.1 +
        co j row - ((sg j).dealt row).2.2 else 0 := rfl
theorem attPub_handed (B : Batch N r) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (X : Row → Vec 6 Fq) (row : Row) :
    (attPub B sg co X).handed row = X row - ∑ j ∈ B.S, ((sg j).dealt row).1 := rfl

theorem attPub_shift (B : Batch N r) (K K' : BKeys N r) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
    (rows : Row → Vec 6 Fq) : attPub (fillB Γ B K) sg co rows =
      attPub (fillB Γ B K') (shiftS Γ B K K' rows sg) (shiftC Γ B K K' sg co) rows := by
  have hd : ∀ j, (shiftS Γ B K K' rows sg j).dealt = (sg j).dealt := shiftS_dealt Γ B K K' rows sg
  refine AttPub.ext' (funext fun row => ?_) (funext fun i => funext fun row => ?_) (funext fun j => funext fun row => ?_)
  · rw [attPub_handed, attPub_handed, fillB_S, fillB_S]; simp only [hd]
  · rw [attPub_corr, attPub_corr, fillB_S, fillB_S]
    simp only [hd]
    by_cases hi : i ∈ B.S
    · rw [if_pos hi, if_pos hi]
      by_cases h : HidS Γ B i
      · rw [fillB_sg_pos h, fillB_sg_pos h]
        have e : (shiftS Γ B K K' rows sg i).pads row = (sg i).pads row + mac (K.1 i) (rows row) - mac (K'.1 i) (rows row) := by
          unfold shiftS; rw [if_pos h]
        rw [e]; abel
      · rw [fillB_sg_neg h, fillB_sg_neg h]
        have e : shiftS Γ B K K' rows sg i = sg i := by unfold shiftS; rw [if_neg h]
        rw [e]
    · rw [if_neg hi, if_neg hi]
  · rw [attPub_corr0, attPub_corr0, fillB_S, fillB_S]
    simp only [hd]
    by_cases hj : j ∈ B.S
    · rw [if_pos hj, if_pos hj]
      by_cases h : HidC Γ B
      · rw [fillB_co_pos h, fillB_co_pos h]
        have e : shiftC Γ B K K' sg co j row = co j row +
            (mac K.2.1 ((sg j).dealt row).1 + macTags K.2.2 B.S ((sg j).dealt row).2.1) -
            (mac K'.2.1 ((sg j).dealt row).1 + macTags K'.2.2 B.S ((sg j).dealt row).2.1) := by
          unfold shiftC; rw [if_pos h, if_pos hj]
        rw [e]; abel
      · rw [fillB_co_neg h, fillB_co_neg h]
        have e : shiftC Γ B K K' sg co = co := by unfold shiftC; rw [if_neg h]
        rw [e]
    · rw [if_neg hj, if_neg hj]

/-- **Filling a new attempt under other keys** gives the attempt with moved pads, and the same public values. -/
theorem fillA_new (B : Batch N r) (K K' : BKeys N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
    (rows : Row → Vec 6 Fq) :
    fillA Γ B K' (newAtt d sg co (attPub (fillB Γ B K) sg co rows)) =
      newAtt d (shiftS Γ B K K' rows sg) (shiftC Γ B K K' sg co)
        (attPub (fillB Γ B K') (shiftS Γ B K K' rows sg) (shiftC Γ B K K' sg co) rows) := by
  have hd : ∀ j, (shiftS Γ B K K' rows sg j).dealt = (sg j).dealt := shiftS_dealt Γ B K K' rows sg
  have hpub := attPub_shift Γ B K K' sg co rows
  refine Attempt.ext' rfl ?_ ?_ hpub rfl rfl rfl rfl rfl
  · funext i
    by_cases h : HidS Γ B i
    · rw [fillA_sg_pos h]
      have e : shiftS Γ B K K' rows sg i =
          ⟨(sg i).dealt, fun row => (sg i).pads row + mac (K.1 i) (rows row) - mac (K'.1 i) (rows row)⟩ := by
        unfold shiftS; rw [if_pos h]
      show SignerAtt.mk (sg i).dealt (padsOf B (newAtt d sg co (attPub (fillB Γ B K) sg co rows)) i (K'.1 i)) =
        shiftS Γ B K K' rows sg i
      rw [e]
      refine congrArg (SignerAtt.mk (sg i).dealt) (funext fun row => ?_)
      unfold padsOf rowsOf
      simp only [newAtt]
      rw [attPub_corr, attPub_handed, fillB_S, if_pos (mem_sdiff.1 h.1).1, fillB_sg_pos h, sub_add_cancel]
      abel
    · rw [fillA_sg_neg h]
      show sg i = shiftS Γ B K K' rows sg i
      unfold shiftS; rw [if_neg h]
  · by_cases h : HidC Γ B
    · rw [fillA_co_pos h]
      show coOf B (newAtt d sg co (attPub (fillB Γ B K) sg co rows)) K'.2 = shiftC Γ B K K' sg co
      funext j row
      unfold coOf shiftC
      rw [if_pos h]
      simp only [newAtt]
      by_cases hj : j ∈ B.S
      · rw [if_pos hj, if_pos hj, attPub_corr0, fillB_S, if_pos hj, fillB_co_pos h]
        abel
      · rw [if_neg hj, if_neg hj]
    · rw [fillA_co_neg h]
      show co = shiftC Γ B K K' sg co
      unfold shiftC; rw [if_neg h]
end Shift

section PrepLaw
open LowerBounds.Exact (law)
open scoped ENNReal
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

/-- Shifting the pads of the signers' coins keeps their law. -/
theorem mean_draw_shift (c : Fin N → Row → Tag r) (g : (Fin N → SignerAtt N r) → ℝ≥0∞) :
    mean (SignerAtt.draw N r) (fun sg => g fun j => ⟨(sg j).dealt, fun row => (sg j).pads row + c j row⟩) =
      mean (SignerAtt.draw N r) g := by
  unfold SignerAtt.draw
  simp only [mean_bind', mean_pure', mean_bind, mean_pure]
  refine mean_congr _ fun dealt _ => ?_
  exact mean_unif_equiv (Equiv.addRight c) (fun pads => g fun j => ⟨dealt j, pads j⟩)

/-- Shifting the coordinator's pads keeps their law. -/
theorem mean_co_shift (c : CoordAtt N r) (g : CoordAtt N r → ℝ≥0∞) :
    mean (unif (CoordAtt N r)) (fun co => g (co + c)) = mean (unif (CoordAtt N r)) g :=
  mean_unif_equiv (Equiv.addRight c) g

theorem mean_comm3 {α β γ δ : Type} (p : PMF α) (p₁ : PMF β) (p₂ : PMF γ) (p₃ : PMF δ)
    (h : α → β → γ → δ → ℝ≥0∞) :
    mean p (fun a => mean p₁ fun x => mean p₂ fun y => mean p₃ fun z => h a x y z) =
      mean p₁ fun x => mean p₂ fun y => mean p₃ fun z => mean p fun a => h a x y z := by
  rw [mean_comm]; refine mean_congr _ fun x _ => ?_
  rw [mean_comm]; refine mean_congr _ fun y _ => ?_
  rw [mean_comm]
end PrepLaw

section PrepStep
open LowerBounds.Exact (law)
open scoped ENNReal
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

/-- The result of a new attempt in batch `b` of the state, from the coins that the step draws. -/
def outP (st : State N r) (X : Hidden) (b : ℕ) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r)
    (co : CoordAtt N r) (hon : Bool) (sg₀ : Fin N → SignerAtt N r) (co₀ : CoordAtt N r) (xi : Vec 5 Fq)
    (u : Vec 6 (ZMod 16)) (e : Pair) : Option (AttPub N r) × (State N r × Hidden) :=
  let sgF := fun j => if j ∈ Γ.C then sg j else sg₀ j
  let coF := if hon then co₀ else co
  let rows := rowsAt A d xi u e
  (some (attPub B sgF coF rows), st.set b { B with attempts := B.attempts ++ [newAtt d sgF coF (attPub B sgF coF rows)] },
    update X (b, B.attempts.length) rows)

theorem law_prepare (st : State N r) (X : Hidden) (b : ℕ) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r)
    (co : CoordAtt N r) (B : Batch N r) (hb : st[b]? = some B) (hB : ∀ j, B.bindings j = []) :
    law (parties up Γ (trueEngine A sh) (.inr (.prepare b d sg co)) (st, X)) =
      (SignerAtt.draw N r).bind fun sg₀ => (unif (CoordAtt N r)).bind fun co₀ => (unif (Vec 5 Fq)).bind fun xi =>
        (unif (Vec 6 (ZMod 16))).bind fun u => maskKey.bind fun e =>
          PMF.pure (outP Γ A st X b B d sg co B.honest sg₀ co₀ xi u e) := by
  simp only [parties, hb, hB, implies_true, if_true, trueEngine]
  simp only [LowerBounds.Exact.law_sample_bind, LowerBounds.Exact.law_bind, LowerBounds.Exact.law_pure, LowerBounds.Exact.law_sample,
    PMF.bind_bind, PMF.pure_bind]
  rfl
end PrepStep

section PrepComm
open LowerBounds.Exact (law)
open scoped ENNReal
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

/-- The move of the signers' pads that refilling makes. -/
def padShift (B : Batch N r) (K K' : BKeys N r) (rows : Row → Vec 6 Fq) : Fin N → Row → Tag r := fun j row =>
  if HidS Γ B j then mac (K.1 j) (rows row) - mac (K'.1 j) (rows row) else 0
/-- The move of the coordinator's pads that refilling makes. -/
def coShift (B : Batch N r) (K K' : BKeys N r) (sgF : Fin N → SignerAtt N r) : CoordAtt N r := fun j row =>
  if HidC Γ B ∧ j ∈ B.S then (mac K.2.1 ((sgF j).dealt row).1 + macTags K.2.2 B.S ((sgF j).dealt row).2.1) -
    (mac K'.2.1 ((sgF j).dealt row).1 + macTags K'.2.2 B.S ((sgF j).dealt row).2.1) else 0

theorem outP_refill (st : State N r) (X : Hidden) (b : ℕ) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r)
    (co : CoordAtt N r) (K K' : ℕ → BKeys N r) (sg₀ : Fin N → SignerAtt N r) (co₀ : CoordAtt N r) (xi : Vec 5 Fq)
    (u : Vec 6 (ZMod 16)) (e : Pair) (hC : ∀ j, HidS Γ B j → j ∉ Γ.C) (hH : HidC Γ B → B.honest = true) :
    fillRes Γ K' (outP Γ A (fill Γ st K) X b (fillB Γ B (K b)) d sg co B.honest sg₀ co₀ xi u e) =
      outP Γ A (fill Γ st K') X b (fillB Γ B (K' b)) d sg co B.honest
        (fun j => ⟨(sg₀ j).dealt, fun row => (sg₀ j).pads row + padShift Γ B (K b) (K' b) (rowsAt A d xi u e) j row⟩)
        (co₀ + coShift Γ B (K b) (K' b) (fun j => if j ∈ Γ.C then sg j else sg₀ j)) xi u e := by
  set rows := rowsAt A d xi u e
  set sgF : Fin N → SignerAtt N r := fun j => if j ∈ Γ.C then sg j else sg₀ j
  set coF := if B.honest then co₀ else co
  have hS : shiftS Γ B (K b) (K' b) rows sgF =
      fun j => if j ∈ Γ.C then sg j else
        (⟨(sg₀ j).dealt, fun row => (sg₀ j).pads row + padShift Γ B (K b) (K' b) rows j row⟩ : SignerAtt N r) := by
    funext j
    unfold shiftS padShift
    by_cases h : HidS Γ B j
    · have hj := hC j h
      simp only [if_pos h, sgF, if_neg hj]
      exact congrArg (SignerAtt.mk (sg₀ j).dealt) (funext fun row => by abel)
    · simp only [if_neg h, sgF]
      split
      · rfl
      · simp
  have hCo : shiftC Γ B (K b) (K' b) sgF coF =
      if B.honest then co₀ + coShift Γ B (K b) (K' b) sgF else co := by
    unfold shiftC coShift
    by_cases h : HidC Γ B
    · have hh := hH h
      simp only [if_pos h, coF, if_pos hh]
      funext j row
      by_cases hj : j ∈ B.S
      · simp only [if_pos hj, Pi.add_apply, and_self, h, hj, true_and, if_true]; abel
      · simp [hj]
    · simp only [if_neg h, coF]
      split
      · funext j row; simp [h]
      · rfl
  unfold outP fillRes
  simp only
  rw [fill_set, fill_fill, fillB_append' (B := B) (K := K b) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl), fillA_new,
    attPub_shift Γ B (K b) (K' b) sgF coF rows, hS, hCo, fillB_length, fillB_length]
end PrepComm

section PrepMix
open LowerBounds.Exact (law)
open scoped ENNReal
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

/-- **A new attempt commutes with refilling in law.** -/
theorem prep_lawcomm (st : State N r) (X : Hidden) (b : ℕ) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r)
    (co : CoordAtt N r) (K K' : ℕ → BKeys N r) :
    (law (parties up Γ (trueEngine A sh) (.inr (.prepare b d sg co)) (fill Γ st K, X))).map (fillRes Γ K') =
      law (parties up Γ (trueEngine A sh) (.inr (.prepare b d sg co)) (fill Γ st K', X)) := by
  cases hb : st[b]? with
  | none =>
    have h1 : (fill Γ st K)[b]? = none := by rw [fill_get, hb]; rfl
    have h2 : (fill Γ st K')[b]? = none := by rw [fill_get, hb]; rfl
    simp only [parties, h1, h2, LowerBounds.Exact.law_pure, PMF.pure_map, fillRes, fill_fill]
  | some B =>
    have h1 : (fill Γ st K)[b]? = some (fillB Γ B (K b)) := by rw [fill_get, hb]; rfl
    have h2 : (fill Γ st K')[b]? = some (fillB Γ B (K' b)) := by rw [fill_get, hb]; rfl
    by_cases hB : ∀ j, B.bindings j = []
    · rw [law_prepare Γ sh up A _ X b d sg co _ h1 hB, law_prepare Γ sh up A _ X b d sg co _ h2 hB]
      refine ext_mean fun g => ?_
      simp only [mean_map, mean_bind, mean_pure, fillB_honest]
      simp only [outP_refill Γ A st X b B d sg co K K' _ _ _ _ _ (fun j h => (mem_sdiff.1 h.1).2) (fun h => h.1)]
      -- the coordinator's pads absorb their move
      have hco : ∀ sg₀ : Fin N → SignerAtt N r, ∀ F : CoordAtt N r → ℝ≥0∞,
          mean (unif (CoordAtt N r)) (fun co₀ => F (co₀ + coShift Γ B (K b) (K' b)
            (fun j => if j ∈ Γ.C then sg j else sg₀ j))) = mean (unif (CoordAtt N r)) F :=
        fun sg₀ F => mean_co_shift _ F
      set Gf := fun sg₀ co₀ xi u e => g (outP Γ A (fill Γ st K') X b (fillB Γ B (K' b)) d sg co B.honest sg₀ co₀ xi u e)
      set σ := fun (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (e : Pair) (sg₀ : Fin N → SignerAtt N r) (j : Fin N) =>
        (⟨(sg₀ j).dealt, fun row => (sg₀ j).pads row + padShift Γ B (K b) (K' b) (rowsAt A d xi u e) j row⟩ : SignerAtt N r)
      have e1 : ∀ sg₀ : Fin N → SignerAtt N r,
          (mean (unif (CoordAtt N r)) fun co₀ => mean (unif (Vec 5 Fq)) fun xi => mean (unif (Vec 6 (ZMod 16))) fun u =>
            mean maskKey fun e => Gf (σ xi u e sg₀) (co₀ + coShift Γ B (K b) (K' b)
              (fun j => if j ∈ Γ.C then sg j else sg₀ j)) xi u e) =
          mean (unif (CoordAtt N r)) fun co₀ => mean (unif (Vec 5 Fq)) fun xi => mean (unif (Vec 6 (ZMod 16))) fun u =>
            mean maskKey fun e => Gf (σ xi u e sg₀) co₀ xi u e :=
        fun sg₀ => hco sg₀ (fun co₀ => mean (unif (Vec 5 Fq)) fun xi => mean (unif (Vec 6 (ZMod 16))) fun u =>
          mean maskKey fun e => Gf (σ xi u e sg₀) co₀ xi u e)
      show (mean (SignerAtt.draw N r) fun sg₀ => mean (unif (CoordAtt N r)) fun co₀ => mean (unif (Vec 5 Fq)) fun xi =>
          mean (unif (Vec 6 (ZMod 16))) fun u => mean maskKey fun e => Gf (σ xi u e sg₀) (co₀ + coShift Γ B (K b) (K' b)
            (fun j => if j ∈ Γ.C then sg j else sg₀ j)) xi u e) =
        mean (SignerAtt.draw N r) fun sg₀ => mean (unif (CoordAtt N r)) fun co₀ => mean (unif (Vec 5 Fq)) fun xi =>
          mean (unif (Vec 6 (ZMod 16))) fun u => mean maskKey fun e => Gf sg₀ co₀ xi u e
      rw [mean_congr _ fun sg₀ _ => e1 sg₀, mean_comm, mean_comm (SignerAtt.draw N r)]
      refine mean_congr _ fun co₀ _ => ?_
      rw [mean_comm3 (SignerAtt.draw N r) (unif (Vec 5 Fq)) (unif (Vec 6 (ZMod 16))) maskKey
          (fun s xi u e => Gf (σ xi u e s) co₀ xi u e),
        mean_comm3 (SignerAtt.draw N r) (unif (Vec 5 Fq)) (unif (Vec 6 (ZMod 16))) maskKey
          (fun s xi u e => Gf s co₀ xi u e)]
      refine mean_congr _ fun xi _ => mean_congr _ fun u _ => mean_congr _ fun e _ => ?_
      exact mean_draw_shift (fun j row => padShift Γ B (K b) (K' b) (rowsAt A d xi u e) j row) (fun s => Gf s co₀ xi u e)
    · have h1' : ¬ ∀ j, (fillB Γ B (K b)).bindings j = [] := hB
      have h2' : ¬ ∀ j, (fillB Γ B (K' b)).bindings j = [] := hB
      simp only [parties, h1, h2, if_neg h1', if_neg h2', LowerBounds.Exact.law_pure, PMF.pure_map, fillRes, fill_fill]
end PrepMix

section LawMix
open LowerBounds.Exact (law)
variable (Γ : Setting N) {β : Type}

/-- **A step that commutes with refilling in law is a mixture of refills.** -/
theorem mix_of_lawcomm (host : State N r × Hidden → LowerBounds.Exact.Plain (β × (State N r × Hidden)))
    (z : State N r × Hidden)
    (hcomm : ∀ K K' : ℕ → BKeys N r, (law (host (fill Γ z.1 K, z.2))).map (fillRes Γ K') = law (host (fill Γ z.1 K', z.2)))
    (hlen : ∀ K, Leaves (fun v => v.2.1.length = z.1.length) (host (fill Γ z.1 K, z.2))) :
    ((kern Γ z).bind (fun s => law (host s))).bind (refill Γ) = (kern Γ z).bind (fun s => law (host s)) := by
  set G : (Fin z.1.length → BKeys N r) → PMF (β × (State N r × Hidden)) :=
    fun Kf => law (host (fill Γ z.1 (extK Kf), z.2))
  have hk : (kern Γ z).bind (fun s => law (host s)) = (unif _).bind G := by
    unfold kern kernAt; rw [PMF.bind_map]; rfl
  rw [hk, PMF.bind_bind]
  have step : ∀ Kf, (G Kf).bind (refill Γ) = (unif (Fin z.1.length → BKeys N r)).bind G := fun Kf => by
    have e1 : ∀ v ∈ (G Kf).support, refill Γ v =
        (unif (Fin z.1.length → BKeys N r)).map fun Kf' => fillRes Γ (extK Kf') v := by
      intro v hv
      rw [refill_eq Γ v (leaves_law' (hlen _) v hv)]; rfl
    rw [bind_congr_supp _ e1]
    simp only [PMF.map]
    rw [PMF.bind_comm]
    congr 1; funext Kf'
    exact (hcomm (extK Kf) (extK Kf'))
  simp only [step, PMF.bind_const]
end LawMix

section PrepMix2
open LowerBounds.Exact (law)
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

/-- **A new attempt is a mixture of refills.** -/
theorem mix_prepare (z : State N r × Hidden) (b : ℕ) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) :
    ((kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.prepare b d sg co)) s))).bind (refill Γ) =
      (kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.prepare b d sg co)) s)) :=
  mix_of_lawcomm Γ _ z (fun K K' => prep_lawcomm Γ sh up A z.1 z.2 b d sg co K K')
    (fun K => leaves_mono'' (parties_length Γ up _ (.prepare b d sg co) rfl _) fun v h => by rw [h, fill_length])
end PrepMix2

section BatchKeys
open scoped ENNReal

/-- Swapping the coordinates in `P` between two functions. -/
def swapP {ι α : Type} (P : ι → Prop) [DecidablePred P] :
    (ι → α) × (ι → α) ≃ (ι → α) × (ι → α) where
  toFun p := (fun j => if P j then p.2 j else p.1 j, fun j => if P j then p.1 j else p.2 j)
  invFun p := (fun j => if P j then p.2 j else p.1 j, fun j => if P j then p.1 j else p.2 j)
  left_inv p := by ext j <;> simp only <;> split <;> rfl
  right_inv p := by ext j <;> simp only <;> split <;> rfl

/-- Drawing two keys and keeping one of them at each coordinate of `P` keeps the uniform law. -/
theorem mean_mix {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (P : ι → Prop) [DecidablePred P]
    (G : (ι → α) → ℝ≥0∞) :
    mean (unif (ι → α)) (fun a => mean (unif (ι → α)) fun a' => G fun j => if P j then a' j else a j) =
      mean (unif (ι → α)) G := by
  have e1 := mean_unif_prod (α := ι → α) (β := ι → α) (fun p => G (swapP (α := α) P p).1)
  have e2 := mean_unif_equiv (swapP (α := α) P) (fun p => G p.1)
  have e3 := mean_unif_prod (α := ι → α) (β := ι → α) (fun p => G p.1)
  simp only [mean_const] at e3
  rw [← e3, ← e2, e1]; rfl
end BatchKeys

section NewBatch
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

theorem BatchPub.ext' {p p' : BatchPub N r} (h1 : p.delta = p'.delta) (h2 : p.keyCorr = p'.keyCorr)
    (h3 : p.keyCorr0 = p'.keyCorr0) : p = p' := by
  cases p; cases p'; simp_all

/-- The batch that a new batch step makes, from the coins that it draws. -/
def newB (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r)
    (sg₀ : Fin N → SignerBatch N r) (co₀ : CoordBatch N r) : Batch N r :=
  let sgF := fun j => if j ∈ Γ.C then sg j else sg₀ j
  let coF := if honest then co₀ else co
  ⟨S, honest, sgF, coF, loadPub S sgF coF sh, [], [], fun _ => [], 0, fun _ => none⟩

theorem hidS_newB (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r)
    (sg₀ : Fin N → SignerBatch N r) (co₀ : CoordBatch N r) (i : Fin N) :
    HidS Γ (newB Γ sh S honest sg co sg₀ co₀) i ↔ i ∈ S \ Γ.C := by
  unfold HidS newB; simp

theorem hidC_newB (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r)
    (sg₀ : Fin N → SignerBatch N r) (co₀ : CoordBatch N r) :
    HidC Γ (newB Γ sh S honest sg co sg₀ co₀) ↔ honest = true := by
  unfold HidC newB; simp

/-- The row of the key tags' `k`-th correction, as loading computes it. -/
def keyRow (S : Finset (Fin N)) (sgF : Fin N → SignerBatch N r) (k : Fin 256) : Vec 6 Fq :=
  toRow (scale (Pi.single k 1) (∑ j ∈ S, weight S j • (sgF j).rho))
/-- The coordinator's row for signer `j`'s key tags. -/
def keyRow0 (S : Finset (Fin N)) (sgF : Fin N → SignerBatch N r) (j : Fin N) (k : Fin 256) : Vec 6 Fq :=
  toRow (scale (Pi.single k 1) (weight S j • (sgF j).rho))

/-- The signers' coins after refilling: new keys at the hidden signers, with the pads moved. -/
def sgMix (S : Finset (Fin N)) (sg : Fin N → SignerBatch N r) (sg₀ : Fin N → SignerBatch N r) (k1 : Fin N → Key r) :
    Fin N → SignerBatch N r := fun i =>
  if i ∈ S \ Γ.C then ⟨(sg₀ i).rho, (sg₀ i).keyTags, k1 i, fun kk => (sg₀ i).keyPads kk +
    (mac (sg₀ i).key (keyRow S (fun j => if j ∈ Γ.C then sg j else sg₀ j) kk) -
      mac (k1 i) (keyRow S (fun j => if j ∈ Γ.C then sg j else sg₀ j) kk))⟩
  else sg₀ i

/-- The coordinator's coins after refilling. -/
def coMix (S : Finset (Fin N)) (sgF : Fin N → SignerBatch N r) (co₀ : CoordBatch N r) (k2 : CKey N r) :
    CoordBatch N r :=
  ⟨k2.1, k2.2, fun j kk => if j ∈ S then co₀.keyPads j kk +
    ((mac co₀.key (keyRow0 S sgF j kk) + macTags co₀.tagKey S ((sgF j).keyTags kk).1) -
      (mac k2.1 (keyRow0 S sgF j kk) + macTags k2.2 S ((sgF j).keyTags kk).1)) else co₀.keyPads j kk⟩

theorem sgMix_rho (S : Finset (Fin N)) (sg sg₀ : Fin N → SignerBatch N r) (k1 : Fin N → Key r) (j : Fin N) :
    (sgMix Γ S sg sg₀ k1 j).rho = (sg₀ j).rho ∧ (sgMix Γ S sg sg₀ k1 j).keyTags = (sg₀ j).keyTags := by
  unfold sgMix; split <;> exact ⟨rfl, rfl⟩

/-- **Filling a new batch with keys `k`** gives the batch of the mixed coins. -/
theorem fillB_newB (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r)
    (sg₀ : Fin N → SignerBatch N r) (co₀ : CoordBatch N r) (k : BKeys N r) :
    fillB Γ (newB Γ sh S honest sg co sg₀ co₀) k = newB Γ sh S honest sg co (sgMix Γ S sg sg₀ k.1)
      (if honest then coMix S (fun j => if j ∈ Γ.C then sg j else sg₀ j) co₀ k.2 else co₀) := by
  set sgF : Fin N → SignerBatch N r := fun j => if j ∈ Γ.C then sg j else sg₀ j
  set sgF' : Fin N → SignerBatch N r := fun j => if j ∈ Γ.C then sg j else sgMix Γ S sg sg₀ k.1 j
  have hrho : ∀ j, (sgF' j).rho = (sgF j).rho ∧ (sgF' j).keyTags = (sgF j).keyTags := fun j => by
    simp only [sgF', sgF]; split
    · exact ⟨rfl, rfl⟩
    · exact sgMix_rho Γ S sg sg₀ k.1 j
  have hrow : ∀ kk, keyRow S sgF' kk = keyRow S sgF kk := fun kk => by
    unfold keyRow; simp only [fun j => (hrho j).1]
  have hrow0 : ∀ j kk, keyRow0 S sgF' j kk = keyRow0 S sgF j kk := fun j kk => by
    unfold keyRow0; rw [(hrho j).1]
  have hsg : ∀ i, (if i ∈ S \ Γ.C then { sgF i with key := k.1 i, keyPads := keyPadsOf (newB Γ sh S honest sg co sg₀ co₀) i (k.1 i) }
      else sgF i) = sgF' i := fun i => by
    by_cases hi : i ∈ S \ Γ.C
    · rw [if_pos hi]
      have hiC : i ∉ Γ.C := (mem_sdiff.1 hi).2
      have hiS : i ∈ S := (mem_sdiff.1 hi).1
      simp only [sgF', sgF, if_neg hiC, sgMix, if_pos hi]
      refine congrArg (SignerBatch.mk (sg₀ i).rho (sg₀ i).keyTags (k.1 i)) (funext fun kk => ?_)
      unfold keyPadsOf newB loadPub
      simp only [if_pos hiS, if_neg hiC]
      show mac (sg₀ i).key (keyRow S sgF kk) + (sg₀ i).keyPads kk - ∑ j ∈ S, (((sgF j).keyTags kk).1 i) -
          mac (k.1 i) (keyRow S sgF kk) + ∑ j ∈ S, (((sgF j).keyTags kk).1 i) = _
      abel
    · rw [if_neg hi]
      simp only [sgF', sgF]
      split
      · rfl
      · rename_i hC
        have : i ∉ S := fun h => hi (mem_sdiff.2 ⟨h, hC⟩)
        simp only [sgMix, mem_sdiff, this, false_and, if_false]
  have hpub : loadPub S sgF (if honest then co₀ else co) sh =
      loadPub S sgF' (if honest then (if honest then coMix S sgF co₀ k.2 else co₀) else co) sh := by
    refine BatchPub.ext' (funext fun j => ?_) (funext fun i => funext fun kk => ?_) (funext fun j => funext fun kk => ?_)
    · simp only [loadPub, (hrho j).1]
    · simp only [loadPub]
      split
      · rename_i hiS
        have e1 : keyRow S sgF' kk = keyRow S sgF kk := hrow kk
        show mac (sgF i).key (keyRow S sgF kk) + (sgF i).keyPads kk - ∑ j ∈ S, ((sgF j).keyTags kk).1 i =
          mac (sgF' i).key (keyRow S sgF' kk) + (sgF' i).keyPads kk - ∑ j ∈ S, ((sgF' j).keyTags kk).1 i
        simp only [e1, fun j => (hrho j).2]
        by_cases hC : i ∈ Γ.C
        · simp only [sgF, sgF', if_pos hC]
        · have hi : i ∈ S \ Γ.C := mem_sdiff.2 ⟨hiS, hC⟩
          simp only [sgF, sgF', if_neg hC, sgMix, if_pos hi]
          abel
      · rfl
    · simp only [loadPub]
      split
      · rename_i hjS
        have e1 : keyRow0 S sgF' j kk = keyRow0 S sgF j kk := hrow0 j kk
        show mac (if honest then co₀ else co).key (keyRow0 S sgF j kk) +
            macTags (if honest then co₀ else co).tagKey S ((sgF j).keyTags kk).1 +
            (if honest then co₀ else co).keyPads j kk - ((sgF j).keyTags kk).2 =
          mac (if honest then (if honest then coMix S sgF co₀ k.2 else co₀) else co).key (keyRow0 S sgF' j kk) +
            macTags (if honest then (if honest then coMix S sgF co₀ k.2 else co₀) else co).tagKey S ((sgF' j).keyTags kk).1 +
            (if honest then (if honest then coMix S sgF co₀ k.2 else co₀) else co).keyPads j kk - ((sgF' j).keyTags kk).2
        rw [e1, (hrho j).2]
        cases honest
        · simp
        · simp only [if_true, coMix, if_pos hjS]; abel
      · rfl
  refine Batch.ext' rfl rfl ?_ ?_ ?_ rfl rfl rfl rfl rfl
  · funext i
    show (fillB Γ (newB Γ sh S honest sg co sg₀ co₀) k).sg i = sgF' i
    rw [← hsg i]
    by_cases h : i ∈ S \ Γ.C
    · rw [fillB_sg_pos ((hidS_newB Γ sh S honest sg co sg₀ co₀ i).2 h), if_pos h]; rfl
    · rw [fillB_sg_neg (fun h' => h ((hidS_newB Γ sh S honest sg co sg₀ co₀ i).1 h')), if_neg h]; rfl
  · cases honest
    · rw [fillB_co_neg (by simp [hidC_newB])]; rfl
    · rw [fillB_co_pos (by simp [hidC_newB])]
      show (⟨k.2.1, k.2.2, keyPads0Of (newB Γ sh S true sg co sg₀ co₀) k.2⟩ : CoordBatch N r) = coMix S sgF co₀ k.2
      unfold coMix
      refine congrArg (CoordBatch.mk k.2.1 k.2.2) (funext fun j => funext fun kk => ?_)
      by_cases hjS : j ∈ S
      · have e1 : keyPads0Of (newB Γ sh S true sg co sg₀ co₀) k.2 j kk =
            (newB Γ sh S true sg co sg₀ co₀).pub.keyCorr0 j kk - mac k.2.1 (keyRow0 S sgF j kk) -
              macTags k.2.2 S ((sgF j).keyTags kk).1 + ((sgF j).keyTags kk).2 := by
          unfold keyPads0Of; rw [if_pos (show j ∈ (newB Γ sh S true sg co sg₀ co₀).S from hjS)]; rfl
        have e2 : (newB Γ sh S true sg co sg₀ co₀).pub.keyCorr0 j kk = mac co₀.key (keyRow0 S sgF j kk) +
            macTags co₀.tagKey S ((sgF j).keyTags kk).1 + co₀.keyPads j kk - ((sgF j).keyTags kk).2 := by
          show (if j ∈ S then _ else _) = _
          rw [if_pos hjS]; rfl
        rw [e1, e2, if_pos hjS]
        abel
      · have e1 : keyPads0Of (newB Γ sh S true sg co sg₀ co₀) k.2 j kk = co₀.keyPads j kk := by
          unfold keyPads0Of; rw [if_neg (show j ∉ (newB Γ sh S true sg co sg₀ co₀).S from hjS)]; rfl
        rw [e1, if_neg hjS]
  · exact hpub
end NewBatch

section BatchResample
open scoped ENNReal
variable (Γ : Setting N)

/-- **The coordinator's coins absorb a refill.** -/
theorem mean_coMix (S : Finset (Fin N)) (sgF : Fin N → SignerBatch N r) (H : CoordBatch N r → ℝ≥0∞) :
    mean (CoordBatch.draw N r) (fun co₀ => mean (unif (CKey N r)) fun k2 => H (coMix S sgF co₀ k2)) =
      mean (CoordBatch.draw N r) H := by
  unfold CoordBatch.draw
  simp only [mean_bind', mean_pure', mean_bind, mean_pure]
  -- pull the fresh keys out past the pads
  have e1 : ∀ key tagKey, (mean (unif (Fin N → Fin 256 → Tag r)) fun pads => mean (unif (CKey N r)) fun k2 =>
      H (coMix S sgF ⟨key, tagKey, pads⟩ k2)) = mean (unif (CKey N r)) fun k2 =>
        mean (unif (Fin N → Fin 256 → Tag r)) fun pads => H ⟨k2.1, k2.2, pads⟩ := fun key tagKey => by
    rw [mean_comm]
    refine mean_congr _ fun k2 _ => ?_
    have := mean_unif_equiv (Equiv.addRight (fun j kk => if j ∈ S then
      ((mac key (keyRow0 S sgF j kk) + macTags tagKey S ((sgF j).keyTags kk).1) -
        (mac k2.1 (keyRow0 S sgF j kk) + macTags k2.2 S ((sgF j).keyTags kk).1)) else 0 : Fin N → Fin 256 → Tag r))
      (fun pads => H ⟨k2.1, k2.2, pads⟩)
    rw [← this]
    refine mean_congr _ fun pads _ => ?_
    congr 1
    unfold coMix
    refine congrArg (CoordBatch.mk k2.1 k2.2) (funext fun j => funext fun kk => ?_)
    simp only [Equiv.coe_addRight, Pi.add_apply]
    split <;> simp
  simp only [e1, mean_const]
  rw [mean_unif_prod]

/-- **The signers' coins absorb a refill.** -/
theorem mean_sgMix (S : Finset (Fin N)) (sg : Fin N → SignerBatch N r) (H : (Fin N → SignerBatch N r) → ℝ≥0∞) :
    mean (SignerBatch.draw N r) (fun sg₀ => mean (unif (Fin N → Key r)) fun k1 => H (sgMix Γ S sg sg₀ k1)) =
      mean (SignerBatch.draw N r) H := by
  unfold SignerBatch.draw
  simp only [mean_bind', mean_pure', mean_bind, mean_pure]
  refine mean_congr _ fun rho _ => mean_congr _ fun tags _ => ?_
  have e0 : ∀ (key : Fin N → Key r) (pads : Fin N → Fin 256 → Tag r),
      keyRow S (fun j => if j ∈ Γ.C then sg j else (⟨rho j, tags j, key j, pads j⟩ : SignerBatch N r)) =
        keyRow S (fun j => if j ∈ Γ.C then sg j else (⟨rho j, tags j, 0, 0⟩ : SignerBatch N r)) := fun key pads => by
    funext kk; unfold keyRow; congr 2; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hC : j ∈ Γ.C <;> simp [hC]
  set ρr := keyRow S (fun j => if j ∈ Γ.C then sg j else (⟨rho j, tags j, 0, 0⟩ : SignerBatch N r))
  set c : (Fin N → Key r) → (Fin N → Key r) → Fin N → Fin 256 → Tag r := fun key k1 i =>
    if i ∈ S \ Γ.C then fun kk => mac (key i) (ρr kk) - mac (k1 i) (ρr kk) else 0
  have e1 : ∀ (key : Fin N → Key r) (pads : Fin N → Fin 256 → Tag r) (k1 : Fin N → Key r),
      sgMix Γ S sg (fun j => ⟨rho j, tags j, key j, pads j⟩) k1 =
      fun j => (⟨rho j, tags j, if j ∈ S \ Γ.C then k1 j else key j, pads j + c key k1 j⟩ : SignerBatch N r) := by
    intro key pads k1; funext i
    unfold sgMix
    split
    · rename_i hi
      simp only [c, if_pos hi]
      refine congrArg (SignerBatch.mk (rho i) (tags i) (k1 i)) (funext fun kk => ?_)
      rw [e0]
      simp
    · rename_i hi
      simp only [c, if_neg hi, add_zero]
  simp only [e1]
  rw [mean_congr _ fun key _ => mean_comm _ _ _]
  have e2 : ∀ (key k1 : Fin N → Key r), (mean (unif (Fin N → Fin 256 → Tag r)) fun pads =>
      H fun j => ⟨rho j, tags j, if j ∈ S \ Γ.C then k1 j else key j, pads j + c key k1 j⟩) =
      mean (unif (Fin N → Fin 256 → Tag r)) fun pads =>
        H fun j => ⟨rho j, tags j, if j ∈ S \ Γ.C then k1 j else key j, pads j⟩ := fun key k1 =>
    mean_unif_equiv (Equiv.addRight (c key k1)) (fun pads =>
      H fun j => ⟨rho j, tags j, if j ∈ S \ Γ.C then k1 j else key j, pads j⟩)
  simp only [e2]
  rw [mean_congr _ fun key _ => mean_comm _ _ _, mean_comm]
  conv_rhs => rw [mean_comm]
  refine mean_congr _ fun pads _ => ?_
  exact mean_mix (fun j => j ∈ S \ Γ.C) (fun key => H fun j => ⟨rho j, tags j, key j, pads j⟩)
end BatchResample

section BatchKern
open scoped ENNReal
variable (Γ : Setting N)

/-- Keys for `L` batches and one more. -/
def snocE (L : ℕ) : (Fin L → BKeys N r) × BKeys N r ≃ (Fin (L + 1) → BKeys N r) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last L))
  left_inv p := by simp
  right_inv f := by simp

theorem fill_snoc (st : State N r) (Kf : Fin st.length → BKeys N r) (k : BKeys N r) (B : Batch N r) :
    fill Γ (st ++ [B]) (extK (snocE st.length (Kf, k))) = fill Γ st (extK Kf) ++ [fillB Γ B k] := by
  rw [fill_append]
  congr 1
  · refine fill_congr Γ st fun b hb => ?_
    have h1 : b < st.length + 1 := by omega
    simp only [extK, snocE, Equiv.coe_fn_mk, h1, hb, dif_pos]
    have : (⟨b, h1⟩ : Fin (st.length + 1)) = Fin.castSucc ⟨b, hb⟩ := rfl
    rw [this, Fin.snoc_castSucc]
  · simp only [extK, snocE, Equiv.coe_fn_mk, show st.length < st.length + 1 by omega, dif_pos]
    have : (⟨st.length, by omega⟩ : Fin (st.length + 1)) = Fin.last st.length := rfl
    rw [this, Fin.snoc_last]

/-- **The kernel on a state with one more batch** draws the keys of the others and then those of the new batch. -/
theorem mean_kern_append (st : State N r) (X : Hidden) (B : Batch N r) (g : State N r × Hidden → ℝ≥0∞) :
    mean (kern Γ (st ++ [B], X)) g = mean (unif (Fin st.length → BKeys N r)) fun Kf =>
      mean (unif (BKeys N r)) fun k => g (fill Γ st (extK Kf) ++ [fillB Γ B k], X) := by
  have hl : (st ++ [B]).length = st.length + 1 := by simp
  unfold kern
  simp only
  rw [hl]
  unfold kernAt
  rw [mean_map]
  simp only
  rw [← mean_unif_congr (snocE (N := N) (r := r) st.length), mean_unif_prod]
  refine mean_congr _ fun Kf _ => mean_congr _ fun k _ => ?_
  rw [fill_snoc]

theorem mean_kern_append' (st : State N r) (X : Hidden) (B : Batch N r) (g : State N r × Hidden → ℝ≥0∞) {L : ℕ}
    (hL : st.length = L) :
    mean (kern Γ (st ++ [B], X)) g = mean (unif (Fin L → BKeys N r)) fun Kf =>
      mean (unif (BKeys N r)) fun k => g (fill Γ st (extK Kf) ++ [fillB Γ B k], X) := by
  subst hL; exact mean_kern_append Γ st X B g
end BatchKern

section BatchMix
open LowerBounds.Exact (law)
open scoped ENNReal
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

theorem law_batch (s : State N r × Hidden) (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r)
    (co : CoordBatch N r) (hS : S.card = Γ.T) :
    law (parties up Γ (trueEngine A sh) (.inr (.batch S honest sg co)) s) =
      (SignerBatch.draw N r).bind fun sg₀ => (CoordBatch.draw N r).bind fun co₀ =>
        PMF.pure (some (newB Γ sh S honest sg co sg₀ co₀).pub, s.1 ++ [newB Γ sh S honest sg co sg₀ co₀], s.2) := by
  simp only [parties, hS, ne_eq, not_true_eq_false, if_false, trueEngine]
  simp only [LowerBounds.Exact.law_sample_bind, LowerBounds.Exact.law_bind, LowerBounds.Exact.law_pure, LowerBounds.Exact.law_sample,
    PMF.bind_bind, PMF.pure_bind]
  rfl

/-- **A new batch is a mixture of refills.** -/
theorem mix_batch (z : State N r × Hidden) (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r)
    (co : CoordBatch N r) :
    ((kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.batch S honest sg co)) s))).bind (refill Γ) =
      (kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.batch S honest sg co)) s)) := by
  by_cases hS : S.card = Γ.T
  · refine ext_mean fun g => ?_
    obtain ⟨st, X⟩ := z
    simp only [mean_bind]
    have hk : ∀ F : State N r × Hidden → ℝ≥0∞, mean (kern Γ (st, X)) F =
        mean (unif (Fin st.length → BKeys N r)) fun Kf => F (fill Γ st (extK Kf), X) := fun F => by
      unfold kern kernAt; rw [mean_map]
    rw [hk, hk]
    simp only [law_batch Γ sh up A _ S honest sg co hS, mean_bind, mean_pure]
    -- the refill of the result draws keys for the old batches and the new one
    have hr : ∀ (Kf : Fin st.length → BKeys N r) (sg₀ : Fin N → SignerBatch N r) (co₀ : CoordBatch N r),
        mean (refill Γ (some (newB Γ sh S honest sg co sg₀ co₀).pub,
          fill Γ st (extK Kf) ++ [newB Γ sh S honest sg co sg₀ co₀], X)) g =
        mean (unif (Fin st.length → BKeys N r)) fun Kf'' => mean (unif (BKeys N r)) fun k =>
          g (some (newB Γ sh S honest sg co sg₀ co₀).pub,
            fill Γ st (extK Kf'') ++ [fillB Γ (newB Γ sh S honest sg co sg₀ co₀) k], X) := by
      intro Kf sg₀ co₀
      unfold refill
      rw [mean_map]
      simp only
      rw [mean_kern_append' Γ (fill Γ st (extK Kf)) X _ _ (fill_length Γ st _)]
      simp only [fill_fill]
    simp only [hr]
    -- the old keys of the kernel no longer matter
    simp only [mean_const]
    rw [mean_congr _ fun sg₀ _ => mean_comm _ _ _, mean_comm]
    refine mean_congr _ fun Kf _ => ?_
    -- the new batch's coins absorb its refilled keys
    set G : Batch N r → ℝ≥0∞ := fun B' => g (some B'.pub, fill Γ st (extK Kf) ++ [B'], X)
    have hG : ∀ sg₀ co₀ k, g (some (newB Γ sh S honest sg co sg₀ co₀).pub,
        fill Γ st (extK Kf) ++ [fillB Γ (newB Γ sh S honest sg co sg₀ co₀) k], X) =
        G (newB Γ sh S honest sg co (sgMix Γ S sg sg₀ k.1)
          (if honest then coMix S (fun j => if j ∈ Γ.C then sg j else sg₀ j) co₀ k.2 else co₀)) := by
      intro sg₀ co₀ k
      rw [← fillB_newB]
      rfl
    simp only [hG]
    show (mean (SignerBatch.draw N r) fun sg₀ => mean (CoordBatch.draw N r) fun co₀ =>
      mean (unif (BKeys N r)) fun k => G (newB Γ sh S honest sg co (sgMix Γ S sg sg₀ k.1)
        (if honest then coMix S (fun j => if j ∈ Γ.C then sg j else sg₀ j) co₀ k.2 else co₀))) =
      mean (SignerBatch.draw N r) fun sg₀ => mean (CoordBatch.draw N r) fun co₀ => G (newB Γ sh S honest sg co sg₀ co₀)
    simp only [show ∀ F : BKeys N r → ℝ≥0∞, mean (unif (BKeys N r)) F =
      mean (unif (Fin N → Key r)) fun k1 => mean (unif (CKey N r)) fun k2 => F (k1, k2) from fun F =>
        mean_unif_prod (α := Fin N → Key r) (β := CKey N r) F]
    have e1 : ∀ sg₀, (mean (CoordBatch.draw N r) fun co₀ => mean (unif (Fin N → Key r)) fun k1 =>
        mean (unif (CKey N r)) fun k2 => G (newB Γ sh S honest sg co (sgMix Γ S sg sg₀ k1)
          (if honest then coMix S (fun j => if j ∈ Γ.C then sg j else sg₀ j) co₀ k2 else co₀))) =
        mean (unif (Fin N → Key r)) fun k1 => mean (CoordBatch.draw N r) fun co₀ =>
          G (newB Γ sh S honest sg co (sgMix Γ S sg sg₀ k1) co₀) := fun sg₀ => by
      rw [mean_comm]
      refine mean_congr _ fun k1 _ => ?_
      cases honest
      · simp only [Bool.false_eq_true, if_false, mean_const]
      · simp only [if_true]
        exact mean_coMix S _ (fun c => G (newB Γ sh S true sg co (sgMix Γ S sg sg₀ k1) c))
    simp only [e1]
    exact mean_sgMix Γ S sg (fun x => mean (CoordBatch.draw N r) fun co₀ => G (newB Γ sh S honest sg co x co₀))
  · refine mix_of_commute Γ _ z (fun K => ?_) ?_
    · simp only [parties, hS, ne_eq, not_false_eq_true, if_true]; rfl
    · simp only [parties, hS, ne_eq, not_false_eq_true, if_true]; rfl
end BatchMix
end GyreHelped.Blame
