import Nunatak.Engine.Proof.SimHop.Compact
import Nunatak.Engine.Proof.SimHop.KernelGiven
/-! # Planting may draw the seed first

Proof of `SimHop.PlantSwap`. Planting draws the ideal preprocessing's hidden values uniformly and the seed's signing fields by
`Laws.Setting.kernel` at what those values show; the kernel is the law of uniform fields given what they show
(`Laws.Setting.kernelGiven`), so the two draws may change places (`SimHop.SwapGiven`) once what they show has one law on both
sides. The settings of the two sides differ only in the hidden pieces of old nonces, and a shift of each `η` by the difference
of the high bits carries one law of what they show to the other. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

variable {F : Field₂} {M : EtaMac}

/-! ## Seeds and their signing fields -/

theorem fields_withFields (v : Seed F M) (ω : Laws.Fields M) : (v.withFields ω).fields = ω := rfl
theorem withFields_fields (v : Seed F M) (ω : Laws.Fields M) : (v.withFields ω).withFields v.fields = v := rfl

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
/-- A uniform seed is a uniform seed with its signing fields drawn afresh. -/
theorem mean_unif_seed (φ : Seed F M → ℝ≥0∞) :
    mean (unif (Seed F M)) φ =
      mean (unif (Seed F M)) fun v => mean (unif (Laws.Fields M)) fun ω => φ (v.withFields ω) := by
  let e : Seed F M × Laws.Fields M ≃ Seed F M × Laws.Fields M :=
    ⟨fun x => (x.1.withFields x.2, x.1.fields), fun x => (x.1.withFields x.2, x.1.fields), fun _ => rfl, fun _ => rfl⟩
  have h := mean_unif_congr e (fun x => φ x.1)
  rw [mean_unif_prod, mean_unif_prod] at h
  simp only [mean_const] at h
  exact h.symm

/-! ## What the signing fields show -/

section View
variable (S : Laws.Setting F M)

theorem seeds_nonce (ω : Laws.Hidden M) (L : Piece) (s' : Sid) :
    (S.seeds ω L s').nonce = (S.seeds (Laws.shell ω.1.nonce 0) L s').nonce := by
  unfold Laws.Setting.seeds
  split_ifs
  · rfl
  · rfl
  · unfold Laws.Setting.hiddenSeed
    split_ifs <;> rfl

theorem seeds_attempt_sid (ω : Laws.Hidden M) (L : Piece) :
    (S.seeds ω L S.sid).attempt = (S.seeds (Laws.shell ω.1.nonce ω.1.attempt) L S.sid).attempt := by
  unfold Laws.Setting.seeds
  split_ifs
  · rfl
  · rfl
  · unfold Laws.Setting.hiddenSeed
    rw [if_pos rfl, if_pos rfl]
    rfl

theorem w1At_shell (ω : Laws.Hidden M) : S.w1At ω = S.w1At (Laws.shell ω.1.nonce ω.1.attempt) := by
  have hn : ∀ L s', (S.seeds ω L s').nonce = (S.seeds (Laws.shell ω.1.nonce ω.1.attempt) L s').nonce := fun L s' =>
    (seeds_nonce S ω L s').trans (seeds_nonce S (Laws.shell ω.1.nonce ω.1.attempt) L s').symm
  have hp : ∀ L, (S.seeds ω L S.sid).attempt = (S.seeds (Laws.shell ω.1.nonce ω.1.attempt) L S.sid).attempt :=
    fun L => (seeds_attempt_sid S ω L).trans (seeds_attempt_sid S (Laws.shell ω.1.nonce ω.1.attempt) L).symm
  funext a
  simp only [Laws.Setting.w1At, noncePiece, hn, hp]

theorem eta_sum (f : Laws.Fields M) (a : Fin cap) :
    (S.seeds (f, 0) 0 S.sid).eta a + (S.seeds (f, 0) 1 S.sid).eta a = f.eta a + S.ownEta a := by
  obtain ⟨A, rq, sid, i, own, seedC, old, rest, key, gOld⟩ := S
  simp only [Laws.Setting.seeds, Laws.Setting.ownEta]
  fin_cases i <;> simp [pieceOf, Laws.Setting.hiddenSeed, add_comm]

theorem fieldView_eq (f : Laws.Fields M) : fieldView S f =
    (fun k => if k.val < S.rq.plan.fresh then Nunatak.gOf (S.freshPieces f.nonce k) else 0, S.tags (f, 0),
      fun a => if a.val < S.rq.plan.attempts.length then
        S.w1At (Laws.shell f.nonce f.attempt) a + f.eta a + S.ownEta a else 0) := by
  simp only [fieldView, Laws.Setting.freshPieces]
  refine congr (congrArg Prod.mk (funext fun k => ?_)) (congrArg (Prod.mk _) (funext fun a => ?_))
  · split_ifs
    · exact congrArg Nunatak.gOf (funext fun L => congrFun (seeds_nonce S (f, 0) L S.sid) k)
    · rfl
  · split_ifs
    · rw [add_assoc, eta_sum, w1At_shell S (f, 0), add_assoc]
    · rfl

/-- Two signing fields show the same view exactly when the second fits the view of the first. -/
theorem view_iff_fits (f₀ f : Laws.Fields M) :
    fieldView S f = fieldView S f₀ ↔
      S.Fits (fieldView S f₀).1 (fieldView S f₀).2.1 (fieldView S f₀).2.2 f := by
  rw [fieldView_eq S f, fieldView_eq S f₀]
  simp only [Laws.Setting.Fits, Prod.mk.injEq]
  constructor
  · rintro ⟨hg, ht, hw⟩
    refine ⟨fun k hk => ?_, ht, fun a ha => ?_⟩
    · have := congrFun hg k; simp only [if_pos hk] at this; rw [this, if_pos hk]
    · have := congrFun hw a; simp only [if_pos ha] at this; rw [this, if_pos ha]
  · rintro ⟨hg, ht, hw⟩
    refine ⟨funext fun k => ?_, ht, funext fun a => ?_⟩
    · by_cases hk : k.val < S.rq.plan.fresh
      · rw [if_pos hk, hg k hk, if_pos hk]
      · rw [if_neg hk, if_neg hk]
    · by_cases ha : a.val < S.rq.plan.attempts.length
      · rw [if_pos ha, hw a ha, if_pos ha]
      · rw [if_neg ha, if_neg ha]

/-- The kernel at a view is the law of uniform signing fields given that they show it. -/
theorem kernel_view (f₀ : Laws.Fields M) :
    S.kernel (fieldView S f₀).1 (fieldView S f₀).2.1 (fieldView S f₀).2.2 =
      given (unif (Laws.Fields M)) fun f => fieldView S f = fieldView S f₀ := by
  rw [Laws.Setting.kernelGiven S _ _ _ ⟨f₀, (view_iff_fits S f₀ f₀).1 rfl⟩]
  congr 1
  funext f
  exact propext (view_iff_fits S f₀ f).symm

end View
/-! ## Two settings that differ in the old nonces' hidden pieces -/

section Two
variable (S : Laws.Setting F M) (o : Sid → Seed F M)

theorem freshPieces_old (x : Fin cap → NoncePiece) (k : Fin cap) :
    ({ S with old := o } : Laws.Setting F M).freshPieces x k = S.freshPieces x k := by
  funext L
  simp only [Laws.Setting.freshPieces, Laws.Setting.seeds]
  split_ifs
  · rfl
  · rfl
  · simp only [Laws.Setting.hiddenSeed, if_pos rfl, if_true]

theorem signingTags_congr (A : Mat) (rq : Request) (s : Sid) (own : Sid → Seed F M) {other other' : Sid → Seed F M}
    (h : other s = other' s) (K : Piece) (key : ModPair) :
    signingTags A rq s own other K key = signingTags A rq s own other' K key := by
  simp only [signingTags, h]

theorem hiddenSeed_old_sid (ω : Laws.Hidden M) :
    ({ S with old := o } : Laws.Setting F M).hiddenSeed ω S.sid = S.hiddenSeed ω S.sid := by
  simp only [Laws.Setting.hiddenSeed, if_pos rfl, if_true]

theorem tags_old (ω : Laws.Hidden M) : ({ S with old := o } : Laws.Setting F M).tags ω = S.tags ω := by
  simp only [Laws.Setting.tags]
  rw [signingTags_congr _ _ _ _ (hiddenSeed_old_sid S o ω)]

/-- The fields with each `η` shifted by `s` times the difference of the high bits in the two settings. -/
def shiftEta (f : Laws.Fields M) (s : ℤ) : Laws.Fields M :=
  ⟨f.nonce, f.attempt, fun a => f.eta a + s • (S.w1At (Laws.shell f.nonce f.attempt) a -
    ({ S with old := o } : Laws.Setting F M).w1At (Laws.shell f.nonce f.attempt) a), f.batchKey, f.attemptKey⟩

/-- Shifting the values `η` is a bijection of the signing fields. -/
def shiftEquiv : Laws.Fields M ≃ Laws.Fields M where
  toFun f := shiftEta S o f 1
  invFun f := shiftEta S o f (-1)
  left_inv f := by
    obtain ⟨x, p, e, b, k⟩ := f
    simp only [shiftEta, Laws.Fields.mk.injEq, true_and, and_true]
    funext a; simp only [one_smul, neg_smul]; abel
  right_inv f := by
    obtain ⟨x, p, e, b, k⟩ := f
    simp only [shiftEta, Laws.Fields.mk.injEq, true_and, and_true]
    funext a; simp only [one_smul, neg_smul]; abel

/-- The shifted fields show in the setting with the other old pieces what the fields show in the first. -/
theorem shiftEta_nonce (f : Laws.Fields M) (s : ℤ) : (shiftEta S o f s).nonce = f.nonce := rfl
theorem shiftEta_attempt (f : Laws.Fields M) (s : ℤ) : (shiftEta S o f s).attempt = f.attempt := rfl
theorem shiftEta_batchKey (f : Laws.Fields M) (s : ℤ) : (shiftEta S o f s).batchKey = f.batchKey := rfl
theorem shiftEta_attemptKey (f : Laws.Fields M) (s : ℤ) : (shiftEta S o f s).attemptKey = f.attemptKey := rfl
theorem shiftEta_eta (f : Laws.Fields M) (a : Fin cap) : (shiftEta S o f 1).eta a = f.eta a +
    (S.w1At (Laws.shell f.nonce f.attempt) a - ({ S with old := o } : Laws.Setting F M).w1At (Laws.shell f.nonce f.attempt) a) := by
  show f.eta a + (1 : ℤ) • _ = _
  rw [one_smul]

theorem fieldView_shift (f : Laws.Fields M) :
    fieldView ({ S with old := o } : Laws.Setting F M) (shiftEta S o f 1) = fieldView S f := by
  refine (fieldView_eq _ _).trans (Eq.trans ?_ (fieldView_eq S f).symm)
  refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ (funext fun a => ?_))
  · show (if k.val < S.rq.plan.fresh then Nunatak.gOf
        (({ S with old := o } : Laws.Setting F M).freshPieces (shiftEta S o f 1).nonce k) else 0) =
      if k.val < S.rq.plan.fresh then Nunatak.gOf (S.freshPieces f.nonce k) else 0
    rw [shiftEta_nonce, freshPieces_old]
  · exact (tags_old S o _).trans (S.tags_congr (ω := (shiftEta S o f 1, 0)) (ω' := (f, 0)) (shiftEta_batchKey S o f 1)
      (shiftEta_attemptKey S o f 1))
  · show (if a.val < S.rq.plan.attempts.length then
        ({ S with old := o } : Laws.Setting F M).w1At (Laws.shell (shiftEta S o f 1).nonce (shiftEta S o f 1).attempt) a +
          (shiftEta S o f 1).eta a + S.ownEta a else 0) =
      if a.val < S.rq.plan.attempts.length then S.w1At (Laws.shell f.nonce f.attempt) a + f.eta a + S.ownEta a else 0
    rw [shiftEta_nonce, shiftEta_attempt, shiftEta_eta]
    generalize S.w1At (Laws.shell f.nonce f.attempt) a = u
    generalize ({ S with old := o } : Laws.Setting F M).w1At (Laws.shell f.nonce f.attempt) a = u'
    split_ifs
    · abel
    · rfl

/-- What uniform fields show has one law in the two settings. -/
theorem view_law : (unif (Laws.Fields M)).map (fieldView ({ S with old := o } : Laws.Setting F M)) =
    (unif (Laws.Fields M)).map (fieldView S) := by
  have h : (fieldView S : Laws.Fields M → _) = fieldView ({ S with old := o } : Laws.Setting F M) ∘ shiftEquiv S o := by
    funext f
    simp only [Function.comp, shiftEquiv, Equiv.coe_fn_mk]
    exact (fieldView_shift S o f).symm
  calc (unif (Laws.Fields M)).map (fieldView ({ S with old := o } : Laws.Setting F M))
      = ((unif (Laws.Fields M)).map (shiftEquiv S o)).map (fieldView ({ S with old := o } : Laws.Setting F M)) := by
        rw [unif_map_equiv]
    _ = (unif (Laws.Fields M)).map (fieldView ({ S with old := o } : Laws.Setting F M) ∘ shiftEquiv S o) :=
        PMF.map_comp _ _ _
    _ = (unif (Laws.Fields M)).map (fieldView S) := congrArg (fun g => (unif (Laws.Fields M)).map g) h.symm

/-- The kernel of the setting with the other old pieces at what fields show in the first: uniform fields given that they
show the same there. -/
theorem kernel_other (f : Laws.Fields M) :
    ({ S with old := o } : Laws.Setting F M).kernel (fieldView S f).1 (fieldView S f).2.1 (fieldView S f).2.2 =
      given (unif (Laws.Fields M)) fun f' => fieldView ({ S with old := o } : Laws.Setting F M) f' = fieldView S f := by
  rw [← fieldView_shift S o f]
  exact kernel_view _ _
end Two

/-! ## Planting -/

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
/-- **Planting may draw the seed first** (`SimHop.PlantSwap`). -/
theorem plantSwap : PlantSwap := by
  intro Q R F M c A piece rq sd known hidden planted oldX σ h s
  show lawWith h (plantP c A piece rq sd known hidden planted oldX) s = lawWith h _ s
  simp only [plantP, plantKernel, lawWith_sample_seq, lawWith_pure]
  refine ext_mean fun φ => ?_
  simp only [mean_bind, mean_pure, mean_map]
  set Sw := plantSetting c A piece rq sd known hidden oldX with hSw
  set Sh := plantSetting c A piece rq sd known hidden (fun s' => (hidden s').nonce) with hSh
  have hw : Sw = ({ Sh with old := Sw.old } : Laws.Setting F M) := rfl
  have hh : Sh = ({ Sw with old := Sh.old } : Laws.Setting F M) := rfl
  -- The kernels as laws given the view.
  have kh (ω : Laws.Fields M) : Sh.kernel (fieldView Sw ω).1 (fieldView Sw ω).2.1 (fieldView Sw ω).2.2 =
      given (unif (Laws.Fields M)) fun f => fieldView Sh f = fieldView Sw ω := by
    rw [hh]; exact kernel_other Sw Sh.old ω
  have kw (θf : Laws.Fields M) : Sw.kernel (fieldView Sh θf).1 (fieldView Sh θf).2.1 (fieldView Sh θf).2.2 =
      given (unif (Laws.Fields M)) fun f => fieldView Sw f = fieldView Sh θf := by
    rw [hw]; exact kernel_other Sh Sw.old θf
  have law : (unif (Laws.Fields M)).map (fieldView Sw) = (unif (Laws.Fields M)).map (fieldView Sh) := by
    rw [hw]; exact view_law Sh Sw.old
  have swap := swapGiven (unif (Laws.Fields M)) (unif (Laws.Fields M)) (fieldView Sw) (fieldView Sh) law
  rw [mean_unif_seed]
  simp only [fields_withFields, kh, kw]
  let Ψ : Laws.Fields M → Laws.Fields M → ℝ≥0∞ := fun ω θf =>
    mean (unif (Seed F M)) fun b => φ ((b.withFields θf, trim planted rq ω), s)
  have eL := congrArg (fun μ => mean μ fun x => Ψ x.1 x.2) swap
  simp only [mean_bind, mean_map] at eL
  refine eL.trans ?_
  rw [mean_comm]
  refine mean_congr _ fun θf _ => ?_
  exact mean_comm _ _ _

end Nunatak.Engine.SimHop
