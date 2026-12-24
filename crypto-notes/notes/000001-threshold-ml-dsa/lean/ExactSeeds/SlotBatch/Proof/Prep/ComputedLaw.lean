import ExactSeeds.SlotBatch.Proof.Prep.ComputedRaw
/-! # The hidden stream is uniform -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Batch Lines Matrix Design ExactSeeds.Proof ExactSeeds.SlotBatch.Proof.Batch
open Common hiding shown law
open scoped BigOperators ENNReal

set_option synthInstance.maxSize 1024

variable {N : ℕ} {D : Design N}
theorem three_add (B : Batch.Program N) (r : BatchReq N) (i : ℕ) (a b : Three B) (P : Part) (j : ℕ) :
    three B r i (a + b) P j = three B r i a P j + three B r i b P j := by
  unfold three
  split_ifs
  · cases P <;> exact spread_add ..
  · exact (add_zero _).symm
theorem residue_add {r : BatchReq N} (a b : Raw D.batch r) (s : Stock) (l : ℕ) :
    D.residue (a + b).res s l = D.residue a.res s l + D.residue b.res s l := by
  cases s <;> simp only [residue, Raw.res] <;> rw [← map_add] <;> congr 1
  · exact spread_add ..
  · exact congrFun (spread_add a.2.1 b.2.1 _) _
  · exact spread_add ..
  · unfold spread
    split_ifs
    exacts [three_add .., (add_zero _).symm]
theorem residue_zero {r : BatchReq N} (s : Stock) (l : ℕ) : D.residue (0 : Raw D.batch r).res s l = 0 := by
  have := residue_add (0 : Raw D.batch r) 0 s l
  rwa [add_zero, left_eq_add] at this

/-- A stream with the values of sets as bits. -/
abbrev Flat (D : Design N) := (((c : Col D.n D.ι) → D.base.Res (D.mod c.1)) × (Fin D.n → Fq) × D.Spare × (Fin D.n → Fin 10 → Bit)) ×
  D.Masks
instance : AddCommGroup (Flat D) := inferInstance
instance : Fintype (Flat D) := inferInstance
def unflat : Flat D ≃ D.setting.Stream :=
  .prodCongr (.prodCongr (.refl _) (.prodCongr (.refl _) (.prodCongr (.refl _) (.piCongrRight fun _ => ten)))) (.refl _)
abbrev Source (y : D.Order) := D.Spare × Raw D.batch y.r × ((s : Stock) → Fin D.n → ZMod D.M → D.base.Res (D.mod s)) × Flat D
instance (y : D.Order) : AddCommGroup (Source y) := inferInstance
instance (y : D.Order) : Fintype (Source y) := inferInstance
theorem unflat_apply (s : Flat D) : unflat s = ((s.1.1, s.1.2.1, s.1.2.2.1, fun l => ten (s.1.2.2.2 l)), s.2) := rfl
/-- The entry of a family of vectors at line `l`. -/
def entry {α : Type} [Zero α] {m : ℕ} (x : Fin m → Vec 6 α) (l : Fin D.n) : α :=
  spread 0 x (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩
theorem entry_add {α : Type} [AddMonoid α] {m : ℕ} (x x' : Fin m → Vec 6 α) (l : Fin D.n) :
    entry (x + x') l = entry x l + entry x' l := congrFun (spread_add x x' _) _
theorem entry_zero {α : Type} [AddGroup α] {m : ℕ} (l : Fin D.n) : entry (0 : Fin m → Vec 6 α) l = 0 := by
  have := entry_add (0 : Fin m → Vec 6 α) 0 l
  rwa [add_zero, left_eq_add] at this
theorem entry_at {α : Type} [Zero α] {m : ℕ} (x : Fin D.n → α) {l : Fin D.n} (hl : l < 1536 * m) :
    entry (fun (g : Fin m) k => D.at' x (1536 * g + k)) l = x l := by
  simp only [entry, spread, dif_pos (show l.val / 1536 < m by omega), Nat.div_add_mod, at', dif_pos l.2]

variable (y : D.Order) (t : D.setting.Sets → Option D.setting.Stream)
/-- The hidden stream on bits. -/
def made' (ω : Source y) : Flat D :=
  (((pieces y t 0).hidden y.r ω.2.1.res (ω.2.2.1, unflat ω.2.2.2),
    fun l => if l < 1536 * y.r.gates then entry ω.2.1.2.2.2.2.1 l - part t none (·.1.2.1 l) else ω.2.2.2.1.2.1 l,
    fun l d i => if l < 1536 * y.r.gates ∧ lacks y l = some d then
      entry ω.2.1.2.2.2.2.2 l i - part t (y.leader l d) (·.1.2.2.1 l d i) else ω.1 l d i,
    fun l => if l < 1536 * y.r.gates ∧ lacks y l = none then entry ω.2.1.2.2.2.2.2 l else ω.2.2.2.1.2.2.2 l), ω.2.2.2.2)
theorem unflat_made (ω : Source y) : unflat (made' y t ω) = build y t ω.1 ω.2.1.res (ω.2.2.1, unflat ω.2.2.2) := by
  have e (l : Fin D.n) (hl : l < 1536 * y.r.gates) :
      ω.2.1.res.hidden (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩ = ten (entry ω.2.1.2.2.2.2.2 l) := by
    simp only [Raw.res, entry, spread, dif_pos (show l.val / 1536 < y.r.gates by omega)]
  have h : (pieces y t 0).hidden = (pieces y t ω.1).hidden := by
    unfold Pieces.hidden Pieces.inverse Pieces.Inverts Pieces.value pieces
    dsimp only
  rw [unflat_apply]
  simp only [made', build, h, Prod.mk.injEq, true_and]
  refine ⟨⟨rfl, funext fun l => funext fun d => funext fun i => ?_, funext fun l => ?_⟩, rfl⟩
  · refine if_ctx_congr Iff.rfl (fun c => congrArg (· - _) ?_) fun _ => rfl
    rw [e l c.1]
    exact (congrFun (ten.left_inv _) i).symm
  · refine (apply_ite ten ..).trans (if_ctx_congr Iff.rfl (fun c => (e l c.1).symm) fun _ => rfl)
theorem made_add (a b : Source y) : made' y t (a + b) + made' y t 0 = made' y t a + made' y t b := by
  refine Prod.ext (Prod.ext (funext fun c => ?_) (Prod.ext (funext fun l => ?_) (Prod.ext
    (funext fun l => funext fun d => funext fun i => ?_) (funext fun l => ?_)))) (add_zero _)
  · let p := pieces y t 0
    let T (ω : Source y) (i : ZMod D.M) := if (D.spot y.r c.1).symm (D.M * c.2.1 + i.val) < D.count y.r c.1 then
      D.residue ω.2.1.res c.1 ((D.spot y.r c.1).symm (D.M * c.2.1 + i.val)) else ω.2.2.1 c.1 c.2.1 i
    let V (ω : Source y) (d : D.ι) := p.value ω.2.2.2.1.1 (c.1, c.2.1, d)
    have hT : T (a + b) = T a + T b := funext fun i => by
      simp only [T, Pi.add_apply]
      split_ifs
      exacts [residue_add .., rfl]
    have hT₀ : T 0 = 0 := funext fun i => by
      simp only [T]
      split_ifs
      exacts [residue_zero .., rfl]
    have hV : V (a + b) = V a + V b - V 0 := funext fun d => by
      simp only [V, Pieces.value, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
        Pi.zero_apply]
      split_ifs <;> ring
    show (a.2.2.2.1.1 c + b.2.2.2.1.1 c + (p.inverse c.1 *ᵥ (T (a + b) - D.code c.1 *ᵥ V (a + b))) c.2.2) +
      (0 + (p.inverse c.1 *ᵥ (T 0 - D.code c.1 *ᵥ V 0)) c.2.2) =
      (a.2.2.2.1.1 c + (p.inverse c.1 *ᵥ (T a - D.code c.1 *ᵥ V a)) c.2.2) +
      (b.2.2.2.1.1 c + (p.inverse c.1 *ᵥ (T b - D.code c.1 *ᵥ V b)) c.2.2)
    simp only [hT, hT₀, hV, mulVec_sub, mulVec_add, mulVec_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    ring
  all_goals
    simp only [made', Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, entry_add,
      entry_zero]
    split_ifs <;> ring
theorem made_onto : Surjective (made' y t) := fun s => by
  let p := pieces y t 0
  let rows (k : Stock) (g : Fin D.n) := D.code k *ᵥ fun d => p.value s.1.1 (k, g, d)
  let flat (k : Stock) (l : ℕ) := D.at' (fun g => rows k g (D.spot y.r k l)) (D.spot y.r k l / D.M)
  let w : Raw D.batch y.r := (fun l => D.toQ.symm (flat .nonce l), fun a k => D.toQ.symm (flat .round (1536 * a + k)),
    fun u l => D.toP.symm (flat (.digit u) l), fun i => (fun j => D.toP.symm (flat (.mask .low) ((D.lay .low).slots * i + j)),
      fun j => D.toP.symm (flat (.mask .kept) ((D.lay .kept).slots * i + j)),
      fun j => D.toP.symm (flat (.mask .fresh) ((D.lay .fresh).slots * i + j))),
    fun g k => D.at' (fun l => s.1.2.1 l + part t none (·.1.2.1 l)) (1536 * g + k),
    fun g k => D.at' (fun l => (lacks y l).elim (s.1.2.2.2 l) fun d i =>
      s.1.2.2.1 l d i + part t (y.leader l d) (·.1.2.2.1 l d i)) (1536 * g + k))
  have res (k : Stock) (l : ℕ) (hl : l < D.count y.r k) : D.residue w.res k l = flat k l := by
    cases k with
    | nonce => simp only [residue, Raw.res, spread, dif_pos (show l < D.batch.lines y.r from hl), w, RingEquiv.apply_symm_apply]
    | round =>
      have : l / 1536 < y.r.attempts.length := by simp only [count] at hl; omega
      simp only [residue, Raw.res, spread, dif_pos this, w, RingEquiv.apply_symm_apply, Nat.div_add_mod]
    | digit u =>
      simp only [residue, Raw.res, spread, dif_pos (show l < D.batch.digits y.r u from hl), w, RingEquiv.apply_symm_apply]
    | mask P =>
      have a : l / (D.lay P).slots < made y.r P := Nat.div_lt_of_lt_mul hl
      have b : l % (D.lay P).slots < (D.lay P).slots := Nat.mod_lt _ (D.lay P).pos
      have c : l / (D.lay P).slots < most y.r := by cases P <;> simp only [made, most] at a ⊢ <;> omega
      simp only [residue, Raw.res, spread, dif_pos c, three, if_pos a]
      cases P <;> simp only [spread, dif_pos b, w, RingEquiv.apply_symm_apply, Nat.div_add_mod]
  refine ⟨(s.1.2.2.1, w, rows, s), Prod.ext (Prod.ext (funext fun c => ?_) (Prod.ext (funext fun l => ?_) (Prod.ext
    (funext fun l => funext fun d => funext fun i => ?_) (funext fun l => ?_)))) rfl⟩
  · have : (fun i : ZMod D.M => if (D.spot y.r c.1).symm (D.M * c.2.1 + i.val) < D.count y.r c.1 then
        D.residue w.res c.1 ((D.spot y.r c.1).symm (D.M * c.2.1 + i.val)) else rows c.1 c.2.1 i) = rows c.1 c.2.1 := funext fun i => by
      split_ifs with h
      · have e : (D.M * c.2.1 + i.val) / D.M = c.2.1 := by
          rw [Nat.mul_add_div (NeZero.pos _), Nat.div_eq_of_lt (ZMod.val_lt i), add_zero]
        rw [res _ _ h]
        simp only [flat, Equiv.apply_symm_apply, e, at', dif_pos c.2.1.2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
          ZMod.natCast_zmod_val]
      · rfl
    show s.1.1 c + (p.inverse c.1 *ᵥ (_ - rows c.1 c.2.1)) c.2.2 = s.1.1 c
    rw [this, sub_self, mulVec_zero, Pi.zero_apply, add_zero]
  · simp only [made', w]
    split_ifs with h
    exacts [by rw [entry_at _ h, add_sub_cancel_right], rfl]
  · simp only [made', w]
    split_ifs with h
    exacts [by rw [entry_at _ h.1, h.2, Option.elim_some, add_sub_cancel_right], rfl]
  · simp only [made', w]
    split_ifs with h
    exacts [by rw [entry_at _ h.1, h.2, Option.elim_none], rfl]

theorem mean_four {A B R F S : Type} {_ : Fintype A} {_ : Nonempty A} {_ : Fintype B} {_ : Nonempty B} [Fintype R] [Nonempty R]
    [Fintype F] [Nonempty F] [Fintype S] [Nonempty S] {i : Fintype (A × B × R × F)} {_ : Nonempty (A × B × R × F)}
    {j : Fintype (R × S)} {_ : Nonempty (R × S)} (e : F ≃ S) (ψ : A → B → R × S → ℝ≥0∞) :
    (mean (unif (A × B × R × F)) fun ω => ψ ω.1 ω.2.1 (ω.2.2.1, e ω.2.2.2)) =
      mean (unif A) fun a => mean (unif B) fun b => mean (unif (R × S)) (ψ a b) := by
  obtain rfl : i = instFintypeProd _ _ := Subsingleton.elim _ _
  obtain rfl : j = instFintypeProd _ _ := Subsingleton.elim _ _
  rw [mean_unif_prod]
  refine congrArg _ (funext fun a => (mean_unif_prod _).trans (congrArg _ (funext fun b => ?_)))
  exact mean_unif_congr (Equiv.prodCongr (.refl R) e) (ψ a b)
/-- Uniform spare values, residues and rest give a uniform stream. -/
theorem streams_law : unif D.setting.Stream =
    (do pure (build y t (← unif D.Spare) (← draw D.batch y.r) (← unif D.Rest))) := ext_mean fun φ => by
  rw [← mean_unif_congr unflat, ← unif_map_affine (made' y t) (made_add y t) (made_onto y t), mean_map]
  simp only [mean_bind', mean_pure', mean_draw]
  exact (congrArg _ (funext fun ω => congrArg φ (unflat_made y t ω))).trans
    (mean_four unflat fun ε (w : Raw D.batch y.r) κ => φ (build y t ε w.res κ))
end ExactSeeds.SlotBatch.Prep.Proof
