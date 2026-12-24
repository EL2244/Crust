import LowDegreePcd.CellTimeInduction
/-! The compiler with cells: the bounds on E1-E5 off P. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
variable {F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N : Type*} [Field F] [AddCommGroup Φ] [Module F Φ]
  [AddCommGroup Y] [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk]
  [Fintype (Φ →ₗ[F] Y)] [Fintype W]
namespace PCDBlocks
variable (Z : PCDBlocks F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N) (R : LRun Y Z.Lc) {η : ℝ}
def hh (x : W) (y : Y) : Dig := Z.M.τ (Z.o x + y)
/-- η bounds the probability of any digest given the coins -/
def Eta (η : ℝ) : Prop := ∀ σ r, P (fun y => Z.O.kap y = r ∧ Z.M.τ y = σ) ≤ η * P (fun y => Z.O.kap y = r)
lemma fib (hη : Z.Eta η) (w σ) : P (fun y => Z.hh w y = σ) ≤ η := by
  refine (P_equiv (Equiv.addLeft (Z.o w)) (fun y => Z.M.τ y = σ)).le.trans ?_
  simpa [P_true] using P_cond Z.O.kap (fun _ => True) (fun _ y => Z.M.τ y = σ) η fun r _ => hη σ r
lemma prsS_agree {S S'} {f g : Φ →ₗ[F] Y} (a : Agree S f g) (b : Agree S' f g) : Z.prsS S S' g = Z.prsS S S' f := by
  funext x; unfold prsS; rw [Z.db_agree a, Z.db_agree b]
lemma prs_meas {j} {f g : Φ →ₗ[F] Y} (b : Agree (R.Ss Z.hd j f) f g) : Z.prs R j g = Z.prs R j f := by
  have b0 : Agree (R.S j f) f g := b.mono le_sup_left
  funext x; unfold prs; rw [R.meas0 j f g b0, (LRun.Ss_meas b0).1, Z.prsS_agree b0 b]
lemma head_of_open {j f x} (o : R.Open Z.hd j f x) : Z.hd x = x := by
  obtain ⟨y, _, rfl⟩ := o; exact Z.hd_hd y
lemma not_loc {j f x} (nw : R.NewO Z.hd j f (Z.hd x)) : x ∉ R.loc j f := fun l => nw.2 ⟨x, l, rfl⟩
lemma J_sub (S' k) : k.elim ∅ Z.O.J ⊆ Z.JpK S' k := by
  unfold JpK; split_ifs
  · exact subset_insert _ _
  · exact Subset.rfl

theorem E12_le (hB : R.T ≤ Z.Lc.B) (h0 : 0 ≤ η) (hη : Z.Eta η) (hν : R.NuFresh Z.Lc.e Z.hh η)
    (hf : R.HeadFirst Z.hd) :
    R.M R.n (fun f => R.Fr Z.hd (Z.Jp R) f ∧ (Z.E1 R f ∨ Z.E2 R f)) ≤ η * (R.T.choose 2 : ℕ) := by
  let _ : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Equiv.injective _)
  let NB : ℕ → W → W → (Φ →ₗ[F] Y) → Prop := fun j x x' f =>
    (R.Open Z.hd (j+1) f x ∧ R.Open Z.hd (j+1) f x') ∧ ¬ (R.Open Z.hd j f x ∧ R.Open Z.hd j f x')
  have mNB : ∀ j x x' f g, NB j x x' f → Agree (R.S j f) f g → NB j x x' g := fun j x x' f g a b => by
    simp only [NB, (LRun.open_meas b).1, (LRun.open_meas b).2]; exact a
  refine le_trans (R.M_mono ?_) (R.chargeM (ι := Fin R.n × W × W) R.n _ η h0
    (fun i f => NB i.1 i.2.1 i.2.2 f ∧
      ((Z.M.ty i.2.1 = Z.M.ty i.2.2 ∧ i.2.1 < i.2.2) ∨ Z.M.ty i.2.1 < Z.M.ty i.2.2))
    (fun i f => R.Fr Z.hd (Z.Jp R) f ∧ NB i.1 i.2.1 i.2.2 f ∧
      (((Z.M.ty i.2.1 = Z.M.ty i.2.2 ∧ i.2.1 < i.2.2) ∧ Z.dig f i.2.1 = Z.dig f i.2.2) ∨
      (Z.Lc.e i.2.1 ∉ R.S i.1 f ∧ Z.M.slot i.2.2 (Z.M.ty i.2.1) = some (Z.dig f i.2.1)))) ?_ ?_)
  · rintro f ⟨fr, ⟨x, x', ne, t, a, b, c⟩ | ⟨j, hj, x, x', a, b, c⟩⟩
    · rcases lt_or_gt_of_ne ne with l | l
      · obtain ⟨j, hj, y⟩ := first_time (A := fun j => R.Open Z.hd j f x ∧ R.Open Z.hd j f x')
          (fun c => LRun.not_open0 f _ c.1) ⟨a, b⟩
        exact ⟨(⟨j, hj⟩, x, x'), fr, y, .inl ⟨⟨t, l⟩, c⟩⟩
      · obtain ⟨j, hj, y⟩ := first_time (A := fun j => R.Open Z.hd j f x' ∧ R.Open Z.hd j f x)
          (fun c => LRun.not_open0 f _ c.1) ⟨b, a⟩
        exact ⟨(⟨j, hj⟩, x', x), fr, y, .inl ⟨⟨t.symm, l⟩, c.symm⟩⟩
    · exact ⟨(⟨j, hj⟩, x, x'), fr, b, .inr ⟨a, c⟩⟩
  · intro f
    rw [← card_image_of_injOn (f := Prod.snd)]
    · refine (asym_card (univ.filter (R.Open Z.hd R.n f)) _ (fun q hq => ?_) fun q a b => ?_).trans
        (Nat.choose_le_choose 2 (LRun.open_card hB f le_rfl))
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
        have := (of_filter hi).1.1
        exact ⟨mem_filter.2 ⟨mem_univ _, this.1.mono i.1.2⟩, mem_filter.2 ⟨mem_univ _, this.2.mono i.1.2⟩⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 a
        obtain ⟨i', hi', e⟩ := mem_image.1 b
        have y := (of_filter hi').2
        rw [e] at y
        simp only [Prod.fst_swap, Prod.snd_swap] at y
        rcases (of_filter hi).2 with x | x <;> rcases y with y | y
        · exact lt_asymm x.2 y.2
        · exact y.ne x.1.symm
        · exact x.ne y.1.symm
        · exact lt_asymm x y
    · rintro ⟨i, q⟩ a ⟨i', q'⟩ b (rfl : q = q')
      have a := (of_filter (mem_coe.1 a)).1
      have b := (of_filter (mem_coe.1 b)).1
      exact Prod.ext (Fin.ext (time_uniq (A := fun j => R.Open Z.hd j f q.1 ∧ R.Open Z.hd j f q.2)
        (fun _ _ l o => ⟨o.1.mono l, o.2.mono l⟩) a b)) rfl
  · rintro ⟨j, x, x'⟩
    have one : ∀ w w' (G : (Φ →ₗ[F] Y) → Prop), w ≠ w' → (∀ f g, G f → Agree (R.S j f) f g → G g) →
        (∀ f, G f → R.NewO Z.hd j f w ∧ R.Open Z.hd (j+1) f w') →
        R.M R.n (fun f => R.Fr Z.hd (Z.Jp R) f ∧ G f ∧ Z.dig f w = Z.dig f w') ≤ η * R.M R.n G := by
      intro w w' G ne mG hG
      refine LRun.headhit hf Z.hd_hd (Z.fib hη) hν j.2 w {w'} G (fun f => Z.dig f w') mG (fun f g b => ?_)
        fun f a => ⟨LRun.miss (Z.not_loc R (by rw [Z.head_of_open R (hG f a).1.1]; exact (hG f a).1)) {w'} ne le_rfl,
          (hG f a).1.1, fun y (hy : y = w') => by rw [hy]; exact (hG f a).2,
          fun s m => ne ((LRun.new_prog hf Z.hd_hd s (hG f a).1).symm.trans m)⟩
      simp only [dig, val, b _ (Submodule.subset_span ⟨w', rfl, rfl⟩)]
    by_cases c : Z.M.ty x = Z.M.ty x' ∧ x < x'
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (R.M_mono (A := NB j x x') fun f a => ⟨a, .inl c⟩) h0)
      have red : ∀ f, (((Z.M.ty x = Z.M.ty x' ∧ x < x') ∧ Z.dig f x = Z.dig f x') ∨
          (Z.Lc.e x ∉ R.S j f ∧ Z.M.slot x' (Z.M.ty x) = some (Z.dig f x))) → Z.dig f x = Z.dig f x' :=
        fun f a => a.elim (·.2) fun a => absurd c.1 (Z.M.slot_lt _ _ _ a.2).ne
      rw [R.M_split _ (NB j x x') (fun f => R.Open Z.hd j f x), R.M_split _ _ (fun f => R.Open Z.hd j f x), mul_add]
      refine add_le_add (le_trans (R.M_mono fun f a => ⟨a.1.1, ⟨a.1.2.1, a.2⟩, (red f a.1.2.2).symm⟩)
        (one x' x _ c.2.ne' (fun f g a b => ⟨mNB _ _ _ f g a.1 b, by rw [(LRun.open_meas b).2]; exact a.2⟩)
          fun f a => ⟨⟨a.1.1.2, fun o => a.1.2 ⟨a.2, o⟩⟩, a.1.1.1⟩))
        (le_trans (R.M_mono fun f a => ⟨a.1.1, ⟨a.1.2.1, a.2⟩, red f a.1.2.2⟩)
        (one x x' _ c.2.ne (fun f g a b => ⟨mNB _ _ _ f g a.1 b, by rw [(LRun.open_meas b).2]; exact a.2⟩)
          fun f a => ⟨⟨a.1.1.1, a.2⟩, a.1.1.2⟩))
    · refine le_trans (R.M_mono ?_) ((LRun.headhit (X := Z.Jp R) hf Z.hd_hd (Z.fib hη) hν j.2 x ∅
        (fun f => (NB j x x' f ∧ Z.M.ty x < Z.M.ty x') ∧ Z.Lc.e x ∉ R.S j f)
        (fun _ => (Z.M.slot x' (Z.M.ty x)).getD (Z.M.τ 0)) ?_ (fun _ _ _ => rfl) ?_).trans
        (mul_le_mul_of_nonneg_left (R.M_mono fun f a => ⟨a.1.1, .inr a.1.2⟩) h0))
      · rintro f ⟨fr, nb, a | a⟩
        · exact absurd a.1 c
        · exact ⟨fr, ⟨⟨nb, Z.M.slot_lt _ _ _ a.2⟩, a.1⟩, by have := a.2; simp only at this; rw [this]; rfl⟩
      · intro f g a b
        exact ⟨⟨mNB _ _ _ f g a.1.1 b, a.1.2⟩, by rw [R.meas0 j f g b]; exact a.2⟩
      · exact fun f a => ⟨by simpa using a.2, a.1.1.1.1, by simp, by simp⟩

theorem E3_le (hB : R.T ≤ Z.Lc.B) :
    R.M R.n (fun f => R.Fr Z.hd (Z.Jp R) f ∧ Z.E3 R f) ≤ Z.O.ε * R.T := by
  have hε : 0 ≤ Z.O.ε := (P_nonneg _).trans (Z.O.Bad_den 0 (.start fun _ => none))
  refine le_trans (R.M_mono ?_) (LRun.charge_cells (hd := Z.hd) hB _ hε (fun j a f => R.Fr Z.hd (Z.Jp R) f ∧
    R.NewO Z.hd j f a ∧ ¬ (R.prog j f).isSome ∧ Z.M.Round a ∧ ∃ p, Z.prs R j f a = some p ∧
    (∀ i, Z.blk i a ∉ Z.Lc.R' (Z.O.J p)) ∧ Z.O.Bad f p (Z.cv f a)) fun j hj a => ?_)
  · rintro f ⟨fr, j, hj, a, x⟩; exact ⟨j, hj, a, fr, x⟩
  by_cases mu : Z.mute a
  · refine le_trans (R.M_mono (B := fun _ => False) ?_) (by
      simpa [PRun.M] using mul_nonneg hε (R.M_nonneg j fun f => R.NewO Z.hd j f a))
    rintro f ⟨-, -, -, -, p, hp, -, b⟩
    exact Z.mute_ok _ _ _ _ _ _ mu hp b
  have ecv : ∀ f, Z.cv f a = Z.O.kap ∘ fun i => Z.o (Z.blk i a) + f (Z.Lc.e (Z.blk i a)) :=
    fun f => funext fun i => if_neg mu
  let J := fun f => (Z.prs R j f a).elim ∅ Z.O.J
  let G := fun f => R.NewO Z.hd j f a ∧ Z.M.Round a ∧ ∀ i, Z.blk i a ∉ Z.Lc.R' (J f)
  let Bad := fun f (y : Blk → Y) => ∃ p, Z.prs R j f a = some p ∧
    Z.O.Bad f p (Z.O.kap ∘ fun i => Z.o (Z.blk i a) + y i)
  have mm : ∀ f g, G f → Agree (R.Ss Z.hd j f) f g → Agree (spanPts F Z.Lc.ev (J f)) f g →
      G g ∧ J g = J f ∧ ∀ y, Bad f y → Bad g y := by
    intro f g x b1 b2
    have eJ : J g = J f := by simp only [J, Z.prs_meas R b1]
    refine ⟨⟨x.1.meas (b1.mono le_sup_left), x.2.1, eJ ▸ x.2.2⟩, eJ, ?_⟩
    rintro y ⟨p, hp, bad⟩
    simp only [J, hp, Option.elim] at b2
    exact ⟨p, by rw [Z.prs_meas R b1, hp], Z.O.Bad_meas p f g b2 _ bad⟩
  refine le_trans (LRun.insQ (hd := Z.hd) (X := Z.Jp R) hj a _
    (fun f => R.Ss Z.hd (j+1) f ⊔ spanPts F Z.Lc.ev (J f)) ?_ _ ?_) ((R.masterV j G
      (fun f => (R.S j f ⊔ spanPts F Z.Lc.ev (J f)) ⊔ Submodule.span F (Z.Lc.e '' {x | R.Open Z.hd j f (Z.hd x)}))
      (fun i => Z.Lc.e (Z.blk i a)) Bad Z.O.ε ?_ (fun _ _ => le_sup_of_le_left le_sup_left) ?_ ?_).trans
      (mul_le_mul_of_nonneg_left (R.M_mono fun f x => x.1) hε))
  · rintro f g ⟨x, y⟩ b
    have b1 := b.mono (le_sup_of_le_left (LRun.Ss_mono f (Nat.le_succ j)))
    obtain ⟨m1, m2, m3⟩ := mm f g x b1 (b.mono le_sup_right)
    have : (fun i => g (Z.Lc.e (Z.blk i a))) = fun i => f (Z.Lc.e (Z.blk i a)) := funext fun i =>
      (b _ (Submodule.mem_sup_left (LRun.mem_Ss (by rw [Z.hd_blk a i x.2.1]; exact x.1.1)))).symm
    exact ⟨⟨m1, this ▸ m3 _ y⟩, by simp only [m2, (LRun.Ss_meas (b1.mono le_sup_left)).2]⟩
  · rintro f ⟨fr, x1, x2, x3, p, hp, x4, x5⟩
    exact ⟨⟨⟨x1, x3, by simp only [J, hp, Option.elim]; exact x4⟩, p, hp, ecv f ▸ x5⟩, fr, x2, x1,
      sup_le_sup_left (Submodule.span_mono (Set.image_mono (coe_subset.2 (Z.J_sub _ _)))) _⟩
  · intro f g x b
    have b1 : Agree (R.Ss Z.hd j f) f g := b.mono (sup_le_sup_right le_sup_left _)
    have b0 : Agree (R.S j f) f g := b1.mono le_sup_left
    obtain ⟨m1, m2, m3⟩ := mm f g x b1 (b.mono (le_sup_of_le_left le_sup_right))
    exact ⟨m1, by simp only [m2, R.meas0 j f g b0, (LRun.open_meas b0).2], m3⟩
  · intro f x
    refine Free.indep _ (Z.blk_inj a x.2.1) (fun i => LRun.free (Z.not_loc R ?_) (x.2.2 i)) _ fun i o => x.1.2 ?_
    · rw [Z.hd_blk a i x.2.1]; exact x.1
    · rw [← Z.hd_blk a i x.2.1]; exact o
  · intro f _
    simp only [Bad]
    cases Z.prs R j f a with
    | none => simpa [P] using hε
    | some p =>
      refine le_trans (le_of_eq ?_) (Z.O.Bad_den f p)
      rw [← P_equiv (Equiv.addLeft fun i => Z.o (Z.blk i a)) (fun y => Z.O.Bad f p (Z.O.kap ∘ y))]
      congr 1; funext y; simp; rfl

def rowK (S' : Submodule F Φ) (k : Option (Pre (Word Ty Sym) (Blk → C))) : Φ × (Y → Prop) :=
  if h : ∃ g ∈ k.elim [] fun p => Z.O.gates (Z.O.Ext p), Z.Lc.ev g.1 ∉ S' then (Z.Lc.ev h.choose.1, h.choose.2)
  else (0, fun _ => False)

theorem E4_le (hB : R.T ≤ Z.Lc.B) (hδ : 0 ≤ Z.O.δ) :
    R.M R.n (fun f => R.Fr Z.hd (Z.Jp R) f ∧ Z.E4 R f) ≤ Z.O.δ * R.T := by
  let ex := fun j a f => ∃ g ∈ (Z.prs R j f a).elim [] fun p => Z.O.gates (Z.O.Ext p), Z.Lc.ev g.1 ∉ R.Ss Z.hd j f
  let row := fun j a f => Z.rowK (R.Ss Z.hd j f) (Z.prs R j f a)
  refine le_trans (R.M_mono ?_) (LRun.charge_cells (hd := Z.hd) hB _ hδ (fun j a f => R.Fr Z.hd (Z.Jp R) f ∧
    ¬ (R.prog j f).isSome ∧ (R.NewO Z.hd j f a ∧ ex j a f) ∧ (row j a f).2 (f (row j a f).1)) fun j hj a => ?_)
  · rintro f ⟨fr, j, hj, a, x1, x2, p, hp, t, b⟩
    refine ⟨j, hj, a, fr, x2, ⟨x1, by simp only [ex, hp]; exact b⟩, ?_⟩
    simp only [row, hp, rowK, Option.elim_some]
    rw [dif_pos b]
    exact t _ b.choose_spec.1
  have mm : ∀ f g, Agree (R.Ss Z.hd j f) f g → row j a g = row j a f ∧ ex j a g = ex j a f ∧
      R.Ss Z.hd j g = R.Ss Z.hd j f := fun f g b => by
    simp only [row, ex, Z.prs_meas R b, (LRun.Ss_meas (b.mono le_sup_left)).1, and_self]
  refine le_trans (LRun.insQ (hd := Z.hd) (X := Z.Jp R) hj a _
    (fun f => R.Ss Z.hd j f ⊔ F ∙ (row j a f).1) ?_ _ ?_) ((R.masterM j (fun f => R.NewO Z.hd j f a ∧ ex j a f)
      (R.Ss Z.hd j) (fun f => (row j a f).1) (fun f => (row j a f).2) Z.O.δ ?_ (fun _ _ => le_sup_left) ?_ ?_).trans
      (mul_le_mul_of_nonneg_left (R.M_mono fun f x => x.1) hδ))
  · rintro f g ⟨x, y⟩ b
    obtain ⟨m1, m2, m3⟩ := mm f g (b.mono le_sup_left)
    simp only [m1, m2, m3]
    rw [← b _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))]
    exact ⟨⟨⟨x.1.meas (b.mono (le_sup_of_le_left le_sup_left)), x.2⟩, y⟩, trivial⟩
  · rintro f ⟨fr, x1, x2⟩
    refine ⟨x2, fr, x1, x2.1.1, sup_le_sup (LRun.Ss_mono f (Nat.le_succ j))
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)⟩
    simp only [row, rowK, Jp, JpK]
    rw [dif_pos x2.1.2, dif_pos x2.1.2]
    exact mem_spanPts (mem_insert_self _ _)
  · intro f g x b
    obtain ⟨m1, m2, m3⟩ := mm f g b
    simp only [m1, m2, m3]
    exact ⟨⟨x.1.meas (b.mono le_sup_left), x.2⟩, trivial, trivial, trivial⟩
  · intro f x
    simp only [row, rowK]
    rw [dif_pos x.2]; exact x.2.choose_spec.2
  · intro f x
    simp only [row, rowK]
    rw [dif_pos x.2]
    have m := x.2.choose_spec.1
    generalize x.2.choose = g at m
    cases hp : Z.prs R j f a with
    | none => simp [hp] at m
    | some p => rw [hp] at m; exact Z.O.gate_den _ g m

theorem E5_le (hB : R.T ≤ Z.Lc.B) (hB' : Z.O.u' ≤ Z.Lc.B') (h0 : 0 ≤ η) (hη : Z.Eta η) :
    R.M R.n (fun f => R.Fr Z.hd (Z.Jp R) f ∧ Z.E5 R f) ≤ Z.O.u' * η * R.T := by
  refine le_trans (R.M_mono ?_) (LRun.charge_cells (hd := Z.hd) hB _ (by positivity) (fun j w f =>
    R.Fr Z.hd (Z.Jp R) f ∧ R.NewO Z.hd j f w ∧ ¬ (R.prog j f).isSome ∧
    ∃ x ∈ Z.Lc.R' (Z.Jl R j f w (Z.cv f w)), Z.M.slot x (Z.M.ty w) = some (Z.dig f w)) fun j hj w => ?_)
  · rintro f ⟨fr, j, hj, a, x⟩; exact ⟨j, hj, a, fr, x⟩
  let J := fun f (r : C) => Z.Jl R j f w fun i =>
    if Z.blk i w = w then (if Z.mute w then Z.O.kap 0 else r) else Z.cv f w i
  let U := fun f => R.Ss Z.hd j f ⊔ Submodule.span F (Z.Lc.e '' {x | Z.hd x = w ∧ x ≠ w})
  have mm : ∀ f g, Agree (U f) f g → J g = J f := by
    intro f g b
    have b1 := b.mono le_sup_left
    have b0 : Agree (R.S j f) f g := b1.mono le_sup_left
    funext r
    simp only [J, Jl, Z.prs_meas R b1, R.meas0 j f g b0, Z.db_agree b0]
    by_cases c : Z.M.kind w = .other
    · simp only [c, if_true]
    · simp only [c, if_false]
      have rd : Z.M.Round w := by
        unfold Fmt1.Round
        cases hk : Z.M.kind w <;> simp_all
      congr 2; funext p; congr 1; funext i
      by_cases c' : Z.blk i w = w
      · simp only [c', if_true]
      · simp only [c', if_false, cv, val, b _ (Submodule.mem_sup_right (Submodule.subset_span ⟨_, ⟨Z.hd_blk w i rd, c'⟩, rfl⟩))]
  have Ule : ∀ f, R.NewO Z.hd j f w → U f ≤ R.Ss Z.hd (j+1) f := fun f x =>
    sup_le (LRun.Ss_mono f (Nat.le_succ j)) (le_sup_of_le_right (Submodule.span_mono (Set.image_mono
      fun y hy => by have := x.1; rw [← hy.1] at this; exact this)))
  refine le_trans (LRun.insQ (hd := Z.hd) (X := Z.Jp R) hj w _ (R.Ss Z.hd (j+1)) ?_ _ ?_)
    (R.masterM j (fun f => R.NewO Z.hd j f w) U (fun _ => Z.Lc.e w) (fun f y => ∃ x ∈ Z.Lc.R'
      (J f (Z.O.kap (Z.o w + y))), Z.M.slot x (Z.M.ty w) = some (Z.M.τ (Z.o w + y))) _ ?_
      (fun _ _ => le_sup_of_le_left le_sup_left) ?_ ?_)
  · rintro f g ⟨x, y⟩ b
    have b0 : Agree (R.S j f) f g := b.mono (le_sup_of_le_left (R.mono j f))
    rw [mm f g (b.mono (Ule f x)), ← b _ (LRun.mem_Ss (by rw [Z.head_of_open R x.1]; exact x.1))]
    exact ⟨⟨x.meas b0, y⟩, (LRun.Ss_meas b0).2⟩
  · rintro f ⟨fr, x1, x2, x3⟩
    refine ⟨⟨x1, ?_⟩, fr, x2, x1, le_sup_left⟩
    have : (fun i => if Z.blk i w = w then (if Z.mute w then Z.O.kap 0 else Z.O.kap (Z.o w + f (Z.Lc.e w)))
        else Z.cv f w i) = Z.cv f w := by
      funext i
      by_cases c : Z.blk i w = w
      · simp only [cv, val, kp, c, if_true]
      · rw [if_neg c]
    simp only [J, this]; exact x3
  · intro f g x b
    have b0 : Agree (R.S j f) f g := b.mono (le_sup_of_le_left le_sup_left)
    exact ⟨x.meas b0, by simp only [U, (LRun.Ss_meas b0).1], rfl, by simp only [mm f g b]⟩
  · intro f x
    have hh := Z.head_of_open R x.1
    refine LRun.miss (Z.not_loc R (hh.symm ▸ x)) {y | y ≠ w} (by simp) (sup_le (sup_le_sup_left
      (Submodule.span_mono (Set.image_mono fun y hy (c : y = w) => x.2 (by rw [← hh, ← c]; exact hy))) _)
      (le_sup_of_le_right (Submodule.span_mono (Set.image_mono fun y hy => hy.2))))
  · intro f _
    refine (P_equiv (Equiv.addLeft (Z.o w)) (fun y => ∃ x ∈ Z.Lc.R' (J f (Z.O.kap y)),
      Z.M.slot x (Z.M.ty w) = some (Z.M.τ y))).le.trans ?_
    have := P_cond Z.O.kap (fun _ => True) (fun r y => ∃ x ∈ Z.Lc.R' (J f r),
      Z.M.slot x (Z.M.ty w) = some (Z.M.τ y)) (Z.O.u' * η) fun r _ => by
        have cd : (J f r).card ≤ Z.O.u' := by
          simp only [J, Jl]
          by_cases c : Z.M.kind w = .other
          · rw [if_pos c]; exact Z.O.Jt_card _ _
          · rw [if_neg c]
            cases Z.prs R j f w with
            | none => simp
            | some p => exact Z.O.Jc_card _ _
        have cd' : ((Z.Lc.R' (J f r)).card : ℝ) ≤ Z.O.u' := by
          exact_mod_cast (Z.Lc.R'_card _ (cd.trans hB')).trans cd
        refine le_trans (P_mono fun y ⟨a, x, b, c⟩ => ⟨x, b, a, by rw [c]; rfl⟩) ((P_exists (Z.Lc.R' (J f r))
          fun x y => Z.O.kap y = r ∧ Z.M.τ y = (Z.M.slot x (Z.M.ty w)).getD (Z.M.τ 0)).trans
          ((sum_le_sum fun x _ => hη _ r).trans ?_))
        rw [sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right cd' (mul_nonneg h0 (P_nonneg _))
    simpa [P_true] using this

def κ (T : ℕ) (η : ℝ) : ℝ := T * Z.O.ε + (T.choose 2 + T * Z.O.u') * η + T * Z.O.δ

theorem off_le (hB : R.T ≤ Z.Lc.B) (hB' : Z.O.u' ≤ Z.Lc.B') (h0 : 0 ≤ η) (hη : Z.Eta η) (hδ : 0 ≤ Z.O.δ)
    (hν : R.NuFresh Z.Lc.e Z.hh η) (so : Z.SimOK R) :
    R.M R.n (fun f => R.Fr Z.hd (Z.Jp R) f ∧ ¬ Z.Off R f) ≤ Z.κ R.T η := by
  refine le_trans (R.M_mono ?_) (((R.M_or _ _ _).trans (add_le_add (Z.E12_le R hB h0 hη hν so.hf)
    ((R.M_or _ _ _).trans (add_le_add (Z.E3_le R hB) ((R.M_or _ _ _).trans
      (add_le_add (Z.E4_le R hB hδ) (Z.E5_le R hB hB' h0 hη))))))).trans (le_of_eq ?_))
  · rintro f ⟨fr, n⟩
    by_contra c
    simp only [fr, true_and, not_or] at c
    exact n ⟨so, fr, c.1.1, c.1.2, c.2.1, c.2.2.1, c.2.2.2⟩
  · unfold κ; ring
end PCDBlocks
end LowDegreeOracle
#print axioms LowDegreeOracle.PCDBlocks.off_le
