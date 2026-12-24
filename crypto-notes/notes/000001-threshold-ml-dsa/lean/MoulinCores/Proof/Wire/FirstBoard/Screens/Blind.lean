import MoulinCores.Proof.Wire.FirstBoard.Screens.Forms

/-! # A false `D` leaves `e + a` nonzero, but for a guess of the first blind -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Screen
open Common Common.KeyOnly SeedEngine Finset Function Classical MoulinCores.Wire.Locks MoulinCores.Wire.Guess
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) {ε : ℝ}

/-- The last values, given the deposits and whether the first sums open. -/
def after (M : Notes R) (j : p.Party) (a : Name) (v : View) (e : Twin R) (J : Job R) (ξ : p.Party → Twin R) (u : Ans R) (x : Products R)
    (c₁ : Prop) : Run R (Ans R) := do
  let r : (Label.answer a v e).Msg := rest panel C C' M J (.answer a v e) (p.signers J.crew) {j}
  let c₂ := Shut panel C C' M J x a v e (← cell (.blind₂ J.kit.1))
  pure (pack J (if c₁ then fun i => (bare C x ξ i).1 - r.1 i else u.1)
    (if c₂ then fun i => (bare C x ξ i).2 - r.2.1 i else u.2.1, response C J v - r.2.2))
variable {panel C C'}
theorem inner_one (M : Notes R) (j a v e J ξ u) : inner panel C C' 1 M j a v e J ξ u = if Done C M J j (.answer a v e) then do
      let x ← sums panel C C' J; let b ← cell (.blind₁ J.kit.1); after panel C C' M j a v e J ξ u x (Shut₁ panel C C' M J x a v e b)
    else pure (pack J u.1 u.2) := by
  simp only [inner, after, one_ne_zero, if_false, if_true, bind_map_left]
theorem inner_two (M : Notes R) (j a v e J ξ u) : inner panel C C' 2 M j a v e J ξ u = if Done C M J j (.answer a v e) then do
      let x ← sums panel C C' J; after panel C C' M j a v e J ξ u x (Opens panel C C' M J x a v e)
    else pure (pack J u.1 u.2) := by
  simp only [inner, after, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, pure_bind]
variable (panel C C')
/-- Form 2, with a read of the first blind that it ignores. -/
def touched : Inn R := fun M j a v e J ξ => do
  let u ← sample (unif (Label.answer a v e).Msg)
  if Done C M J j (.answer a v e) then do
    let x ← sums panel C C' J; let _ ← cell (.blind₁ J.kit.1); after panel C C' M j a v e J ξ u x (Opens panel C C' M J x a v e)
  else pure (pack J u.1 u.2)
def guess : Bytes ⊕ Post R → Board R → Run R Prop
  | .inr (.send j (.answer a v e) J), B => if Done C B.2.1 J j (.answer a v e) ∧ (gaps J v).1 ≠ 0 then do
      let x ← sums panel C C' J; Shut₁ panel C C' B.2.1 J x a v e <$> cell (.blind₁ J.kit.1)
    else pure False
  | _, _ => pure False
variable {panel C C'}
theorem shut_cases (F : Fine (R := R) panel C C' ε) (M : Notes R) (J x a v e b) :
    (Shut₁ panel C C' M J x a v e b ↔ Opens panel C C' M J x a v e) ∨ (gaps J v).1 ≠ 0 ∧ Shut₁ panel C C' M J x a v e b := by
  by_cases h : (gaps J v).1 = 0
  · have e₁ : v.mask = J.base.masked v.chal := by
      have := F.rings.back.2.2 (J.base.masked v.chal - v.mask)
      rw [show R.upMask _ = 0 from h, map_zero] at this
      exact (sub_eq_zero.1 this.symm).symm
    exact .inl (by simp only [Shut₁, Opens, h, mul_zero, zero_add, sub_eq_zero, e₁, true_and])
  · by_cases s : Shut₁ panel C C' M J x a v e b
    · exact .inr ⟨h, s⟩
    · exact .inl ⟨fun k => (s k).elim, fun k => (h (by simp only [gaps, k.1, sub_self, map_zero])).elim⟩
theorem coupled_same {α : Type} (μ : PMF α) {Rel : α → α → Prop} (h : ∀ a ∈ μ.support, Rel a a) : Coupled Rel 1 0 μ μ := by
  have := coupled_maps (Rel := Rel) μ (f := id) (g := id) h
  rwa [PMF.map_id] at this
theorem field_le (F : Fine (R := R) panel C C' ε) {w : R.Λ .mask} (hw : w ≠ 0) (y : R.Λ .mask) :
    mean (unif (R.Λ .mask)) (fun b => ind (b * w + y = 0)) ≤ .ofReal ε := by
  obtain ⟨w', e⟩ := F.rings.fields.1.mul_inv_cancel hw
  refine (mean_ind_mono _ (E' := fun b => b ∈ ({-y * w'} : Set _)) fun b _ h => ?_).trans ((mean_unif_set _ 1 (by simp)).trans ?_)
  · rw [Set.mem_singleton_iff, ← eq_neg_of_add_eq_zero_left h, mul_assoc, e, mul_one]
  · have := ENNReal.ofReal_le_ofReal (F.rings.large .mask)
    rwa [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_one, ENNReal.ofReal_natCast, ← Nat.cast_one] at this
/-- All cells but the first blinds. -/
def Rest (z : Z R) : Prop := ∀ n, z ≠ .inl (.inr (.blind₁ n))
theorem plain_rest (z : Z R) (h : Plain z) : Rest z := by rintro n rfl; exact h
theorem reads_after (M : Notes R) (j a v e J ξ u x c) : Reads Rest (after panel C C' M j a v e J ξ u x c) := ⟨nofun, fun _ => trivial⟩
theorem open_eq (M : Notes R) (j a v J) {ϑ : ℕ} (h : ϑ ≠ 0) : «open» panel C C' ϑ M j a v J = sample (unif (Twin R)) := by
  simp only [«open», h, false_and, if_false, bind_pure]

theorem blind (F : Fine (R := R) panel C C' ε) : Within R ε (isGuess R) (mid panel C C' 3 1) (mid panel C C' 3 2) := fun D n hD => by
  have o : «open» (R := R) panel C C' 2 = «open» panel C C' 1 := by funext M j a v J; rw [open_eq _ _ _ _ _ two_ne_zero, open_eq _ _ _ _ _ one_ne_zero]
  rw [mid_eq _ _ _ (by omega), mid_eq _ _ _ le_rfl, o]
  refine hop (guess panel C C') (k₁ := gen panel C C' («open» panel C C' 1) (touched panel C C'))
    (Rel := fun (a : Board R × Tab (V R)) s _ T => a = (s, T)) (Inv := fun _ T => ∀ n, T (.inl (.inr (.blind₁ n))) = none)
    ?_ (blur_gen (fun _ _ _ _ _ => .refl _) fun M j a v e J ξ => Blur.right _ fun u => ?_) (fun x B T h r hr n => ?_) ?_ D hD rfl fun _ => rfl
  · rintro x _ B L T rfl -
    refine cases_other (E := fun x => Coupled (fun r r' => Hit (ν R) (guess panel C C') ((x, B) :: L) r'.2 ∨ r.1 = r'.1.1 ∧ r.2 = (r'.1.2, r'.2)) 1 0
      (under (ro (ν R)) (gen panel C C' («open» panel C C' 1) (drawn panel C C' 1)) x (B, T))
      (lawWith (ro (ν R)) (gen panel C C' («open» panel C C' 1) (touched panel C C') x B) T)) (fun x h => ?_) (fun j a v J => ?_) (fun j a v e J => ?_) x
    all_goals
      rw [← PMF.map_id (lawWith _ _ T)]
      refine Coupled.map ?_
    · rw [gen_other h]; exact coupled_same _ fun _ _ => .inr ⟨rfl, rfl⟩
    · rw [gen_open, gen_open]; exact coupled_same _ fun _ _ => .inr ⟨rfl, rfl⟩
    rw [gen_answer, gen_answer]
    split_ifs
    swap
    · exact coupled_same _ fun _ _ => .inr ⟨rfl, rfl⟩
    simp only [answerWith, drawn, touched, inner_one, map_bind, bind_assoc, lawWith_seq]
    refine coupled_binds _ fun ξ _ => coupled_binds _ fun u _ => ?_
    by_cases d : Done C B.2.1 J j (.answer a v e)
    swap
    · simp only [if_neg d]; exact coupled_same _ fun _ _ => .inr ⟨rfl, rfl⟩
    simp only [if_pos d, lawWith_seq, PMF.bind_bind]
    refine coupled_binds _ fun x hx => coupled_binds _ fun b hb => ?_
    rcases shut_cases F B.2.1 J x.1 a v e b.1 with h | h
    · rw [propext h]; exact coupled_same _ fun _ _ => .inr ⟨rfl, rfl⟩
    · refine Coupled.of_forall _ fun r hr _ => .inl ⟨_, List.mem_cons_self, ?_⟩
      have g : Grows b.2 r.2 := by
        obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        exact ((grows_run _ _ y hy).trans (grows_run _ _ z hz)).trans (grows_run _ _ r hr)
      have gx := gives_run (asks_sums J) _ x hx _ ((grows_run _ _ b hb).trans g)
      have gb := gives_run (q := cell (.blind₁ J.kit.1)) (fun _ => trivial) _ b hb _ g
      simp only [guess, id, if_pos (And.intro d h.1), odds_seq, odds_map, gx, gb, mean_pure]
      exact ind_pos h.2
  · rw [inner_two]
    split_ifs
    · exact Blur.right _ fun x => Blur.drop _ _
    · exact .refl _
  · refine (off_run (reads_gen plain_rest (fun M j a v J => ?_) (fun M j a v e J ξ => ?_) x B) T r hr _ fun k => k n rfl).trans (h n)
    · rw [open_eq _ _ _ _ _ one_ne_zero]; exact reads_sample _
    · refine (reads_sample _).bind fun u => ?_
      rw [inner_two]
      exact reads_ite ((reads_mono (reads_sums J) plain_rest).bind fun x => reads_after ..) (reads_pure _)
  · intro x B T h
    refine cases_other (E := fun x => odds (ν R) (guess panel C C' x B) T ≤ (isGuess R x).toNat * ENNReal.ofReal ε) (fun x k => ?_)
      (fun j a v J => (odds_pure _ _).le.trans (by simp)) (fun j a v e J => ?_) x
    · have : guess panel C C' x B = pure False := by
        rcases x with _ | _ | _ | ⟨j, l, J⟩ | _ | _
        case inr.send => cases l; exacts [rfl, rfl, rfl, k.elim]
        all_goals rfl
      rw [this, odds_pure]; simp
    · simp only [guess, isGuess, Bool.toNat_true, Nat.cast_one, one_mul]
      split_ifs with k
      · rw [odds_seq]
        refine mean_le _ fun x hx => ?_
        have := (off_run (reads_mono (reads_sums J) plain_rest) T x hx _ fun k => k J.kit.1 rfl).trans (h _)
        refine (odds_fresh this _).le.trans ?_
        simp only [Shut₁, add_sub_assoc]
        exact field_le F k.2 _
      · rw [odds_pure]; simp

end MoulinCores.Wire.First.Mid.Screen
