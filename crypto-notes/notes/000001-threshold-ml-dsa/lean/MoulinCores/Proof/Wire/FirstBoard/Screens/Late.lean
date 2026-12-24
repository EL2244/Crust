import MoulinCores.Proof.Wire.FirstBoard.Screens.Record

/-! # The screen makes the last Open uniform, and the factors the sums of the last Answer -/
noncomputable section
namespace MoulinCores.Wire.First.Mid
namespace Screen
open Common Common.KeyOnly SeedEngine Finset Function Classical MoulinCores.Wire.Locks
open scoped ENNReal
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ} {α β : Type}
attribute [-instance] instDecidableEqSum

/-- Uniform factors times a value that is zero or a unit. -/
theorem factor_law {Λ ι : Type} [CommRing Λ] [Fintype Λ] [Fintype ι] [DecidableEq ι] (hf : IsField Λ) (w : Λ) (c d : ι → Λ) (G : (ι → Λ) → ℝ≥0∞) :
    mean (unif (ι → Λ)) (fun f => G fun i => f i * w + c i - d i) = mean (unif (ι → Λ)) fun u => G (if w = 0 then fun i => c i - d i else u) := by
  split_ifs with h
  · simp only [h, mul_zero, zero_add]
  · obtain ⟨w', e⟩ := hf.mul_inv_cancel h
    exact mean_unif_equiv ⟨fun f i => f i * w + c i - d i, fun u i => (u i + d i - c i) * w',
      fun f => funext fun i => by simp [mul_assoc, e], fun u => funext fun i => by simp [mul_assoc, mul_comm w', e]⟩ G
theorem answer_law (F : Fine (R := R) panel C C' ε) (M : Notes R) (j a v e) (J : Job R) (ξ x) (b : Twin R) (G : Ans R → ℝ≥0∞) :
    mean (unif (p.Party → Twin R)) (fun f => G (factored panel C C' M j a v e J ξ x (b * gaps J v - M.opening panel C C' J.crew J.named x a v) f)) =
      mean (unif (Label.answer a v e).Msg) fun u =>
        let r : (Label.answer a v e).Msg := rest panel C C' M J (.answer a v e) (p.signers J.crew) {j}
        G (pack J (if Shut₁ panel C C' M J x a v e b.1 then fun i => (bare C x ξ i).1 - r.1 i else u.1)
          (if Shut panel C C' M J x a v e b.2 then fun i => (bare C x ξ i).2 - r.2.1 i else u.2.1, response C J v - r.2.2)) := by
  have e₁ : Shut₁ panel C C' M J x a v e b.1 ↔ (e + (b * gaps J v - M.opening panel C C' J.crew J.named x a v)).1 = 0 := by
    simp only [Shut₁, Prod.fst_add, Prod.fst_sub, Prod.fst_mul]; rw [add_comm, add_sub_assoc]
  have e₂ : Shut panel C C' M J x a v e b.2 ↔ (e + (b * gaps J v - M.opening panel C C' J.crew J.named x a v)).2 = 0 := by
    simp only [Shut, Prod.snd_add, Prod.snd_sub, Prod.snd_mul]; rw [add_comm, add_sub_assoc]
  rw [show unif (Label.answer a v e).Msg = unif ((p.Party → R.Λ .mask) × (p.Party → R.Λ .pass) × Vec 5 Fq) from unif_eq _,
    ← mean_unif_congr (Equiv.arrowProdEquivProdArrow _ (fun _ => R.Λ .mask) fun _ => R.Λ .pass).symm]
  simp only [mean_unif_prod, mean_const, e₁, e₂, factored, Prod.fst_add (_ * _), Prod.snd_add (_ * _), Prod.fst_mul _ (e + _), Prod.snd_mul _ (e + _)]
  generalize e + (b * gaps J v - M.opening panel C C' J.crew J.named x a v) = w
  generalize rest panel C C' M J (.answer a v e) (p.signers J.crew) {j} = r
  refine (factor_law F.rings.fields.1 w.1 (fun i => (bare C x ξ i).1) r.1 fun y₁ => mean (unif (p.Party → R.Λ .pass)) fun f₂ =>
    G (pack J y₁ (fun i => f₂ i * w.2 + (bare C x ξ i).2 - r.2.1 i, response C J v - r.2.2))).trans ?_
  exact mean_congr _ fun u _ => factor_law F.rings.fields.2 w.2 (fun i => (bare C x ξ i).2) r.2.1 fun y₂ => G (pack J _ (y₂, _))

theorem lift₂ {q : Run R α} (hq : Reads Most q) {T T' : Tab (V R)} (h : ∀ z, Most z → T z = T' z) :
    Coupled (fun r r' => ((r.1 = r'.1 ∧ Moved Most T r.2 r'.2) ∧ r ∈ (lawWith (ro (ν R)) q T).support) ∧ r' ∈ (lawWith (ro (ν R)) q T').support) 1 0
      (lawWith (ro (ν R)) q T) (lawWith (ro (ν R)) q T') := Pads.coupled_and (lift' hq h fun _ e => e) fun _ e => e
variable (panel C C') in
def Inv (u u' : Board R × Tab (V R)) : Prop :=
  u.1 = u'.1 ∧ Rec u.1.1 u.1.2.1 ∧ (∀ z, Most z → u.2 z = u'.2 z) ∧ Tied panel C C' u.1.1 u.1.2.1 u.2 u'.2
/-- One piece of code on both sides, and then boards that keep the invariant. -/
theorem quiet {q : Run R α} (hq : Reads Most q) {T T' : Tab (V R)} (h : ∀ z, Most z → T z = T' z) {B : Record R} {M : Notes R}
    (r : Rec B M) (t : Tied panel C C' B M T T') (kept) (f : α → β) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Inv panel C C' (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro (ν R)) ((fun y => (f y, B, M, kept)) <$> q) T) (lawWith (ro (ν R)) ((fun y => (f y, B, M, kept)) <$> q) T') := by
  rw [lawWith_map, lawWith_map]
  exact Coupled.map ((lift₂ hq h).mono (fun _ y e => ⟨congrArg f e.1.1.1, rfl, r, e.1.1.2.agree, t.grow e.1.1.2 (grows_run q T' y e.2)⟩) le_rfl le_rfl)
theorem most_update {T T' : Tab (V R)} (h : ∀ z, Most z → T z = T' z) {y : Z R} (hy : ¬ Most y) (w) (z) (hz : Most z) : update T y w z = T' z :=
  (update_of_ne (by rintro rfl; exact hy hz) _ _).trans (h z hz)
theorem reads_before (J : Job R) : Reads Most (before panel C C' J) :=
  (reads_mono (reads_sums J) plain_most).bind fun _ => ⟨by simp [Most], fun _ => ⟨by simp [Most], fun _ => trivial⟩⟩
theorem before_gives {J : Job R} {T : Tab (V R)} {r} (hr : r ∈ (lawWith (ro (ν R)) (before panel C C' J) T).support) :
    Gives (ν R) (sums panel C C' J) r.1.1 r.2 ∧ r.2 (.inl (.inr (.blind₁ J.kit.1))) = some r.1.2.1 ∧ r.2 (.inl (.inr (.blind₂ J.kit.1))) = some r.1.2.2 := by
  simp only [before, both, bind_assoc, pure_bind] at hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  refine ⟨(gives_run (asks_sums J) _ x hx).grow ((grows_run _ _ b₁ h₁).trans (grows_run _ _ b₂ h₂)), grows_run _ _ b₂ h₂ _ _ ?_, ?_⟩
  · rw [cell, lawWith_call] at h₁; rw [(mem_ro _ h₁).1, update_self]
  · rw [cell, lawWith_call] at h₂; rw [(mem_ro _ h₂).1, update_self]

theorem inner_sim (F : Fine (R := R) panel C C' ε) {B : Record R} {M : Notes R} {j a v e J} (ok : B.Allows panel C M.who (.send j (.answer a v e) J))
    (r : Rec B M) {U U' : Tab (V R)} (h : ∀ z, Most z → U z = U' z) (t : Tied panel C C' B M U U') (ξ) :
    Coupled (fun y y' => y.1 = y'.1 ∧ (∀ z, Most z → y.2 z = y'.2 z) ∧
      ∀ o, Tied panel C C' (B.note (.send j (.answer a v e) J) o) (noted M j (.answer a v e) y.1) y.2 y'.2) 1 0
      (lawWith (ro (ν R)) (innerFactor panel C C' M j a v e J ξ) U) (lawWith (ro (ν R)) (drawn panel C C' 1 M j a v e J ξ) U') := by
  by_cases d : Done C M J j (.answer a v e)
  · obtain ⟨x, b, h₁, h₂, h₃, h₄, h₅⟩ := t.value a v J ok.2.2.2.2.2.2.1 (r.closed ok d)
    rw [innerFactor, if_pos d, lawWith_seq, h₁ U fun _ _ e => e, PMF.pure_bind, cell, lawWith_call_seq, ro_some _ h₅, PMF.pure_bind, cell,
      lawWith_call_seq, ro_none _ (t.fresh' ok r), PMF.bind_map, drawn, lawWith_sample_seq]
    refine coupled_seq (Pads.coupled_of_law _ _ (answer_law F M j a v e J ξ x b)) fun f u k => ?_
    rw [inner_one, if_pos d, lawWith_seq, h₂ U' fun _ _ e => e, PMF.pure_bind, cell, lawWith_call_seq, ro_some _ h₃, PMF.pure_bind, after, cell,
      lawWith_call_seq, ro_some _ h₄, PMF.pure_bind]
    exact Coupled.pure ⟨k, most_update h (fun k => (k _).2 rfl) _, fun o => t.answers ok r d f _ o⟩
  · rw [innerFactor, if_neg d, ← bind_pure_comp, drawn, lawWith_sample_seq, lawWith_sample_seq]
    refine coupled_binds _ fun u _ => ?_
    rw [inner_one, if_neg d]
    exact Coupled.pure ⟨rfl, h, fun o => t.same (same_note (l := .answer a v e) (by simp))⟩
theorem late_sim (F : Fine (R := R) panel C C' ε) : Sim (Inv panel C C') (under (ro (ν R)) (gen panel C C' (openScreen panel C C') (innerFactor panel C C')))
    (under (ro (ν R)) (gen panel C C' (openTouched panel C C') (drawn panel C C' 1))) := by
  rintro x ⟨⟨B, M, kept⟩, T⟩ ⟨_, T'⟩ ⟨rfl, r, h, t⟩
  refine Coupled.map ?_
  dsimp only at r h t ⊢
  refine cases_other (E := fun x => Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Inv panel C C' (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
    (lawWith (ro (ν R)) (gen panel C C' (openScreen panel C C') (innerFactor panel C C') x (B, M, kept)) T)
    (lawWith (ro (ν R)) (gen panel C C' (openTouched panel C C') (drawn panel C C' 1) x (B, M, kept)) T')) (fun x k => ?_)
    (fun j a v J => ?_) (fun j a v e J => ?_) x
  · rw [← gen_other (op := openScreen panel C C') (inn := innerFactor panel C C') (op' := openTouched panel C C') (inn' := drawn panel C C' 1) k]
    refine (lift₂ (reads_mono (reads_other k _) plain_most) h).mono (fun y y' e => ?_) le_rfl le_rfl
    have s := other_keeps k _ _ y e.1.2
    exact ⟨congrArg (·.1) e.1.1.1, congrArg (·.2) e.1.1.1, r.same s.1 fun a v e i m => .inl (s.2 a v e ▸ m), e.1.1.2.agree,
      (t.grow e.1.1.2 (grows_run _ _ y' e.2)).same s.1⟩
  · rw [gen_open, gen_open]
    split_ifs with ok
    swap
    · exact Coupled.pure ⟨rfl, rfl, r, h, t⟩
    rw [lawWith_map, lawWith_map]
    refine Coupled.map ?_
    simp only [openScreen, openTouched]
    split_ifs with d
    · rw [lawWith_seq, lawWith_seq]
      refine coupled_seq (lift₂ (reads_before J) h) ?_
      rintro ⟨xb, U⟩ ⟨_, U'⟩ ⟨⟨⟨rfl, m⟩, g⟩, g'⟩
      replace t := t.grow m (grows_run _ _ _ g')
      have fresh : U (.inl (.inr (.screen J.kit))) = none := t.fresh ok
      let c := xb.2 * gaps J v - xb.1.weigh v - rest panel C C' M J (.open a v) (p.signers J.crew) {j}
      rw [cell, lawWith_call_seq, ro_none _ fresh, PMF.bind_map, lawWith_sample, ← unif_map_sub c, PMF.map_comp]
      refine coupled_binds (unif (Twin R)) fun s _ => Coupled.pure ?_
      have e : xb.2 * gaps J v - s - xb.1.weigh v - rest panel C C' M J (.open a v) (p.signers J.crew) {j} = c - s := by simp only [c]; abel
      have gr : Grows U (update U (.inl (.inr (.screen J.kit))) (some s)) := grows_update fun w k => by rw [fresh] at k; cases k
      dsimp only [Function.comp]
      rw [e]
      refine ⟨rfl, rfl, r.opens ok _, most_update m.agree (fun k => (k _).1 rfl) _, t.opens ok _ r gr (fun κ => by dsimp only; rw [update_of_ne (by simp)])
        (fun κ k => ?_) fun _ => ⟨xb.1, xb.2, (before_gives g).1.grow gr, (before_gives g').1, (before_gives g').2.1, (before_gives g').2.2, ?_⟩⟩
      · by_cases k' : κ = J.kit
        · exact .inr ⟨k', d⟩
        · exact .inl (by dsimp only at k; rwa [update_of_ne (by simpa using k')] at k)
      · dsimp only; rw [update_self]; exact congrArg some (by simp only [c]; abel)
    · rw [lawWith_sample, lawWith_sample]
      exact coupled_maps _ fun y _ => ⟨rfl, rfl, r.opens ok _, h, t.opens ok _ r (fun _ _ e => e) (fun _ => rfl) (fun _ => .inl) fun k => (d k).elim⟩
  · rw [gen_answer, gen_answer]
    split_ifs with ok
    swap
    · exact Coupled.pure ⟨rfl, rfl, r, h, t⟩
    simp only [answerWith, map_bind, map_pure]
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (lift₂ (reads_mono (reads_look (z := .keys a v e) trivial) plain_most) h) ?_
    rintro ⟨ξ, U⟩ ⟨_, U'⟩ ⟨⟨⟨rfl, m⟩, -⟩, g'⟩
    replace t := t.grow m (grows_run _ _ _ g')
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (Rel := fun y y' => y.1 = y'.1 ∧ (∀ z, Most z → y.2 z = y'.2 z) ∧
      ∀ o, Tied panel C C' (B.note (.send j (.answer a v e) J) o) (noted M j (.answer a v e) y.1) y.2 y'.2) ?_ ?_
    · exact inner_sim F ok r m.agree t ξ
    · rintro ⟨y, W⟩ ⟨_, W'⟩ ⟨rfl, h, t⟩
      simp only [bind_pure_comp]
      exact quiet (reads_mono (reads_cover ..) plain_most) h (r.answers ok y y) (t y) kept id
end Screen

open Common in
theorem screens {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}
    (F : Fine (R := R) panel C C' ε) : Screens (R := R) panel C C' ε := by
  refine ⟨fun D => (Screen.to_cells panel C C' D).trans (le_trans ?_ (Screen.from_touched panel C C' D)), Screen.blind F⟩
  refine (Screen.late_sim F).under ⟨rfl, ⟨fun _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun _ _ _ e => ?_⟩, fun _ _ => rfl,
    fun _ e => (e rfl).elim, fun _ e => (e rfl).elim, fun _ _ _ e => ?_⟩ Prop D ind ind_le_one
  all_goals cases e

end MoulinCores.Wire.First.Mid
