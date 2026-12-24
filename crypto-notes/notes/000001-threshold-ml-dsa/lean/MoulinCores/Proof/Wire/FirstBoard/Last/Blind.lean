import MoulinCores.Proof.Wire.FirstBoard.Last.Tools

/-! # The verdict in place of the second blind -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Last
open Common Common.KeyOnly SeedEngine MoulinCores.Wire.Guess Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) {ε : ℝ}

/-- What the last Answer gives, once all values are read. -/
def ending (M : Notes R) (j : p.Party) (a : Name) (v : View) (e : Twin R) (J : Job R) (ξ : p.Party → Twin R)
    (u : (p.Party → R.Λ .mask) × Hid R) (x : Products R) (w : p.Party → R.Λ .pass) (k₁ : R.Λ .mask) (c₂ : Prop) (k₂ : R.Λ .pass) :
    ((p.Party → R.Λ .mask) × Hid R) × (Notes R → Notes R) :=
  let l := Label.answer a v e; let S := p.signers J.crew; let j₀ := apart C J.crew j
  let opens := Opens panel C C' M J x a v e
  let t := bare C x (update ξ j₀ (k₁, k₂))
  (pack J (if opens then fun i => (t i).1 - (rest panel C C' M J l S {j}).1 i else u.1) u.2, fun M =>
    let r : l.Msg := rest panel C C' M J l S {j₀}
    let h : Hid R := (fun i => (t i).2 - r.2.1 i, response C J v - r.2.2)
    if opens then setAt M a v e j₀ k₁ (if c₂ then fun i => if i ∈ S then (M.sent l j₀).2.1 i - h.1 i else w i else w)
      (if c₂ then some (k₂, (M.sent l j₀).2.2 - h.2) else none) else M)
/-- A pass and a true `e'`. -/
def Passed (M : Notes R) (J : Job R) (x : Products R) (a : Name) (v : View) (e : Twin R) : Prop :=
  (J.base.verdict C v).isSome ∧ e.2 = (M.opening panel C C' J.crew J.named x a v).2
theorem closing_late {ϑ : ℕ} (h : ϑ ≠ 3) (M : Notes R) (j a v e J ξ u) : closing panel C C' ϑ M j a v e J ξ u = (do
    let x ← sums panel C C' J
    let w ← sample (unif (p.Party → R.Λ .pass))
    let k₁ : R.Λ .mask ← (if Opens panel C C' M J x a v e then cell (.key₁ a v e) else pure 0)
    let c₂ : Prop ← (if ϑ = 5 then pure (Passed panel C C' M J x a v e)
      else if Opens panel C C' M J x a v e then Shut panel C C' M J x a v e <$> cell (.blind₂ J.kit.1) else pure False)
    let k₂ : R.Λ .pass ← (if c₂ ∧ Opens panel C C' M J x a v e then cell (.key₂ a v e) else pure 0)
    pure (ending panel C C' M j a v e J ξ u x w k₁ c₂ k₂)) := by
  simp only [closing, h, false_or, false_and, if_false]; rfl
theorem ending_shut {M : Notes R} {j a v e J ξ u x w k₁ k₂} (h : ¬ Opens panel C C' M J x a v e) (c c' : Prop) :
    ending panel C C' M j a v e J ξ u x w k₁ c k₂ = ending panel C C' M j a v e J ξ u x w k₁ c' k₂ := by
  simp only [ending, if_neg h]

theorem gaps_pass (J : Job R) (v : View) : (gaps J v).2 = if (J.base.verdict C v).isSome then 0 else 1 := by
  have : J.base.values.passes v.mask = if (J.cell.val - firstCell p.k v.mask) % 64 ≤ 32 then 1 else 0 := by
    simp only [Rings.Outputs.passes, Wire.Job.values, sum_ite_eq', mem_filter, mem_univ, true_and]; rfl
  have e : (J.base.verdict C v).isSome ↔ (J.cell.val - firstCell p.k v.mask) % 64 ≤ 32 := by
    unfold Wire.Job.verdict
    split_ifs with c
    · exact ⟨fun _ => c, fun _ => rfl⟩
    · exact ⟨nofun, fun h => (c h).elim⟩
  simp only [gaps, this, e]
  split_ifs <;> simp
/-- The blind opens the second sums on a refusal. -/
def Lucky (M : Notes R) (J : Job R) (x : Products R) (a : Name) (v : View) (e : Twin R) (b : R.Λ .pass) : Prop :=
  ¬ (J.base.verdict C v).isSome ∧ Shut panel C C' M J x a v e b
theorem shut_iff {M : Notes R} {J x a v e b} (h : ¬ Lucky panel C C' M J x a v e b) :
    Shut panel C C' M J x a v e b = Passed panel C C' M J x a v e := by
  by_cases c : (J.base.verdict C v).isSome
  · simp only [Shut, Passed, gaps_pass C, c, if_true, mul_zero, zero_add, sub_eq_zero, true_and]
  · exact propext ⟨fun s => (h ⟨c, s⟩).elim, fun s => (c s.1).elim⟩
theorem closing_eq {M : Notes R} {j a v e J ξ u x b} {T : Tab (V R)} (hx : Gives (ν R) (sums panel C C' J) x T)
    (hb : Gives (ν R) (cell (.blind₂ J.kit.1)) b T) (h : ¬ Lucky panel C C' M J x a v e b) :
    lawWith (ro (ν R)) (closing panel C C' 4 M j a v e J ξ u) T = lawWith (ro (ν R)) (closing panel C C' 5 M j a v e J ξ u) T := by
  rw [closing_late _ _ _ (by decide), closing_late _ _ _ (by decide), hx.seq, hx.seq]
  refine law_front _ fun w U g => law_front _ fun k₁ U' g' => ?_
  rw [if_neg (by decide), if_pos rfl, pure_bind]
  by_cases o : Opens panel C C' M J x a v e
  · rw [if_pos o, (((hb.grow g).grow g').map _).seq, shut_iff panel C C' h]
  · rw [if_neg o, pure_bind, if_neg fun c => o c.2, if_neg fun c => o c.2, pure_bind, pure_bind, ending_shut panel C C' o]

/-- Reads the deposits and the second blind at each Answer. -/
def early : (x : Bytes ⊕ Post R) → Run R (Option (Products R × R.Λ .pass))
  | .inr (.send _ (.answer ..) J) => do let x ← sums panel C C' J; let b : R.Λ .pass ← cell (.blind₂ J.kit.1); pure (some (x, b))
  | _ => pure none
def guess : (x : Bytes ⊕ Post R) → Board R → Run R Prop
  | .inr (.send _ (.answer a v e) J), B => do let x ← sums panel C C' J; Lucky panel C C' B.2.1 J x a v e <$> cell (.blind₂ J.kit.1)
  | _, _ => pure False
def touched (k : Side R) : Side R := fun x B => early panel C C' x >>= fun _ => k x B
theorem plain_sums (J : Job R) : Plain (sums panel C C' J) := fun _ _ _ => trivial
theorem mid_other (x : Bytes ⊕ Post R) (hx : ∀ j a v e J, x ≠ .inr (.send j (.answer a v e) J)) (B : Board R) :
    mid panel C C' 3 4 x B = mid panel C C' 3 5 x B := by
  rcases x with z | ⟨a, y⟩ | z | ⟨j, l, J⟩ | ⟨j, y, J⟩ | ⟨a, j, v, r⟩
  any_goals rfl
  obtain ⟨_, M, kept⟩ := B
  cases l with
  | answer a v e => exact absurd rfl (hx j a v e J)
  | «open» a v => simp only [mid, side, Mid.open, Nat.reduceEqDiff, false_and, if_false]
  | top a m => simp only [mid, side]
  | stage a s v => simp only [mid, side]
theorem step (x : Bytes ⊕ Post R) (B : Board R) (L) (T : Tab (V R)) :
    Coupled (fun r r' => Hit (ν R) (guess panel C C') ((x, B) :: L) r'.2 ∨ r.1 = r'.1.1 ∧ r.2 = (r'.1.2, r'.2)) 1 0
      (under (ro (ν R)) (touched panel C C' (mid panel C C' 3 4)) x (B, T)) (lawWith (ro (ν R)) (touched panel C C' (mid panel C C' 3 5) x B) T) := by
  rw [← PMF.map_id (lawWith _ (touched panel C C' (mid panel C C' 3 5) x B) T)]
  refine Coupled.map ?_
  dsimp only [id]
  by_cases hx : ∀ j a v e J, x ≠ .inr (.send j (.answer a v e) J)
  · rw [touched, touched, mid_other panel C C' x hx]
    exact (Coupled.refl _).mono (fun _ _ h => .inr (h ▸ ⟨rfl, rfl⟩)) le_rfl le_rfl
  simp only [not_forall, not_not] at hx
  obtain ⟨j, a, v, e, J, rfl⟩ := hx
  simp only [touched, early, bind_assoc, pure_bind]
  refine coupled_front _ fun r hr => coupled_front _ fun r' hr' => ?_
  have hx := ((plain_sums panel C C' J).gives r hr).grow (grows _ r' hr')
  have hb := (show Plain (cell (R := R) (.blind₂ J.kit.1)) from fun _ => trivial).gives r' hr'
  by_cases h : Lucky panel C C' B.2.1 J r.1 a v e r'.1
  · refine Coupled.of_forall _ fun b hb' _ => .inl ⟨_, List.mem_cons_self, sure_stays ?_ _ b hb'⟩
    rw [guess, Guess.odds, Blur.lazy_ro, hx.seq, (hb.map _) _ fun _ _ e => e, PMF.pure_map, mean_pure, ind_pos h]
  · refine (Coupled.of_eq ?_).mono (fun _ _ h => .inr (h ▸ ⟨rfl, rfl⟩)) le_rfl le_rfl
    obtain ⟨B, M, kept⟩ := B
    simp only [mid, side]
    split_ifs
    swap; · rfl
    simp only [lawWith_map]
    congr 2
    simp only [answer, Nat.reduceLeDiff, if_false]
    refine law_front _ fun ξ U g => law_front _ fun u U' g' => law_back _ ?_
    split_ifs
    · exact closing_eq panel C C' ((hx.grow g).grow g') ((hb.grow g).grow g') h
    · rfl

/-- All cells but the second blinds. -/
def NoBlind (z : Z R) : Prop := ∀ n, z ≠ .inl (.inr (.blind₂ n))
theorem reads_sums (J : Job R) : Reads NoBlind (sums panel C C' J) := ⟨nofun, fun _ => ⟨nofun, fun _ => ⟨nofun, fun _ => trivial⟩⟩⟩
theorem reads_cover (c ξ j) (l : Label R) (m) : Reads NoBlind (cover c ξ j l m : Run R _) := by
  cases l
  any_goals trivial
  exact ⟨nofun, fun _ => ⟨nofun, fun _ => trivial⟩⟩
theorem reads_mid (x : Bytes ⊕ Post R) (B : Board R) : Reads NoBlind (mid panel C C' 3 5 x B) := by
  rcases x with z | x
  · exact ⟨nofun, fun _ => trivial⟩
  refine .ite (.map _ ?_) trivial
  obtain ⟨B, M, kept⟩ := B
  rcases x with ⟨a, y⟩ | z | ⟨j, l, J⟩ | ⟨j, y, J⟩ | ⟨a, j, v, r⟩
  · trivial
  · refine .map _ ?_
    rcases M.set z with _ | y
    exacts [⟨nofun, fun _ => trivial⟩, trivial]
  · cases l with
    | top a m => exact .map _ (.sample _)
    | stage a s v => exact .map _ (.bind (.sample _) fun u => .bind (.ite trivial trivial) fun _ => trivial)
    | «open» a v => exact .map _ (.bind (.sample _) fun u => by rw [if_neg (by simp)]; trivial)
    | answer a v e =>
      refine .map _ (.bind (.call nofun) fun ξ => .bind (.sample _) fun u => ?_)
      rw [if_neg (by decide)]
      refine .bind (.ite ?_ trivial) fun y => .bind (.ite trivial (reads_cover ..)) fun _ => trivial
      rw [closing_late _ _ _ (by decide)]
      refine .bind (reads_sums ..) fun x => .bind (.sample _) fun w => .bind (.ite (.call nofun) trivial) fun k => ?_
      rw [if_pos rfl]
      exact .bind trivial fun c => .bind (.ite (.call nofun) trivial) fun _ => trivial
  · exact ⟨nofun, fun _ => trivial⟩
  · trivial
theorem rare (F : Fine (R := R) panel C C' ε) (x : Bytes ⊕ Post R) (B : Board R) (T : Tab (V R)) (h : ∀ n, T (.inl (.inr (.blind₂ n))) = none) :
    Guess.odds (ν R) (guess panel C C' x B) T ≤ (isGuess R x).toNat * .ofReal ε := by
  by_cases hx : ∀ j a v e J, x ≠ .inr (.send j (.answer a v e) J)
  · have : guess panel C C' x B = pure False := by
      unfold guess; split
      · exact absurd rfl (hx _ _ _ _ _)
      · rfl
    rw [this, odds_pure, ind_neg id]; exact zero_le
  simp only [not_forall, not_not] at hx
  obtain ⟨j, a, v, e, J, rfl⟩ := hx
  rw [guess, odds_seq]
  refine mean_le _ fun r hr => ?_
  have fresh : r.2 (.inl (.inr (.blind₂ J.kit.1))) = none := ((reads_sums panel C C' J).keeps r hr _ fun c => c _ rfl).trans (h _)
  erw [odds_fresh fresh]
  simp only [isGuess, Bool.toNat_true, Nat.cast_one, one_mul]
  refine (mean_ind_mono (unif (R.Λ .pass)) (E' := fun b => b = (B.2.1.opening panel C C' J.crew J.named r.1 a v).2 - e.2) fun b _ c => ?_).trans ?_
  · have := c.2
    rw [Shut, gaps_pass C, if_neg c.1, mul_one] at this
    linear_combination this
  · rw [mean_ind_eq, unif_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ← one_div]
    exact ENNReal.ofReal_le_ofReal (F.rings.large .pass)

theorem blind (F : Fine (R := R) panel C C' ε) : Within R ε (isGuess R) (mid panel C C' 3 4) (mid panel C C' 3 5) := fun D n hD => by
  refine (Blur.run (k' := touched panel C C' (mid panel C C' 3 4)) (fun x B => (Blur.drop _ _).symm) _ _ Prop D ind ind_le_one).trans ?_
  exact hop (guess panel C C') (k₁ := touched panel C C' (mid panel C C' 3 5)) (Rel := fun a s _ T => a = (s, T))
    (Inv := fun _ T => ∀ n, T (.inl (.inr (.blind₂ n))) = none)
    (fun x _ s L T e _ => e ▸ step panel C C' x s L T) (fun x s => Blur.drop _ _)
    (fun x s T h r hr n => ((reads_mid panel C C' x s).keeps r hr _ fun c => c n rfl).trans (h n))
    (fun x s T h => rare panel C C' F x s T h) D hD rfl fun _ => rfl

end MoulinCores.Wire.First.Mid.Last
