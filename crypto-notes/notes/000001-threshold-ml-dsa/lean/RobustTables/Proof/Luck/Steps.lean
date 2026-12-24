import RobustTables.Proof.Luck.Plan
import RobustTables.Proof.Luck.Flat

/-! # One step of the coordinator does not raise the mean of the potential -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
namespace Steps
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {Z : X.Cheats} {g : X.Fixed} {B B' : Books p} {σ σ' : St Z}
  {D : Act → Name → Prop} {h' n : ℕ} {c : ℝ≥0∞}

/-! ## What stays -/
theorem over_grown {T T' : Tabs X} (h : Grown T T') (o : Over C h' n T) : Over C h' n T' :=
  o.imp (fun a => a.trans_le (h.filled_le _)) fun a => a.trans_le (h.filled_le _)
theorem stale_mono {T T' : Tabs X} {A A' : Set Name} (h : Grown T T') (s : A ⊆ A') : staleCost n A' T' ≤ staleCost n A T := by
  have : filled (BlendCell A) T ≤ filled (BlendCell A') T' := (Set.encard_le_encard fun z hz => by
    obtain ⟨⟨a, K, t, e, m⟩, hz⟩ := hz; exact ⟨⟨a, K, t, e, s m⟩, hz⟩).trans (h.filled_le _)
  exact ENNReal.div_le_div_right (tsub_le_tsub_left (ENat.toENNReal_le.2 this) _) _
theorem late_stays (hK : Kept C Q key B σ) (hb : Beside C D σ σ') (hD : ∀ b ∈ begun B, ¬ D .locks b) (l : Late C σ.1.roots σ.2.2) :
    Late C σ'.1.roots σ'.2.2 := by
  obtain ⟨b, j, hj, l⟩ := l
  by_cases m : b ∈ begun B
  · refine ⟨b, j, hj, ?_⟩
    rw [hb.roots b (hD b m)]
    exact l.imp (fun ⟨l, r, a, t, u⟩ => ⟨l, r, a, hb.grown _ _ t, u⟩) fun ⟨l, a, d, s, m, x, y, t, u⟩ => ⟨l, a, d, s, m, x, y, hb.grown _ _ t, u⟩
  · rw [hK.unlocked b m] at l
    rcases l with ⟨_, _, a, _⟩ | ⟨_, _, _, _, _, a, _⟩
    · exact absurd a (by simp)
    · exact absurd rfl a
theorem foul_stays (hK : Kept C Q key B σ) (hb : Beside C D σ σ') (hD : ∀ b ∈ begun B, ¬ D .locks b) :
    foul C C' key g B.given σ' = foul C C' key g B.given σ := by
  refine List.countP_congr fun y hy => ?_
  obtain ⟨m, nm⟩ := hK.given y hy
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 nm
  have e : g.honest C' key σ'.2.1.1 σ'.2.1.2.2 y.attempt = g.honest C' key σ.2.1.1 σ.2.1.2.2 y.attempt := by
    funext j
    simp only [Fixed.honest, Fixed.truth, Front.at', hv, hb.later.names _ _ hv, hb.later.nonces _ (hK.sane.named _ nm)]
  have f : Foul C C' key g σ' y.attempt ↔ Foul C C' key g σ y.attempt := by
    unfold Foul Clean; rw [e]; simp only [hb.roots _ (hD _ m)]
  rw [decide_eq_true_iff, decide_eq_true_iff, f]

/-! ## The potential -/
variable (C C' key g c) in
/-- The count of foul attempts with the price of the active cheaters. -/
def rest (B : Books p) (σ : St Z) : ℝ≥0∞ :=
  if Good C X B ∧ ¬ Late C σ.1.roots σ.2.2 then foul C C' key g B.given σ + c * #(C ∩ B.active) else 0
theorem worth_over (o : Over C h' n σ.2.2) : worth C C' Q key g h' n c B σ = 0 := if_pos o
theorem worth_eq (o : ¬ Over C h' n σ.2.2) : worth C C' Q key g h' n c B σ =
    min (Q : ℝ≥0∞) (Q * lateCost C h' σ.1.roots σ.2.2 + Q * staleCost n (begun B) σ.2.2 + rest C C' key g c B σ) := if_neg o
theorem worth_le_cap : worth C C' Q key g h' n c B σ ≤ Q := by
  by_cases o : Over C h' n σ.2.2
  · rw [worth_over o]; exact zero_le
  · rw [worth_eq o]; exact min_le_left _ _
theorem worth_le : worth C C' Q key g h' n c B σ ≤
    Q * lateCost C h' σ.1.roots σ.2.2 + Q * staleCost n (begun B) σ.2.2 + rest C C' key g c B σ := by
  by_cases o : Over C h' n σ.2.2
  · rw [worth_over o]; exact zero_le
  · rw [worth_eq o]; exact min_le_right _ _
theorem mean_three {α : Type} {law : PMF α} {w L F : α → ℝ≥0∞} {q x l f : ℝ≥0∞} (hL : mean law L ≤ l) (hF : mean law F ≤ f)
    (h : ∀ r ∈ law.support, w r ≤ q * L r + x + F r) : mean law w ≤ q * l + x + f := by
  refine (mean_mono _ h).trans ?_
  rw [mean_add, mean_add_const, mean_mul]
  gcongr
theorem min_add_le (q x y : ℝ≥0∞) : min q (x + y) ≤ x + min q y := by
  rcases le_total q y with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans le_add_self
  · rw [min_eq_right h]; exact min_le_right _ _
/-- A step after which the count has not grown. -/
theorem calm {α : Type} {law : PMF (α × St Z)} {f : α → Books p}
    (hL : mean law (fun r => lateCost C h' r.2.1.roots r.2.2.2) ≤ lateCost C h' σ.1.roots σ.2.2)
    (h : ∀ r ∈ law.support, Grown σ.2.2 r.2.2.2 ∧ begun B ⊆ begun (f r.1) ∧ rest C C' key g c (f r.1) r.2 ≤ rest C C' key g c B σ) :
    mean law (fun r => worth C C' Q key g h' n c (f r.1) r.2) ≤ worth C C' Q key g h' n c B σ := by
  by_cases o : Over C h' n σ.2.2
  · exact mean_le _ fun r hr => (worth_over (over_grown (h r hr).1 o)).le.trans zero_le
  rw [worth_eq o]
  refine le_min (mean_le _ fun r _ => worth_le_cap) ?_
  refine mean_three hL (mean_const law _).le fun r hr => worth_le.trans ?_
  obtain ⟨a, b, d⟩ := h r hr
  have := stale_mono (n := n) a b
  gcongr

/-! ## The books -/
theorem suffer_active (e : Event p) : (B.suffer e).active = B.active \ e.all := by
  ext j; simp only [Books.active, Books.suffer, Event.all, mem_sdiff, mem_union, mem_univ, true_and]; tauto
theorem afterList_books (l : Listing p) (r : Ending p) :
    (B.afterList l r).batches = B.batches ∧ (B.afterList l r).tries = B.tries ∧ (B.afterList l r).active ⊆ B.active := by
  cases r with
  | event e m => exact ⟨rfl, rfl, (suffer_active e).le.trans sdiff_subset⟩
  | _ => exact ⟨rfl, rfl, Subset.refl _⟩
theorem afterBatch_begun (b : Name) (r : Except (Event p) (List Stock)) : begun (B.afterBatch X b r) = insert b (begun B) := by
  cases r <;> (ext; simp [begun, Books.afterBatch, Books.suffer])
theorem afterBatch_good {b : Name} {r : Except (Event p) (List Stock)} (h : Good C X (B.afterBatch X b r)) : Good C X B := by
  cases r <;> exact fun b e m => h b e (List.mem_cons_of_mem _ m)
theorem foul_append (x y : List Stock) : foul C C' key g (x ++ y) σ = foul C C' key g x σ + foul C C' key g y σ := List.countP_append
end Steps
open Steps

theorem listStep_of (hL : LateFalls) (hF : FramesRun) (hA : Apart) : ListStep := by
  intro p X C C' Q ε key Z g H ν fine B k l plan σ h' n c hK
  have fr := hF p X C C' Q ε key Z g H ν fine _ (serve k B.sum l plan) (fun _ _ => False) σ ((hA p X ε fine.ok).1 k B.sum l plan) hK.toFit
  have bk := fun r => afterList_books (B := B) l r
  have gv (r) : (B.afterList l r).given = B.given := by simp only [Books.given, (bk r).1]
  have bg (r) : begun (B.afterList l r) = begun B := by simp only [begun, (bk r).1]
  refine ⟨fun r hr => ?_, calm ?_ fun r hr => ?_⟩
  · obtain ⟨fit, be⟩ := fr r hr
    refine { fit with unnamed := ?_, unchosen := ?_, unlocked := ?_, known := ?_, given := ?_, count := ?_ }
    · intro y hy; rw [be.names y id]; exact hK.unnamed y (bg _ ▸ hy)
    · intro b hb; rw [be.chosen b id]; exact hK.unchosen b (bg _ ▸ hb)
    · intro b hb; rw [be.roots b id]; exact hK.unlocked b (bg _ ▸ hb)
    · intro z m hz t
      exact (be.known z m id t).elim (fun t => be.heard z (hK.known z m (bg _ ▸ hz) t)) id
    · intro y hy; rw [bg, be.names _ id]; exact hK.given y (gv _ ▸ hy)
    · rw [gv, (bk _).2.1]; exact hK.count
  · obtain ⟨N, s, T⟩ := σ
    rw [mean_congr _ (g' := fun r => lateCost C h' N.roots r.2.2.2) fun r hr => by rw [funext fun b => (fr r hr).2.roots b id], mean_onOrder, mean_onMove]
    exact hL p X ε C g H ν h' N.roots _ _ T fine.ok hK.stood
  · obtain ⟨-, be⟩ := fr r hr
    refine ⟨be.grown, (bg _).ge, ?_⟩
    unfold rest
    split_ifs with a b
    · rw [gv, foul_stays hK be fun _ _ => id]
      have := card_le_card (inter_subset_inter_left (s := C) (bk r.1).2.2)
      gcongr
    · exact absurd ⟨fun b e m => a.1 b e ((bk r.1).1 ▸ m), fun t => a.2 (late_stays hK be (fun _ _ => id) t)⟩ b
    · exact zero_le
    · exact le_rfl

theorem batchStep_of (hB : BatchKeeps) (hL : LateBatch) (hU : Audit) (hF : FramesRun) (hA : Apart) : BatchStep := by
  intro p X C C' Q ε key Z g H ν fine B b size σ h' n β ρ c hK ad hl hρ hc hβ h1 hr
  have new : b ∉ begun B := ad.1
  have fr := hF p X C C' Q ε key Z g H ν fine _ (prepare key.1.2 b size).run (fun _ b' => b' = b) σ (((hA p X ε fine.ok).2 b ∅).1 key.1.2 size) hK.toFit
  have far : ∀ b' ∈ begun B, ¬ b' = b := fun b' m e => new (e ▸ m)
  have kp := hB p X C C' Q ε key Z g H ν fine B b size σ hK ad
  have lt := hL p X C C' Q ε key Z g H ν fine B b size σ h' hK new
  have au := hU p X C C' Q ε key Z g H ν fine B b size σ n β ρ c hK new hl hρ hc ad.2.2.1 hβ h1 hr
  -- After an event on an active cheater, fewer cheaters are active.
  have fewer (e : Event p) (h : Good C X (B.afterBatch X b (.error e))) : #(C ∩ (B.afterBatch X b (.error e)).active) + 1 ≤ #(C ∩ B.active) := by
    obtain ⟨⟨j, hj⟩, sub⟩ := h b e List.mem_cons_self
    have e' : (B.afterBatch X b (.error e)).active = B.active \ e.all := suffer_active e
    rw [e']
    refine card_lt_card ⟨inter_subset_inter_left sdiff_subset, fun s => ?_⟩
    have m := mem_inter.1 (sub hj)
    exact (mem_sdiff.1 (mem_inter.1 (s (mem_inter.2 ⟨m.2, ad.2.1 m.1⟩))).2).2 hj
  by_cases busy : (Good C X B ∧ ¬ Late C σ.1.roots σ.2.2) ∧ #(C ∩ B.active) ≠ 0
  · by_cases o : Over C h' n σ.2.2
    · exact mean_le _ fun r hr => (worth_over (over_grown (fr r hr).2.grown o)).le.trans zero_le
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero busy.2
    rw [worth_eq o]
    refine le_min (mean_le _ fun r _ => worth_le_cap) ?_
    refine (mean_three (q := Q) (x := foul C C' key g B.given σ + c * a) lt au fun r hr => ?_).trans (le_of_eq ?_)
    · by_cases o' : Over C h' n r.2.2.2
      · rw [worth_over o']; exact zero_le
      have be := (fr r hr).2
      rw [worth_eq o', if_neg fun t => o' (.inr t), afterBatch_begun]
      refine le_trans (min_le_min_left _ ?_) (min_add_le _ _ _)
      obtain ⟨e | x, σ'⟩ := r
      · have : rest C C' key g c (B.afterBatch X b (.error e)) σ' ≤ foul C C' key g B.given σ + c * a := by
          unfold rest
          split_ifs with t
          · have := fewer e t.1
            have gv : (B.afterBatch X b (.error e)).given = B.given := rfl
            rw [gv, foul_stays hK be far]
            have : #(C ∩ (B.afterBatch X b (.error e)).active) ≤ a := by omega
            gcongr
          · exact zero_le
        dsimp only
        rw [add_zero, add_right_comm]
        gcongr
      · have : rest C C' key g c (B.afterBatch X b (.ok x)) σ' ≤
            foul C C' key g B.given σ + c * a + ind (¬ Late C σ'.1.roots σ'.2.2) * (foul C C' key g x σ' + c) := by
          unfold rest
          split_ifs with t
          · have gv : (B.afterBatch X b (.ok x)).given = x ++ B.given := rfl
            have ac : (B.afterBatch X b (.ok x)).active = B.active := rfl
            rw [gv, ac, foul_append, foul_stays hK be far, ind_pos t.2, ha]
            push_cast; apply le_of_eq; ring
          · exact zero_le
        dsimp only
        exact (add_le_add le_rfl this).trans (le_of_eq (by ring))
    · rw [rest, if_pos busy.1, ha]; push_cast; ring
  · refine calm (f := B.afterBatch X b) lt fun r hr => ?_
    have be := (fr r hr).2
    refine ⟨be.grown, by rw [afterBatch_begun]; exact Set.subset_insert _ _, ?_⟩
    unfold rest
    split_ifs with t u
    · have z : #(C ∩ B.active) = 0 := by_contra fun z => busy ⟨u, z⟩
      obtain ⟨e | x, σ'⟩ := r
      · have := fewer e t.1; omega
      · have gv : (B.afterBatch X b (.ok x)).given = x ++ B.given := rfl
        have ac : (B.afterBatch X b (.ok x)).active = B.active := rfl
        have none : foul C C' key g x σ' = 0 := List.countP_eq_zero.2 fun y hy => by
          have m := (kp _ hr).2 x rfl y hy
          have hb : X.batch (.attempt y.attempt) = b := by
            obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 m
            cases i <;> simp only [Option.some.injEq, reduceCtorEq] at e
            exact ((fine.ok.items b).2 _).1 (e ▸ hi)
          refine fun t => of_decide_eq_true t fun j hj => ?_
          have s := (fine.ok.panels y.attempt).2.2 (mem_inter.1 hj).1
          rw [Firm.makers, hb] at s
          exact absurd (mem_inter.2 ⟨(mem_inter.1 hj).2, ad.2.1 s⟩) (by rw [card_eq_zero.1 z]; exact notMem_empty j)
        dsimp only
        rw [gv, ac, foul_append, none, zero_add, foul_stays hK be far]
    · exact absurd ⟨afterBatch_good t.1, fun l => t.2 (late_stays hK be far l)⟩ u
    · exact zero_le
    · exact le_rfl

end RobustTables.Luck
