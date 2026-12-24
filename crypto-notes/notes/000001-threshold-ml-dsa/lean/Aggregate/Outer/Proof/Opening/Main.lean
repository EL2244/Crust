import Aggregate.Outer.Proof.Opening.Final
import Aggregate.Outer.Proof.Opening.Fold
import Aggregate.Outer.Proof.Opening.Level
import Aggregate.Outer.Proof.Opening.List

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

namespace OpMain

theorem ok_parts {q nz n : ℕ} {κ : ℚ} {l : Lv} (h : l.Ok q nz n κ) :
    1 ≤ l.k ∧ l.gq % 64 ≤ 56 ∧ pointsLine q (l.rows n) (l.deg n) l.L nz (l.k - 1) ≤ κ ∧
      l.indexLine q n * pass l.gq ≤ κ := by
  unfold Lv.Ok at h
  obtain ⟨h1, -, -, hg, -, -, -, -, -, hl⟩ := h
  refine ⟨h1, hg, hl _ ?_, hl _ ?_⟩ <;> simp [Lv.lines, Lv.rows, Lv.deg, Lv.indexLine]

end OpMain

theorem levels_doomed {E : Type} [Field E] [Fintype E] [CharP E 2] {nz : ℕ} {κ : ℚ} {cm : ℕ → E}
    {om0 : (ℕ → E) → E} (hnz : 2 ≤ nz) (hA : Affine om0) (hcm : Set.InjOn cm (Set.Iio (2 ^ 27))) :
    ∀ (rest : List Lv) (l : Lv) (before : ℕ) (f : ℕ → ℕ → E) (st : St E nz),
      levelsOk (Fintype.card E) nz κ before (l :: rest) →
      InvF cm om0 (before - l.k) l f (l.k - 1) st →
      Doomed (ENNReal.ofReal κ) (fun _ => True) (levels cm om0 before (l :: rest) f st) := by
  intro rest
  induction rest with
  | nil =>
    intro l before f st hlev hF
    obtain ⟨-, hok, hfin⟩ := hlev
    obtain ⟨hk1, hg, -, hidx⟩ := OpMain.ok_parts hok
    simp only [levels]
    refine Doomed.bind (R := fun s => ¬ InvM cm om0 (before - l.k) l f 0 s) ?_
      (folds_doomed hnz hA hok hcm (l.k - 1) st (by omega) hF)
    intro s hs
    have hM : InvM cm om0 (before - l.k) l f 0 s := not_not.mp hs
    refine doomed_send.2 fun Go => ?_
    refine doomed_ground_of hg {d | RowsOk cm (before - l.k) l f s.cf Go.1 Go.2 d.1 ∧
      ¬ InvE om0 (before - l.k) Go.1 (before - l.k) ((s.merge d.2).close (before - l.k) l.k Go.2)}
      (round_last hok hM Go.1 Go.2) hidx ?_
    intro d hd
    rw [doomed_check]
    intro hrows
    have hE : InvE om0 (before - l.k) Go.1 (before - l.k)
        ((s.merge d.2).close (before - l.k) l.k Go.2) := by
      by_contra h
      exact hd ⟨hrows, h⟩
    exact final_doomed hA hfin (before - l.k) _ le_rfl hE
  | cons l' rest' ih =>
    intro l before f st hlev hF
    obtain ⟨-, hok, hlev'⟩ := hlev
    obtain ⟨hk1, hg, -, hidx⟩ := OpMain.ok_parts hok
    have hnext := hlev'
    obtain ⟨hkb', hok', -⟩ := hlev'
    obtain ⟨hk1', -, hpts', -⟩ := OpMain.ok_parts hok'
    have hn' : before - l.k - l'.k + l'.k = before - l.k := by omega
    have hc' : l'.k - 1 + 1 = l'.k := by omega
    simp only [levels]
    refine Doomed.bind (R := fun s => ¬ InvM cm om0 (before - l.k) l f 0 s) ?_
      (folds_doomed hnz hA hok hcm (l.k - 1) st (by omega) hF)
    intro s hs
    have hM : InvM cm om0 (before - l.k) l f 0 s := not_not.mp hs
    refine doomed_send.2 fun go => ?_
    refine doomed_draw_of {pt | ¬ GoodAt cm (before - l.k - l'.k) l' go.1 (l'.k - 1) [] pt}
      (le_trans (round_points hnz hok' hcm (l'.k - 1) []) hpts') ?_
    intro pt hpt
    have hgood : GoodAt cm (before - l.k - l'.k) l' go.1 (l'.k - 1) [] pt := not_not.mp hpt
    rw [doomed_check]
    intro hd
    refine doomed_send.2 fun hv => ?_
    refine doomed_ground_of hg {d | ¬ InvF cm om0 (before - l.k - l'.k) l' go.1 (l'.k - 1)
      (s.next cm (before - l.k) l f go.2 pt hv d.1 d.2.1 d.2.2)}
      (round_index (l' := l') (n' := before - l.k - l'.k) (c := l'.k - 1) hok hM hn' hc'
        go.1 go.2 hgood hd hv) hidx ?_
    intro d hdn
    exact ih l' (before - l.k) go.1 _ hnext (not_not.mp hdn)

theorem opening_sound : OpeningStmt := by
  intro K E _ _ _ _ _ nz ncols κ cm kd l rest Wit front f hlev hnz hok hcm hz hfront hlam
  have hcmE : Set.InjOn (fun x => algebraMap K E (cm x)) (Set.Iio (2 ^ 27)) :=
    fun a ha b hb h => hcm ha hb ((algebraMap K E).injective h)
  have hok0 := hok
  rw [hlev] at hok0
  obtain ⟨hkmu, hokl, -⟩ := hok0
  obtain ⟨hk1, -, hpts, -⟩ := OpMain.ok_parts hokl
  unfold outerCheck
  refine doomed_draw_of {pt | ¬ GoodAt (fun x => algebraMap K E (cm x)) (kd.mu - l.k) l
      (fun x t => algebraMap K E (f x t)) (l.k - 1) [] pt}
    (le_trans (round_points hnz hokl hcmE (l.k - 1) []) hpts) ?_
  intro pt hpt
  have hgood : GoodAt (fun x => algebraMap K E (cm x)) (kd.mu - l.k) l
      (fun x t => algebraMap K E (f x t)) (l.k - 1) [] pt := not_not.mp hpt
  rw [doomed_check]
  intro hd
  refine doomed_send.2 fun hv => ?_
  have hmu : kd.mu - l.k + (l.k - 1 + 1) = kd.mu := by omega
  by_cases hex : ∃ W ∈ listAt (fun x => algebraMap K E (cm x)) (kd.mu - l.k) l
      (fun x t => algebraMap K E (f x t)) (l.k - 1 + 1) [],
      Near (T := cols (l.k - 1)) pt (fun s => (hv s).1) (fun s => (hv s).2) W
  · obtain ⟨W, hW, hWn⟩ := hex
    obtain ⟨T, hT, hTz, hTW⟩ := start_table (nz := nz) hkmu hokl hcm hz (by omega) hW
    refine Doomed.bind
      (R := fun o => ∑ y ∈ range (2 ^ kd.mu), o.2 y * algebraMap K E (T y) = o.1) ?_
      (hfront T hTz (hlam T hT))
    intro o ho
    rw [hlev]
    refine levels_doomed hnz (affine_extOf kd.mu o.2) hcmE rest l kd.mu _ _ (hlev ▸ hok) ?_
    refine ⟨fun d hd => by simp at hd, hgood, hd, ?_⟩
    intro W' hW' hW'n
    have hWW : W' = W := by
      by_contra hne
      exact hgood.2 ⟨_, _, W', hW', W, hW, hne, hW'n, hWn⟩
    subst hWW
    rw [value_start (kd.mu - l.k) (l.k - 1 + 1) _ rfl W']
    show tableValue (extOf kd.mu o.2) [] (kd.mu - l.k + (l.k - 1 + 1)) [] (tableOf (kd.mu - l.k) W') ≠ o.1
    rw [hmu, tableValue_first]
    simpa [hTW] using ho
  · refine Doomed.bind (R := fun _ => False) ?_ (doomed_of_false _ front)
    intro o _
    rw [hlev]
    refine levels_doomed hnz (affine_extOf kd.mu o.2) hcmE rest l kd.mu _ _ (hlev ▸ hok) ?_
    exact ⟨fun d hd => by simp at hd, hgood, hd, fun W' hW' hW'n => absurd ⟨W', hW', hW'n⟩ hex⟩

end Aggregate.Iop
