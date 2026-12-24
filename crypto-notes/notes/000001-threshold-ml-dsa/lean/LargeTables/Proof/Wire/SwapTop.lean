import LargeTables.Proof.Wire.Swap

/-! # The step of both hosts, and the claim -/
noncomputable section
namespace LargeTables.Wire.Swap
open Common Common.KeyOnly Finset Function Classical
open MoulinTables.Wire.Locks (Both until_both)
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (blur_test)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) {T K : Cells R} {z : Hash R}

theorem off_of (n : ¬ Real K z) (d : ∀ g ∈ guesses z, keyVal K g.1 ≠ none) : Off K z := by
  by_cases s : Shaped z
  · obtain ⟨g, m, e⟩ : ∃ g ∈ guesses z, keyVal K g.1 ≠ some g.2 := by simpa [Real, s] using n
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (d g m)
    exact .inr ⟨g, m, x, hx, fun q => e (q ▸ hx)⟩
  · exact .inl s
theorem key_replays {c : KeyAt p} {k : R.K} (e : keyVal K c = some k) : Replays Cell.law ((Probe.key c k).check C C') True K := fun K' h => by
  rw [Probe.check, lawWith_map, keyCell, run_cell, ro_some _ (h _ _ e), PMF.pure_map]; simp

theorem step (x : Op R) (S₁ S : Side R) (o : x.Proper) (h : Rel T K) :
    Both (fun (r r' : (x.Val × Side R) × Cells R) => Bad C C' (r'.1.2, r'.2) ∨ r.1.1 = r'.1.1 ∧ Rel r.2 r'.2)
      (lawWith (ro Cell.law) (firstE C C' x S₁) T) (lawWith (ro Cell.law) (secondE C C' x S) K) := by
  cases x with
  | opens U => exact Both.pure (.inr ⟨rfl, h⟩)
  | cell c =>
    have b : Base c := by rcases c with (_ | _ | _ | _) | _ | _ | _ <;> first | exact o | trivial
    simp only [firstE, secondE, first, second, lawWith_map]
    exact Both.map ((h.run (Pure.call b)).mono fun _ _ e => .inr ⟨e.1, e.2.1⟩)
  | probe ok q =>
    simp only [firstE, secondE, first, second, map_eq_pure_bind, lawWith_seq]
    refine (h.run (pure_check C C' q)).seq ?_
    rintro ⟨a, T₁⟩ ⟨_, K₁⟩ ⟨rfl, h₁, -, re⟩
    split_ifs with c
    · rw [lawWith_seq, re K₁ (.refl _), PMF.pure_bind]; exact Both.pure (.inr ⟨rfl, h₁⟩)
    · refine Both.pure ?_
      by_cases e : a
      · exact .inl ⟨q, List.mem_cons_self, eq_true e ▸ re⟩
      · exact .inr ⟨eq_false e, h₁⟩
  | own y =>
    cases y with
    | wrap v j =>
      simp only [firstE, secondE, first, second, keyReads, Spot.read, onTables, look, via_bind, via_call, map_eq_pure_bind, bind_assoc, pure_bind, lawWith_seq]
      refine (h.run (pure_key ⟨.wrap, v, 0, j⟩)).seq ?_
      rintro ⟨a, T₁⟩ ⟨_, K₁⟩ ⟨rfl, h₁, -, re⟩
      rw [run_cell, run_cell]
      refine (read_spot (z := .wrap v j a) h₁ ⟨trivial, fun g hg => ?_⟩).seq fun _ _ e => Both.pure (.inr e)
      obtain rfl := List.mem_singleton.1 hg; exact key_read _ _ _ re.mem
    | lock v i j =>
      simp only [firstE, secondE, first, second, keyReads, Spot.read, onTables, look, via_bind, via_call, map_eq_pure_bind, bind_assoc, pure_bind, lawWith_seq]
      refine (h.run (pure_key ⟨.lock, v, i, j⟩)).seq ?_
      rintro ⟨a, T₁⟩ ⟨_, K₁⟩ ⟨rfl, h₁, -, re⟩
      rw [run_cell, run_cell]
      refine (read_spot (z := .lock v i j a) h₁ ⟨trivial, fun g hg => ?_⟩).seq fun _ _ e => Both.pure (.inr e)
      obtain rfl := List.mem_singleton.1 hg; exact key_read _ _ _ re.mem
    | body v i j =>
      have e : onTables (R := R) (Spot.read (.body v i j)) = onTables (chain v i j) >>= fun k => cell (.table (.hash (.body v i j k))) := by
        simp only [Spot.read, onTables, via_bind]; rfl
      simp only [firstE, secondE, first, second, keyReads, e, map_eq_pure_bind, bind_assoc, pure_bind, lawWith_seq]
      refine (h.run (pure_chain v i j)).seq ?_
      rintro ⟨a, T₁⟩ ⟨_, K₁⟩ ⟨rfl, h₁, -, re⟩
      rw [run_cell, run_cell]
      exact (read_spot (z := .body v i j a) h₁ (chain_read v i j _ _ re.mem)).seq fun _ _ e => Both.pure (.inr e)
  | hash z =>
    simp only [firstE, secondE, lawWith_seq]
    refine (h.run (pure_all (guesses z))).seq ?_
    rintro ⟨b, T₁⟩ ⟨_, K₁⟩ ⟨rfl, h₁, -, re⟩
    obtain ⟨hb, d⟩ := all_read _ _ _ re.mem
    have apart (S' : Side R) (n : ¬ Real K₁ z) : Both (fun (r r' : (z.Val × Side R) × Cells R) => Bad C C' (r'.1.2, r'.2) ∨ r.1.1 = r'.1.1 ∧ Rel r.2 r'.2)
        (lawWith (ro Cell.law) ((·, S₁) <$> cell (.table (.hash z))) T₁) (lawWith (ro Cell.law) ((·, S') <$> cell (.table (.hash z))) K₁) := by
      rw [lawWith_map, lawWith_map, run_cell, run_cell]
      exact Both.map ((read_apart h₁ (off_of n d)).mono fun _ _ e => .inr e)
    simp only [first, second]
    split_ifs with s
    · split
      · rename_i g e
        by_cases r : Real K₁ z
        · refine Both.of_forall _ fun w hw _ => .inl ?_
          obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hw
          exact ⟨_, List.mem_cons_self, key_replays C C' (grows _ _ u hu _ _ (r.2 g (List.mem_of_find?_eq_some e)))⟩
        · exact apart _ r
      · rw [lawWith_seq, re K₁ (.refl _), PMF.pure_bind]
        dsimp only
        split_ifs with a
        · rw [lawWith_map, lawWith_map, run_cell, run_cell]
          exact Both.map ((read_spot h₁ ⟨s, hb.1 a⟩).mono fun _ _ e => .inr e)
        · exact apart _ fun r => a (hb.2 r.2)
    · exact apart _ fun r => s r.1

theorem only_of {α : Type} {E : Ops R α} (h : Proper E) : Only Op.Proper E := by
  induction E with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem win_eq {k k' : (x : Op R) → Side R → OnCells R (x.Val × Side R)} (e : ∀ x S, Blur Cell.law (k x S) (k' x S)) (E : Ops R Prop) :
    mean (lawWith (under (ro Cell.law) k) E ({}, fun _ => none)) (fun r => ind r.1) = mean (under' k' E) fun r => ind r.1.1 := by
  have := blur_test e E {} (fun _ => none) fun r => pure r.1
  have e (a : Prop) (T : Cells R) : lazy Cell.law (pure a : OnCells R Prop) T True = ind a := by
    rw [← mean_ind_true]; exact mean_pure _ _
  simp only [e] at this
  rw [this, under', mean_lawWith_serve]
end LargeTables.Wire.Swap
namespace LargeTables.Wire
open Common Common.KeyOnly Swap
open MoulinTables.Wire.Locks (Both until_both)
open MoulinCores.Wire.Locks (blur_test)

theorem swap : Swap := fun p R C C' E o => by
  have start : Rel (fun _ => none : Cells R) fun _ => none :=
    ⟨fun _ _ => rfl, fun z => by split_ifs <;> rfl, fun _ _ e => absurd rfl e, fun _ e => absurd rfl e⟩
  obtain ⟨a, b⟩ := until_both (h := under (ro Cell.law) (firstE C C')) (h' := under (ro Cell.law) (secondE C C')) (Rel := fun s t => Rel s.2 t.2)
    (Bad := Bad C C') (fun x s t o h _ => Both.map (step C C' x s.1 t.1 o h)) (bad_stays C C') E (only_of o) (s := ({}, fun _ => none))
    (t := ({}, fun _ => none)) (.inr start)
  have l : mean (lawWith (under (ro Cell.law) (secondE C C')) E ({}, fun _ => none)) (fun r => risk C C' r.2.1 r.2.2) = lose₂ C C' E := by
    rw [lose₂, under', mean_lawWith_serve]
    exact blur_test (blur_second C C') E {} (fun _ => none) fun r => anyTrue C C' r.2.log
  rw [win₁, win₂, ← win_eq (blur_first C C'), ← win_eq (blur_second C C'), ← l]
  refine ⟨a.trans ?_, ?_⟩
  · rw [mean_add]; exact add_le_add le_rfl (mean_mono _ fun r _ => bad_risk C C' r.2)
  · refine le_trans ?_ (add_le_add b le_rfl)
    rw [← mean_add]
    refine mean_mono _ fun r _ => ?_
    by_cases c : Bad C C' r.2
    · exact (ind_le_one _).trans (((ind_pos c).ge.trans (bad_risk C C' _)).trans le_add_self)
    · simp only [c, not_false_iff, and_true]; exact le_self_add

end LargeTables.Wire
