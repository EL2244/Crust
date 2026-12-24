import LargeTables.Proof.Wire.Moves.StreamsFolds

/-! # The keys that a total reads, and new streams of locks -/
noncomputable section
namespace LargeTables.Wire.Moves.Streams
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal coupled_seq coupled_maps coupled_right)
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (each_leaves)
open LargeTables.Wire.Rare (toCells cell_run)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {T : Cells R} {B : Rec R} {j : p.Party} {J : Job R} {chals : List Chal} {v : View p}

theorem reads_keys (S : Finset p.Party) (u : Use) (i : ℕ) : Reads Plain ((keysO (R := R) C S u v i).via toCells) := by
  simp only [keysO, via_each, via_ite, via_pure, op, via_call, toCells]
  exact Thin.reads_each fun _ => Thin.reads_ite ⟨trivial, fun _ => trivial⟩ trivial
theorem keys_drawn {S : Finset p.Party} {u : Use} {i : ℕ} {r} (hr : r ∈ (law ((keysO (R := R) C S u v i).via toCells) T).support) :
    ∀ l ∈ S \ C, r.2 (.table (.key u v i l)) ≠ none := fun l => by
  simp only [keysO, via_each, via_ite, via_pure, op, via_call, toCells] at hr
  exact each_leaves (P := fun (l : p.Party) _ (K : Cells R) => l ∈ S \ C → K (.table (.key u v i l)) ≠ none)
    (fun l K r hr m => by rw [if_pos m, cell_run] at hr; rw [(mem_ro _ hr).1, update_self]; nofun)
    (fun l _ K K' g e m => Swap.Grows.ne_none g (e m)) hr l
theorem reads_total (l : Label p) : Reads Plain ((namedTotal C B j J chals l).via toCells) := by
  cases l with
  | number v => simp only [namedTotal, via_ite, via_sample]; exact Thin.reads_ite (reads_keys _ _ _) fun _ => trivial
  | release v =>
    simp only [namedTotal, via_bind, via_sample, via_each, via_ite, via_map, via_pure]
    exact fun _ => Thin.reads_each fun _ => Thin.reads_ite (Thin.reads_ite ((reads_keys _ _ _).map _) ((reads_keys _ _ _).map _)) trivial
  | _ => trivial
theorem reads_bodies (l : Label p) : Reads Plain ((bodiesO (R := R) j l).via toCells) := by
  cases l with
  | release v =>
    simp only [bodiesO, via_map, via_each, via_ite, via_pure, op, via_call, toCells]
    exact Reads.map _ (Thin.reads_each fun _ => Thin.reads_ite ⟨trivial, fun _ => trivial⟩ trivial)
  | _ => trivial
theorem total_wraps {r} (hr : r ∈ (law ((namedTotal C B j J chals (.number v)).via toCells) T).support)
    (n : B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin) : ∀ l ∈ v.list.signers \ C, r.2 (.table (.key .wrap v 0 l)) ≠ none := by
  rw [namedTotal, if_pos n] at hr; exact keys_drawn hr
theorem total_locks {r} (hr : r ∈ (law ((namedTotal C B j J chals (.release v)).via toCells) T).support) (i : Fin 16)
    (n : B.Shows C J chals j v i.val ∧ J.Passes v i) : ∀ l ∈ v.list.signers \ C, r.2 (.table (.key .lock v i l)) ≠ none := by
  simp only [namedTotal, via_bind, via_sample, via_each, via_ite, via_map, via_pure] at hr
  obtain ⟨u, -, hr⟩ := mem_lawWith_seq.1 hr
  refine each_leaves (P := fun (i : Fin 16) _ (K : Cells R) => B.Shows C J chals j v i.val ∧ J.Passes v i →
    ∀ l ∈ v.list.signers \ C, K (.table (.key .lock v i l)) ≠ none) (fun i K r hr n => ?_) (fun i _ K K' g e n l m => Swap.Grows.ne_none g (e n l m)) hr i n
  rw [if_pos n.1, if_pos n.2] at hr
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  exact keys_drawn hx
/-- New streams of locks over the points a are uniform values. -/
theorem fresh_locks {n : ℕ} (ι : Fin n → Fin 16) (inj : Injective ι) (P : Fin n → Prop) (a : Fin n → Vec 5 Fq) (h : ∀ i, P i → T (.spot (.lock v (ι i) j)) = none) :
    Coupled (fun r w => r.1 = (fun i => if P i then w i else 0) ∧ (∀ i, P i → r.2 (.spot (.lock v (ι i) j)) = some (w i - a i)) ∧
        ∀ c, (∀ i, P i → c ≠ .spot (.lock v (ι i) j)) → r.2 c = T c) 1 0
      (law (each n fun i => if P i then (fun x : Vec 5 Fq => a i + x) <$> cell (.spot (.lock v (ι i) j)) else pure 0) T) (each n fun _ => unif (Vec 5 Fq)) := by
  induction n generalizing T with
  | zero => exact Coupled.pure ⟨Subsingleton.elim _ _, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    simp only [law, each, lawWith_seq]
    refine coupled_seq (Rel := fun (r : Vec 5 Fq × Cells R) w => r.1 = (if P 0 then w else 0) ∧ (P 0 → r.2 (.spot (.lock v (ι 0) j)) = some (w - a 0)) ∧
      ∀ c, (P 0 → c ≠ .spot (.lock v (ι 0) j)) → r.2 c = T c) ?_ ?_
    · split_ifs with c
      · rw [lawWith_map, cell_run, ro_none _ (h 0 c), PMF.map_comp, ← unif_map_add (a 0)]
        exact coupled_maps (unif (Vec 5 Fq)) fun x _ => ⟨rfl, fun _ => by simp, fun y hy => update_of_ne (hy c) _ _⟩
      · have := coupled_right (Rel := fun (r : Vec 5 Fq × Cells R) (w : Vec 5 Fq) => r.1 = 0 ∧ (P 0 → r.2 (.spot (.lock v (ι 0) j)) = some (w - a 0)) ∧
          ∀ c, (P 0 → c ≠ .spot (.lock v (ι 0) j)) → r.2 c = T c) (f := .pure (0, T)) (g := PMF.pure) (unif (Vec 5 Fq))
          fun _ _ => Coupled.pure ⟨rfl, fun x => (c x).elim, fun _ _ => rfl⟩
        rwa [PMF.bind_pure] at this
    · rintro ⟨x, K⟩ w ⟨e, b, c⟩
      have ne (i : Fin n) : Cell.spot (R := R) (.lock v (ι i.succ) j) ≠ .spot (.lock v (ι 0) j) := fun z =>
        Fin.succ_ne_zero i (inj (by injection z with z; injection z))
      have k := ih (T := K) (fun i => ι i.succ) (inj.comp (Fin.succ_injective _)) (fun i => P i.succ) (fun i => a i.succ)
        fun i hi => (c _ fun _ => ne i).trans (h _ hi)
      refine coupled_seq k fun r y z => Coupled.pure ⟨funext fun i => ?_, fun i => ?_, fun x hx => (z.2.2 x fun i => hx i.succ).trans (c x (hx 0))⟩
      · refine Fin.cases e (fun i => congrFun z.1 i) i
      · exact Fin.cases (fun x => (z.2.2 _ fun i _ => (ne i).symm).trans (b x)) (fun i => z.2.1 i) i

end LargeTables.Wire.Moves.Streams
