-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandFirst`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandStep
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {w w' : World G} {s : State G} {ds : List (Due G)} {D : Due G}
  {F : β × World G × State G × Bool → ℝ≥0∞} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

theorem cut_nth_add (u : Fin 2960 → Twin) (e : KP × ResharingField.Kq) :
    cut (16, 32) (nth (u + fun i : Fin 2960 => ResharingField.narrow e i)) = cut (16, 32) (nth u) + ResharingField.narrow e := by
  have : cut (16, 32) (nth (u + fun i : Fin 2960 => ResharingField.narrow e i)) = cut (16, 32) (nth u + ResharingField.narrow e) := funext fun i => by
    by_cases h : i < 2960
    · simp only [cut, nth_eq, dif_pos h, Pi.add_apply]
    · simp only [cut, if_neg (show ¬ i < 16 by omega), if_neg (show ¬ i < 32 by omega)]
  rw [this, ← cutL_apply, map_add, cutL_apply, cutL_apply, ResharingField.cut_narrow le_rfl le_rfl]
theorem handed_shift (e : KP × ResharingField.Kq) (φ : OutputShares → ℝ≥0∞) :
    avg (w.handed a κ) φ = avg (w.handed a κ) fun aim => φ (aim + Pi.single .checkCoin (ResharingField.narrow e)) := by
  unfold World.handed
  rw [av_map, av_map]
  refine (Moulin.Base.mean_flat_add (Pi.single 0 fun i : Fin 2960 => ResharingField.narrow e i) _).symm.trans (congrArg _ (funext fun u => ?_))
  congr 1
  funext x
  cases x <;> simp [cut_nth_add]
theorem added_shift (h : a.transcript.task matches .reshare ..) (aim : OutputShares) (π : Table G) (e : Vals) :
    w.added a κ (aim + Pi.single .checkCoin e) π = w.added a κ aim π + fun j => bump a.transcript.task j e := by
  unfold World.added
  generalize w.secrets a κ = tot
  generalize a.transcript.task = t at h
  cases t with
  | reshare S key ρ =>
    funext j x
    cases x <;> simp [shiftTo, bump, smul_add, add_sub_right_comm]
  | _ => simp at h
theorem ideal_shift (h : a.transcript.task matches .reshare ..) (e : KP × ResharingField.Kq) (φ : OutputShares → ℝ≥0∞) :
    avg (w.ideal a κ) φ = avg (w.ideal a κ) fun aim => φ (aim + Pi.single .checkCoin (ResharingField.narrow e)) := by
  have : w.ideal a κ = w.handed a κ := by
    unfold World.ideal World.idealOn
    dsimp only
    split <;> simp_all
  rw [this]; exact handed_shift e φ

theorem crowds_congr (h : w'.committed = w.committed) : w'.crowds ds = w.crowds ds := by simp only [World.crowds, World.of, h]
theorem pot_congr (h : w'.committed = w.committed) : pot w' s ds = pot w s ds := by rw [pot, pot, crowds_congr h]
theorem sealed_old {m : ℕ} (h : m < ds.length) : Sealed s (ds ++ [D]) m ↔ Sealed s ds m := by
  rw [Sealed, Sealed, List.getElem?_append_left h]
theorem shiftW_congr {ε ε' : ℕ → Vals} (h : ∀ m < w.committed.length, ε' m = ε m) : shiftW ε' w = shiftW ε w := by
  have : (shiftW ε' w).committed = (shiftW ε w).committed := List.ext_getElem? fun m => by
    rw [shiftW_get, shiftW_get]
    rcases e : w.committed[m]? with _ | y
    · rfl
    · rw [h m (List.getElem?_eq_some_iff.1 e).1]
  exact congrArg (fun p => { w with committed := p }) this
theorem shiftS_congr {ε ε' : ℕ → Vals} (h : ∀ a ∈ s.runs, ε' a.own.1 = ε a.own.1) : shiftS ε' s = shiftS ε s :=
  congrArg (fun l => { s with runs := l }) (List.map_congr_left fun a ha => by rw [shiftRun, shiftRun, h a ha])
theorem crowdOf_old {m : ℕ} (h : m < w.committed.length) (v) : crowdOf (w.with I v) m D = crowdOf w m D := by
  simp only [crowdOf, World.with, World.of, List.getElem?_append_left h, List.take_append_of_le_length h.le]
theorem pot_first (W : Well w g s ds) {v} (T : s.Tidy g ((w.with I v).crowds (ds ++ [D]))) (lt : ds.length < G.maxRuns) :
    pot (w.with I v) s (ds ++ [D]) ≤ pot w s ds := by
  have len := W.owes.length_eq
  refine add_le_add ?_ (mul_le_mul_left (Nat.cast_le.2 ?_) _)
  · split_ifs with x y
    · rfl
    · obtain ⟨C, hC, rt⟩ := x
      obtain ⟨m, D', hD', rfl⟩ := mem_crowds.1 hC
      obtain ⟨τ, hτ, u, -⟩ := rt.1
      obtain ⟨b, -, C, hC', -, -, reach, -⟩ := W.tidy.tags τ hτ
      obtain ⟨D'', hD'', rfl⟩ := Option.map_eq_some_iff.1 ((crowds_get _).symm.trans hC')
      have hm := (List.getElem?_eq_some_iff.1 hD'').1
      have e := crowd_unique T hC (crowd_mem ((List.getElem?_append_left hm).trans hD'')) u reach.under
      rw [e, crowdOf_old (len ▸ hm)] at rt
      exact absurd ⟨_, crowd_mem hD'', rt⟩ y
    all_goals exact zero_le
  · have : #{n ∈ range (ds ++ [D]).length | Sealed s (ds ++ [D]) n} ≤ #{n ∈ range ds.length | Sealed s ds n} + 1 := by
      refine le_trans (card_le_card fun m hm => ?_) (card_insert_le ds.length _)
      obtain ⟨h1, h2⟩ := mem_filter.1 hm
      rw [mem_range, List.length_append, List.length_singleton] at h1
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
      · exact mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 h, (sealed_old h).1 h2⟩)
      · exact mem_insert_self ..
    unfold budget
    rw [List.length_append, List.length_singleton] at this ⊢
    omega
theorem first_le (hG : G.Ok) (kept : Kept') (enters : Enters) (B : Bounds g F) (W : Well w g s ds) (same : w'.committed = w.committed)
    (lt : ds.length < G.maxRuns) (rid : a.transcript.sid = some I) (wide : Bool → X Vals) (f : Response G → β)
    (R : ∀ aim π, Ready (w'.with I (w'.added a κ aim π)) g s (ds ++ [w'.due a κ s]) a κ I) :
    avg (unif (Coins G)) (fun δ => avg (w'.ideal a κ) fun aim => avg (unif (Table G)) fun π =>
      avg (fixed g (State.enter (plainHooks wide) (((shiftW (mask s ds δ) w').with I (w'.added a κ aim π)).entryAt I a κ)
        (shiftS (mask s ds δ) s))) fun r => F (f r.1, (shiftW (mask s ds δ) w').with I (w'.added a κ aim π), r.2, false)) ≤
      pot w s ds := by
  have len : ds.length = w'.committed.length := same ▸ W.owes.length_eq
  have tI : I.1 = a.transcript.task := by obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 rid; rfl
  generalize hD : w'.due a κ s = D at R
  have tD : D.base.task = a.transcript.task := hD ▸ rfl
  let H (δ : Coins G) (v : Party G → OutputShares) : ℝ≥0∞ :=
    avg (fixed g (State.enter (plainHooks wide) (((shiftW (mask s ds δ) w').with I v).entryAt I a κ) (shiftS (mask s ds δ) s)))
      fun r => F (f r.1, (shiftW (mask s ds δ) w').with I v, r.2, false)
  have old (δ) (m) (h : m < ds.length) : mask s (ds ++ [D]) δ m = mask s ds δ m := by rw [mask, mask, sealed_old h]
  have moved (δ) : (avg (w'.ideal a κ) fun aim => avg (unif (Table G)) fun π => H δ (w'.added a κ aim π)) = avg (w'.ideal a κ)
      fun aim => avg (unif (Table G)) fun π => H δ (w'.added a κ aim π + fun j => bump I.1 j (mask s (ds ++ [D]) δ ds.length)) := by
    by_cases x : Sealed s (ds ++ [D]) ds.length
    · have h : a.transcript.task matches .reshare .. := by
        obtain ⟨S, key, ρ, e⟩ := ((sealed_iff w (List.getElem?_concat_length ..)).1 x).hand
        change D.base.afterCommit.task = _ at e
        rw [Transcript.after_t, Task.after_hand, tD] at e
        rw [e]
      rw [ideal_shift h (nth δ ds.length), mask, if_pos x, tI]
      simp only [added_shift h]
    · rw [mask, if_neg x]
      simp only [bump_zero]
      exact congrArg _ (funext fun aim => congrArg _ (funext fun π => congrArg _ (add_zero _).symm))
  refine le_trans (av_mono _ fun δ _ => (moved δ).le) ?_
  rw [av_comm]
  refine av_le _ fun aim _ => ?_
  rw [av_comm]
  refine av_le _ fun π _ => le_trans (av_mono _ fun δ _ => le_of_eq ?_) ((enter_le hG kept B wide enters (R aim π)
    (by rw [List.length_append]; exact lt) f).trans ?_)
  · rw [shiftW_with, ← len, shiftW_congr fun m h => old δ m (len ▸ h), shiftS_congr fun b hb => old δ _ (by
      obtain ⟨_, h, -⟩ := run_due W hb; exact (List.getElem?_eq_some_iff.1 h).1)]
  · have e (v) : (w'.with I v).committed = (w.with I v).committed := by rw [World.with, World.with, same]
    exact (pot_congr (e _)).trans_le (pot_first W (crowds_congr (e _) ▸ (R aim π).well.tidy) lt)
end MoulinMajority.Adaptive.Hand
