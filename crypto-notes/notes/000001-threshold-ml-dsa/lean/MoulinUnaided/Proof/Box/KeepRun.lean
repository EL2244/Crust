import MoulinUnaided.Proof.Box.AlgSpec
import MoulinUnaided.Proof.Box.KeepRunStep
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {r : ℕ} {j : Party G} {u : Run G}

namespace Keep
theorem inRun_all (F : D.Facts O) {f : Run G → X (Option (Msg × State G))} (h : ∀ u, D.1.s.runs[r]? = some u → D.Kept O (f u)) :
    All ((fixed O (D.1.s.inRun r f)).map fun o => (o.1, D.set o.2)) (·.2.Facts O) := by
  rw [State.inRun, fixed_tried]
  refine All.map (All.map (All.mono (P := fun o => ∀ y ∈ o, (D.set y.2).Facts O) ?_ ?_))
  · cases e : D.1.s.runs[r]? with
    | none => exact Duo.kept_none
    | some u => exact h u e
  · rintro (_ | y) h
    exacts [F, h y rfl]
def misses (O : Table) (r : ℕ) (j : Party G) (x : Item G) (D : Duo G) : ℝ≥0∞ :=
  avg ((fixed O (answer (.net r j x) D.1.s)).map fun o => (o.1, D.set o.2)) fun y => if y.2.Facts O then 0 else 1
theorem misses_le {x} : misses O r j x D ≤ 1 := mean_le _ fun _ _ => by split_ifs <;> simp
theorem misses_zero (F : D.Facts O) {x} (h : ∀ u, D.1.s.runs[r]? = some u → D.Kept O (D.1.s.step r j u x)) :
    misses O r j x D = 0 := le_zero_iff.1 (mean_le _ fun y e => by rw [if_pos (inRun_all F h y e)])
theorem misses_step (F : D.Facts O) (e : D.1.s.runs[r]? = some u) {x} (h : D.Kept O (D.1.s.step r j u x)) :
    misses O r j x D = 0 := misses_zero F fun _ e' => by cases e.symm.trans e'; exact h

theorem misses_false (hS : Spreads) (F : D.Facts O) (e : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j) {L y σ k}
    (hb : D.1.s.place r j = ⟨L, .coms y σ k⟩) (l : Listing G) :
    avg (unif Moulin.F) (fun ν => misses O r j (.coms l) (D.set (D.1.s.put r j ⟨L, .coms y (σ + ν) k⟩))) ≤ unit := by
  obtain ⟨sig, S⟩ := F.sound
  set c := ∑ i ∈ (u.parties \ G.C).erase j, sig i r L + ∑ i ∈ u.parties ∩ G.C, l i with hc
  refine (mean_mono _ (g' := fun ν => if ν = -(σ + c) then 1 else 0) fun ν _ => ?_).trans ?_
  · split_ifs with z
    · exact misses_le
    have T := D.still_wrote r j ⟨L, .coms y (σ + ν) k⟩ [] [] []
    have S' := S.step F T rfl (fun _ => .inl) fun _ _ _ _ n => (n ⟨u, e, hl⟩).elim
    have shape := F.shaped r u e j
    rw [hb] at shape
    have F' : (D.set (D.1.s.put r j ⟨L, .coms y (σ + ν) k⟩)).Facts O :=
      F.of_member T e (x := none) rfl (fun _ => .inl) (fun _ => .inl) shape nofun
        (fun P key hu l p hp => F.pooled r P key j (hu ▸ e) l p (by rw [hb]; cases k <;> exact hp)) (by simp [hb])
        (by simpa [hb] using F.plain r j)
        (fun _ _ _ _ _ _ _ _ _ _ _ z => by rcases shape with ⟨_, _, _, _, _, _, -, -, rfl⟩ | ⟨_, _, rfl, -⟩ <;> cases z)
        (fun _ => nofun) (fun d dw b l n z => F.guessed r j d dw b _ e l n (by rwa [hb])) ⟨sig, S'⟩
    refine (misses_step F' e (F'.step e (State.put_member ..) _ nofun fun _ _ _ _ e1 e2 _ => ⟨sig, S', fun _ => .inr ?_⟩)).le
    cases e1; cases e2
    rw [add_assoc, ← hc]
    exact fun w => z (by linear_combination w)
  · rw [mean_unif_point, hS.1, Nat.cast_pow]; rfl

theorem keeps_net (hS : Spreads) (F : D.Facts O) (r j) (x : Item G) : Keeps O D (.net r j x) := by
  unfold Keeps
  rw [both_then O (p := D.1.before D.Valid r j x) rfl, mean_bind]
  change avg _ (misses O r j x) ≤ _
  unfold Sim.before
  have plain {p : Boxed (Sim G)} (e : p = pure D.1) (h : misses O r j x D = 0) :
      avg (onBox G O p D.2) (misses O r j x) ≤ D.1.s.checkCost (.net r j x) * unit := by
    rw [e, onBox_pure, mean_pure, h]; exact zero_le
  obtain ⟨sig, S⟩ := F.sound
  cases e : D.1.s.runs[r]? with
  | none => exact plain rfl (misses_zero F fun u e' => by rw [e] at e'; cases e')
  | some u =>
    rcases hb : D.1.s.place r j with ⟨L, st⟩
    dsimp only [Option.elim]
    by_cases hl : lead u.parties = some j
    swap
    · exact plain (if_neg hl) (misses_step F e (F.step e hb x (fun _ _ _ _ l => absurd l hl) fun _ _ _ _ _ _ _ =>
        ⟨sig, S, fun l => absurd l hl⟩))
    rw [if_pos hl]
    have noted {d dw a} : misses O r j (.sums d dw a)
        ({ D.1 with found := (u.of, guess (d - (D.1.told r).d)) :: D.1.found }, D.2) = 0 := by
      have F' : Duo.Facts O ({ D.1 with found := (u.of, guess (d - (D.1.told r).d)) :: D.1.found }, D.2) := F.of_same
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.subset_cons_self _ _⟩ rfl rfl rfl
      exact misses_step F' e (F'.step e hb _ (fun _ _ _ z _ _ => by cases z; exact List.mem_cons_self) nofun)
    split
    · rw [onBox_pure, mean_pure, noted]; exact zero_le
    · rw [onBox_pure, mean_pure, noted]; exact zero_le
    · split_ifs with c
      · refine plain rfl (misses_step F e (F.step e hb _ nofun fun _ _ _ _ _ _ t => ⟨sig, S, fun _ => .inl ?_⟩))
        exact (D.holds_iff O 0 e _).1 (c.resolve_right fun n => n t)
      · have cost : D.1.s.checkCost (.net r j (.coms ‹_›)) = 1 :=
          if_pos ⟨⟨u, e, hl⟩, by rw [hb], u, e, by rw [hb]; exact not_not.1 fun n => c (.inr n)⟩
        rw [onBox_map, onBox_sample, mean_map, mean_map, cost, Nat.cast_one, one_mul]
        exact misses_false hS F e hl hb _
    · next n1 n2 n3 =>
      refine plain rfl (misses_step F e (F.step e hb x (fun d dw a e1 _ e2 => ?_) fun l y σ k e1 e2 _ => (n3 _ _ _ _ e1 e2).elim))
      rcases e2 with ⟨_, _, e2⟩ | ⟨_, _, e2⟩
      exacts [(n1 _ _ _ _ _ e1 e2).elim, (n2 _ _ _ _ _ e1 e2).elim]
end Keep

theorem keepsNet : Spreads → KeepsNet := fun hS _ O _ _ F => ⟨keeps_net hS F, fun r j L => keeps_of_all (by
  rw [both_play O rfl]
  exact inRun_all F fun _ e => F.follow e L)⟩
end MoulinUnaided.Box
