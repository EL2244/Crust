import MoulinHelped.Proof.KeyConsistency.AboveKeepsReply
open Common.Hop
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (g : Oracles)
namespace Key.KP

theorem start_aim (aim aim' : Aim G) (j : Party G) (t : Task G) (w : World G) (sb : (later G g).σ) :
    step Task.plan (modeAt g aim) (.start j t) (w, sb) = step Task.plan (modeAt g aim') (.start j t) (w, sb) := by
  simp only [step]
  erw [answer_start]

theorem shift_of_passed (W w : World G) (s : State G) (b : Bool) (n : ℕ → Omega) (hp : W.committed = w.committed) :
    Upst.shift (W, s, b) n = Upst.shift (w, s, b) n := by
  funext no j
  simp only [Upst.shift, Upst.Pending, Upst.keyNo, hp]
  rfl
theorem plant_of_passed (W w : World G) (s : State G) (b : Bool) (n : ℕ → Omega) (hp : W.committed = w.committed) :
    Upst.plant (W, s, b) n = addAtL (Upst.shift (w, s, b) n) g ((W, s, b) : World G × (later G g).σ) := by
  rw [plant_eq_addAt, shift_of_passed W w s b n hp]; rfl
theorem point_plant {β : Type} (w : World G) (s : State G) (b : Bool) (n : ℕ → Omega) (F : β × Upst G → ℝ≥0∞)
    (y : β × World G × (later G g).σ) (hp : y.2.1.committed = w.committed) (hs : y.2.2 = ((s, b) : State G × Bool)) :
    F (y.1, addAtL (Upst.shift (w, s, b) n) g y.2) =
      avg (unif Omega) fun ω => F (y.1, Upst.plant ((y.2 : Upst G)) (update n (Upst.makes (w, s, b)) ω)) := by
  obtain ⟨x, W, sb⟩ := y
  simp only at hp hs
  subst hs
  have drop (ω : Omega) : Upst.plant (W, s, b) (update n (Upst.makes (w, s, b)) ω) = Upst.plant (W, s, b) n :=
    plant_congr _ fun k hk => update_of_ne (by simp only [Upst.makes, hp] at hk; exact Nat.ne_of_lt hk) _ _
  have e2 : (avg (unif Omega) fun ω => F (x, Upst.plant (W, s, b) (update n (Upst.makes (w, s, b)) ω))) =
      F (x, Upst.plant (W, s, b) n) := by simp only [drop, avg_const]
  rw [plant_of_passed g W w s b n hp] at e2
  exact e2.symm

theorem start_support (aim : Aim G) (j : Party G) (t : Task G) (w : World G) (sb : (later G g).σ) :
    ∀ y ∈ (step Task.plan (modeAt g aim) (.start j t) (w, sb)).support, y.2.1.committed = w.committed ∧ y.2.2 = sb := by
  intro y hy
  simp only [step] at hy
  erw [answer_start] at hy
  simp only [modeAt, mode', StateT.run, PMF.support_map, Set.mem_image] at hy
  obtain ⟨u, hu, rfl⟩ := hy
  simp only [bind, StateT.bind, pure, StateT.pure, PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hu
  subst hu
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem start_plant (j : Party G) (t : Task G) (z : Upst G) (n : ℕ → Omega) (F : Response G × Upst G → ℝ≥0∞) :
    avg (upStep g (.start j t) (z.plant n)) F =
      avg (upStep0 g (.start j t) z) fun y => avg (unif Omega) fun ω => F (y.1, y.2.plant (update n z.makes ω)) := by
  obtain ⟨w, s, b⟩ := z
  have e := start_addAt (Upst.shift (w, s, b) n) g World.ideal j t w s b
  have e0 := start_aim g World.ideal World.ideal0 j t w ((s, b) : State G × Bool)
  show avg (step Task.plan (modeAt g World.ideal) (.start j t)
      (w.addPassed (Upst.shift (w, s, b) n), s.addKeep (Upst.shift (w, s, b) n), b)) F = _
  rw [e, e0]
  erw [avg_map]
  refine avgOn fun y hy => ?_
  obtain ⟨hp, hs⟩ := start_support g World.ideal0 j t w ((s, b) : State G × Bool) y hy
  exact point_plant g w s b n F y hp hs
theorem look_aim (aim aim' : Aim G) (w : World G) (sb : (later G g).σ) :
    step Task.plan (modeAt g aim) .look (w, sb) = step Task.plan (modeAt g aim') .look (w, sb) := rfl
theorem stop_aim (aim aim' : Aim G) (c : ℕ) (w : World G) (sb : (later G g).σ) :
    step Task.plan (modeAt g aim) (.abort c) (w, sb) = step Task.plan (modeAt g aim') (.abort c) (w, sb) := by
  simp only [step]
  erw [answer_stop]
theorem look_support (aim : Aim G) (w : World G) (sb : (later G g).σ) :
    ∀ y ∈ (step Task.plan (modeAt g aim) .look (w, sb)).support, y.2.1.committed = w.committed ∧ y.2.2 = sb := by
  intro y hy
  simp only [step, PMF.support_map, Set.mem_image] at hy
  obtain ⟨u, hu, rfl⟩ := hy
  erw [answer_look] at hu
  simp only [StateT.run, pure, StateT.pure, PMF.support_pure, Set.mem_singleton_iff] at hu
  subst hu
  exact ⟨rfl, rfl⟩
theorem stop_support (aim : Aim G) (c : ℕ) (w : World G) (sb : (later G g).σ) :
    ∀ y ∈ (step Task.plan (modeAt g aim) (.abort c) (w, sb)).support, y.2.1.committed = w.committed ∧ y.2.2 = sb := by
  intro y hy
  simp only [step, PMF.support_map, Set.mem_image] at hy
  obtain ⟨u, hu, rfl⟩ := hy
  erw [answer_stop] at hu
  simp only [StateT.run, pure, StateT.pure, PMF.support_pure, Set.mem_singleton_iff] at hu
  subst hu
  split <;> exact ⟨rfl, rfl⟩

theorem look_plant (z : Upst G) (n : ℕ → Omega) (F : (Move.look (G := G)).Reply × Upst G → ℝ≥0∞) :
    avg (upStep g .look (z.plant n)) F =
      avg (upStep0 g .look z) fun y => avg (unif Omega) fun ω => F (y.1, y.2.plant (update n z.makes ω)) := by
  obtain ⟨w, s, b⟩ := z
  have e := look_addAt (Upst.shift (w, s, b) n) g World.ideal w s b
  have e0 := look_aim g World.ideal World.ideal0 w ((s, b) : State G × Bool)
  show avg (step Task.plan (modeAt g World.ideal) .look
      (w.addPassed (Upst.shift (w, s, b) n), s.addKeep (Upst.shift (w, s, b) n), b)) F = _
  rw [e, e0]
  erw [avg_map]
  refine avgOn fun y hy => ?_
  obtain ⟨hp, hs⟩ := look_support g World.ideal0 w ((s, b) : State G × Bool) y hy
  exact point_plant g w s b n F y hp hs

theorem stop_plant (c : ℕ) (z : Upst G) (n : ℕ → Omega) (F : Response G × Upst G → ℝ≥0∞) :
    avg (upStep g (.abort c) (z.plant n)) F =
      avg (upStep0 g (.abort c) z) fun y => avg (unif Omega) fun ω => F (y.1, y.2.plant (update n z.makes ω)) := by
  obtain ⟨w, s, b⟩ := z
  have e := stop_addAt (Upst.shift (w, s, b) n) g World.ideal c w s b
  have e0 := stop_aim g World.ideal World.ideal0 c w ((s, b) : State G × Bool)
  show avg (step Task.plan (modeAt g World.ideal) (.abort c)
      (w.addPassed (Upst.shift (w, s, b) n), s.addKeep (Upst.shift (w, s, b) n), b)) F = _
  rw [e, e0]
  erw [avg_map]
  refine avgOn fun y hy => ?_
  obtain ⟨hp, hs⟩ := stop_support g World.ideal0 c w ((s, b) : State G × Bool) y hy
  exact point_plant g w s b n F y hp hs
theorem after_plant (x : OnlineMove G) (z : Upst G) (n : ℕ → Omega) (F : x.Reply × Upst G → ℝ≥0∞)
    (hq : ∀ c r p, x = .next c r p → ∀ a ∈ z.2.1.runs[c]?, Upst.shift z n a.own.1 a.party ≠ 0 →
      ∀ k, a.take z.2.1.tags (fun _ => False) r p ≠ some (.inr k))
    (hw : ∀ c ts msg, x = .sign c ts msg → ∀ a ∈ z.2.1.runs[c]?, Upst.shift z n a.own.1 a.party ≠ 0 →
      ∀ pool, a.result ≠ some (some pool))
    (hb : ∀ c ts msg y, x = .fastSign c ts msg y → ∀ a ∈ z.2.1.runs[c]?, Upst.shift z n a.own.1 a.party ≠ 0 →
      ∀ pool, a.result ≠ some (some pool))
    (ho : ∀ c r y, x = .fastNext c r y → ∀ a ∈ z.2.1.runs[c]?, Upst.shift z n a.own.1 a.party ≠ 0 →
      z.2.1.fast.waits.lookup c = none)
    (hsh : ∀ y ∈ (upStep0 g (.online x) z).support, Upst.shift y.2 n = Upst.shift z n) :
    avg (upStep g (.online x) (z.plant n)) F =
      avg (upStep0 g (.online x) z) fun y => avg (unif Omega) fun ω => F (y.1, y.2.plant (update n z.makes ω)) := by
  obtain ⟨w, s, b⟩ := z
  have e := after_addAt (Upst.shift (w, s, b) n) g World.ideal x w s b hq hw hb ho
  have e1 := step_after_eq g World.ideal x w s b
  have e0 := step_after_eq g World.ideal0 x w s b
  show avg (step Task.plan (modeAt g World.ideal) (.online x)
      (w.addPassed (Upst.shift (w, s, b) n), s.addKeep (Upst.shift (w, s, b) n), b)) F = _
  rw [e, e1]
  change _ = avg (step Task.plan (modeAt g World.ideal0) (.online x) (w, s, b)) _
  rw [e0]
  erw [avg_map, avg_map, avg_map]
  refine avgOn fun r hr => ?_
  have hy := hsh (r.1, w, r.2, b) (by
    change _ ∈ (step Task.plan (modeAt g World.ideal0) (.online x) (w, s, b)).support
    rw [e0]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)
  have drop (ω : Omega) : Upst.plant (w, r.2, b) (update n (Upst.makes (w, s, b)) ω) = Upst.plant (w, r.2, b) n :=
    plant_congr _ fun k hk => update_of_ne (Nat.ne_of_lt hk) _ _
  have e2 : (avg (unif Omega) fun ω => F (r.1, Upst.plant (w, r.2, b) (update n (Upst.makes (w, s, b)) ω))) =
      F (r.1, Upst.plant (w, r.2, b) n) := by simp only [drop, avg_const]
  rw [plant_eq_addAt, hy] at e2
  exact e2.symm
end Key.KP
end MoulinHelped
