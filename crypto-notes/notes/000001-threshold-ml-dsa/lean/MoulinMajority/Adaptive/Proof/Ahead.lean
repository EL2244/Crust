import MoulinMajority.Adaptive.Proof.AheadStep
/-! # The simulator that draws late against the simulator that draws once for each session -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open MoulinMajority.Check (avg_swap Post.avg_map')
open scoped ENNReal
variable {G : Setup} {g : Oracles} {β γ : Type}

theorem ahead_sims_map (f : β → γ) (p : Sims G β) (n : Notes G) (l : List KeyState) :
    onBox G g ((f <$> p) n) l = (onBox G g (p n) l).map fun r => ((f r.1.1, r.1.2), r.2) :=
  @onBox_bind ⟨fun _ => False⟩ G _ _ g l (p n) _
/-- Each move runs a program on the state after the commit point, and it keeps the list of falls. -/
theorem ahead_move_form (F D : Finset (Party G)) (x : Move G) (z : Stand G) : ∃ (β : Type) (p : Mode G (StateT (State G) (Sims G)) → StateT (State G) (Sims G) β)
    (f : β × State G → x.Reply × Stand G), (∀ μ, z.move (Sim.hooksAt D) μ x = f <$> p μ z.s) ∧ (∀ r, (f r).2.falls = z.falls) ∧
    LateLeads g (LateUnread z.w) (p (Sim.lateMode F D)) (p (Sim.modeAt F D)) fun b n ν κ => ∀ s, LateUnread (f (b, s)).2.w n ν κ := by
  let _ := Bad.of z.fallen
  have plain (x x' : Move G) (e : x'.Reply = x.Reply) (hx : ∀ j t, x' ≠ .start j t)
      (h : ∀ μ, z.move (Sim.hooksAt D) μ x = (fun r => (e ▸ r.1, { z with w := r.2.1, s := r.2.2 })) <$> host μ x' (z.w, z.s)) :
      ∃ (β : Type) (p : Mode G (StateT (State G) (Sims G)) → StateT (State G) (Sims G) β)
        (f : β × State G → x.Reply × Stand G), (∀ μ, z.move (Sim.hooksAt D) μ x = f <$> p μ z.s) ∧ (∀ r, (f r).2.falls = z.falls) ∧
        LateLeads g (LateUnread z.w) (p (Sim.lateMode F D)) (p (Sim.modeAt F D)) fun b n ν κ => ∀ s, LateUnread (f (b, s)).2.w n ν κ :=
    ⟨_, fun μ => answer Task.plan μ x' z.w, fun r => (e ▸ r.1.1, { z with w := r.1.2, s := r.2 }),
      fun μ => (h μ).trans (by rw [host, Functor.map_map]; rfl), fun _ => rfl,
      fun s n l ν κ h Φ Φ' H => late_leads_answer F D x' hx s n l ν κ h Φ Φ' fun b s n l ν κ h => H b s n l ν κ fun _ => h⟩
  match x with
  | .start j t => exact ⟨_, fun μ => begin μ j t z.w, _, fun _ => rfl, fun _ => rfl,
      fun s n l ν κ h Φ Φ' H => late_leads_begin F D j t s n l ν κ h Φ Φ' fun b s n l ν κ h => H b s n l ν κ fun _ => h⟩
  | .online (.sign c ts msg) => exact ⟨_, fun _ => State.open (Sim.hooksAt D) c ts msg, _, fun _ => rfl, fun _ => rfl,
      LateLeads.par (notesPar_open g D c ts msg) fun _ _ _ _ _ h e _ => h.alike e⟩
  | .reply c r p => exact plain _ (.reply c r (z.names c p)) rfl nofun fun _ => rfl
  | .abort c => exact plain _ _ rfl nofun fun _ => rfl
  | .look => exact plain _ _ rfl nofun fun _ => rfl
  | .online (.ora y) => exact plain _ _ rfl nofun fun _ => rfl
  | .online (.next c r p) => exact plain _ _ rfl nofun fun _ => rfl
  | .online .look => exact plain _ _ rfl nofun fun _ => rfl
variable (C : Finset (Party G))
theorem ahead_flagged {f : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)} (x : Act G) (z n l b) (Φ) :
    avg (flagged (boxed g f) x ((z, n, l), b)) Φ = avg (onBox G g (f x (z, n)) l) fun r =>
      Φ (r.1.1, (r.1.2.1, r.1.2.2, r.2), b || decide (z.Spoils r.1.2.1)) := by
  rw [flagged, boxed, Post.avg_map', Post.avg_map']
theorem ahead_moved {x : Move G} {f : β × State G → x.Reply × Stand G} {p : Sims G (β × State G)} {q : Sims G (x.Reply × Stand G)} (e : q = f <$> p) (n l)
    (Φ : (x.Reply × Stand G × Notes G) × List KeyState → ℝ≥0∞) : avg (onBox G g ((fun r => (r.1.1, r.1.2, r.2)) <$> q.run n) l) Φ =
      avg (onBox G g (p n) l) fun r => Φ (((f r.1.1).1, (f r.1.1).2, r.1.2), r.2) := by
  rw [@onBox_map ⟨fun _ => False⟩, Post.avg_map', e, StateT.run, ahead_sims_map, Post.avg_map']
/-- After a fall outside C the value is 0. -/
theorem ahead_dead {pay : Win → SimStand G × Bool → ℝ≥0∞} (off : ∀ o s, s.1.1.falls.toFinset ≠ C → pay o s = 0)
    (A : Prog (Act G) Act.Reply Win) (s : SimStand G × Bool) (j) (hj : j ∈ s.1.1.falls) (hC : j ∉ C) :
    Hop.val (flagged (boxed g (Sim.late C))) pay A s = 0 := by
  refine nonpos_iff_eq_zero.1 ((val_le_falls (fun s => if j ∈ s.1.1.falls then 0 else ⊤) (fun o s => ?_) (fun x s => ?_) A s).trans_eq (if_pos hj))
  · split_ifs with h
    · exact (off o s fun e => hC (e ▸ List.mem_toFinset.2 h)).le
    · exact le_top
  · obtain ⟨⟨z, n, l⟩, b⟩ := s
    dsimp only
    split_ifs with h
    swap
    · exact le_top
    rw [ahead_flagged]
    cases x with
    | move x =>
      obtain ⟨β, p, f, e, same, -⟩ := ahead_move_form (g := g) z.fallen (z.fallen ∪ C) x z
      refine (ahead_moved (e _) n l _).trans_le ?_
      simp only [same, if_pos h, avg_const, le_refl]
    | fall i =>
      refine (avg_pure ..).trans_le ?_
      by_cases m : z.May i
      · simp [m, Stand.without, h]
      · simp [m, h]
theorem LateUnread.without {z : Stand G} {n ν κ} (h : LateUnread z.w n ν κ) (j : Party G) : LateUnread (z.without j).w n ν κ := by
  refine h.goes (fun i x hx => ?_) rfl rfl fun x hx => ⟨_, List.mem_map_of_mem hx, rfl, rfl, List.suffix_rfl, id⟩
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans hx)
  have f := h.fair i a ha
  refine ⟨f.1, f.2, f.3, fun q => f.4 ?_⟩
  by_cases e : a.party = j
  · simp [e] at q
  · simpa [e] using q
theorem ahead_from {pay : Win → SimStand G × Bool → ℝ≥0∞} (off : ∀ o s, s.1.1.falls.toFinset ≠ C → pay o s = 0)
    (blind : ∀ o z n n' l b, pay o ((z, n, l), b) = pay o ((z, n', l), b)) (A : Prog (Act G) Act.Reply Win) :
    ∀ z n l b ν κ, LateUnread z.w n ν κ →
      Hop.val (flagged (boxed g (Sim.late C))) pay A ((z, n, l), b) ≤
      avg ν fun c => Hop.val (flagged (boxed g (Sim.answer C))) pay A
        ((z, n.recast c κ, l), b) := by
  induction A with
  | ret o => intro z n l b ν κ _; simp only [val_ret, blind o z _ n]; exact (avg_const ..).ge
  | draw q k ih => intro z n l b ν κ h; simp only [val_draw]; rw [avg_swap]; exact avg_le_avg fun y _ => ih y z n l b ν κ h
  | ask x k ih =>
    intro z n l b ν κ h
    simp only [val_ask, ahead_flagged]
    cases x with
    | move x =>
      obtain ⟨β, p, f, e, -, le⟩ := ahead_move_form (g := g) z.fallen (z.fallen ∪ C) x z
      refine (ahead_moved (e _) n l _).trans_le (Eq.trans_ge (congrArg _ (funext fun c => ahead_moved (e _) _ l _)) ?_)
      exact le z.s n l ν κ h _ _ fun y s n l ν κ h => ih _ _ n l _ ν κ (h s)
    | fall j =>
      refine (avg_pure ..).trans_le ?_
      by_cases m : z.May j
      · by_cases hj : j ∈ C
        · simp only [if_pos m]
          refine (ih _ _ n l _ ν κ (h.without j)).trans_eq (congrArg _ (funext fun c => Eq.symm ((avg_pure ..).trans ?_)))
          simp only [if_pos m, if_pos hj]
        · simp only [if_pos m]
          exact (ahead_dead C off _ _ j (by simp [Stand.without]) hj).trans_le zero_le
      · simp only [if_neg m]
        refine (ih _ _ n l _ ν κ h).trans_eq (congrArg _ (funext fun c => Eq.symm ((avg_pure ..).trans ?_)))
        simp only [if_neg m]
theorem ahead : Ahead := by
  intro G g C A _ _
  unfold simOn
  refine (ahead_from C (fun o s e => ?_) (fun _ _ _ _ _ _ => ?_) A .init ⟨[], []⟩ [] false (.pure []) id
    ⟨nofun, rfl, rfl, fun c hc => ?_, nofun, nofun⟩).trans_eq (avg_pure ..)
  · exact if_neg fun z => e z.2
  · rfl
  · rw [(PMF.mem_support_pure_iff _ _).1 hc]; rfl
end MoulinMajority.Adaptive
