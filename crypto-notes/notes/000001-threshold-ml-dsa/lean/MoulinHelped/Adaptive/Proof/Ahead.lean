import MoulinHelped.Adaptive.Proof.AheadRound
import MoulinHelped.Adaptive.Proof.AheadStep
/-! # The simulator that draws late against the simulator that draws once for each session -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open MoulinMajority.Check (avg_swap Post.avg_map')
open scoped ENNReal
variable {G : Setup} {g : Oracles} {β γ : Type}

theorem ahead_sims_map (f : β → γ) (p : Sims G β) (n : Notes G) (l : List KeyState) :
    onBox G g ((f <$> p) n) l = (onBox G g (p n) l).map fun r => ((f r.1.1, r.1.2), r.2) :=
  @onBox_bind ⟨fun _ => False⟩ G _ _ g l (p n) _
/-- A move keeps the list of falls. -/
theorem ahead_move_falls (η μ ρ) (x : Move G) (z : Stand G) : ∃ (β : Type) (p : Sims G β) (f : β → x.Reply × Stand G),
    z.move η μ ρ x = f <$> p ∧ ∀ r, (f r).2.falls = z.falls := by
  match x with
  | .start .. | .reply .. | .abort _ | .look | .online (.sign ..) | .online (.ora _) | .online (.next ..) | .online .look | .online (.peek ..)
  | .online (.fastSign ..) | .online (.fastNext ..) => exact ⟨_, _, _, rfl, fun _ => rfl⟩
theorem late_leads_move (F D : Finset (Party G)) (x : Move G) (z : Stand G) : SimLeads g (LateAfter D z.w z.s z.links)
    (z.move (Sim.hooksAt D) (Sim.lateMode F D) (Sim.lateRounds F D) x) (z.move (Sim.hooksAt D) (Sim.modeAt F D) (Sim.roundsAt F D) x)
    fun r n ν κ => r.2.falls = z.falls ∧ LateAfter D r.2.w r.2.s r.2.links n ν κ := by
  intro n l ν κ ⟨R, h⟩
  revert n l ν κ
  change SimLeads g (LateUnread ⟨D, z.links.map (·.1), R⟩ z.w z.s) _ _ _
  let _ := Bad.of z.fallen
  have plain (x' : Move G) (hx : ∀ j t, x' ≠ .start j t) (h₁ : ∀ c ts m, x' ≠ .online (.sign c ts m))
      (h₂ : ∀ c ts m y, x' ≠ .online (.fastSign c ts m y)) (h₃ : ∀ c r y, x' ≠ .online (.fastNext c r y)) :
      SimLeads g (LateUnread ⟨D, z.links.map (·.1), R⟩ z.w z.s) (host (Sim.lateMode F D) x' (z.w, z.s)) (host (Sim.modeAt F D) x' (z.w, z.s))
        fun r n ν κ => z.falls = z.falls ∧ LateAfter D r.2.1 r.2.2 z.links n ν κ :=
    SimLeads.map _ (((late_leads_answer F D x' hx h₁ h₂ h₃).sim z.s).mono (fun _ _ _ => id) fun _ _ _ _ h => ⟨rfl, R, h⟩)
  match x with
  | .start j t => exact SimLeads.map _ (((late_leads_begin F D j t).sim z.s).mono (fun _ _ _ => id) fun _ _ _ _ h => ⟨rfl, R, h⟩)
  | .online (.sign c ts msg) =>
    exact SimLeads.map _ (((LateLeads.par (pre := LateUnread ⟨D, z.links.map (·.1), R⟩ z.w) (post := fun _ => LateUnread ⟨D, z.links.map (·.1), R⟩ z.w)
      (notesPar_open g D c ts msg) fun s n l _ _ h r hr e => h.alike e (h.spare.open g D n l c ts msg r hr)).sim z.s).mono (fun _ _ _ => id)
        fun _ _ _ _ h => ⟨rfl, R, h⟩)
  | .online (.fastSign c ts msg y) =>
    refine SimLeads.map _ (SimLeads.given (fun _ _ _ h => h.spare) fun spare => ?_)
    unfold State.openFour
    rcases ha : z.s.runs[c]? with _ | a
    · exact .pure fun _ _ _ h => ⟨rfl, R, h⟩
    dsimp only
    rcases hp : a.result with _ | _ | pool
    iterate 2 exact .pure fun _ _ _ h => ⟨rfl, R, h⟩
    dsimp only
    split_ifs with q
    · have e (p : StateT (List (Transcript G × Table G)) (Sims G) (Response G × State G)) (v : List (Party G × Task G × ℕ)) :
          ((fun y => ((y.1, v), y.2)) <$> p) z.links = (fun r => (((r.1.1, v), r.1.2), r.2)) <$> p z.links := by
        rw [map_eq_pure_bind (m := Sims G)]; rfl
      rw [e, e]
      exact SimLeads.map _ ((late_leads_brief F D z.links _ _ (spare.opens ha hp q.1 q.2.2.1 q.2.2.2 msg)).mono
        (fun _ _ _ h => h.toLateCore) fun _ _ _ _ h => ⟨rfl, h⟩)
    · exact .pure fun _ _ _ h => ⟨rfl, R, h⟩
  | .online (.fastNext c r y) =>
    refine SimLeads.map _ (SimLeads.given (fun _ _ _ h => h.spare) fun spare => ?_)
    rw [answer_onward, answer_onward]
    split
    · rename_i a k ha hk
      refine (late_leads_brief F D z.links _ _ (spare.onward ha hk r)).mono (fun _ _ _ h => h.toLateCore) fun _ _ _ _ h => ⟨rfl, h⟩
    · exact .pure fun _ _ _ h => ⟨rfl, R, h⟩
  | .reply c r p => exact SimLeads.map _ (plain (.reply c r (z.names c p)) nofun nofun nofun nofun)
  | .abort c => exact SimLeads.map _ (plain _ nofun nofun nofun nofun)
  | .look => exact SimLeads.map _ (plain _ nofun nofun nofun nofun)
  | .online (.ora y) => exact SimLeads.map _ (plain _ nofun nofun nofun nofun)
  | .online (.next c r p) => exact SimLeads.map _ (plain _ nofun nofun nofun nofun)
  | .online .look => exact SimLeads.map _ (plain _ nofun nofun nofun nofun)
  | .online (.peek c r) => exact SimLeads.map _ (plain _ nofun nofun nofun nofun)
variable (C : Finset (Party G))
theorem ahead_flagged {f : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)} (x : Act G) (z n l b) (Φ) :
    avg (flagged (boxed g f) x ((z, n, l), b)) Φ = avg (onBox G g (f x (z, n)) l) fun r =>
      Φ (r.1.1, (r.1.2.1, r.1.2.2, r.2), b || decide (z.Spoils r.1.2.1)) := by
  rw [flagged, boxed, Post.avg_map', Post.avg_map']
theorem ahead_moved {x : Move G} (q : Sims G (x.Reply × Stand G)) (n l) (Φ : (x.Reply × Stand G × Notes G) × List KeyState → ℝ≥0∞) :
    avg (onBox G g ((fun r => (r.1.1, r.1.2, r.2)) <$> q.run n) l) Φ = avg (onBox G g (q n) l) fun r => Φ ((r.1.1.1, r.1.1.2, r.1.2), r.2) := by
  rw [@onBox_map ⟨fun _ => False⟩, Post.avg_map', StateT.run]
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
      obtain ⟨β, p, f, e, same⟩ := ahead_move_falls (Sim.hooksAt (z.fallen ∪ C)) (Sim.lateMode z.fallen (z.fallen ∪ C))
        (Sim.lateRounds z.fallen (z.fallen ∪ C)) x z
      refine (ahead_moved _ n l _).trans_le ?_
      rw [e, ahead_sims_map, Post.avg_map']
      simp only [same, if_pos h, avg_const, le_refl]
    | fall i =>
      refine (avg_pure ..).trans_le ?_
      by_cases m : z.May i
      · simp [m, Stand.without, h]
      · simp [m, h]
theorem LateUnread.without {z : Stand G} {γ n ν κ} (h : LateUnread γ z.w z.s n ν κ) (j : Party G) :
    LateUnread γ (z.without j).w (z.without j).s n ν κ := by
  refine (h.alike ⟨rfl, rfl⟩ ⟨h.spare.fall j, rfl⟩).goes (fun i x hx => ?_) rfl rfl
    fun x hx => ⟨_, List.mem_map_of_mem hx, rfl, rfl, List.suffix_rfl, id⟩
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans hx)
  have f := h.fair i a ha
  by_cases e : a.party = j
  · exact ⟨f.1, f.2, f.3, by simp [e], by simp [e]⟩
  · exact ⟨f.1, f.2, f.3, by simpa [e] using f.4, by simpa [e] using f.5⟩
theorem ahead_from {pay : Win → SimStand G × Bool → ℝ≥0∞} (off : ∀ o s, s.1.1.falls.toFinset ≠ C → pay o s = 0)
    (blind : ∀ o z n n' l b, pay o ((z, n, l), b) = pay o ((z, n', l), b)) (A : Prog (Act G) Act.Reply Win) :
    ∀ z n l b ν κ, z.fallen ⊆ C → LateAfter C z.w z.s z.links n ν κ →
      Hop.val (flagged (boxed g (Sim.late C))) pay A ((z, n, l), b) ≤
      avg ν fun c => Hop.val (flagged (boxed g (Sim.answer C))) pay A
        ((z, n.recast c κ, l), b) := by
  induction A with
  | ret o => intro z n l b ν κ _ _; simp only [val_ret, blind o z _ n]; exact (avg_const ..).ge
  | draw q k ih => intro z n l b ν κ sub h; simp only [val_draw]; rw [avg_swap]; exact avg_le_avg fun y _ => ih y z n l b ν κ sub h
  | ask x k ih =>
    intro z n l b ν κ sub h
    simp only [val_ask, ahead_flagged]
    cases x with
    | move x =>
      have le := late_leads_move (g := g) z.fallen (z.fallen ∪ C) x z n l ν κ (by rwa [union_eq_right.2 sub])
      refine (ahead_moved (z.move _ (Sim.lateMode z.fallen (z.fallen ∪ C)) (Sim.lateRounds z.fallen (z.fallen ∪ C)) x) n l _).trans_le
        (Eq.trans_ge (congrArg _ (funext fun c =>
          ahead_moved (z.move _ (Sim.modeAt z.fallen (z.fallen ∪ C)) (Sim.roundsAt z.fallen (z.fallen ∪ C)) x) _ l _)) (le _ _ ?_))
      intro y n l ν κ h
      exact ih _ _ n l _ ν κ (by rwa [Stand.fallen, h.1]) (by simpa only [union_eq_right.2 sub] using h.2)
    | fall j =>
      refine (avg_pure ..).trans_le ?_
      by_cases m : z.May j
      · by_cases hj : j ∈ C
        · simp only [if_pos m]
          have sub' : (z.without j).fallen ⊆ C := fun i hi => by
            simp only [Stand.fallen, Stand.without, List.toFinset_append, mem_union, List.mem_toFinset, List.mem_singleton] at hi
            exact hi.elim (fun q => sub (List.mem_toFinset.2 q)) fun q => q ▸ hj
          refine (ih _ _ n l _ ν κ sub' (h.imp fun _ q => q.without j)).trans_eq (congrArg _ (funext fun c => Eq.symm ?_))
          simp only [Sim.answer, if_pos m, if_pos hj, map_pure]
          exact avg_pure ..
        · simp only [if_pos m]
          exact (ahead_dead C off _ _ j (by simp [Stand.without]) hj).trans_le zero_le
      · simp only [if_neg m]
        refine (ih _ _ n l _ ν κ sub h).trans_eq (congrArg _ (funext fun c => Eq.symm ?_))
        simp only [Sim.answer, if_neg m]
        exact avg_pure ..
theorem ahead : Ahead := by
  intro G g C A _ _
  have start : LateAfter C (Stand.init (G := G)).w Stand.init.s Stand.init.links { coins := [], moved := [] } (.pure ([], 0)) id := by
    refine ⟨∅, ⟨nofun, rfl, rfl, fun c hc => ?_, nofun, nofun, List.nodup_nil, nofun⟩, unspent_init⟩
    rw [(PMF.mem_support_pure_iff _ _).1 hc]; rfl
  unfold simOn
  refine (ahead_from C (fun o s e => ?_) (fun _ _ _ _ _ _ => ?_) A .init _ [] false _ id (empty_subset C) start).trans_eq (avg_pure ..)
  · exact if_neg fun z => e z.2
  · rfl
end MoulinHelped.Adaptive
