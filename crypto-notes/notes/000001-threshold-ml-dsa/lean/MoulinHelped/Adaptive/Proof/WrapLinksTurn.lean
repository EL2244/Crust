import MoulinHelped.Adaptive.Proof.WrapLinksList
/-! # One step of four rounds, with streams for pads drawn early or late -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {s : State G} {l : Pads G} {c : ℕ} {a : OnlineRun G} {x : Vals} {p : PostCommit G Unit} {t : τ} {π π' : Table G} {j : Party G}

theorem called_marks {β : Type} (p : PostCommit G β) (s : State G) : (s.called g a p).fast = s.fast := by
  unfold State.called
  induction p.asks g generalizing s with
  | nil => rfl
  | cons y l ih => exact (ih _).trans (by cases y <;> rfl)
theorem used_congr {s' : State G} (e : s'.fast.marks = s.fast.marks) : Used C s' = Used C s := by
  funext d; simp only [Used, e]
theorem padAmong_in (hj : j ∈ C) (e : ∀ a b, a ∈ C ∨ b ∈ C → π' a b = π a b) (H : Finset (Party G)) : padAmong π' H j = padAmong π H j := by
  simp only [padAmong, e j _ (.inl hj), e _ j (.inr hj)]
/-- What a round gives on the streams π. -/
def Kit.spoken (K : Kit G τ) (C F : Finset (Party G)) (π : Table G) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (t : τ) :
    PMF ((Vals × State G) × τ) := if f.holds (s.last a) then K.padAt C F π a f x s t else PMF.pure ((0, s), t)
theorem spoken_congr {f} (e : ∀ u v, (a.party ∉ C ∧ f.holds (s.last a)) ∨ u ∈ C ∨ v ∈ C → π' u v = π u v) :
    K.spoken C F π' a f x s t = K.spoken C F π a f x s t := by
  unfold Kit.spoken
  split_ifs with h
  · by_cases ha : a.party ∈ C
    · simp only [Kit.padAt, if_pos ha, State.roundOn, padAmong_in ha fun u v k => e u v (.inr k)]
    · rw [show π' = π from funext₂ fun u v => e u v (.inl ⟨ha, h⟩)]
  · rfl
theorem used_formed {f y} (d) : Used C (s.formed a f y).2 d ↔ Used C s d ∨ a.party ∉ C ∧ d = a.transcript := by
  simp only [Used, State.formed, List.mem_cons, exists_eq_or_imp, eq_comm (a := d)]
  exact or_comm
theorem spoken_used {f r} (hr : r ∈ (K.spoken C F π a f x s t).support) (d) :
    Used C r.1.2 d ↔ Used C s d ∨ (a.party ∉ C ∧ f.holds (s.last a)) ∧ d = a.transcript := by
  unfold Kit.spoken at hr
  split_ifs at hr with h
  · simp only [h, and_true]
    unfold Kit.padAt at hr
    dsimp only at hr
    split_ifs at hr
    · cases (PMF.mem_support_pure_iff _ _).1 hr
      exact used_formed d
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact used_formed d
  · cases (PMF.mem_support_pure_iff _ _).1 hr
    simp only [h, and_false, false_and, or_false]
theorem turn_keys {late : Bool} (nd : (l.map (·.1)).Nodup) : ∀ r ∈ (K.turn g C late F c a x p s l t).support, (r.2.2.1.map (·.1)).Nodup := by
  intro r hr
  unfold Kit.turn at hr
  dsimp only at hr
  split at hr
  · obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨y₀, h₀, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    exact (again_mem hy).2 ▸ (linkLaw_mem h₀).2 nd
  · cases (PMF.mem_support_pure_iff _ _).1 hr
    exact nd
theorem turn_late (nd : (l.map (·.1)).Nodup) (W : Response G × State G × Pads G × τ → ℝ≥0∞) :
    avg (redrawn C (Used C s) l) (fun L => avg (K.turn g C false F c a x p s L t) W) =
      avg (K.turn g C true F c a x p s l t) fun r => avg (redrawn C (Used C r.2.1) r.2.2.1) fun L => W (r.1, r.2.1, L, r.2.2.2) := by
  have u : Used C (s.called g a p) = Used C s := used_congr (congrArg (·.marks) (called_marks p s))
  unfold Kit.turn
  dsimp only
  generalize s.called g a p = s' at u ⊢
  rw [← u]
  rcases p.head g with _ | _ | ⟨f, k⟩ | _
  case send =>
    let Q := a.party ∉ C ∧ f.holds (s'.last a)
    let Φ (π : Table G) (L : Pads G) := avg (K.spoken C F π a f x s' t) fun r => W ((r.1.2.flew c a f k r.1.1).1, (r.1.2.flew c a f k r.1.1).2, L, r.2)
    have key := link_late (C := C) (P := Used C s') (P' := fun J => Used C s' J ∨ Q ∧ J = a.transcript) (Q := Q) nd (fun _ => Iff.rfl) Φ fun π π' e => by
      funext L
      simp only [Φ]
      rw [spoken_congr fun u v h => e u v (h.imp_left fun h => .inr ⟨h, rfl⟩)]
    have e1 : again C (false = true ∧ a.party ∉ C ∧ f.holds (s'.last a) ∧ ¬ Used C s' a.transcript) a.transcript = PMF.pure :=
      funext fun y => if_neg fun h => nomatch h.1
    have e2 : (true = true ∧ a.party ∉ C ∧ f.holds (s'.last a) ∧ ¬ Used C s' a.transcript) = (Q ∧ ¬ Used C s' a.transcript) := by
      simp only [Q, true_and, and_assoc]
    dsimp only
    rw [e1, e2]
    simp only [PMF.bind_pure]
    refine Eq.trans (avg_congr_on fun L _ => (mean_seq ..).trans (avg_congr_on fun y _ => avg_map ..)) (key.trans ?_)
    refine Eq.trans (avg_congr_on fun y _ => ?_) (mean_seq ..).symm
    refine (mean_swap ..).trans (Eq.trans (avg_congr_on fun r hr => ?_) (avg_map ..).symm)
    rw [← funext fun d => propext (spoken_used hr d)]
    rfl
  all_goals simp only [avg_pure]
end MoulinHelped.Adaptive.Wrap
