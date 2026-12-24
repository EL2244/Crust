-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagMove`.
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPlan
import MoulinHelped.Adaptive.Static.Proof.Simulation.Moves
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
variable {G : Setup} (g : Oracles) (Γ : Gap G) (dr : List ((ℕ × ℕ) × Vals) → List ((ℕ × ℕ) × Vals)) (s : State G)
  {a : OnlineRun G} {c : ℕ} {wide : Bool → X Vals} {pad : Pad G}

def lift : State G := { Γ.state s with fast.drawn := dr s.fast.drawn }
theorem lift_id : lift Γ id s = Γ.state s := rfl
theorem lift_get (c : ℕ) : (lift Γ dr s).runs[c]? = s.runs[c]?.map Γ.run := List.getElem?_map ..
structure Blind (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) : Prop where
  store : ∀ key share, Ask.store key share ∈ p.asks g → share (Γ.run a).own.2 = share a.own.2 + vanishing key.committee a.party • Γ.recs key.keyNo
  fly : ∀ f k, p.head g = .send f k → f.body (Γ.run a).own.2 = f.body a.own.2
  done : ∀ b, p.head g = .done (some b) → Γ.post a.own.1 a.party = 0
theorem called_lift {β : Type} (p : PostCommit G β) (h : ∀ key share, Ask.store key share ∈ p.asks g →
    share (Γ.run a).own.2 = share a.own.2 + vanishing key.committee a.party • Γ.recs key.keyNo) :
    (lift Γ dr s).called g (Γ.run a) p = lift Γ dr (s.called g a p) := by
  unfold State.called
  generalize p.asks g = l at h
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    have e : (lift Γ dr s).did g (Γ.run a) x = lift Γ dr (s.did g a x) := by
      cases x with
      | store key share => simp only [State.did, h key share List.mem_cons_self]; rfl
      | _ => rfl
    rw [List.foldl_cons, List.foldl_cons, e]
    exact ih _ fun key share hx => h key share (List.mem_cons_of_mem _ hx)
theorem gap_zero (h : Γ.post a.own.1 a.party = 0) : Γ.run a = a := by rw [Gap.run, h, add_zero]
theorem ends_lift {p} (ha : s.runs[c]? = some a) (h : Blind g Γ a p) :
    (lift Γ dr s).ends g c (Γ.run a) p = ((s.ends g c a p).1, lift Γ dr (s.ends g c a p).2) := by
  unfold State.ends
  rw [called_lift g Γ dr s p h.store]
  rcases e : p.head g with b | _ | ⟨f, k⟩ | _
  · have r : (Γ.run a).ready b = Γ.run (a.ready b) ∧ (Γ.run a).deposit b = a.deposit b := by
      rcases b with _ | b
      · exact ⟨rfl, rfl⟩
      · have z := h.done b e
        rw [gap_zero Γ z, gap_zero Γ (a := a.ready (some b)) z]; exact ⟨rfl, rfl⟩
    refine Prod.ext r.2 ?_
    have : ((s.called g a p).runs.map Γ.run).modify c (·.ready b) = ((s.called g a p).runs.modify c (·.ready b)).map Γ.run := by
      refine List.ext_getElem? fun n => ?_
      simp only [List.getElem?_modify, List.getElem?_map, called_runs]
      by_cases hc : c = n
      · subst hc; rw [ha]; simp [r.1]
      · cases s.runs[n]? <;> simp [hc]
    exact congrArg (fun l => ({ lift Γ dr (s.called g a p) with runs := l } : State G)) this
  · rfl
  · simp only [State.sends, h.fly f k e, lift, Gap.state, List.map_set]; rfl
  · rfl
theorem blind_fail : Blind g Γ a .fail := ⟨nofun, nofun, nofun⟩
theorem put_lift (b : OnlineRun G) : (lift Γ dr s).put c (Γ.run b) = lift Γ dr (s.put c b) := by
  simp only [State.put, lift, Gap.state, List.map_set]
def nextOf (c : ℕ) (r : Broadcast G) (p : Private G) : Response G × State G := match s.runs[c]? with
  | none => (.quiet, s)
  | some a => match a.take s.tags (fun _ => False) r p with
    | none => (.quiet, s)
    | some (.inl x) => (x, s.put c (a.took r))
    | some (.inr P) => (s.put c (a.took r)).ends g c (a.took r) P
theorem fixed_next (c r p) : fixed g (State.answer (plainHooks wide pad) (.next c r p) s) = PMF.pure (nextOf g s c r p) := by
  rw [answer_next, nextOf]
  rcases h : s.runs[c]? with _ | a
  · rfl
  dsimp only
  rcases a.take s.tags (fun _ => False) r p with _ | x | P
  exacts [rfl, rfl, fixed_settle g wide P _ (put_get h _)]
theorem next_lift {r p} (h : ∀ a P, s.runs[c]? = some a → a.take s.tags (fun _ => False) r p = some (.inr P) → Blind g Γ (a.took r) P) :
    nextOf g (lift Γ dr s) c r p = ((nextOf g s c r p).1, lift Γ dr (nextOf g s c r p).2) := by
  unfold nextOf
  rw [lift_get]
  rcases e : s.runs[c]? with _ | a
  · rfl
  have t : (Γ.run a).take (lift Γ dr s).tags (fun _ => False) r p = a.take s.tags (fun _ => False) r p := rfl
  simp only [Option.map_some, t]
  rcases e' : a.take s.tags (fun _ => False) r p with _ | x | P
  · rfl
  · exact Prod.ext rfl (put_lift Γ dr s (a.took r))
  · exact (congrArg (fun s' => State.ends g s' c (Γ.run (a.took r)) P) (put_lift Γ dr s (a.took r))).trans
      (ends_lift g Γ dr _ (put_get e _) (h a P e e'))

theorem pure_eq {α β : Type} (f : α → β) (x : α) {y : β} (h : y = f x) : PMF.pure y = (PMF.pure x).map f := h ▸ (PMF.pure_map f x).symm
theorem held_lift {no : ℕ} (h : Γ.post no = 0) : (lift Γ dr s).sharesOf no = s.sharesOf no := funext fun j => by
  show ((s.runs.map Γ.run).find? _).elim _ _ = _
  rw [List.find?_map, State.sharesOf]
  show (Option.map Γ.run (s.runs.find? fun b => b.party = j ∧ b.own.1 = no)).elim _ _ = _
  generalize e : (s.runs.find? fun b => b.party = j ∧ b.own.1 = no) = y
  rcases y with _ | b
  · rfl
  · have := List.find?_some e
    simp only [decide_eq_true_eq] at this
    show b.own.2 + Γ.post b.own.1 b.party = _
    rw [this.2, h]; exact add_zero _
theorem brief_lift (L : Local g pad) (ha : s.runs[c]? = some a) (z : Γ.post a.own.1 = 0) (tag tag' : Bool) (x : Vals) (p : PostCommit G Unit)
    (st : ∀ key share, Ask.store key share ∉ p.asks g) :
    fixed g (State.fastSettle (hooksOf wide tag pad) c x p (lift Γ dr s)) =
      (fixed g (State.fastSettle (hooksOf wide tag' pad) c x p s)).map fun r => (r.1, lift Γ dr r.2) := by
  have za : Γ.run a = a := gap_zero Γ (congrFun z _)
  have cl : (lift Γ dr s).called g a p = lift Γ dr (s.called g a p) := by
    have := called_lift g Γ dr s (a := a) p fun key share h => absurd h (st key share)
    rwa [za] at this
  rw [fixed_brief g (fun _ => rfl) x p _ ((lift_get Γ dr s c).trans (by rw [ha, Option.map_some, za])), fixed_brief g (fun _ => rfl) x p s ha, cl]
  rcases p.head g with _ | _ | ⟨f, k⟩ | _
  iterate 2 exact pure_eq _ _ rfl
  swap
  · exact pure_eq _ _ rfl
  generalize s.called g a p = s₁
  have e := L.2 a f x s₁ (lift Γ dr s₁).runs (lift Γ dr s₁).stored (dr s₁.fast.drawn) (held_lift Γ dr s₁ z)
  dsimp only
  refine (congrArg (PMF.map _) e).trans ?_
  rw [PMF.map_comp, PMF.map_comp]
  refine Up.map_congr fun r hr => ?_
  obtain ⟨v, s₂⟩ := r
  obtain ⟨_, _, _, m, -, rfl⟩ := L.1 a f x s₁ _ hr
  simp only [comp, State.flew, lift, Gap.state, List.map_set, show Γ.run { a with log := (f, { sum := v }) :: a.log } = _ from
    gap_zero Γ (a := { a with log := (f, { sum := v }) :: a.log }) (congrFun z _)]
theorem locals : Locals := fun G g => by
  refine ⟨⟨fits_padded g, fun a f x s runs recs drawn => ?_⟩, fits_ideal g, fun a f x s runs recs drawn => ?_⟩ <;> intro φ h
  · unfold State.padded
    dsimp only
    rw [show (φ s).last a = s.last a from rfl]
    split_ifs
    · rw [fixed_bind, fixed_bind, PMF.map_bind]
      exact congrArg _ (funext fun v => pure_eq _ _ rfl)
    · exact pure_eq _ _ rfl
  · unfold State.ideal
    dsimp only
    have t : (φ s).secrets a = s.secrets a := by rw [State.secrets, h]; rfl
    have v (u x) : (φ s).macMask a u x = s.macMask a u x := by unfold State.macMask; rw [t]
    rw [show (φ s).last a = s.last a from rfl]
    by_cases c : f.holds (s.last a)
    · rw [if_pos c, if_pos c, fixed_bind, fixed_bind, PMF.map_bind]
      refine congrArg _ (funext fun u => pure_eq _ _ ?_)
      simp only [h, t, v]; rfl
    · rw [if_neg c, if_neg c]; exact pure_eq _ _ rfl
end MoulinHelped.Adaptive.Tags
