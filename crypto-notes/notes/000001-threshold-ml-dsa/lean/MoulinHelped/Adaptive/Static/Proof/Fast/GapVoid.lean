-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapVoid`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapFactor
import MoulinHelped.Adaptive.Static.Proof.Fast.UpVoid
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open MoulinHelped.Adaptive.Brief (Caller Box)
variable {G : Setup} {g : Oracles} {s : State G} {c : ℕ} {a : OnlineRun G} {wide : Bool → X MoulinMajority.Vals} {pad : Pad G}

theorem holds_ends (h : s.runs[c]? = some a) (P : PostCommit G (Option ReadyBatch)) : s.Holds (s.ends g c a P).2 := by
  have h' : (s.called g a P).runs[c]? = some a := by rwa [called_runs]
  refine (holds_called (g := g) (a := a) P).trans ?_
  unfold State.ends
  cases P.head g with
  | send f k => exact holds_set h' rfl (fun _ => id) ⟨rfl, rfl, rfl, rfl⟩
  | done b =>
    refine holds_set h' (a' := a.ready b) (List.modify_eq_set_getElem? .. |>.trans (by rw [h']; rfl)) (fun _ => id) ⟨rfl, rfl, rfl, ?_⟩
    cases b
    exacts [rfl, keyHeld_update (x := .part) _ ⟨nofun, nofun, nofun⟩ _]
  | _ => exact .refl
theorem holds_settled (h : s.runs[c]? = some a) (P) : ∀ r ∈ (fixed g (State.settle (plainHooks wide pad) c P s)).support, s.Holds r.2 :=
  fun r hr => by rw [fixed_settle g wide P s h, PMF.mem_support_pure_iff] at hr; exact hr ▸ holds_ends h P
theorem holds_briefed (fits : Pad.Fits g pad) (h : s.runs[c]? = some a) (x P) :
    ∀ r ∈ (fixed g (State.fastSettle (plainHooks wide pad) c x P s)).support, s.Holds r.2 := fun r hr => by
  have b := briefly_of g wide fits h x P r hr
  have h' : (s.called g a P).runs[c]? = some a := by rwa [called_runs]
  refine (holds_called (g := g) (a := a) P).trans ?_
  unfold State.Briefly at b
  split at b
  · rename_i f k _
    obtain ⟨v, _, ⟨_, _, _, _, -, rfl⟩, rfl⟩ := b
    exact holds_set h' (a' := { a with log := (f, { sum := v }) :: a.log }) rfl (fun _ => id) ⟨rfl, rfl, rfl, rfl⟩
  · exact b ▸ .refl
theorem holds_entered {e : Entry G} : ∀ r ∈ (fixed g (State.enter (plainHooks wide pad) e s)).support, s.Holds r.2 := fun r hr => by
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  exact (State.Holds.of (s := s) (s' := s.add (e.run s u)) (fun _ => id) (List.subset_append_left ..)).trans
    (holds_settled (add_get ..) _ r hr)
theorem holds_answered (fits : Pad.Fits g pad) (x : OnlineMove G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide pad) x s)).support, s.Holds r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : s.Holds s') : ∀ r ∈ (fixed g (pure (y, s') : X _)).support, s.Holds r.2 :=
    fun r hr => by rw [Up.fixed_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  have opens {c a pool ts} (ha : s.runs[c]? = some a) {s' : State G} {b} (e : s'.runs = s.runs.set c (a.left pool ts) ++ [b])
      (r : s'.stored = s.stored) : s.Holds s' := (holds_set (s' := s.put c (a.left pool ts)) ha rfl (fun _ => id) ⟨rfl, rfl, rfl, rfl⟩).trans
    (.of (r ▸ fun _ => id) (e ▸ List.subset_append_left ..))
  cases x with
  | ora z => exact same .refl
  | look => exact same .refl
  | peek c r => rw [fixed_peek]; exact same .refl
  | next c r p =>
    rw [answer_next]; split
    · exact same .refl
    · rename_i a ha
      have put : s.Holds (s.put c (a.took r)) := holds_set ha rfl (fun _ => id) ⟨rfl, rfl, rfl, rfl⟩
      split
      exacts [same .refl, same put, fun y hy => put.trans (holds_settled (put_get ha _) _ y hy)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same .refl
    · rename_i a ha; split
      · split_ifs
        exacts [fun y hy => (opens (s' := s.waved ..) ha rfl rfl).trans (holds_settled (waved_get ..) _ y hy), same .refl]
      · exact same .refl
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same .refl
    · rename_i a ha; split
      · split_ifs
        exacts [fun y hy => (opens (s' := s.briefed ..) ha rfl rfl).trans (holds_briefed fits (briefed_get ..) _ _ y hy), same .refl]
      · exact same .refl
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha _
      exact fun y hy => (holds_set (s' := s.onward c a r) ha rfl (fun _ => id) ⟨rfl, rfl, rfl, rfl⟩).trans
        (holds_briefed fits (onward_get ha r) _ _ y hy)
    · exact same .refl

variable {z : Bool} {h : Brief.Host G} {b : Box G}
theorem lands_left (F : Flying G) : lawWith h (lands z (.inl F)) b = (h (.inr (F.call z)) b).map fun r => (F.heard r.1, r.2) := rfl
theorem lands_right (s : State G) : lawWith h (lands z (.inr s)) b = .pure ((.quiet, s), b) := rfl
theorem lands_mem {o : Flying G ⊕ State G} {r} (m : r ∈ (lawWith h (lands z o) b).support) :
    ∃ ρ, r.1 ∈ (landing g (fixedPad ρ) o).support := by
  cases o with
  | inl F =>
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lands_left F ▸ m)
    exact ⟨y.1, by rw [landing_fixedPad]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
  | inr s => exact ⟨none, (PMF.mem_support_pure_iff ..).2 (congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 m))⟩
theorem late_mem {y : OnlineMove G} {r} (m : r ∈ (lawWith h (late g z s y) b).support) :
    ∃ ρ, r.1 ∈ (fixed g (State.answer (plainHooks (fun _ => drawWideMask) (fixedPad ρ)) y s)).support := by
  cases y with
  | fastSign c ts msg x => exact (lands_mem m).imp fun ρ e => (brief_lands g _ _ s c ts msg x).symm ▸ e
  | fastNext c x y => exact (lands_mem m).imp fun ρ e => (onward_lands g _ _ s c x y).symm ▸ e
  | _ => obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨none, hy⟩
def Dead (y : St G × Box G) : Prop := y.1.2.2 = true ∨ y.1.2.1.Torn
theorem entersAt_holds {β : Type} {a κ I} {f : Response G → β} {y : St G} :
    ∀ r ∈ (entersAt g mute a κ I f y).support, y.2.1.Holds r.2.2.1 := fun r hr => by
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact holds_entered x hx
theorem passes_holds {β : Type} {aim : Aim G} {w a κ I} {f : Response G → β} {e : Bool} :
    ∀ r ∈ ((firstAt aim w a κ I (s, e)).bind (entersAt g mute a κ I f)).support, s.Holds r.2.2.1 := fun r hr => by
  obtain ⟨y, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
  have : y.2.1 = s := by
    unfold firstAt at h1
    split_ifs at h1
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1; rfl
    · rw [(PMF.mem_support_pure_iff ..).1 h1]
  exact this ▸ entersAt_holds r h2
theorem dead_stays (parts : Parts) (aim : Aim G) (x : Move G) (y : St G × Box G) (d : Dead y) :
    ∀ r ∈ (kernel g z aim h x y).support, Dead r.2 := by
  by_cases l : y.1.2.2 = true
  · exact fun r hr => .inl (kernel_stays parts aim x y l r hr)
  obtain ⟨⟨w, s, e⟩, b⟩ := y
  obtain rfl : e = false := Bool.eq_false_iff.2 l
  suffices ∀ r ∈ (kernel g z aim h x ((w, s, false), b)).support, s.Holds r.2.1.2.1 from
    fun r hr => .inr ((this r hr).torn (d.resolve_left l))
  intro r hr
  rw [kernel_eq, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  obtain ⟨r, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  clear hr
  have done {p : PMF (x.Reply × St G)} {b} (e : r ∈ (lawWith h (sample p : Caller G _) b).support)
      (l : ∀ r ∈ p.support, s.Holds r.2.2.1) : s.Holds r.1.2.2.1 := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 e; exact l y hy
  cases y with
  | said _ _ => exact (PMF.mem_support_pure_iff ..).1 m ▸ .refl
  | late y f =>
    simp only [rest, Bool.false_eq_true, if_false] at m
    rw [lawWith_map] at m
    obtain ⟨r, m1, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨ρ, m2⟩ := late_mem m1
    exact holds_answered (fits_fixedPad g ρ) y _ m2
  | pass w' a κ f =>
    simp only [rest, firstLaw_eq, enters_eq] at m
    rcases e : a.transcript.sid with _ | I <;> simp only [e, Option.elim] at m
    · exact (PMF.mem_support_pure_iff ..).1 m ▸ .refl
    split_ifs at m
    · exact done m entersAt_holds
    · exact done m passes_holds
    · obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact done m passes_holds
end MoulinHelped.Adaptive.Gap
