-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpVoid`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpTagDraw
open Moulin.Proof.Box MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
variable {G : Setup} {g : Oracles} {s s' s'' : State G} {c : ℕ} {a : OnlineRun G}

def State.Holds (s s' : State G) : Prop := s.stored ⊆ s'.stored ∧ ∀ b ∈ s.runs, ∃ b' ∈ s'.runs,
  b'.party = b.party ∧ b'.own.1 = b.own.1 ∧ b'.transcript.task = b.transcript.task ∧ keyWithMasks b'.own.2 = keyWithMasks b.own.2
theorem State.Holds.of (r : s.stored ⊆ s'.stored) (h : s.runs ⊆ s'.runs) : s.Holds s' := ⟨r, fun b hb => ⟨b, h hb, rfl, rfl, rfl, rfl⟩⟩
theorem State.Holds.refl : s.Holds s := .of (fun _ => id) fun _ => id
theorem State.Holds.trans (h : s.Holds s') (h' : s'.Holds s'') : s.Holds s'' := ⟨List.Subset.trans h.1 h'.1, fun b hb =>
  let ⟨b', h1, e1, e2, e3, e4⟩ := h.2 b hb; let ⟨b'', h2, f1, f2, f3, f4⟩ := h'.2 b' h1
  ⟨b'', h2, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4⟩⟩
theorem State.Holds.torn (h : s.Holds s') (t : s.Torn) : s'.Torn := by
  obtain ⟨of, t⟩ := t
  refine ⟨of, fun ⟨u, an, ag⟩ => t ⟨u, fun x hx e a ha n1 n2 mk => ?_, fun x hx e => ?_⟩⟩
  · obtain ⟨a', ha', e1, e2, e3, e4⟩ := h.2 a ha
    obtain ⟨c, c0, hc⟩ := an x (h.1 hx) e a' ha' (e2.trans n1) (e1.trans n2) (e3 ▸ mk)
    refine ⟨c, c0, fun b hb n mk' => ?_⟩
    obtain ⟨b', hb', f1, f2, f3, f4⟩ := h.2 b hb
    rw [← e4, ← f4, ← f1]; exact hc b' hb' (f2.trans n) (f3 ▸ mk')
  · obtain ⟨c, h0, hc⟩ := ag x (h.1 hx) e
    exact ⟨c, h0, fun j hj y hy => hc j hj y (h.1 hy)⟩
theorem holds_set (h : s.runs[c]? = some a) {a' : OnlineRun G} (e : s'.runs = s.runs.set c a') (r : s.stored ⊆ s'.stored)
    (k : a'.party = a.party ∧ a'.own.1 = a.own.1 ∧ a'.transcript.task = a.transcript.task ∧ keyWithMasks a'.own.2 = keyWithMasks a.own.2) : s.Holds s' := by
  refine ⟨r, fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  rw [e]
  by_cases e : c = n
  · subst e; obtain rfl := Option.some.inj (h.symm.trans hn)
    exact ⟨a', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1), k⟩
  · exact ⟨b, List.mem_of_getElem? ((List.getElem?_set_ne e).trans hn), rfl, rfl, rfl, rfl⟩
theorem holds_called {β : Type} (P : PostCommit G β) : s.Holds (s.called g a P) :=
  .of (foldl_did_recs g a _ s) (by rw [called_runs])
theorem keyHeld_update (o : OutputShares) {x : Output} (h : x ≠ .key ∧ x ≠ .tieMask ∧ x ≠ .macKeys) (v : Vals) : keyWithMasks (update o x v) = keyWithMasks o := by
  simp only [keyWithMasks, update_of_ne h.1.symm, update_of_ne h.2.1.symm, update_of_ne h.2.2.symm]
theorem holds_retagging (x : Step) : ∀ s' ∈ (fixed g (retagging a x s)).support, s.Holds s' ∧ s'.runs.length = s.runs.length := by
  intro s' h
  have same (h : s' ∈ (fixed g (pure s : X _)).support) : s.Holds s' ∧ s'.runs.length = s.runs.length := by
    rw [fixed_pure, PMF.mem_support_pure_iff] at h; exact h ▸ ⟨.refl, rfl⟩
  cases x
  case tag k of y z =>
    by_cases d : UpTag.Draws s a.own.1 k
    · rw [retagging, UpTag.fixed_retag d] at h
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      refine ⟨⟨fun _ => id, fun b hb => ⟨_, List.mem_map_of_mem hb, (UpTag.lifted_seat _).1, (UpTag.lifted_seat _).2.1,
        congrArg _ (UpTag.lifted_seat _).2.2.1, ?_⟩⟩, List.length_map _⟩
      unfold UpTag.lifted; split_ifs
      · simp only [keyWithMasks, Pi.add_apply, Pi.single_eq_of_ne (show Output.key ≠ .tagTest from nofun),
          Pi.single_eq_of_ne (show Output.tieMask ≠ .tagTest from nofun), Pi.single_eq_of_ne (show Output.macKeys ≠ .tagTest from nofun), Pi.zero_apply, add_zero]
      · rfl
    · exact same (by rwa [retagging, UpTag.retag_still d] at h)
  all_goals exact same h
theorem holds_settle (h : s.runs[c]? = some a) (P : PostCommit G (Option ReadyBatch)) :
    ∀ r ∈ (fixed g (State.settle midHooks c P s)).support, s.Holds r.2 := by
  intro r hr
  rw [UpTag.fixed_settle_tag P s h] at hr
  have h' : (s.called g a P).runs[c]? = some a := by rwa [called_runs]
  cases e : P.head g with
  | send f k =>
    rw [e] at hr
    obtain ⟨s₁, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨m, len⟩ := holds_retagging _ s₁ h1
    have lt : c < s₁.runs.length := len ▸ (List.getElem?_eq_some_iff.1 h').1
    refine (holds_called P).trans (m.trans ?_)
    rw [List.getElem?_eq_getElem lt]
    exact holds_set (List.getElem?_eq_getElem lt) rfl (fun _ => id) ⟨rfl, rfl, rfl, rfl⟩
  | done b =>
    rw [e, PMF.mem_support_pure_iff, State.ends, e] at hr
    subst hr
    refine (holds_called P).trans (holds_set h' (a' := a.ready b) (List.modify_eq_set_getElem? .. |>.trans (by rw [h']; rfl))
      (fun _ => id) ⟨rfl, rfl, rfl, ?_⟩)
    cases b
    exacts [rfl, keyHeld_update (x := .part) _ ⟨nofun, nofun, nofun⟩ _]
  | _ =>
    rw [e, PMF.mem_support_pure_iff, State.ends, e] at hr
    exact hr ▸ holds_called P
theorem holds_brief (h : s.runs[c]? = some a) (x : Vals) (P : PostCommit G Unit) :
    ∀ r ∈ (fixed g (State.fastSettle midHooks c x P s)).support, s.Holds r.2 := by
  intro r hr
  rw [fixed_brief g (fun _ => rfl) x P s h] at hr
  refine (holds_called (g := g) (a := a) P).trans ?_
  have h' : (s.called g a P).runs[c]? = some a := by rwa [called_runs]
  cases e : P.head g with
  | send f k =>
    rw [e] at hr
    obtain ⟨y, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨_, _, _, _, -, e'⟩ := fits_ideal g a f x _ y h1
    exact holds_set h' (a' := { a with log := (f, { sum := y.1 }) :: a.log }) (by rw [e']; rfl) (by rw [e']; exact fun _ => id) ⟨rfl, rfl, rfl, rfl⟩
  | _ => rw [e, PMF.mem_support_pure_iff] at hr; exact hr ▸ .refl
theorem holds_enter {e : Entry G} {r} (hr : r ∈ (fixed g (State.enter midHooks e s)).support) : s.Holds r.2 := by
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  exact (State.Holds.of (s := s) (s' := s.add (e.run s u)) (fun _ => id) (List.subset_append_left ..)).trans (holds_settle (add_get ..) _ r hr)
theorem holds_all (x : OnlineMove G) : ∀ r ∈ (fixed g (State.answer midHooks x s)).support, s.Holds r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : s.Holds s') : ∀ r ∈ (fixed g (pure (y, s') : X _)).support, s.Holds r.2 :=
    fun r hr => by rw [fixed_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  have opens {c a pool ts} (ha : s.runs[c]? = some a) {s' : State G} {b} (e : s'.runs = s.runs.set c (a.left pool ts) ++ [b])
      (r : s'.stored = s.stored) : s.Holds s' := (holds_set (s' := s.put c (a.left pool ts)) ha rfl (fun _ => id) ⟨rfl, rfl, rfl, rfl⟩).trans
    (.of (r ▸ fun _ => id) (e ▸ List.subset_append_left ..))
  cases x with
  | ora z => exact same .refl
  | look => exact same .refl
  | peek c r => rw [fixed_peek_of g (fun _ => rfl)]; exact same .refl
  | next c r p =>
    rw [answer_next]; split
    · exact same .refl
    · rename_i a ha
      have put : s.Holds (s.put c (a.took r)) := holds_set ha rfl (fun _ => id) ⟨rfl, rfl, rfl, rfl⟩
      split
      exacts [same .refl, same put, fun y hy => put.trans (holds_settle (put_get ha _) _ y hy)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same .refl
    · rename_i a ha; split
      · split_ifs
        exacts [fun y hy => (opens (s' := s.waved ..) ha rfl rfl).trans (holds_settle (waved_get ..) _ y hy), same .refl]
      · exact same .refl
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same .refl
    · rename_i a ha; split
      · split_ifs
        exacts [fun y hy => (opens (s' := s.briefed ..) ha rfl rfl).trans (holds_brief (briefed_get ..) _ _ y hy), same .refl]
      · exact same .refl
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha _
      exact fun y hy => (holds_set (s' := s.onward c a r) ha rfl (fun _ => id) ⟨rfl, rfl, rfl, rfl⟩).trans
        (holds_brief (onward_get ha r) _ _ y hy)
    · exact same .refl
theorem holds_answer {x : OnlineMove G} {r} (hr : r ∈ (fixed g (State.answer midHooks x s)).support) : s.Holds r.2 := holds_all x r hr

theorem link_mid_plain : (midMode (G := G) g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem mid_first_state (w : World G) (a κ) (z : State G × Bool) : ∀ r ∈ ((midMode g).firstCommit w a κ z).support,
    r.2 = if w.Sound Task.plan a.transcript then z else (z.1, true) := by
  intro r hr
  obtain ⟨⟨v, z₁⟩, h1, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨⟨u, z₂⟩, h2, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h2
  obtain rfl : r = (_, z₂) := (PMF.mem_support_pure_iff ..).1 hr
  obtain rfl : z₁ = z₂ := congrArg Prod.snd e
  change (v, z₁) ∈ ((if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (laterOn G g midHooks) _) z).support at h1
  by_cases sd : w.Sound Task.plan a.transcript
  · rw [if_neg fun c => c.2 sd] at h1
    rw [if_pos sd]
    split_ifs at h1
    · obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h1; exact (congrArg Prod.snd e).symm
    · exact congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h1)
  · rw [if_pos ⟨rfl, sd⟩] at h1
    rw [if_neg sd]
    exact congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h1)
def Void (z : World G × State G × Bool) : Prop := z.2.2 = true ∨ z.2.1.Torn
theorem void_enter {w : World G} {e : Entry G} {z : State G × Bool} (d : Void (w, z)) :
    ∀ r ∈ ((laterOn G g midHooks).enter e z).support, Void (w, r.2) := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact d.imp_right (holds_enter hy).torn
theorem void_stays (parts : Parts) (x : Move G) (z : World G × State G × Bool) (d : Void z) :
    ∀ r ∈ (step Task.plan (midMode g) x z).support, Void r.2 := by
  intro r hr
  obtain ⟨w, z⟩ := z
  replace hr := (PMF.mem_support_bind_iff ..).1 ((parts G).1 _ (midMode g) x w z link_mid_plain ▸ hr)
  obtain ⟨y, -, hr⟩ := hr
  cases y with
  | said r w' => exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
  | late y f =>
    obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨y', hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
    exact d.imp_right (holds_answer hy).torn
  | pass w' a κ f =>
    simp only [MoveOutcome.rest] at hr
    cases hI : a.transcript.sid with
    | none => rw [hI] at hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
    | some I =>
      rw [hI] at hr
      obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨r, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
      refine void_enter ?_ r h3
      split_ifs at h1
      · exact (PMF.mem_support_pure_iff ..).1 h1 ▸ d
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
        have := mid_first_state w' a κ z y hy
        split_ifs at this
        · exact this ▸ d
        · exact .inl (congrArg Prod.snd this)
end MoulinHelped.Adaptive
