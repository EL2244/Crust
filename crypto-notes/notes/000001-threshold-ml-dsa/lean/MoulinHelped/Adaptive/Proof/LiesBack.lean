import MoulinHelped.Adaptive.Proof.LiesBackMove
import MoulinHelped.Adaptive.Proof.WrapLazy
/-! # A miss that shows after a move showed before it, or the move made it -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart (Went Gone plays landed fourOf onwardOf)
variable {G : Setup} {g : Oracles} {z z' : Stand G}

theorem landed_form {w : World G} {c a k y} (h : y ∈ (landed g z w c a k).support) :
    y.2.falls = z.falls ∧ y.2.opened = z.opened ∧ (y.2.s = z.s ∨ ∃ e u, y.2.s = (Apart.enterOf g e z.s u).2) := by
  cases k with
  | ask x _ => exact x.elim
  | fail => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, rfl, .inl rfl⟩
  | send f k => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, rfl, .inl rfl⟩
  | done κ =>
    unfold landed at h
    dsimp only at h
    rcases hI : a.transcript.sid with _ | I <;> rw [hI] at h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, rfl, .inl rfl⟩
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact ⟨rfl, rfl, .inr ⟨_, u, rfl⟩⟩
theorem capped_of (falls : z.fallen ⊆ z'.fallen) (roles : Wrap.roles z.w <+: Wrap.roles z'.w) (opened : z.opened <+: z'.opened)
    (h : z'.Capped) : z.Capped := fun D hD => by
  have := h D (hD.trans falls)
  let _ := Bad.of D
  refine ⟨fun t => le_trans ?_ (this.1 t), le_trans ?_ this.2⟩
  · have c (w : World G) : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) =
        (Wrap.roles w).countP fun y => y.2.IsLeader y.1 ∧ y.2.cap.1 = t.cap.1 := by rw [List.countP_map]; rfl
    rw [c, c]; exact roles.sublist.countP_le
  · obtain ⟨l, e⟩ := opened
    rw [← e, List.filter_append, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
theorem went_roles (h : Went g z z') : Wrap.roles z.w <+: Wrap.roles z'.w := by
  rcases h.steps with ⟨j, -, rfl⟩ | s
  · simp only [Wrap.roles, Stand.without, List.map_map]
    exact List.prefix_rfl
  · exact @Wrap.roles_step G (Bad.of z.fallen) _ _ s.2

theorem plays_back (fit : G.Fit) (tidy : z.Tidy) (gone : Gone z.fallen z.s) {x : Act G} {y} (h : y ∈ (plays g z x).support) :
    z.opened <+: y.2.opened ∧ (@Nice G g (Bad.of z.fallen) z.s → @Told G g (Bad.of y.2.fallen) y.2.s →
      @Told G g (Bad.of z.fallen) z.s ∨ Struck g z.fallen x z.s) := by
  let _ := Bad.of z.fallen
  have one {β : Type} {y y' : β × Stand G} {E : Prop} (h : y ∈ (PMF.pure y').support) (e : y'.2.falls = z.falls) (o : z.opened <+: y'.2.opened)
      (k : Nice g z.s → Told g y'.2.s → Told g z.s) :
      z.opened <+: y.2.opened ∧ (Nice g z.s → @Told G g (Bad.of y.2.fallen) y.2.s → Told g z.s ∨ E) := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    refine ⟨o, fun N t => .inl (k N ?_)⟩
    rwa [Stand.fallen, e] at t
  have same := List.prefix_rfl (l := z.opened)
  match x with
  | .fall j =>
    by_cases m : z.May j
    · obtain rfl : y = (some (z.history j), z.without j) := ((PMF.mem_support_pure_iff ..).1 h).trans (if_pos m)
      exact ⟨same, fun N t => .inl (told_fall fit tidy.bears m N t)⟩
    · obtain rfl : y = (none, z) := ((PMF.mem_support_pure_iff ..).1 h).trans (if_neg m)
      exact ⟨same, fun _ => .inl⟩
  | .move (.start j t) => refine one h ?_ ?_ ?_ <;> split_ifs <;> first | rfl | exact same | exact fun _ => id
  | .move .look => exact one h rfl same fun _ => id
  | .move (.abort c) => refine one h ?_ ?_ ?_ <;> cases z.w.runs[c]? <;> first | rfl | exact same | exact fun _ => id
  | .move (.reply c r p) =>
    unfold plays at h
    dsimp only at h
    split at h
    · obtain ⟨w, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨e, o, k⟩ := landed_form h
      refine ⟨o ▸ same, fun N t => .inl ?_⟩
      rw [Stand.fallen, e] at t
      rcases k with k | ⟨e, u, k⟩ <;> rw [k] at t
      exacts [t, told_enter N e u t]
    · exact one h rfl same fun _ => id
    · exact one h rfl same fun _ => id
  | .move (.online (.ora _)) => exact one h rfl same fun _ => id
  | .move (.online .look) => exact one h rfl same fun _ => id
  | .move (.online (.next c r p)) => exact one h rfl same fun N => told_next N c r p
  | .move (.online (.sign c ts msg)) => exact one h rfl (List.prefix_append ..) fun N => told_sign N c ts msg
  | .move (.online (.peek ..)) => exact one h rfl same fun _ => id
  | .move (.online (.fastSign c ts msg v)) =>
    change y ∈ (fourOf g z c ts msg v).support at h
    unfold fourOf at h
    rcases ha : z.s.runs[c]? with _ | a <;> simp only [ha] at h
    · exact one h rfl same fun _ => id
    rcases hp : a.result with _ | _ | pool <;> simp only [hp] at h
    · exact one h rfl same fun _ => id
    · exact one h rfl same fun _ => id
    split_ifs at h with o
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact ⟨List.prefix_append .., fun N t => .inl (told_short N ha (by rw [corrupt_of]; exact gone.ready ha hp) hp o.1 o.2.2.1 hu t)⟩
    · exact one h rfl same fun _ => id
  | .move (.online (.fastNext c r v)) =>
    change y ∈ (onwardOf g z c r v).support at h
    unfold onwardOf at h
    split at h
    · rename_i a k ha hk
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      obtain ⟨b, hb, up⟩ := gone.2 _ (Apart.mem_of_lookup hk)
      cases hb.symm.trans ha
      exact ⟨same, fun N t => (told_onward N ha (by rwa [corrupt_of]) hk hu t).imp_right fun k => ⟨(c, r), rfl, k⟩⟩
    · exact one h rfl same fun _ => id

theorem backs : Backs := fun G g x z fit tidy gone r hr => by
  have w := Apart.realHost_went hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have k := plays_back fit tidy gone (Apart.plays_eq x z.1 ▸ hy)
  exact ⟨capped_of w.fallen (went_roles w) k.1, k.2⟩
end MoulinHelped.Adaptive.Liar
