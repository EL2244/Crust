import MoulinTables.Proof.Engine.Runs.Local

/-! # The simulator of the engine reads streams of seeds only under the program and the name of a run -/
noncomputable section
namespace MoulinTables.Opened.Sim
open Common Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinTables.Run.Local hiding flat nameOf Within
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {i : G.H} {n : ℕ} (X : G.Profile) (M : G.Program → G.Matching) (s : G.Sim)
/-- The table whose streams of seeds are those of the name `rid`, under all names. -/
def flat (t : G.Table) (rid : G.Dg) : G.Table := { t with src := fun _ => t.src rid, side := fun _ => t.side rid, blind := fun _ => t.blind rid }
/-- The program and the name of a run that goes on. -/
def nameOf : G.Mirror → Option (G.Program × G.Dg) | .joining L | .live L => some (L.req.prog, L.view.rid) | _ => none
/-- All runs that go on have names in `S`. -/
def Within (S : G.Program × G.Dg → Prop) (s : G.Sim) : Prop := ∀ i n rid, nameOf (s.runs i n) = some rid → S rid
variable {s} {k : Option (G.Program → G.Table)} {S : G.Program × G.Dg → Prop}
theorem Within.put (h : Within S s) {s' : G.Sim} {i n} {m : G.Mirror} (e : s'.runs = put s.runs i n m) (hm : ∀ rid, nameOf m = some rid → S rid) :
    Within S s' := fun j l rid hr => by
  rw [e, Setting.put] at hr
  by_cases a : j = i
  · subst a
    rw [update_self] at hr
    by_cases b : l = n
    · subst b; rw [update_self] at hr; exact hm _ hr
    · rw [update_of_ne b] at hr; exact h _ _ _ hr
  · rw [update_of_ne a] at hr; exact h _ _ _ hr

theorem sendsRound_onto {L : G.Copy} (T : G.Track)
    (e : flat ((onto k s).table L.req.prog) L.view.rid = flat (s.table L.req.prog) L.view.rid) :
    sendsRound (onto k s) i n L T = sendsRound s i n L T :=
  show sendsRound (onto (some fun _ => flat ((onto k s).table L.req.prog) L.view.rid) s) i n L T =
    sendsRound (onto (some fun _ => flat (s.table L.req.prog) L.view.rid) s) i n L T by rw [e]
theorem error_flat (T : G.Track) (P : G.Program) (t : G.Table) (v : G.View) (c n) : T.error P (flat t v.rid) v c n = T.error P t v c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Track.error, ih]
theorem generators_flat (T : G.Track) (M : G.Matching) (P : G.Program) (t : G.Table) (v : G.View) (sums c) :
    T.generators M P (flat t v.rid) v sums c = T.generators M P t v sums c := by
  funext x
  rcases x with _ | _ | x
  · cases c <;> rfl
  · exact error_flat ..
  · rfl
theorem sendsVerdict_onto (M : G.Matching) {L : G.Copy} (T : G.Track) (las)
    (e : flat ((onto k s).table L.req.prog) L.view.rid = flat (s.table L.req.prog) L.view.rid) :
    sendsVerdict X M (onto k s) i L T las = sendsVerdict X M s i L T las := by
  have one (k' : Option (G.Program → G.Table)) : sendsVerdict X M (onto k' s) i L T las =
      sendsVerdict X M (onto (some fun _ => flat ((onto k' s).table L.req.prog) L.view.rid) s) i L T las := by
    unfold sendsVerdict
    simp only [← generators_flat T M L.req.prog ((onto k' s).table L.req.prog)]
    rfl
  exact (one k).trans (e ▸ (one s.known).symm)
theorem sends_onto (M : G.Matching) {L : G.Copy} (T : G.Track)
    (e : flat ((onto k s).table L.req.prog) L.view.rid = flat (s.table L.req.prog) L.view.rid) :
    sends X M (onto k s) i n L T = (fun r => (r.1, onto k r.2)) <$> sends X M s i n L T := by
  unfold sends
  dsimp only
  split
  · split
    · rw [sendsRound_onto T e, map_bind]; rfl
    · rfl
  · simp only [map_bind, sendsVerdict_onto X M T _ e]; rfl
theorem fails_onto : fails (onto k s) i n = onto k <$> fails s i n := rfl
theorem sends_leaves (M : G.Matching) {L : G.Copy} (T : G.Track) (h : Within S s) (hL : S (L.req.prog, L.view.rid)) :
    Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (sends X M s i n L T) := by
  have live (L' : G.Copy) (e : (L'.req.prog, L'.view.rid) = (L.req.prog, L.view.rid)) (rid) (hr : nameOf (Mirror.live L') = some rid) : S rid := by
    cases hr; exact e ▸ hL
  unfold sends
  exact leaves_ite (leaves_ite (leaves_seq _ fun _ => ⟨rfl, h.put rfl (live _ rfl)⟩) ⟨rfl, h.put rfl (live _ rfl)⟩)
    (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, h.put rfl (live _ rfl)⟩)
theorem fails_leaves {β : Type} (b : β) (h : Within S s) :
    Leaves (fun r : β × G.Sim => r.2.known = s.known ∧ Within S r.2) ((b, ·) <$> fails s i n) := by
  rw [fails, Functor.map_map]
  exact leaves_map _ fun _ => ⟨rfl, h.put rfl nofun⟩

variable (h : Within S s) (hS : ∀ y, S y → flat ((onto k s).table y.1) y.2 = flat (s.table y.1) y.2)
include h hS
theorem join_onto (y) : simulator X M (.join i n y) (onto k s) = (fun r => (r.1, onto k r.2)) <$> simulator X M (.join i n y) s := by
  simp only [simulator, show (onto k s).runs = s.runs from rfl, show (onto k s).tracks = s.tracks from rfl]
  split
  · rename_i L hL
    have e := hS _ (h i n (L.req.prog, L.view.rid) (by rw [hL]; rfl))
    split
    · rw [show ((onto k s).table L.req.prog).join = (s.table L.req.prog).join from (congrArg Table.join e :), apply_ite (Functor.map _), map_bind]
      exact ite_congr rfl (fun _ => congrArg _ (funext fun _ => sends_onto X _ _ e)) fun _ => rfl
    · rfl
  · rfl
theorem reply_onto (y) : simulator X M (.reply i n y) (onto k s) = (fun r => (r.1, onto k r.2)) <$> simulator X M (.reply i n y) s := by
  simp only [simulator, show (onto k s).runs = s.runs from rfl, show (onto k s).tracks = s.tracks from rfl]
  split
  · rename_i L hL
    have e := hS _ (h i n (L.req.prog, L.view.rid) (by rw [hL]; rfl))
    split
    · rw [apply_ite (Functor.map _), map_bind]
      refine ite_congr rfl (fun _ => bind_leaves (advance_leaves X ..) fun a ha => ?_) fun _ => rfl
      obtain _ | v := a
      · rfl
      · have hv : v.rid = L.view.rid := ha v rfl
        have sp : spoils (M L.req.prog) L.req.prog ((onto k s).table L.req.prog) v.rid = spoils (M L.req.prog) L.req.prog (s.table L.req.prog) v.rid :=
          show spoils _ _ (flat ((onto k s).table L.req.prog) v.rid) v.rid = spoils _ _ (flat (s.table L.req.prog) v.rid) v.rid by rw [hv, e]
        have se (T) := sends_onto (i := i) (n := n) X (M L.req.prog) (L := { L with view := v }) T (k := k) (s := s) (by rw [hv]; exact e)
        dsimp only
        rw [apply_ite (Functor.map _), sp]
        simp only [map_bind, se]
    · rfl
  · rfl
theorem verdict_onto (y) : simulator X M (.verdict i n y) (onto k s) = (fun r => (r.1, onto k r.2)) <$> simulator X M (.verdict i n y) s := by
  have step (k' : Option (G.Program → G.Table)) (L : G.Copy) (hL : s.runs i n = .live L) : simulator X M (.verdict i n y) (onto k' s) =
      (fun r => (r.1, onto k' r.2)) <$> simulator X M (.verdict i n y) (onto (some fun _ => flat ((onto k' s).table L.req.prog) L.view.rid) s) := by
    simp only [simulator, show ∀ k, (onto k s).runs = s.runs from fun _ => rfl, show ∀ k, (onto k s).tracks = s.tracks from fun _ => rfl, hL]
    split
    · rw [map_bind]
      refine congrArg _ (funext fun las => ?_)
      rw [apply_ite (Functor.map _)]
      exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    · rfl
  by_cases hL : ∃ L, s.runs i n = .live L
  · obtain ⟨L, hL⟩ := hL
    have e := hS _ (h i n (L.req.prog, L.view.rid) (by rw [hL]; rfl))
    rw [step k L hL, e]
    conv_rhs => rw [show s = onto s.known s from rfl, step s.known L hL, Functor.map_map]
    rfl
  · simp only [simulator, show (onto k s).runs = s.runs from rfl]
    split
    · exact absurd ⟨_, ‹_›⟩ hL
    · rfl
omit hS
theorem join_leaves (y) : Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (simulator X M (.join i n y) s) := by
  simp only [simulator]
  split
  · rename_i L hL
    split
    · exact leaves_ite (leaves_seq _ fun _ => sends_leaves X _ _ h (h i n _ (by rw [hL]; rfl))) (fails_leaves _ h)
    · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩
theorem reply_leaves (y) : Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (simulator X M (.reply i n y) s) := by
  simp only [simulator]
  split
  · rename_i L hL
    split
    · refine leaves_ite (leaves_bind (advance_leaves X ..) fun a ha => ?_) (fails_leaves _ h)
      obtain _ | v := a
      · exact fails_leaves _ h
      · have hv : S (L.req.prog, v.rid) := (ha v rfl).symm ▸ h i n _ (by rw [hL]; rfl)
        exact leaves_ite (leaves_seq _ fun _ => sends_leaves X _ _ h hv) (leaves_seq _ fun _ => sends_leaves X _ _ h hv)
    · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩
theorem verdict_leaves (y) : Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (simulator X M (.verdict i n y) s) := by
  simp only [simulator]
  split
  · split
    · exact leaves_seq _ fun _ => leaves_ite (leaves_seq _ fun _ => ⟨rfl, h.put rfl nofun⟩) (fails_leaves _ h)
    · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩
theorem started_leaves (x rid) (hr : ∀ y, X.parse x = some y → S (y.prog, rid)) : Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (simulator X M (.started i n x rid) s) := by
  simp only [simulator]
  split
  · exact ⟨rfl, h⟩
  · exact leaves_seq _ fun _ => ⟨rfl, h.put rfl fun _ e => by cases e; exact hr _ ‹_›⟩
theorem aside_leaves (p y) : Leaves (fun r => r.2.known = s.known ∧ Within S r.2) (simulator X M (.aside i n p y) s) := by
  simp only [simulator]
  split
  · rename_i L hL
    exact leaves_ite ⟨rfl, h.put rfl fun _ e => by cases e; exact h i n _ (by rw [hL]; rfl)⟩ (fails_leaves _ h)
  · exact ⟨rfl, h⟩
omit h in
theorem aside_onto (p y) : simulator X M (.aside i n p y) (onto k s) = (fun r => (r.1, onto k r.2)) <$> simulator X M (.aside i n p y) s := by
  simp only [simulator, show (onto k s).runs = s.runs from rfl]
  split
  · rw [apply_ite (Functor.map _)]; exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · rfl
omit h in
theorem started_onto (x rid) (e : ∀ P, ((onto k s).table P).join = (s.table P).join) :
    simulator X M (.started i n x rid) (onto k s) = (fun r => (r.1, onto k r.2)) <$> simulator X M (.started i n x rid) s := by
  simp only [simulator, e]
  split
  · rfl
  · rw [map_bind]; rfl


end MoulinTables.Opened.Sim
