import RobustTables.Proof.Batches.Over.Local.Par

/-! # The simulator of the engine on two tables that agree under the name of a run -/
noncomputable section
namespace RobustTables.Batch.Over.Near
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables.Run.Local (flat onto)
open RobustTools RobustTools.Extra
open MoulinTables.Run.Local
variable {G : Setting} [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) {as : Tags G} {k' : Known G} {s : G.Sim} {i : G.H} {n : ℕ}

/-- All runs that go on have their tags. -/
def Tagged (as : Tags G) (s : G.Sim) : Prop := ∀ i n c, copied (s.runs i n) = some c → as i n = some (c.view.rid, c.req.prog)
theorem put_at {β : Type} (f : G.H → ℕ → β) (i n b j m) : put f i n b j m = if j = i ∧ m = n then b else f j m := by
  by_cases e : j = i
  · subst e; simp [Setting.put, update_apply]
  · simp [Setting.put, e]
theorem Tagged.put (h : Tagged as s) {s' : G.Sim} {m : G.Mirror} (e : s'.runs = put s.runs i n m)
    (hm : ∀ c, copied m = some c → as i n = some (c.view.rid, c.req.prog)) : Tagged as s' := fun j l c hc => by
  rw [e, put_at] at hc
  split_ifs at hc with a
  · rw [a.1, a.2]; exact hm c hc
  · exact h j l c hc
/-- The results on the two tables. -/
def Onto (as : Tags G) (k' : Known G) (s : G.Sim) {β : Type} (a b : β × G.Sim) : Prop :=
  b = (a.1, onto k' a.2) ∧ a.2.known = s.known ∧ Tagged as a.2

theorem sends_par (M : G.Matching) {L : G.Copy} (T : G.Track) (h : Tagged as s) (hL : as i n = some (L.view.rid, L.req.prog))
    (e : flat ((onto k' s).table L.req.prog) L.view.rid = flat (s.table L.req.prog) L.view.rid) :
    Par Any (Onto as k' s) (sends X M s i n L T) (sends X M (onto k' s) i n L T) := by
  rw [sends_onto X M T e]
  refine Par.image ?_ _
  have live (L' : G.Copy) (e : L'.view = L.view) (e' : L'.req = L.req) (c) (hc : copied (Mirror.live L') = some c) :
      as i n = some (c.view.rid, c.req.prog) := by cases hc; rw [e, e']; exact hL
  unfold sends
  exact leaves_ite (leaves_ite (leaves_seq _ fun _ => ⟨rfl, h.put rfl (live _ rfl rfl)⟩) ⟨rfl, h.put rfl (live _ rfl rfl)⟩)
    (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, h.put rfl (live _ rfl rfl)⟩)
theorem fails_par {β : Type} (b : β) (h : Tagged as s) : Par Any (Onto as k' s) ((b, ·) <$> fails s i n) ((b, ·) <$> fails (onto k' s) i n) := by
  rw [fails, fails, Functor.map_map, Functor.map_map]
  exact (Par.refl _).map fun _ _ _ => ⟨rfl, rfl, h.put rfl nofun⟩
theorem advance_rid {Q : Type} {R : Q → Type} (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    Leaves (fun a => ∀ v' ∈ a, v'.rid = v.rid) (advance ask X P j v sent e) := by
  have last {c : Prop} [Decidable c] (v' : G.View) (h : v'.rid = v.rid) : ∀ w ∈ (if c then none else some v' : Option G.View), w.rid = v.rid := by
    intro w hw; split at hw
    · cases hw
    · cases hw; exact h
  unfold advance
  dsimp only
  split
  · nofun
  · refine leaves_ite nofun (leaves_seq _ fun _ => ?_)
    refine leaves_ite (leaves_seq _ fun y => ?_) (leaves_ite (leaves_seq _ fun y => ?_) (leaves_seq _ fun y => ?_)) <;>
      exact leaves_ite (leaves_seq _ fun _ => last _ rfl) (leaves_seq _ fun _ => last _ rfl)

variable (h : Tagged as s) (hM : Meet as s.known k')
include h hM
theorem join_par (y) : Par Any (Onto as k' s) (Setting.simulator X M (.join i n y) s) (Setting.simulator X M (.join i n y) (onto k' s)) := by
  simp only [Setting.simulator, show (onto k' s).runs = s.runs from rfl, show (onto k' s).tracks = s.tracks from rfl]
  split
  · rename_i L hL
    have a := h i n L (by rw [hL]; rfl)
    have e : flat ((onto k' s).table L.req.prog) L.view.rid = flat (s.table L.req.prog) L.view.rid := hM _ _ _ _ a
    split
    · rw [show ((onto k' s).table L.req.prog).join = (s.table L.req.prog).join from (congrArg Table.join e :)]
      exact .ite .rfl (fun _ => (Par.refl _).seq fun _ => sends_par X _ _ h a e) fun _ => fails_par _ h
    · exact .pure ⟨rfl, rfl, h⟩
  · exact .pure ⟨rfl, rfl, h⟩
theorem takes_par {c : G.Copy} (a : as i n = some (c.view.rid, c.req.prog)) (y) :
    Par Any (Onto as k' s) (takes X M s i n c y) (takes X M (onto k' s) i n c y) := by
  have e : flat ((onto k' s).table c.req.prog) c.view.rid = flat (s.table c.req.prog) c.view.rid := hM _ _ _ _ a
  simp only [takes, show (onto k' s).tracks = s.tracks from rfl]
  split
  · refine .ite .rfl (fun _ => (Par.leaves (advance_rid X ..)).bind ?_) fun _ => .pure ⟨rfl, rfl, h⟩
    rintro (_ | v) _ ⟨rfl, ha⟩
    · exact .pure ⟨rfl, rfl, h⟩
    · have hv : v.rid = c.view.rid := ha v rfl
      have sp : spoils (M c.req.prog) c.req.prog ((onto k' s).table c.req.prog) v.rid = spoils (M c.req.prog) c.req.prog (s.table c.req.prog) v.rid :=
        show spoils _ _ (flat ((onto k' s).table c.req.prog) v.rid) v.rid = spoils _ _ (flat (s.table c.req.prog) v.rid) v.rid by rw [hv, e]
      have se (T) := sends_par (i := i) (n := n) X (M c.req.prog) (L := { c with view := v }) T (k' := k') h (by rw [a, ← hv]) (by rw [hv]; exact e)
      dsimp only
      rw [sp]
      exact .ite .rfl (fun _ => (Par.refl _).seq se) fun _ => (Par.refl _).seq se
  · exact .pure ⟨rfl, rfl, h⟩
theorem verdict_par (y) : Par Any (Onto as k' s) (Setting.simulator X M (.verdict i n y) s) (Setting.simulator X M (.verdict i n y) (onto k' s)) := by
  have step (k : Known G) (L : G.Copy) (hL : s.runs i n = .live L) : Setting.simulator X M (.verdict i n y) (onto k s) =
      (fun r => (r.1, onto k r.2)) <$> Setting.simulator X M (.verdict i n y) (onto (some fun _ => flat ((onto k s).table L.req.prog) L.view.rid) s) := by
    simp only [Setting.simulator, show ∀ k, (onto k s).runs = s.runs from fun _ => rfl, show ∀ k, (onto k s).tracks = s.tracks from fun _ => rfl, hL]
    split
    · rw [map_bind]
      refine congrArg _ (funext fun las => ?_)
      rw [apply_ite (Functor.map _)]
      exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    · rfl
  have eq : Setting.simulator X M (.verdict i n y) (onto k' s) = (fun r => (r.1, onto k' r.2)) <$> Setting.simulator X M (.verdict i n y) s := by
    by_cases hL : ∃ L, s.runs i n = .live L
    · obtain ⟨L, hL⟩ := hL
      have e : flat ((onto k' s).table L.req.prog) L.view.rid = flat (s.table L.req.prog) L.view.rid := hM _ _ _ _ (h i n L (by rw [hL]; rfl))
      rw [step k' L hL, e]
      conv_rhs => rw [show s = onto s.known s from rfl, step s.known L hL, Functor.map_map]
      rfl
    · simp only [Setting.simulator, show (onto k' s).runs = s.runs from rfl]
      split
      · exact absurd ⟨_, ‹_›⟩ hL
      · rfl
  rw [eq]
  refine Par.image ?_ _
  simp only [Setting.simulator]
  split
  · split
    · refine leaves_seq _ fun _ => leaves_ite (leaves_seq _ fun _ => ⟨rfl, h.put rfl nofun⟩) ?_
      rw [fails, Functor.map_map]
      exact leaves_map _ fun _ => ⟨rfl, h.put rfl nofun⟩
    · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩
omit hM in
theorem started_par {x rid y} (p : X.parse x = some y) (a : as i n = some (rid, y.prog))
    (e : flat ((onto k' s).table y.prog) rid = flat (s.table y.prog) rid) :
    Par Any (Onto as k' s) (Setting.simulator X M (.started i n x rid) s) (Setting.simulator X M (.started i n x rid) (onto k' s)) := by
  simp only [Setting.simulator, p, show ((onto k' s).table y.prog).join = (s.table y.prog).join from (congrArg Table.join e :)]
  exact (Par.refl _).seq fun _ => .pure ⟨rfl, rfl, h.put rfl fun c hc => by cases hc; exact a⟩

end RobustTables.Batch.Over.Near
