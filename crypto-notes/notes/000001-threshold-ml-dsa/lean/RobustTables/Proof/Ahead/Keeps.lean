import RobustTables.Proof.Ahead.Keeps.Front

/-! # Each move keeps the invariant -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
namespace Keeps
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {G : X.Grove} {W : X.Held} {V : Vault p} {x : X.Move} {key : Key}

theorem ends_row (F : X.Front) (j a mode) : Ends (fun r => r.1 = a) (row C' key F V j a mode) := by
  cases mode
  · exact ends_map fun _ => rfl
  · exact (Ends.all (form C' key F V a j)).bind fun _ _ => ends_map fun _ => rfl
  · exact (Ends.all (form C' key F V a j)).bind fun _ _ => ends_map fun _ => rfl
theorem ends_leave (mode j a m) : Ends (fun r => r.2.front = G.front ∧ r.2.leaf = G.leaf) (leave mode G j a m) :=
  ends_map fun _ => by cases mode <;> exact ⟨rfl, rfl⟩
theorem names_of_rows {l : List Name} {rows : List (Name × Sent × Dig)} (h : List.Forall₂ (fun a r => r.1 = a) l rows) : ∀ r ∈ rows, r.1 ∈ l := by
  induction h with
  | nil => nofun
  | cons e _ ih => intro r m; rcases List.mem_cons.1 m with rfl | m; exacts [e ▸ List.mem_cons_self, List.mem_cons_of_mem _ (ih r m)]
/-- A move that changes no more than statements and values that were set. -/
theorem quiet (h : Base C G.front W) {G' : X.Grove} (a : G'.front.names = G.front.names) (b : G'.front.points = G.front.points)
    (c : G'.front.chosen = G.front.chosen) (d : G'.front.stage = G.front.stage) (e : G'.front.live = G.front.live) (f : G'.front.spoiled = G.front.spoiled)
    (g : G'.front.formed = G.front.formed) (i : G'.leaf = G.leaf) (s : (∀ j a, x ≠ .commit j a ∧ x ≠ .audit j a) → G'.set = G.set) :
    Base C G'.front W ∧ Grows C x G W V G' W V :=
  ⟨base_same h a c d e f, grows (.same a b c d e f) g i s (Went.refl (key := (0, 0)) (take := none) ..)⟩
theorem note_keeps (h : Base C G.front W) {made} (m : made ⊆ W.desk.book.made) {W' : X.Held} {V' : Vault p} {take} (w : Went key take W.desk V W'.desk V') :
    Base C (G.front.note made x) W' ∧ Grows C x G W V { G with front := G.front.note made x } W' V' :=
  have n := noted h m x
  ⟨base_desk n.1.1 w.made fun _ u => .inl (w.committed ▸ u), grows n.1.2 n.2 rfl (fun _ => rfl) w⟩
end Keeps
open Keeps

attribute [local irreducible] step booked rear form feign row leave in
theorem keeps : Keeps := by
  rintro p X C C' Q ε τ h mode key x ⟨G, W, V, t⟩ fine b
  have same : Base C G.front W ∧ Grows C x G W V G W V := quiet b rfl rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
  have still : Went key none W.desk V W.desk V := .refl ..
  cases x with
  | ask | keys => rw [host]; refine ends_map fun _ => ?_; exact same
  | shown => rw [host]; exact same
  | lock j n =>
    rw [host]
    refine ends_ite (fun e => (ends_mapM fun a _ => ends_row G.front j a mode).bind fun rows u => ends_then fun r => ?_) fun _ => same
    obtain ⟨b', l⟩ := staged (x := .lock j n) (F' := { G.front.move j n .locked with
      formed := update G.front.formed j (rows.foldl (fun g x => update g x.1 (0, x.2.1)) (G.front.formed j)) }) b rfl rfl rfl (fun _ _ u => u) subset_rfl rfl
      b.apart nofun (fun _ => .inr ⟨rfl, e⟩) nofun nofun
    refine ⟨b', l.names, l.points, l.chosen, l.fresh, l.busy, l.live, l.spoiled, fun i a w => ?_, fun _ => rfl, subset_rfl, fun _ _ => rfl, subset_rfl,
      fun _ => rfl⟩
    by_cases c : i = j
    swap
    · exact ⟨congrFun (update_of_ne c ..) a, congrFun (update_of_ne c ..) a⟩
    subst c
    have off : ∀ r ∈ rows, r.1 ≠ a := by
      rintro r m rfl
      obtain rfl := ((mem_leaves fine.ok).1 (names_of_rows u r m)).1
      exact w.elim (fun w => w rfl) fun w => w e.2.1
    exact ⟨(congrFun (update_self i _ G.front.formed) a).trans (foldl_off (·.1) (fun x => (0, x.2.1)) rows _ off),
      (congrFun (update_self i _ G.leaf) a).trans (foldl_off (·.1) (·.2.2) rows _ off)⟩
  | hold j y =>
    rw [host]
    refine ends_ite (fun _ => Ends.map ((ends_rear h (ends_step C Q key C' _ W V) t).mono fun r w => ?_)) fun _ => same
    exact note_keeps (made := ∅) (x := .hold j y) b (Set.empty_subset _) w
  | commit j a =>
    rw [host]
    refine ends_ite (fun e => (ends_rear h (ends_lift (ends_booked C C' Q key _ W.desk V)) t).bind ?_) fun _ => same
    rintro ⟨⟨⟨y, B⟩, V'⟩, t'⟩ w
    have sent {G' : X.Grove} (u : G'.front = G.front ∧ G'.leaf = G.leaf) :
        Base C G'.front { W with desk := { W.desk with book := B, committed := insert (j, a) W.desk.committed } } ∧
        Grows C (.commit j a) G W V G' { W with desk := { W.desk with book := B, committed := insert (j, a) W.desk.committed } } V := by
      have l : Keeps.Later C (.commit j a) G.front G'.front := u.1 ▸ .same rfl rfl rfl rfl rfl rfl
      refine ⟨u.1 ▸ base_desk b w.made fun z m => (Set.mem_insert_iff.1 m).symm.imp_right fun c => by rw [c]; exact outside_of_hold b e.1, l.names, l.points, l.chosen, l.fresh, l.busy, l.live,
        l.spoiled, fun _ _ _ => by rw [u.1, u.2]; exact ⟨rfl, rfl⟩, fun c => ((c j a).1 rfl).elim, w.made, fun _ _ => rfl, Set.subset_insert ..,
        fun c => (c j a rfl).elim⟩
    refine ends_ite (fun _ => ends_ite (fun _ => ?_) fun _ => sent ⟨rfl, rfl⟩) fun _ => same
    cases mode
    · exact ends_then fun m => Ends.map ((ends_leave _ j a m).mono fun _ u => sent u)
    all_goals exact ends_then fun m => Ends.map ((ends_leave _ j a m).mono fun _ u => sent u)
  | audit j a =>
    rw [host]
    refine ends_ite (fun _ => ends_then fun k => ?_) fun _ => same
    have sent {G' : X.Grove} (u : G'.front = G.front ∧ G'.leaf = G.leaf) : Base C G'.front W ∧ Grows C (.audit j a) G W V G' W V :=
      quiet b (by rw [u.1]) (by rw [u.1]) (by rw [u.1]) (by rw [u.1]) (by rw [u.1]) (by rw [u.1]) (by rw [u.1]) u.2 fun c => ((c j a).2 rfl).elim
    cases mode <;> exact ends_then fun m => Ends.map ((ends_leave _ j a m).mono fun _ u => sent u)
  | sums j a s =>
    rw [host]
    refine ends_ite (fun _ => ends_then fun _ => ends_then fun _ => ?_) fun _ => same
    exact quiet b rfl rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
  | single j a =>
    rw [host]
    refine ends_ite (fun _ => ends_map fun _ => ?_) fun _ => same
    exact quiet b rfl rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
  | judge j c =>
    simp only [host]
    refine ends_ite (fun _ => ?_) fun _ => same
    cases c
    · refine ends_map fun _ => ?_; exact same
    · exact same
  | late y =>
    by_cases e : ∃ j z named, y = .call (.hold j z) named
    · obtain ⟨j, z, named, rfl⟩ := e
      rw [host]; exact same
    rw [host]
    · exact Ends.map ((ends_rear h (ends_step C Q key C' y W V) t).mono fun r w => note_keeps b (Set.empty_subset _) w)
    · exact fun j z named c => e ⟨j, z, named, c⟩
  | name y m n => rw [host]; exact note_keeps (x := .name y m n) b subset_rfl still
  | spoil n => rw [host]; exact note_keeps (x := .spoil n) b (Set.empty_subset _) still
  | ready j n => rw [host]; exact note_keeps (x := .ready j n) b (Set.empty_subset _) still
  | pass j n K => rw [host]; exact note_keeps (x := .pass j n K) b (Set.empty_subset _) still
  | dismiss j n => rw [host]; exact note_keeps (x := .dismiss j n) b (Set.empty_subset _) still

end RobustTables.Ahead
