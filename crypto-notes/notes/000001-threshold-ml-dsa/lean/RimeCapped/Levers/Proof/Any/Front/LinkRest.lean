import RimeCapped.Levers.Proof.Any.Front.LinkTake
/-! # Any T of N: Commit and the small moves, in the middle game and at the front -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest)
variable {G : Sharing} {D : Draws G} {α β : Type} {key : Key G} {ν : Names G} {t : St G} {f : Front.State D} {c : Core.State G}
variable (a : Rho × Mat) (L : Tied key ν t f c) (T : Table D)
include L

theorem hash_sim (y : Bytes) : Sim a.2 key (answer D a key (.hash y) (t, T)) (Front.answer D a (.hash y)) (world T f c) (Moved key) :=
  fun F Φ hF => by
  simp only [answer, Front.answer, mean_map']
  rw [Mirrors.hash]; exact mean_mono _ fun r _ => hF _ _ _ (.inr ⟨rfl, ν, f, c, rfl, L⟩)
theorem ask_sim (z : Cell G) : Sim a.2 key (answer D a key (.ask z) (t, T)) (Front.answer D a (.ask z)) (world T f c) (Moved key) :=
  fun F Φ hF => by
  simp only [answer, Front.answer, mean_map']
  rw [Mirrors.look]; exact mean_mono _ fun r _ => hF _ _ _ (.inr ⟨rfl, ν, f, c, rfl, L⟩)
theorem deal_sim (rest : Vec 6 Fq) :
    Sim a.2 key (answer D a key (.deal rest) (t, T)) (Front.answer D a (.deal rest)) (world T f c) (Moved key) := fun F Φ hF => by
  simp only [answer, Front.answer, mean_pure', after_bind, after_modify, after_pure]
  rw [after_core]
  simp only [Core.answer, mean_lawWith_pure, world, L.key₂, L.key₁]
  rcases e : t.key with _ | v
  · refine hF _ _ _ (.inr ⟨rfl, ν, { f with key := some (image a.2 (nearest (key.piece G.C)) + rest) },
      { c with key := some (image a.2 (nearest (key.piece G.C)) + rest) }, rfl, ?_⟩)
    exact { L with key₁ := rfl, key₂ := rfl }
  · refine hF _ _ _ (.inr ⟨rfl, ν, f, c, ?_, L⟩)
    simp [world, L.key₁, e]
theorem name_sim (g : Dig) : Sim a.2 key (answer D a key (.name g) (t, T)) (Front.answer D a (.name g)) (world T f c) (Moved key) :=
  fun F Φ hF => by
  simp only [answer, Front.answer, mean_pure', after_modify, world, L.key₁, L.gid]
  split_ifs with q
  · exact hF _ _ _ (.inr ⟨rfl, ν, { f with gid := g }, c, by simp [world, L.key₁], { L with gid := rfl }⟩)
  · exact hF _ _ _ (.inr ⟨rfl, ν, f, c, by simp [world, L.key₁, L.gid], L⟩)
theorem expire_sim (s : t.Fine) (h : ℕ) :
    Sim a.2 key (answer D a key (.expire h) (t, T)) (Front.answer D a (.expire h)) (world T f c) (Moved key) := fun F Φ hF => by
  simp only [answer, Front.answer, mean_map', after_discard]
  refine take_sim L s.2 T h 0 _ _ (fun u g _ _ _ _ F Φ hF => ?_) _ _ fun v b s m => hF _ _ _ (m.imp_right fun m => ⟨rfl, m.2⟩)
  rw [mean_pure', after_fail]; exact hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)

/-- A new session. -/
theorem Tied.enter (hs : t.Shape) (i : Party G) (r : Dig × Dig × (Fin G.ρ.K → G.ρ.Index)) :
    Tied key ⟨update ν.st t.count 0, ν.ld⟩ (entered t i (some r)) { f with sessions := f.sessions ++
      [⟨i, 1, 1, r.1, r.2.1, r.2.2, 0, 0, none, 0, 0, 0, 0, 0, [], none, none, 0, fun _ => none, fun _ => none, fun _ => false⟩] } c := by
  have st (u) (hu : u ∈ t.sessions) : update ν.st t.count 0 u.run = ν.st u.run := update_of_ne (hs.lt u (St.mem_all hu)).ne _ _
  have old {u} (hu : u ∈ (entered t i (some r)).sessions) (p : 2 ≤ u.passed) : u ∈ t.sessions :=
    (List.mem_append.1 hu).resolve_right fun z => by cases List.mem_singleton.1 z; exact absurd p (by simp [Rec.new])
  have new {u} (hu : u ∈ t.sessions) : u ∈ (entered t i (some r)).sessions := List.mem_append_left _ hu
  refine { L with
    shadows := ?_, early := fun u hu p => ?_, attempts := fun u hu p j => ?_, room := fun u hu p => ?_, apart := fun u hu v hv p p' => ?_
    lead := fun vw hj => ?_, teams := fun vw J hJ j => ?_, owed := fun vw X hX j x hx Y hY => L.owed vw X hX j x hx Y fun v hv => hY v (new hv)
    listed := fun v hv p => L.listed v (old hv (by omega)) p, tags := ⟨L.tags.1, fun v hv p => L.tags.2 v (old hv (by omega)) p⟩ }
  · simp only [entered, Option.elim_some, List.map_append, L.shadows, List.map_singleton]
    congr 1
    · exact List.map_congr_left fun u hu => by simp only [shadow, st u hu]
    · simp [shadow, Rec.new]
  · rcases List.mem_append.1 hu with z | z
    · exact L.early u z p
    · cases List.mem_singleton.1 z; exact fun _ => rfl
  · simp only [Names.of, st u (old hu p)]; exact L.attempts u (old hu p) p j
  · simp only [st u (old hu p)]; exact L.room u (old hu p) p
  · simpa only [st u (old hu p), st v (old hv p')] using L.apart u (old hu p) v (old hv p') p p'
  · obtain ⟨v, m, p, a, b⟩ := L.lead vw hj
    exact ⟨v, new m, p, a, by simpa only [st v m] using b⟩
  · obtain ⟨num, aim, val, a1, a2, a3, a4⟩ := L.teams vw J hJ j
    exact ⟨num, aim, val, a1, fun v hv p q => by simpa only [st v (old hv p)] using a2 v (old hv p) p q,
      fun z => let ⟨v, m, b⟩ := a3 z; ⟨v, new m, b⟩, fun v hv p => a4 v (old hv (by omega)) p⟩
theorem commit_sim (s : t.Fine) (i : Party G) :
    Sim a.2 key (answer D a key (.commit i) (t, T)) (Front.answer D a (.commit i)) (world T f c) (Moved key) := fun F Φ hF => by
  simp only [answer, Front.answer, after_obind, after_oget, after_need, after_lift, after_samples, after_fresh, after_test, after_omodify,
    after_opure, Option.elim_some, Option.elim_none]
  rw [show (world T f c).1.gid = t.gid from L.gid]
  have no : F (none, t, T) ≤ Φ none (world T f c) := hF _ _ _ (.inr ⟨rfl, ν, f, c, rfl, L⟩)
  rcases hg : t.gid with _ | g
  · simpa only [Option.isSome_none, Bool.false_eq_true, false_and, if_false, mean_pure', Option.elim_none] using no
  by_cases hi : i ∉ G.C.1
  swap; · simpa only [hi, and_false, if_false, mean_pure', Option.elim_some] using no
  have lost : F (none, entered t i none, T) ≤ Φ none (world T f c) := hF _ _ _ (.inr ⟨rfl, ν, f, c, rfl, { L with }⟩)
  simp only [Option.isSome_some, hi, not_false_eq_true, and_self, if_true, commit, mean_map', mean_bind', mean_pure', Option.elim_some]
  refine mean_mono _ fun v _ => ?_
  rcases every v with _ | y
  · simp only [Option.isSome_none, Bool.false_eq_true, false_and, if_false, mean_const, Option.elim_none]; exact lost
  refine mean_mono _ fun out _ => mean_mono _ fun out' _ => ?_
  simp only [Option.isSome_some, true_and]
  split_ifs with q
  swap; · rw [mean_const]; exact lost
  exact mean_mono _ fun r _ => hF _ _ _ (.inr ⟨rfl, _, _, c, by simp [world, L.gid, hg], L.enter s.2.shape i r⟩)
end RimeCapped.Levers.Any.Middle
