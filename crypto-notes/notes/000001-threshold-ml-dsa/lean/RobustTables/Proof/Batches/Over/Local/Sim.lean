import RobustTables.Proof.Batches.Over.Local.Base

/-! # The parts of the simulator of batches on two such states -/
noncomputable section
namespace RobustTables.Batch.Over.Near
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables.Run.Local (flat onto)
open RobustTools RobustTools.Extra
open MoulinTables.Run.Local
variable {G : Setting} [G.Chosen] {E : Extra G} (X : G.Profile) (M : G.Program → G.Matching) {as : Tags G} {k k' : Known G} {s s' : E.Sim} {i : G.H} {n : ℕ}
  {rid : G.Dg} {P : G.Program}

/-! ## Honest code on a spoiled batch -/
theorem speaks_leaves (L : G.Live) (t : G.Table) (j : G.H) : Leaves (fun o => o.2.view = L.view ∧ o.2.req = L.req) (speaks (E := E) X L t j) := by
  unfold speaks
  refine leaves_ite (leaves_map' (J := fun o => o.2.view = L.view ∧ o.2.req = L.req) ?_ fun _ h => h) ⟨rfl, rfl⟩
  unfold Live.send
  dsimp only
  exact leaves_ite (leaves_ite (leaves_seq _ fun _ => ⟨rfl, rfl⟩) (leaves_seq _ fun _ => ⟨rfl, rfl⟩)) ⟨rfl, rfl⟩
theorem speaks_flat (L : G.Live) {t t' : G.Table} (e : flat t' L.view.rid = flat t L.view.rid) (j : G.H) :
    speaks (E := E) X L t' j = speaks (E := E) X L t j :=
  show speaks (E := E) X L (flat t' L.view.rid) j = speaks (E := E) X L (flat t L.view.rid) j by rw [e]
theorem hears_par (L : G.Live) {t t' : G.Table} (e : flat t' L.view.rid = flat t L.view.rid) (j : G.H) (y : G.Str) :
    Par Any (fun a b => a = b ∧ a.2.view.rid = L.view.rid ∧ a.2.req = L.req ∧ ∀ v ∈ a.1, v.1.rid = L.view.rid)
      (hears (E := E) X L t j y) (hears (E := E) X L t' j y) := by
  unfold hears
  refine (Par.leaves (advance_rid X ..)).bind ?_
  rintro (_ | v) _ ⟨rfl, ha⟩
  · exact .pure ⟨rfl, rfl, rfl, nofun⟩
  · have hv : v.rid = L.view.rid := ha v rfl
    dsimp only
    rw [speaks_flat X { L with view := v } (t := t) (t' := t') (by rw [hv]; exact e)]
    refine (Par.leaves (speaks_leaves X _ t j)).map ?_
    rintro a _ ⟨rfl, h, h'⟩
    exact ⟨rfl, by rw [h]; exact hv, h', by rintro _ ⟨⟩; exact hv⟩

/-! ## What the two states share -/
namespace Sims
variable (H : Sims as k k' s s')
include H
theorem base_eq : s'.base = onto k' s.base := congrArg (·.base) H.same
theorem runs_eq : s'.runs = s.runs := congrArg (·.runs) H.same
theorem verdict_eq : s'.verdict = s.verdict := congrArg (·.verdict) H.same
theorem shown_eq : s'.shown = s.shown := congrArg (·.shown) H.same
theorem said_eq : s'.said = s.said := congrArg (·.said) H.same
theorem bare_eq : s'.bare = s.bare := by rw [Sim.bare, Sim.bare, show s'.marks = s.marks from congrArg (·.marks) H.same]
theorem track_eq (P rid) : s'.track P rid = s.track P rid := by rw [Sim.track, Sim.track, H.base_eq]; rfl
theorem world_cases (rid) : (s.world rid = none ∧ s'.world rid = none) ∨
    ∃ t t' w, s.world rid = some (t, w) ∧ s'.world rid = some (t', w) ∧ flat t' rid = flat t rid := by
  have := congrFun H.world rid
  unfold worlds at this
  rcases a : s.world rid with _ | ⟨t, w⟩ <;> rcases b : s'.world rid with _ | ⟨t', w'⟩ <;> rw [a, b] at this
  · exact .inl ⟨rfl, rfl⟩
  · cases this
  · cases this
  · obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj this)
    exact .inr ⟨t, t', w', rfl, rfl, e⟩
theorem world_none (rid) : s.world rid = none ↔ s'.world rid = none := by
  rcases H.world_cases rid with ⟨a, b⟩ | ⟨_, _, _, a, b, -⟩ <;> simp [a, b]
theorem tagged : Tagged as s.base := H.base
theorem meet (hM : Meet as k k') : Meet as s.base.known k' := H.known ▸ hM
theorem base_flat (hM : Meet as k k') (a : as i n = some (rid, P)) : flat (s'.base.table P) rid = flat (s.base.table P) rid := by
  rw [H.base_eq]; exact H.meet hM _ _ _ _ a
theorem table_flat (hM : Meet as k k') (a : as i n = some (rid, P)) : flat (s'.table P rid) rid = flat (s.table P rid) rid := by
  rcases H.world_cases rid with ⟨b, c⟩ | ⟨_, _, _, b, c, e⟩
  · simp only [Extra.Sim.table, b, c]; exact H.base_flat hM a
  · simp only [Extra.Sim.table, b, c]; exact e
theorem offset_eq {v : G.View} (e : flat (s'.base.table P) v.rid = flat (s.base.table P) v.rid) (T check) :
    s'.offset X T check P v = s.offset X T check P v := by
  have this (l) : T.world (s'.base.table P) v.rid 0 l = T.world (s.base.table P) v.rid 0 l :=
    show T.world (flat (s'.base.table P) v.rid) v.rid 0 l = T.world (flat (s.base.table P) v.rid) v.rid 0 l by rw [e]
  simp only [Sim.offset, this, H.bare_eq]
theorem joined_eq {v : G.View} (e : flat (s'.base.table P) v.rid = flat (s.base.table P) v.rid) : s'.joined X P v = s.joined X P v := by
  have a : (s'.base.table P).src v.rid = (s.base.table P).src v.rid := congrArg (·.src v.rid) e
  have b : (s'.base.table P).side = (s.base.table P).side := congrArg (·.side) e
  simp only [Sim.joined, a, b, H.bare_eq]
omit H in
theorem tested_eq {v : G.View} {t t' : G.Table} (e : flat t' v.rid = flat t v.rid) (car) : testedOn (E := E) P v (t', car) = testedOn (E := E) P v (t, car) :=
  show testedOn (E := E) P v (flat t' v.rid, car) = testedOn (E := E) P v (flat t v.rid, car) by rw [e]
theorem blinded_eq {v : G.View} {t t' : G.Table} (e : flat t' v.rid = flat t v.rid) (car β) : s'.blinded P v (t', car) β = s.blinded P v (t, car) β := by
  unfold Sim.blinded; rw [tested_eq e, H.bare_eq]
/-- A new state of the simulator of the engine, and a longer list of messages. -/
theorem rebase {β : Type} {a b : β × G.Sim} (o : Onto as k' s.base a b) (l) :
    Sims as k k' { s with base := a.2, said := l } { s' with base := b.2, said := l } := by
  obtain ⟨rfl, e, t⟩ := o
  refine ⟨e.trans H.known, ?_, H.world, t, H.live, H.verdict⟩
  rw [H.same]
theorem rebase' {β : Type} {a b : β × G.Sim} (o : Onto as k' s.base a b) : Sims as k k' { s with base := a.2 } { s' with base := b.2 } := by
  have := H.rebase o s.said
  rw [show ({ s' with base := b.2 } : E.Sim) = { s' with base := b.2, said := s.said } by rw [← H.said_eq]]
  exact this
theorem relive {L : G.Live} (a : as i n = some (L.view.rid, L.req.prog)) :
    Sims as k k' { s with runs := put s.runs i n (some L) } { s' with runs := put s'.runs i n (some L) } := by
  refine ⟨H.known, ?_, H.world, H.base, fun j m L' e => ?_, H.verdict⟩
  · rw [H.same]
  · dsimp only at e
    rw [put_at] at e
    split_ifs at e with c
    · cases e; rw [c.1, c.2]; exact a
    · exact H.live j m L' e
theorem judged (v : G.View) (ok : Prop) : Sims as k k' { s with verdict := update s.verdict v.rid (some (v, ok)) }
    { s' with verdict := update s'.verdict v.rid (some (v, ok)) } := by
  refine ⟨H.known, ?_, H.world, H.base, H.live, fun r w b e => ?_⟩
  · rw [H.same]
  · dsimp only at e
    rw [update_apply] at e
    split_ifs at e with c
    · cases e; exact c.symm
    · exact H.verdict r w b e
theorem unveiled (x) : Sims as k k' { s with shown := x } { s' with shown := x } := by
  refine ⟨H.known, ?_, H.world, H.base, H.live, H.verdict⟩
  rw [H.same]
end Sims

/-! ## The parts -/
variable (H : Sims as k k' s s') (hM : Meet as k k')
include H
theorem relays_par {a b : G.Sent × G.Sim} (o : Onto as k' s.base a b) :
    Par Any (fun x y => x.1 = y.1 ∧ Sims as k k' x.2 y.2 ∧ ∀ v ∈ x.1, ∃ P, as i n = some (v.1.rid, P)) (relays i n s a) (relays i n s' b) := by
  have r := H.rebase o s.said
  have r' (l) := H.rebase o l
  obtain ⟨rfl, -, t⟩ := o
  simp only [relays, show (onto k' a.2).runs = a.2.runs from rfl, H.said_eq]
  split
  · rename_i m c _ hc
    have tag : ∀ v ∈ some (c.view, some m), ∃ P, as i n = some (v.1.rid, P) := by rintro _ ⟨⟩; exact ⟨_, t i n c (by rw [hc]; rfl)⟩
    exact .ite .rfl (fun _ => (Par.refl _).seq fun _ => .pure ⟨rfl, r' _, tag⟩) fun _ => (Par.refl _).seq fun _ => .pure ⟨rfl, r' _, tag⟩
  · rename_i m c _ hc
    exact .pure ⟨rfl, r, by rintro _ ⟨⟩; exact ⟨_, t i n c (by rw [hc]; rfl)⟩⟩
  · exact .pure ⟨rfl, r, nofun⟩
include hM
theorem redraws_par {y : G.Request} (a : as i n = some (rid, y.prog)) (T : G.Track) :
    Par Any (Sims as k k') (redraws X M y rid T s) (redraws X M y rid T s') := by
  have e := H.base_flat hM a
  have mix (u : G.Table) : flat (u.mix (s'.base.table y.prog)) rid = flat (u.mix (s.base.table y.prog)) rid :=
    show flat (u.mix (flat (s'.base.table y.prog) rid)) rid = flat (u.mix (flat (s.base.table y.prog) rid)) rid by rw [e]
  have sp (T : G.Track) : spoils (M y.prog) y.prog (s'.base.table y.prog) rid T = spoils (M y.prog) y.prog (s.base.table y.prog) rid T :=
    show spoils _ _ (flat (s'.base.table y.prog) rid) rid T = spoils _ _ (flat (s.base.table y.prog) rid) rid T by rw [e]
  unfold redraws
  refine .ite (not_congr (H.world_none rid)) (fun _ => .pure H) fun _ => ?_
  dsimp only
  rw [sp]
  refine (Par.refl _).seq fun T' => ?_
  rcases T'.spoil with _ | W
  · exact .pure H
  dsimp only
  generalize W.1.car = car
  have src (u : G.Table) : (u.mix (s'.base.table y.prog)).src rid = (u.mix (s.base.table y.prog)).src rid := congrArg (·.src rid) (mix u)
  let priv (j : G.H) := if j ∈ y.prog.preparers \ G.corrupt then some (W.2 j) else none
  have cond : (fun u : G.Table => (u.mix (s'.base.table y.prog)).src rid = W.1.t ∧ (∀ j v z m x, (j, v, z, m) ∈ s'.said → v.rid = rid → priv j = some x →
        (rebuilt T car j ⟨y, v, 0, fun _ => none⟩ x).message (u.mix (s'.base.table y.prog)) j E.entry z = m) ∧
      ∀ v ok, s'.verdict rid = some (v, ok) → (ok ↔ ∀ c ∈ X.rings y.prog, testedOn (E := E) y.prog v (u.mix (s'.base.table y.prog), car) c = 0)) =
      fun u => (u.mix (s.base.table y.prog)).src rid = W.1.t ∧ (∀ j v z m x, (j, v, z, m) ∈ s.said → v.rid = rid → priv j = some x →
        (rebuilt T car j ⟨y, v, 0, fun _ => none⟩ x).message (u.mix (s.base.table y.prog)) j E.entry z = m) ∧
      ∀ v ok, s.verdict rid = some (v, ok) → (ok ↔ ∀ c ∈ X.rings y.prog, testedOn (E := E) y.prog v (u.mix (s.base.table y.prog), car) c = 0) := by
    funext u
    rw [H.said_eq, H.verdict_eq, src]
    refine propext (and_congr_right fun _ => and_congr (forall₅_congr fun j v z m x => imp_congr_right fun _ => imp_congr_right fun hv => ?_)
      (forall₂_congr fun v ok => imp_congr_right fun hv => ?_))
    · subst hv
      rw [show (rebuilt T car j ⟨y, v, 0, fun _ => none⟩ x).message (u.mix (s'.base.table y.prog)) j E.entry z =
        (rebuilt T car j ⟨y, v, 0, fun _ => none⟩ x).message (flat (u.mix (s'.base.table y.prog)) v.rid) j E.entry z from rfl, mix u]
      rfl
    · rw [Sims.tested_eq (t := u.mix (s.base.table y.prog)) (by rw [H.verdict _ _ _ hv]; exact mix u)]
  rw [cond]
  refine (Par.refl _).seq fun u => .pure ⟨H.known, ?_, funext fun r => ?_, H.base, fun j m L c => ?_, H.verdict⟩
  · rw [H.same]; rfl
  · have := congrFun H.world r
    simp only [worlds, update_apply] at this ⊢
    split_ifs with c
    · subst c; simp only [Option.map_some, mix]
    · exact this
  · dsimp only at c
    rcases d : s.runs j m with _ | L'
    · rw [d] at c
      obtain ⟨w, hw, c⟩ := Option.bind_eq_some_iff.1 (show (copied (s.base.runs j m)).bind _ = some L from c)
      by_cases q : w.view.rid = rid
      · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 ((if_pos q).symm.trans c)
        exact H.base j m w hw
      · cases (if_neg q).symm.trans c
    · rw [d] at c; cases c; exact H.live j m _ d

end RobustTables.Batch.Over.Near
