import RobustTables.Proof.Batches.Over.Local.Sim

/-! # The simulator of batches on two such states -/
noncomputable section
namespace RobustTables.Batch.Over.Near
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables.Run.Local (flat onto)
open RobustTools RobustTools.Extra
open MoulinTables.Run.Local
variable {G : Setting} [G.Chosen] {E : Extra G} (X : G.Profile) (M : G.Program → G.Matching) {as : Tags G} {k k' : Known G} {s s' : E.Sim} {i : G.H} {n : ℕ}
  {u : Course G} (H : Sims as k k' s s') (hM : Meet as k k')

/-- What the honest sum is held to on a spoiled batch. -/
def spoiledGoal (P : G.Program) (v : G.View) (s : E.Sim) : E.commits.Goal := fun c => (s.world v.rid).map fun w =>
  let t := s.offset X w.2.2 true P v c
  (s.shown v.rid).elim (t, (Ideal.span (Set.range (testedOn (E := E) P v (w.1, w.2.1) c))).toAddSubgroup)
    fun β => (t + s.blinded P v (w.1, w.2.1) β c, ⊥)
include H hM
theorem spoiled_eq {P} {v : G.View} (a : as i n = some (v.rid, P)) : spoiledGoal X P v s' = spoiledGoal X P v s := by
  funext c
  rcases H.world_cases v.rid with ⟨b, b'⟩ | ⟨t, t', w, b, b', e⟩
  · simp only [spoiledGoal, b, b', Option.map_none]
  · simp only [spoiledGoal, b, b', Option.map_some, H.offset_eq X (H.base_flat hM a), H.shown_eq, Sims.tested_eq e, H.blinded_eq e]
variable (a : as i n = some (u.view.rid, u.req.prog))
include a
theorem closes_par : Par Any (fun x y => x.1 = y.1 ∧ Sims as k k' x.2 y.2) (closes X M i u s) (closes X M i u s') := by
  have e := H.base_flat hM a
  unfold closes
  dsimp only
  refine .ite (not_congr (H.world_none _)) (fun _ => .pure ⟨(spoiled_eq X H hM a).symm, H⟩) fun _ => ?_
  rw [H.track_eq]
  rcases s.track u.req.prog u.view.rid with _ | T
  · exact .pure ⟨rfl, H⟩
  have sound : T.Sound (M u.req.prog) u.req.prog (s'.base.table u.req.prog) u.view (s'.base.sums u.req.prog T u.view) =
      T.Sound (M u.req.prog) u.req.prog (s.base.table u.req.prog) u.view (s.base.sums u.req.prog T u.view) := by
    have one (k : Known G) : T.Sound (M u.req.prog) u.req.prog ((onto k s.base).table u.req.prog) u.view ((onto k s.base).sums u.req.prog T u.view) =
        let t := flat ((onto k s.base).table u.req.prog) u.view.rid
        T.Sound (M u.req.prog) u.req.prog t u.view ((onto (some fun _ => t) s.base).sums u.req.prog T u.view) := rfl
    rw [H.base_eq] at e ⊢
    exact (one k').trans (e ▸ (one s.base.known).symm)
  dsimp only [Option.elim]
  rw [sound, show s'.base.runs = s.base.runs by rw [H.base_eq]; rfl, show s'.base.told = s.base.told by rw [H.base_eq]; rfl]
  refine .ite .rfl (fun _ => .pure ⟨?_, H.judged ..⟩) fun _ => (redraws_par X M (H.judged ..) hM a T).map fun x y r => ⟨(spoiled_eq X r hM a).symm, r⟩
  exact funext fun c => congrArg (fun z : E.tallies.Entry => some (z c, ⊥)) ((H.judged ..).offset_eq X e T true).symm
theorem unveils_eq (m : E.Mem) : unveils X m u s' = unveils X m u s := by
  unfold unveils
  rw [H.shown_eq, H.verdict_eq]
  congr 2
  funext β
  refine propext (forall₂_congr fun v ok => ?_)
  by_cases hv : s.verdict u.view.rid = some (v, ok)
  · have r := H.verdict _ _ _ hv
    have o (T) := H.offset_eq X (H.base_flat hM (r.symm ▸ a)) T true
    rcases H.world_cases v.rid with ⟨b, b'⟩ | ⟨t, t', w, b, b', e⟩
    · simp only [b, b', reduceCtorEq, false_imp_iff, implies_true]
    · rw [b, b']
      constructor
      · rintro h _ y c ⟨⟩ d
        have := h _ y c rfl d
        rwa [o, H.blinded_eq e] at this
      · rintro h _ y c ⟨⟩ d
        have := h _ y c rfl d
        rwa [← o, ← H.blinded_eq e] at this
  · simp only [hv, false_imp_iff, implies_true]

variable {Q : Type} {R : Q → Type} {ok : Q → Prop} {up : (c : G.Both) → Prog Q R (Both.Ans G c)}
  (hup : ∀ c, (∀ j x y, c ≠ .inl (.start j x y)) → Par ok Eq (up c) (up c))
include hup
omit H hM a in
theorem adv_par {α β : Type} {Rel : α → β → Prop} {x : G.Acts α} {y : G.Acts β} (h : Par Any Rel x y) :
    Par ok Rel (x.via fun c => up (.inr c)) (y.via fun c => up (.inr c)) := h.via fun c _ => hup (.inr c) nofun
omit H hM a in
theorem hash_par {α β : Type} {Rel : α → β → Prop} {x : Prog G.Hash (Hash.Ans G) α} {y : Prog G.Hash (Hash.Ans G) β} (h : Par Any Rel x y) :
    Par ok Rel (x.via fun z => up (.inr (.hash z))) (y.via fun z => up (.inr (.hash z))) := h.via fun z _ => hup (.inr (.hash z)) nofun
theorem entry_par (m : E.Mem) (check : Bool) : Par ok (fun x y => x.1 = y.1 ∧ Sims as k k' x.2 y.2)
    ((Extra.simulator X M up).entry m i n check u s) ((Extra.simulator X M up).entry m i n check u s') := by
  simp only [Extra.simulator]
  rw [H.joined_eq X (H.base_flat hM a)]
  refine .ite .rfl (fun _ => (adv_par hup (closes_par X M H hM a)).bind ?_) fun _ => (Par.sample _).seq fun _ => .pure ⟨rfl, H⟩
  rintro ⟨x, t⟩ ⟨_, t'⟩ ⟨rfl, r⟩
  exact (Par.sample _).seq fun _ => .pure ⟨rfl, r⟩
theorem shows_par (m : E.Mem) : Par ok (fun x y => x.1 = y.1 ∧ Sims as k k' x.2 y.2)
    ((Extra.simulator X M up).shows m i n u s) ((Extra.simulator X M up).shows m i n u s') := by
  simp only [Extra.simulator]
  refine Par.bind (Rel := Sims as k k') ?_ fun t t' r => ?_
  · rw [H.track_eq]
    rcases s.track u.req.prog u.view.rid with _ | T
    exacts [.pure H, adv_par hup (redraws_par X M H hM a T)]
  rw [unveils_eq X r hM a]
  refine (Par.sample _).seq fun β => .pure ⟨?_, r.shown_eq ▸ r.unveiled _⟩
  dsimp only
  rw [r.runs_eq, r.bare_eq]
  rcases c : t.runs i n with _ | L
  · rfl
  have e := r.table_flat hM a
  have l : L.view.rid = u.view.rid := (Prod.mk.inj (Option.some.inj ((r.live _ _ _ c).symm.trans a))).1
  rw [← l] at e ⊢
  exact congrArg some (show opened L (flat _ L.view.rid) _ i = opened L (flat _ L.view.rid) _ i by rw [e])
omit hup in
theorem pads_eq (r g) : (Extra.simulator X M up).pads i r g u s' = (Extra.simulator X M up).pads i r g u s :=
  show padsOf (flat (s'.table u.req.prog u.view.rid) u.view.rid) i r g = padsOf (flat (s.table u.req.prog u.view.rid) u.view.rid) i r g by
    rw [H.table_flat hM a]
omit a
theorem go_par : Par ok (fun x y => x.1 = y.1 ∧ Sims as k k' x.2 y.2) ((Extra.simulator X M up).go i n s) ((Extra.simulator X M up).go i n s') := by
  simp only [Extra.simulator]
  rw [H.runs_eq, show s'.base.runs = s.base.runs by rw [H.base_eq]; rfl]
  split
  · rename_i L c
    have a := H.live _ _ _ c
    rw [speaks_flat X L (H.table_flat hM a)]
    refine (hash_par hup (Par.leaves (speaks_leaves X L _ i))).map ?_
    rintro o _ ⟨rfl, h, h'⟩
    exact ⟨rfl, H.runs_eq ▸ H.relive (by rw [h, h']; exact a)⟩
  · rename_i c _ hc
    have a := H.base i n c (by rw [hc]; rfl)
    have mac : macs s'.base i c = macs s.base i c := by
      rw [macs, macs, show (s'.base.table c.req.prog).join = (s.base.table c.req.prog).join from (congrArg Table.join (H.base_flat hM a) :), H.base_eq]; rfl
    rw [H.track_eq, mac, H.base_eq]
    refine .ite (or_congr (not_congr (H.world_none _)) .rfl) (fun _ => .pure ⟨rfl, H⟩) fun _ => (hup (.inl (.give i n fun _ => E.entry)) nofun).seq fun _ => ?_
    exact (adv_par hup ((join_par X M H.tagged (H.meet hM) _).bind fun _ _ o => relays_par H o)).map fun x y r => ⟨by rw [r.1], r.2.1⟩
  · exact .pure ⟨rfl, H⟩
theorem reply_par (e : G.Str) : Par ok (fun x y => x.1 = y.1 ∧ Sims as k k' x.2 y.2 ∧ ∀ v ∈ x.1, ∃ P, as i n = some (v.1.rid, P))
    ((Extra.simulator X M up).reply i n e s) ((Extra.simulator X M up).reply i n e s') := by
  simp only [Extra.simulator]
  rw [H.runs_eq, show s'.base.runs = s.base.runs by rw [H.base_eq]; rfl]
  split
  · rename_i L c
    have a := H.live _ _ _ c
    refine (hash_par hup (hears_par X L (H.table_flat hM a) i e)).map ?_
    rintro o _ ⟨rfl, h, h', h''⟩
    exact ⟨rfl, H.runs_eq ▸ H.relive (by rw [h, h']; exact a), fun v hv => ⟨_, by rw [h'' v hv]; exact a⟩⟩
  · rename_i c _ hc
    have a := H.base i n c (by rw [hc]; rfl)
    rw [H.base_eq]
    refine .ite (not_congr (H.world_none _)) (fun _ => .pure ⟨rfl, H, nofun⟩) fun _ => (hup (.inl (.give i n fun _ => E.entry)) nofun).seq fun _ => ?_
    exact adv_par hup ((takes_par X M H.tagged (H.meet hM) a _).bind fun _ _ o => relays_par H o)
  · exact .pure ⟨rfl, H, nofun⟩
theorem finish_par : Par ok (Sims as k k') ((Extra.simulator X M up).finish i n s) ((Extra.simulator X M up).finish i n s') := by
  simp only [Extra.simulator]
  rw [show s'.base.runs = s.base.runs by rw [H.base_eq]; rfl]
  split
  · rename_i c hc
    have e := H.base_flat hM (H.base i n c (by rw [hc]; rfl))
    have sum : Extra.sums s'.base i c = Extra.sums s.base i c := by
      have one (k : Known G) : Extra.sums (onto k s.base) i c =
          Extra.sums (onto (some fun _ => flat ((onto k s.base).table c.req.prog) c.view.rid) s.base) i c := rfl
      rw [H.base_eq] at e ⊢
      exact (one k').trans (e ▸ (one s.base.known).symm)
    rw [sum, H.verdict_eq]
    refine .ite (and_congr (H.world_none _) .rfl) (fun _ => ?_) fun _ => .pure H
    have := (adv_par hup (verdict_par (i := i) (n := n) X M H.tagged (H.meet hM) (Extra.sums s.base i c))).map
      (f := fun o => { s with base := o.2 }) (f' := fun o => { s' with base := o.2 }) fun _ _ o => H.rebase' o
    rwa [← H.base_eq, H.verdict_eq] at this
  · exact .pure H

end RobustTables.Batch.Over.Near
