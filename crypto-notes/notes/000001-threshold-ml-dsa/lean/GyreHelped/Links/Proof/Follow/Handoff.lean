import GyreHelped.Links.Proof.Follow.HandoffAccept
import GyreHelped.Links.Proof.Follow.HandoffReceive
/-! # A sender hands off -/
noncomputable section
namespace GyreHelped.Links.Hand
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t s' t' : State p L}

theorem eval_mapM {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → Prog Z V β) (l : List α) :
    eval g (l.mapM f) = l.map fun a => eval g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; simp only [eval_bind, eval_pure, ih, List.map_cons]
/-- The public part of a request's groups, and a sender's point of a group. -/
abbrev pubsOf {n : ℕ} (outs : Fin n → Circuit.Out p.κ Fq) (gs : List ℕ) : List (Pub p) :=
  gs.map fun g => ((if h : g < n then some (outs ⟨g, h⟩) else none).map pubOf).getD fun _ => (true, 0)
abbrev pointOf {n : ℕ} (outs : Fin n → Circuit.Out p.κ Fq) (key : KeyOut p L X.sl) (S : Finset (Fin p.N)) (lv g : ℕ) :
    Layer.Share L p.N := match (if h : g < n then some (outs ⟨g, h⟩) else none) with
  | some o => (o.xi, o.x, Layer.packE o.e, Layer.packMask (fun i => (o.m i).value), fun i =>
      if i ∈ S then Layer.dot L (fun e => X.sl.elt (key.levels lv i e)) (L.pack (Layer.packE o.e, o.xi, o.x)) else 0)
  | none => 0
theorem ideal_handoff {I : Engine.State p L} {n x a ns outs key} {rq : Engine.Request p} (nm) (h1 : I.batches[n]? = some x)
    (h2 : x.party = .inl a) (h3 : x.nonces = some ns) (h4 : x.signAt X.E X.ω x.view = .pass outs)
    (h5 : helperKey X.E X.sl X.ω I a x.run = some key)
    (h6 : rq.Rules ∧ a ∈ rq.senders ∧ ∀ g ∈ rq.groups, g < x.task.val ∧ (n, g) ∉ I.spent) :
    X.ideal (.handoff n rq nm) I = (rq.groups.map fun g => Deal.handoffSent rq.signers (pointOf outs key rq.signers rq.level g) fun j =>
        if j ∈ rq.signers then (if j ∈ p.Cs then nm g j else
          X.g (.inr (.stream ⟨⟨x.run, x.task, ns⟩, rq, pubsOf outs rq.groups⟩ g a j))) else 0,
      { I with spent := I.spent ++ rq.groups.map (n, ·)
               said := (a, .label ⟨⟨x.run, x.task, ns⟩, rq, pubsOf outs rq.groups⟩) :: I.said }) := by
  rw [ideal_eq _ (by simp)]
  simp only [answer, Engine.answerWith, h1, h2, h3, h4, h5, if_pos h6, eval_bind, eval_pure, eval_mapM, eval_each]
  refine Prod.ext (List.map_congr_left fun g _ => congrArg _ (funext fun j => ?_)) rfl
  split_ifs <;> rfl
theorem hash_congr (O : Ops X) (hw : Wire X w) {y y' : Node p} (e : y' = y) : X.Sim (hash y) (hash y') w fun a b w' =>
    a = X.h y ∧ b = X.h y ∧ y ∈ w'.c.hashed ∧ Wire X w' ∧ Calm ∅ w w' := e ▸ O.hash w y hw
theorem counted_of {x : Proc p L p.κ} {c : Core p} (h : Engine.Counted (c.batchProc x)) : Engine.Counted x.core := by
  obtain ⟨a, b, c, d, e⟩ := h
  simp only [Core.batchProc, Proc.face, List.length_map] at a b c d e
  exact ⟨a, b, c, d, e⟩

theorem moves_handoff (O : Ops X) (F : Facts X) (n rq) : Moves X (.handoff n rq) := fun w s t h => by
  have same : X.Sim (pure (([], 0), s)) (pure (([], 0), t)) w fun (a b : (List (Layer.Share L p.N) × (Fin p.N → Key)) × State p L) w' =>
    a.1 = b.1 ∧ Rel X w' a.2 b.2 := .pure fun _ => ⟨rfl, h⟩
  simp only [answerWith, h.shadow.batches, List.getElem?_map, h.shadow.spent]
  rcases hx : s.batches[n]? with _ | x
  · exact same
  have mem := List.mem_of_getElem? hx
  simp only [Option.map_some, show x.face.core.party = x.core.party from rfl, show x.face.rid = x.rid from rfl,
    show x.face.core.run = x.core.run from rfl, show x.face.core.view = x.core.view from rfl]
  rcases hp : x.core.party with a | a
  swap; · exact same
  rcases hr : x.rid with _ | rid
  · exact same
  have shape := F.signShape x x.core.view
  obtain ⟨k1, k2⟩ := F.helperKey w s t a x.core.run h
  dsimp only
  split
  swap
  · next no =>
    split
    · next outs' kid' key' e1 e2 =>
      rw [e1] at shape
      obtain ⟨outs, e, -⟩ := Plan.map_eq_pass shape.symm
      rw [e2] at k1
      obtain ⟨k, e', -⟩ := Option.map_eq_some_iff.1 k1.symm
      exact (no outs k.1 k.2 e e').elim
    · exact same
  next outs kid key e1 e2 =>
  rw [e1] at shape
  obtain ⟨outs', e1', eo⟩ := Plan.map_eq_pass shape
  rw [e2] at k1
  obtain ⟨⟨kid', key'⟩, e2', ek⟩ := Option.map_eq_some_iff.1 k1
  obtain rfl : kid = kid' := (congrArg Prod.fst ek).symm
  simp only [e1', e2']
  refine Ctx.Sim.ite .rfl (fun c => ?_) fun _ => same
  have pubs : pubsOf outs' rq.groups = pubsOf outs rq.groups := List.map_congr_left fun g _ => by
    have (g : Fin x.core.task.val) : pubOf (outs' g) = pubOf (outs g) := by
      have e := congrFun eo g
      unfold pubOf
      rw [show (outs' g).d = (outs g).d from (congrArg Circuit.Out.d e).symm,
        show (outs' g).void = (outs g).void from (congrArg Circuit.Out.void e).symm]
    by_cases hg : g < x.core.task.val
    · rw [dif_pos hg, dif_pos (show g < x.face.core.task.val from hg)]; exact this _
    · rw [dif_neg hg, dif_neg (show ¬ g < x.face.core.task.val from hg)]
  refine (hash_congr O h.wire (congrArg (Node.label kid rid rq) pubs)).bind fun lab _ w1 ⟨a1, b1, hy, hw1, c1⟩ => ?_
  subst a1 b1
  have h1 := calm_none F h hw1 c1
  obtain ⟨hk, ga, up, V, kd⟩ := (F.helperKey w1 s t a x.core.run h1).2 _ e2
  obtain ⟨ns, gr, -, tr, -⟩ := (h1.batch x mem).joined rid hr
  let lb : Label p := ⟨⟨x.core.run, x.core.task, ns⟩, w1.c.request X.cap rq, pubsOf outs rq.groups⟩
  have hl : w1.c.label (X.h (.label kid rid rq (pubsOf outs rq.groups))) = some lb := get_label (by
    rw [hw1.current _ hy]
    simp only [Core.meaning, F.runOf w1 _ _ hw1 kd, Option.bind_some, gr, if_true, lb])
  refine (Ctx.Sim.mapM (T := ∅) (S := fun g v v' => ∀ j, ((j ∈ p.Cs → v' j = v j) ∧ (j ∉ p.Cs → v' j = 0)) ∧
      (j ∈ rq.signers → j ∉ p.Cs → v j = X.g (.inr (.stream lb g a j))) ∧ (j ∉ rq.signers → v j = 0))
      rq.groups hw1 fun g _ w' hw' k' => Ctx.Sim.each hw' fun j w'' hw'' k'' =>
        sim_mask O F hw'' (k''.le.label (k'.le.label hl)) rfl a j g true (me := .inl a) (peer := .inr j) rfl rfl
          (up_calm k'' (up_calm k' up)) (j ∈ rq.signers)).bind fun m m' w2 ⟨hm, hw2, c2⟩ => ?_
  have h2 := calm_none F h1 hw2 c2
  have l2 := c2.le.label hl
  refine (O.told w2 _ _ hw2 (by trivial) (by trivial)).bind fun u u' w3 ⟨e3, e3', e4, hw3⟩ => ?_
  let nm (g : ℕ) : Fin p.N → Layer.Share L p.N := m'.getD (rq.groups.idxOf g) 0
  have hd (own) : X.heard w2.c (.handoff n (X.h (.label kid rid rq (pubsOf outs rq.groups))) nm own) w2.I =
      X.ideal (.handoff n lb.req nm) w2.I := by
    simp only [Ctx.heard, hear, l2, Option.elim]
    exact heard_move w2.c _ _
  have bp : w2.c.batchProc x = { x.face.core with nonces := some ns } := by
    simp only [Core.batchProc, hr, Option.bind_some, c2.le.get _ _ gr]
  have ix : w2.I.batches[n]? = some { x.face.core with nonces := some ns } := by rw [h2.batches, List.getElem?_map, hx, ← bp]; rfl
  have cnt := counted_of (bp ▸ ((F.basic _ h2.reached).2.batch n _ ix).counted)
  have sg := (F.signAt x ns x.core.view tr (by rw [hp]; rfl) (by rw [hp]; exact ga) cnt le_rfl).symm.trans e1
  have id := ideal_handoff (X := X) (rq := lb.req) nm ix hp rfl sg (by rw [c2.I]; exact hk) (by rw [h2.spent]; exact c)
  have sp := F.step _ (.handoff n lb.req nm) h2.reached
  have co := F.coins _ (.handoff n lb.req nm) h2.reached h2.coins
  rw [hd, id] at e3' e4
  rw [id] at sp co
  subst e4
  have h3 : Rel X _ { s with spent := s.spent ++ rq.groups.map (n, ·) } { t with spent := s.spent ++ rq.groups.map (n, ·) } :=
    frame F h2 ⟨hw3, .refl _, sp.1, sp.2, co, rfl, rfl, rfl, rfl, by simp [St.at], by simp, { h.shadow with spent := rfl },
      by rw [← h2.spent]; rfl, h2.nonces, h2.issued, h.caps.2.2, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  have msgs : u = u' := by
    rw [e3, e3']
    refine List.map_congr_left fun g hg => congrArg _ (funext fun j => ?_)
    rcases getD_of_forall hm g with ⟨-, e⟩ | ⟨e, -⟩
    swap; · exact (e hg).elim
    obtain ⟨⟨b1, -⟩, b2, b3⟩ := e j
    by_cases hj : j ∈ rq.signers
    · rw [if_pos (show j ∈ lb.req.signers from hj)]
      split
      · exact (b1 ‹_›).symm
      · exact b2 hj ‹_›
    · rw [if_neg (show j ∉ lb.req.signers from hj)]; exact b3 hj
  refine (Ctx.Sim.each (T := {e | ∃ j, e = .tag x.core.run (party (.inl a)) (party (.inr j))
      (.label (X.h (.label kid rid rq (pubsOf outs rq.groups))))}) (S := fun _ v v' => v = v') hw3 fun j w' hw' k' =>
      Ctx.Sim.ite .rfl (fun _ => (O.tag w' _ _ _ _ hw' (by
        simp only [Core.runIn, label_get (k'.le.label l2), Option.map_some]; rfl)).mono fun _ _ _ k =>
          ⟨k.1, k.2.1, k.2.2.mono fun _ e => ⟨j, e⟩⟩) fun _ => .pure fun _ => ⟨rfl, hw', .refl ..⟩).bind
    fun τ τ' w4 ⟨eτ, hw4, c4⟩ => .pure fun _ => ⟨by rw [msgs, funext eτ], ?_⟩
  have := F.calm _ _ _ _ _ h3 hw4 c4 fun r' a' b z ⟨j, e⟩ => by
    cases e
    exact ⟨a, ga, rfl, lb, c4.le.label l2, by rw [c4.I]; exact List.mem_cons_self⟩
  simpa only [h.shadow.batches] using this
end GyreHelped.Links.Hand
