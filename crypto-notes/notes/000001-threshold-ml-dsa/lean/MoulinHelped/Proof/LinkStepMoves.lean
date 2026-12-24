import MoulinHelped.Proof.LinkStepReply
open Common.Hop
noncomputable section
namespace MoulinHelped.Linking.Step
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β γ ι : Type} {tabs : Tabs G} {names : ℕ → Party G → Prop} {w w' : World G} {s : State G}

def Secs (P : β → Prop) : Low G β → Prop
  | .ret b => P b
  | .draw _ f => ∀ b, Secs P (f b)
  | .ask (.inl _) _ => False
  | .ask (.inr _) f => ∀ y, Secs P (f y)
theorem Secs.bind {P : β → Prop} {P' : γ → Prop} {p : Low G β} {f : β → Low G γ} (h : Secs P p) (hf : ∀ b, P b → Secs P' (f b)) :
    Secs P' (p >>= f) := by
  show Secs P' (p.bind f)
  induction p with
  | ret b => exact hf b h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => rcases y with y | y; exacts [h.elim, fun r => ih r (h r)]
theorem Secs.map {P : β → Prop} {P' : γ → Prop} {p : Low G β} {f : β → γ} (h : Secs P p) (hf : ∀ b, P b → P' (f b)) :
    Secs P' (f <$> p) := h.bind hf
theorem Secs.seq {δ : Type} {P' : δ → Prop} {p : Low G β} {q : Low G γ} {f : β → γ → δ} (h : Secs (fun _ => True) p)
    (h' : Secs (fun _ => True) q) (hf : ∀ b c, P' (f b c)) : Secs P' (f <$> p <*> q) :=
  Secs.bind (P := fun u => ∃ b, u = f b) (h.map fun b _ => ⟨b, rfl⟩) fun _ ⟨b, e⟩ => h'.map fun c _ => e ▸ hf b c
theorem secs_safely (x : SecretCall G) : Secs (fun _ => True) (safely x) := fun _ => trivial
theorem secs_mapM {Q : ι → β → Prop} {f : ι → Low G β} (l : List ι) (h : ∀ x, Secs (Q x) (f x)) :
    Secs (List.Forall₂ Q l) (l.mapM f) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ u => ih.bind fun _ v => List.Forall₂.cons u v
theorem secs_arc (l : Link G) (o i j : Party G) : Secs (fun _ => True) (l.streamsFor o i j) := by
  refine (secs_mapM (Q := fun _ _ => True) _ fun u => Secs.seq ?_ ?_ fun _ _ => trivial).bind fun _ _ => trivial
  all_goals beta_reduce; split_ifs <;> first | exact secs_safely _ | trivial
theorem secs_repad (l : Link G) : Secs (fun _ => True) (l.repad true) := by
  have two (y j) : Secs (fun _ => True) (l.signed y j) := Secs.seq (secs_safely _) (secs_safely _) fun _ _ => trivial
  refine (secs_mapM (Q := fun _ _ => True) _ fun j => (two _ j).bind fun _ _ => Secs.map (P := fun _ => True) ?_ fun _ _ => trivial).map
    fun _ _ => trivial
  split_ifs; exacts [two _ j, trivial]
theorem secs_seeds (l : Link G) (c d) : Secs (fun _ => True) (l.discloseSeeds true c d) := by
  refine (secs_mapM (Q := fun _ _ => True) _ fun _ => ?_).map fun _ _ => trivial
  exact secs_safely _
theorem secs_keys (l : Link G) (x) : Secs (fun _ => True) (l.discloseKeys true x) := by
  refine (secs_mapM (Q := fun _ _ => True) _ fun _ => ?_).map fun _ _ => trivial
  exact secs_safely _
variable (k : Kit G) (g : (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z)
theorem sec_le (x : Vault G) {P : β → Prop} {p : Low G β} (h : Secs P p) (z z' : GameState G) : ∀ (sh : HiddenStore G) {F F'},
    (∀ b sh₁, P b → F (b, z, sh₁, tabs) ≤ F' (b, z', sh₁)) →
    avg (fixed g (p.serve (filledE k x) (z, sh, tabs))) F ≤ avg (fixed g (p.serve (lowI k) (z', sh))) F' := by
  induction p with
  | ret b => exact fun sh F F' hF => (avg_pure ..).trans_le ((hF b sh h).trans_eq (avg_pure (b, z', sh) F').symm)
  | draw q f ih =>
    exact fun sh F F' hF => (avgB ..).trans_le ((avg_le_avg fun b _ => ih b (h b) sh hF).trans_eq (avgB ..).symm)
  | ask y f ih =>
    rcases y with y | y
    · exact h.elim
    intro sh F F' hF
    refine (congrArg (avg · F) (fixed_bind ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · F') (fixed_bind ..)).symm)
    simp only [filledE, filled, lowI, fixed_map, avgB, avgM]
    exact avg_le_avg fun r _ => ih r.1 (h r.1) r.2 hF

theorem serve_mapM {σ Z : Type} {V : Z → Type} {h : (y : StepCall G ⊕ SecretCall G) → σ → Prog Z V (Beneath G y × σ)} {f f' : ι → Low G β}
    (l : List ι) (e : ∀ x ∈ l, ∀ t, (f x).serve h t = (f' x).serve h t) : ∀ t, (l.mapM f).serve h t = (l.mapM f').serve h t := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    intro t
    rw [List.mapM_cons, List.mapM_cons]
    refine (Law.serve_bind ..).trans (Eq.trans ?_ (Law.serve_bind ..).symm)
    rw [e x (by simp)]
    refine congrArg _ (funext fun r => (Law.serve_bind ..).trans (Eq.trans ?_ (Law.serve_bind ..).symm))
    rw [ih fun y hy => e y (by simp [hy])]
theorem show_eq (n : ℕ) {l l' : List Disclosure} (h : ∀ c, l.flatMap (·.points c) = l'.flatMap (·.points c)) (t : GameState G × HiddenStore G) :
    (safely (.disclose n l) : Low G Bytes).serve (lowI k) t = (safely (.disclose n l') : Low G Bytes).serve (lowI k) t := by
  have : (t.2.answer k (.disclose n l) : Sh (Bytes × HiddenStore G)) = t.2.answer k (.disclose n l') := by simp only [HiddenStore.answer, h]
  exact congrArg (fun q : Sh (Bytes × HiddenStore G) => Prog.bind ((fun r => (r.1, t.1, r.2)) <$> onCell q) fun r => .ret (r.1, r.2)) this
theorem keys_eq (l : Link G) {x x' : Party G → PairStreams × PairStreams} (h : KeysAlike l.task l.party x x') (t : GameState G × HiddenStore G) :
    (l.discloseKeys true x).serve (lowI k) t = (l.discloseKeys true x').serve (lowI k) t := by
  refine (serve_map ..).trans (Eq.trans (congrArg _ (serve_mapM _ (fun j hj t => ?_) t)) (serve_map ..).symm)
  refine show_eq k _ (fun c => ?_) t
  have one {a a' : PairStreams} (u : Same l.task l.party j a a') (i i' : Party G) : (uses.flatMap fun u =>
      [Disclosure.draws (l.streamId i i' u false) fun n => (a u n).1.val, .draws (l.streamId i i' u true) fun n => (a u n).2.val]).flatMap (·.points c) =
      (uses.flatMap fun u => [Disclosure.draws (l.streamId i i' u false) fun n => (a' u n).1.val,
        .draws (l.streamId i i' u true) fun n => (a' u n).2.val]).flatMap (·.points c) := by
    obtain ⟨u1, u2, u3⟩ := u.2 hj
    simp only [List.flatMap_assoc]
    refine congrArg (List.flatMap · uses) (funext fun v => ?_)
    cases v with
    | point b => rw [(u1 b).1]
    | deal b => rw [(u1 b).2]
    | rounding => rw [u2]
    | online => rw [u.1]
    | opening f => simp [Disclosure.points, Link.streamId, StreamId.input, u3 f]
  have u := h j (partners_sub hj)
  simp only [if_true, List.flatMap_append, one u.1, one u.2]
theorem seeds_eq (l : Link G) {d d' : ℕ → Pair} (h : ∀ c < l.seeds.length, d c = d' c) (t : GameState G × HiddenStore G) :
    (l.discloseSeeds true (List.range l.seeds.length) d).serve (lowI k) t = (l.discloseSeeds true (List.range l.seeds.length) d').serve (lowI k) t :=
  (serve_map ..).trans ((congrArg _ (serve_mapM _ (fun c hc t => by rw [h c (List.mem_range.1 hc)]) t)).trans (serve_map ..).symm)

theorem played_after (x : OnlineMove G) : played (.online x) (w, s) = (fun r => (r.1, w, r.2)) <$> State.answer realHooks x s :=
  Law.bind_assoc (State.answer realHooks x s) _ _
theorem bare_next {c r p} (h : ∀ a ∈ s.runs[c]?, Logged a s.tags (fun _ => True) r p) :
    (StepCall.next c r p).answer (w, s) = (fun r => (r.1, w, r.2)) <$> State.answer realHooks (.next c r p) s := by
  rcases ha : s.runs[c]? with _ | a
  · simp only [StepCall.answer, State.answer, ha]; rfl
  · have e := take_eq (a' := a) (apart := fun _ => False) (p' := p) (p'' := p) rfl (h a ha) (fun _ _ => id) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp only [StepCall.answer, State.answer, ha, e]
    cases a.heard r p <;> rfl
theorem WRel.begun (hG : G.Ok) (h : WRel names tabs w w') {j : Party G} {t : Task G} (ht : t.Ok) :
    WRel names tabs (w.begun Task.plan j t) (w'.begun Task.plan j t) := by
  refine ⟨h.tables, h.tags, h.passed, by simp [World.begun, h.len], fun e a a' ha ha' => ?_⟩
  by_cases c : e < w.runs.length
  · rw [World.begun, List.getElem?_append_left c] at ha; rw [World.begun, List.getElem?_append_left (h.len ▸ c)] at ha'
    exact h.runs e a a' ha ha'
  · rw [World.begun, List.getElem?_append_right (not_lt.1 c)] at ha
    rw [World.begun, List.getElem?_append_right (h.len ▸ not_lt.1 c)] at ha'
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? ha); obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? ha')
    refine ⟨rfl, ht, rfl, fun _ _ => rfl, fun κ hκ => ?_, fun I hI => (by cases hI), fun _ q => (q rfl).elim, fun _ => List.cons_ne_nil _ _⟩
    have r := reads_member (i := j) hG ht t.plan
    generalize t.plan.party t j = m at r hκ
    cases m <;> cases hκ
    exact r.2
theorem WRel.starts (h : WRel names tabs w w') (j : Party G) (t : Task G) (b : Bool) : w'.Starts j t b ↔ w.Starts j t b := by
  have e : w'.runs.map (fun a => (a.party, a.transcript)) = w.runs.map fun a => (a.party, a.transcript) := by
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_map, List.getElem?_map]
    rcases ha : w.runs[n]? with _ | a
    · rw [h.miss ha]
    · obtain ⟨a', ha', u⟩ := h.get ha; rw [ha', Option.map_some, Option.map_some, u.seat, u.dg]
  have := congrArg (List.countP fun y : Party G × Transcript G => y.2.task.IsLeader y.1 ∧ y.2.task.cap.1 = t.cap.1) e
  rw [List.countP_map, List.countP_map] at this
  unfold World.Starts
  rw [h.len]; exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    imp_congr_right fun _ => this ▸ Iff.rfl
end MoulinHelped.Linking.Step
