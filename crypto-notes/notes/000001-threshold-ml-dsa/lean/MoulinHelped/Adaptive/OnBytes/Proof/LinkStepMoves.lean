-- Counterpart under static corruption: `MoulinHelped.Proof.LinkStepMoves`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepReply
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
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
theorem secs_seeds (l : Link G) (c d) : Secs (fun _ => True) (l.discloseSeeds true c d) := by
  refine (secs_mapM (Q := fun _ _ => True) _ fun _ => ?_).map fun _ _ => trivial
  exact secs_safely _
theorem secs_keys (l : Link G) (x) : Secs (fun _ => True) (l.discloseKeys true x) := by
  refine (secs_mapM (Q := fun _ _ => True) _ fun _ => ?_).map fun _ _ => trivial
  exact secs_safely _
theorem serve_bind' {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R β) (f : β → Prog Q R γ) (t : σ) :
    (p >>= f).serve h t = p.serve h t >>= fun r => (f r.1).serve h r.2 := Law.serve_bind ..
variable (k : Kit G) (g : (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z)
theorem sec_le (x : Vault G) {P : β → Prop} {p : Low G β} (h : Secs P p) (z z' : Stand G) : ∀ (sh : HiddenStore G) {F F'},
    (∀ b sh₁, P b → F (b, z, sh₁, tabs) ≤ F' (b, z', sh₁)) →
    avg (fixed g (p.serve (filled k x) (z, sh, tabs))) F ≤ avg (fixed g (p.serve (lowI k) (z', sh))) F' := by
  induction p with
  | ret b => exact fun sh F F' hF => (avg_pure ..).trans_le ((hF b sh h).trans_eq (avg_pure (b, z', sh) F').symm)
  | draw q f ih =>
    exact fun sh F F' hF => (avgB ..).trans_le ((avg_le_avg fun b _ => ih b (h b) sh hF).trans_eq (avgB ..).symm)
  | ask y f ih =>
    rcases y with y | y
    · exact h.elim
    intro sh F F' hF
    refine (congrArg (avg · F) (fixed_bind ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · F') (fixed_bind ..)).symm)
    simp only [filled, lowI, fixed_map, avgB, avgM]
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
theorem show_eq (n : ℕ) {l l' : List Disclosure} (h : ∀ c, l.flatMap (·.points c) = l'.flatMap (·.points c)) (t : Stand G × HiddenStore G) :
    (safely (.disclose n l) : Low G Bytes).serve (lowI k) t = (safely (.disclose n l') : Low G Bytes).serve (lowI k) t := by
  have : (t.2.answer k (.disclose n l) : Sh (Bytes × HiddenStore G)) = t.2.answer k (.disclose n l') := by simp only [HiddenStore.answer, h]
  exact congrArg (fun q : Sh (Bytes × HiddenStore G) => Prog.bind ((fun r => (r.1, t.1, r.2)) <$> onCell q) fun r => .ret (r.1, r.2)) this
theorem keys_eq (l : Link G) {x x' : Party G → PairStreams × PairStreams} (h : KeysAlike l.task l.party x x') (t : Stand G × HiddenStore G) :
    (l.discloseKeys true x).serve (lowI k) t = (l.discloseKeys true x').serve (lowI k) t := by
  refine (serve_map ..).trans (Eq.trans (congrArg _ (serve_mapM _ (fun j hj t => ?_) t)) (serve_map ..).symm)
  refine show_eq k _ (fun c => ?_) t
  have one {a a' : PairStreams} (u : Same l.task l.party j a a') (i i' : Party G) :
      (l.told i i' a).flatMap (·.points c) = (l.told i i' a').flatMap (·.points c) := by
    unfold Link.told
    obtain ⟨u1, u2, u3⟩ := u.2 hj
    simp only [List.flatMap_assoc]
    refine congrArg (List.flatMap · uses) (funext fun v => ?_)
    cases v with
    | point b => rw [(u1 b).1]
    | deal b => rw [(u1 b).2]
    | rounding => rw [u2]
    | online => rw [u.1]
    | opening f => simp [Disclosure.points, Link.streamId, StreamId.input, u3 f]
  have u := h j (@partners_sub (Bad.of (G := G) ∅) _ _ _ _ hj)
  simp only [if_true, List.flatMap_append, one u.1, one u.2]
theorem seeds_eq (l : Link G) {d d' : ℕ → Pair} (h : ∀ c < l.seeds.length, d c = d' c) (t : Stand G × HiddenStore G) :
    (l.discloseSeeds true (List.range l.seeds.length) d).serve (lowI k) t = (l.discloseSeeds true (List.range l.seeds.length) d').serve (lowI k) t :=
  (serve_map ..).trans ((congrArg _ (serve_mapM _ (fun c hc t => by rw [h c (List.mem_range.1 hc)]) t)).trans (serve_map ..).symm)

section
variable [Bad]
theorem played_after (x : OnlineMove G) : played (.online x) (w, s) = (fun r => (r.1, w, r.2)) <$> State.answer realHooks x s :=
  Law.bind_assoc (State.answer realHooks x s) _ _
theorem bare_next {c r p} (h : ∀ a ∈ s.runs[c]?, Logged a s.tags (fun _ => True) r p) :
    replyLate c r p s = State.answer realHooks (.next c r p) s := by
  rcases ha : s.runs[c]? with _ | a
  · simp only [replyLate, State.answer, ha]
  · have e := take_eq (a' := a) (apart := fun _ => False) (p' := p) (p'' := p) rfl (h a ha) (fun _ _ _ => id) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp only [replyLate, State.answer, ha, e]
    cases a.heard r p <;> rfl
theorem WRel.begun (hG : G.Ok) (h : WRel names tabs w w') {j : Party G} {t : Task G} (ht : t.Ok) (hj : j ∉ G.corrupt) :
    WRel names tabs (w.begun Task.plan j t) (w'.begun Task.plan j t) := by
  refine ⟨h.tables, h.tags, h.passed, by simp [World.begun, h.len], fun e a a' ha ha' => ?_⟩
  by_cases c : e < w.runs.length
  · rw [World.begun, List.getElem?_append_left c] at ha; rw [World.begun, List.getElem?_append_left (h.len ▸ c)] at ha'
    exact h.runs e a a' ha ha'
  · rw [World.begun, List.getElem?_append_right (not_lt.1 c)] at ha
    rw [World.begun, List.getElem?_append_right (h.len ▸ not_lt.1 c)] at ha'
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? ha); obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? ha')
    refine ⟨rfl, ht, rfl, fun _ _ => rfl, fun κ hκ => ?_, fun I hI => (by cases hI), fun _ q => (q rfl).elim, fun _ => List.cons_ne_nil _ _, fun _ => hj⟩
    have r := reads_member (i := j) hG ht t.plan
    generalize t.plan.party t j = m at r hκ
    cases m <;> cases hκ
    exact r.2
theorem WRel.outward (h : WRel names tabs w w') :
    w.runs.map (fun a => (a.party, a.transcript)) = w'.runs.map fun a => (a.party, a.transcript) := by
  refine List.ext_getElem? fun n => ?_
  rw [List.getElem?_map, List.getElem?_map]
  rcases ha : w.runs[n]? with _ | a
  · rw [h.miss ha]
  · obtain ⟨a', ha', u⟩ := h.get ha; rw [ha', Option.map_some, Option.map_some, u.seat, u.dg]
abbrev Begins (w : World G) (s : State G) (j : Party G) (t : Task G) : Prop :=
  t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ (s.share t j).isSome = true
theorem begin_eq (j : Party G) (t : Task G) : (Adaptive.begin (plainMode realHooks) j t w).run s =
    pure (if Begins w s j t then (.sent {}, w.begun Task.plan j t) else (.quiet, w), s) := by
  by_cases c : Begins w s j t
  · rw [if_pos c]
    refine (show _ = (if Begins w s j t then _ else _ : StateT (State G) X _).run s from rfl).trans ?_
    rw [if_pos c]
    simp only [World.settle, World.begun, Plan.party, PartySteps.bind_eq, exchange, PartySteps.bind, PartySteps.cont]
    rw [List.set_append_right _ _ (le_refl _), Nat.sub_self]
    simp [Run.send]
  · rw [if_neg c]
    refine (show _ = (if Begins w s j t then _ else _ : StateT (State G) X _).run s from rfl).trans ?_
    rw [if_neg c]; rfl
end
/-- A move after the commit point reads the fallen places and the state after the commit point alone. -/
def onl (F : Finset (Party G)) : (x : OnlineMove G) → State G → X (x.Reply × State G × List (Party G × Task G × ℕ))
  | .sign c ts msg, s => letI := Bad.of F; (fun r => (r.1.1, r.2, r.1.2)) <$> State.open realHooks c ts msg s
  | x, s => letI := Bad.of F; (fun r => (r.1, r.2, [])) <$> State.answer realHooks x s
theorem answer_online (x : OnlineMove G) (z : Stand G) (hs : ∀ c ts msg v, x ≠ .fastSign c ts msg v) (hn : ∀ c r v, x ≠ .fastNext c r v) : z.answer (.move (.online x)) =
    (fun r => (r.1, { z with s := r.2.1, opened := z.opened ++ r.2.2 })) <$> onl z.fallen x z.s := by
  letI := Bad.of z.fallen
  have one (x : OnlineMove G) : (fun r : x.Reply × GameState G => (r.1, ({ z with w := r.2.1, s := r.2.2 } : Stand G))) <$> played (.online x) (z.w, z.s) =
      (fun r => (r.1, { z with s := r.2.1, opened := z.opened ++ r.2.2 })) <$> (fun r => (r.1, r.2, [])) <$> State.answer realHooks x z.s := by
    rw [played_after]; simp only [Functor.map_map, List.append_nil]
  cases x with
  | sign c ts msg => show (fun r => (r.1.1, ({ z with s := r.2, opened := z.opened ++ r.1.2 } : Stand G))) <$> State.open realHooks c ts msg z.s = _; simp only [onl, Functor.map_map]
  | ora y => exact one _
  | next c r p => exact one _
  | look => exact one _
  | peek c r => exact one _
  | fastSign c ts msg v => exact absurd rfl (hs c ts msg v)
  | fastNext c r v => exact absurd rfl (hn c r v)
theorem mem_bad {F : Finset (Party G)} {p : Party G} : p ∈ @Setup.corrupt (Bad.of F) G ↔ p ∈ F := by
  simp only [Setup.corrupt, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨j, m, e⟩ => Fin.ext e ▸ m, fun m => ⟨p, m, rfl⟩⟩
theorem ok_at {F : Finset (Party G)} (fit : G.Fit) (h : G.Bears F) : @Setup.Ok (Bad.of F) G :=
  ⟨fit.1, fun ρ => ⟨(fit.2 ρ).1, by
    have : @Setup.corrupt (Bad.of F) G = F := Finset.ext fun _ => mem_bad
    rw [this]; exact h ρ, (fit.2 ρ).2.2⟩⟩
/-- The relation between the steps on bytes and those over ideal channels. -/
structure SRel (names : ℕ → Party G → Prop) (tabs : Tabs G) (z z' : Stand G) : Prop where
  eq : z' = { z with w := z'.w, links := z'.links }
  bears : G.Bears z.fallen
  w : @WRel (Bad.of z.fallen) G names tabs z.w z'.w
end MoulinHelped.Adaptive.OnBytes.Linking.Step
