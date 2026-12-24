import MoulinHelped.Live.Proof.NoFinding.Lifetime
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α : Type} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s s₀ : FaithfulState G}

theorem lost_steady : Steady (strict G g) fun z => z.2.2 = true := fun _ _ hz r hr =>
  by_contra fun e => nomatch ((Glob.step_above hr).2 (Bool.eq_false_iff.2 e)).symm.trans hz
theorem reports_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : s.reports ⊆ (eval g (State.settle realHooks c p s)).2.reports := by
  induction p generalizing s with
  | done b => exact List.Subset.refl _
  | fail => exact List.Subset.refl _
  | send f k => rw [State.settle]; cases s.runs[c]? <;> exact List.Subset.refl _
  | ask x k ih =>
    rcases ha : s.runs[c]? with _ | a
    · rewrite [State.settle, ha]; exact List.Subset.refl _
    · rw [settle_ask ha]
      refine List.Subset.trans ?_ (ih _ _)
      cases x <;> first | exact List.Subset.refl _ | exact List.subset_cons_self _ _
theorem reports_brief (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) :
    ∀ u ∈ (fixed g (State.fastSettle realHooks c x p s)).support, s.reports ⊆ u.2.reports := by
  have same {s : State G} {u} (hu : u ∈ (fixed g (pure (Response.quiet, s) : X (Response G × State G))).support) : s.reports ⊆ u.2.reports := by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact List.Subset.refl _
  induction p generalizing s with
  | ask z k ih =>
    intro u hu
    rw [State.fastSettle] at hu
    rcases ha : s.runs[c]? with _ | a <;> rw [ha, Option.elim] at hu
    · exact same hu
    simp only [realHooks, id, fixed_bind, fixed_eval g (noDraw_serve' a z), eval_serve, PMF.pure_bind] at hu
    refine List.Subset.trans ?_ (ih _ _ u hu)
    cases z <;> first | exact List.Subset.refl _ | exact List.subset_cons_self _ _
  | send f k =>
    intro u hu
    rw [State.fastSettle] at hu
    rcases ha : s.runs[c]? with _ | a <;> rw [ha, Option.elim] at hu
    · exact same hu
    rw [fixed_map, PMF.mem_support_map_iff] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    change r ∈ (fixed g (State.padded a f x s)).support at hr
    unfold State.padded at hr
    split_ifs at hr
    · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hr⟩ := hr
      rw [fixed_pure, PMF.mem_support_pure_iff] at hr
      subst hr; exact List.Subset.refl _
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hr
      subst hr; exact List.Subset.refl _
  | done b => exact fun u hu => same hu
  | fail => exact fun u hu => same hu
theorem reports_step {x : Move G} {r} (h : r ∈ (step Task.plan (strict G g) x z).support) : z.2.1.reports ⊆ r.2.2.1.reports := by
  rcases strict_step h with h | ⟨-, -, x', v, h⟩ | ⟨c, r', p, a, b, κ, I, x', h⟩
  · rewrite [h.above]; exact List.Subset.refl _
  · by_cases pl : x'.Plain
    swap
    · have same {y} (e : (v, r.2.2.1) ∈ (fixed g (pure (y, z.2.1) : X (x'.Reply × State G))).support) : z.2.1.reports ⊆ r.2.2.1.reports := by
        rw [fixed_pure, PMF.mem_support_pure_iff] at e; rewrite [show r.2.2.1 = _ from congrArg Prod.snd e]; exact List.Subset.refl _
      cases x' with
      | fastSign c ts msg y =>
        rw [answer_brief] at h
        split at h
        · exact same h
        split at h
        · split_ifs at h
          exacts [reports_brief _ _ _ (State.briefed ..) _ h, same h]
        · exact same h
      | fastNext c r y =>
        rw [answer_onward] at h
        split at h
        exacts [reports_brief _ _ _ (State.onward ..) _ h, same h]
      | _ => exact absurd trivial pl
    rw [fixed_eval g (noDraw_answer _ _ pl), PMF.mem_support_pure_iff] at h
    rw [show r.2.2.1 = _ from congrArg Prod.snd h]
    cases x' with
    | fastSign => exact pl.elim
    | fastNext => exact pl.elim
    | peek c r => rw [answer_peek]; split <;> [rw [eval_map]; skip] <;> exact List.Subset.refl _
    | ora z => exact List.Subset.refl _
    | look => exact List.Subset.refl _
    | next c r p =>
      rw [answer_next]
      split
      · exact List.Subset.refl _
      · split
        exacts [List.Subset.refl _, List.Subset.refl _, reports_settle _ _ (State.put ..)]
    | sign c ts msg =>
      rw [answer_wave]
      split
      · exact List.Subset.refl _
      · split
        · split_ifs
          exacts [reports_settle _ _ (State.waved ..), List.Subset.refl _]
        · exact List.Subset.refl _
  · obtain ⟨u, -, e⟩ := enter_eval h.enter
    rw [show r.2.2.1 = _ from congrArg Prod.snd e]
    exact reports_settle _ _ (State.add ..)
variable (g) in
def Held (key : KeyInfo) (u : ℕ → Vals) (z : St (later G g)) : Prop :=
  (∀ j ∈ G.members key.committee \ G.corrupt, (j, key, curve (G.f key.committee) u (G.point j)) ∈ z.2.1.stored) ∧ ∃ j, (j, key) ∈ z.2.1.reports
theorem held_steady (key : KeyInfo) (u) : Steady (strict G g) (Held g key u) := fun _ _ hz _ hr =>
  ⟨fun j hj => (Glob.step_above hr).1 (hz.1 j hj), hz.2.imp fun _ h => reports_step hr h⟩
variable (g D) in
def Keyed (key : KeyInfo) (z : St (later G g)) (s : FaithfulState G) : Prop := key.committee = D.committee ∧ ∃ u, Held g key u z ∧
  ∀ j ∈ G.members key.committee ∩ G.corrupt, s.share j = curve (G.f key.committee) u (G.point j)
theorem lost_keeps {p : Coordinator G α} (h : z.2.2 = true) {Q : α → CoordRuns G → St (later G g) → FaithfulState G → Prop} :
    GivesF g D p m z s fun a m' z' s' => z'.2.2 = true ∨ Q a m' z' s' :=
  (GivesF.of (Gives.steady lost_steady h fun _ _ _ h => h)).mono fun _ _ _ _ => .inl

theorem door_any {t : Task G} {o : Party G → OutputShares} {d : Transcript G} {key u} {c : Party G → ℕ} {f : Outgoing G OutputShares} {f' : Party G → Outgoing G OutputShares}
    {k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} {b : Party G → Message G} (v : View G) (sub : f.echo ⊆ t.parties)
    (shape : ∀ j ∈ t.parties \ G.corrupt, Shaped t f (f' j) j ((f' j).body (o j))) (hb : ∀ j ∈ t.parties \ G.corrupt, b j = (f' j).body (o j))
    (list : ∀ j ∈ t.parties, ∀ i ∈ t.parties \ G.corrupt, hubEntries f v j i = (b i).entry j) (bad : ∀ j, (v.priv j).spoiled ⊆ G.corrupt)
    (flown : ∀ j ∈ t.parties \ G.corrupt, ∃ x, Settled o d j (c j) (.send (f' j) (k' j)) x m z.2.1) :
    Door t g o ⟨d.task, v.broadcast :: d.past⟩ key u v (fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) false false c none True
      (fun j => k' j v.broadcast (hubEntries f v j)) m z := by
  refine (Gives.gather (μ := strict G g) (fun _ z => ∀ i ∈ t.parties \ G.corrupt, i ∈ f.echo → (i, d, (b i).entry) ∈ z.2.1.tags)
    (fun j m z => ∃ x, Settled o d j (c j) (.send (f' j) (k' j)) x m z.2.1)
    (fun j y m z => Raw t g o ⟨d.task, v.broadcast :: d.past⟩ j (c j) false false none True (k' j v.broadcast (hubEntries f v j)) y.1 m z.2.1)
    (fun j hj m z hI hP' => Gives.visit_late (Gives.after ?_))
    (fun m m' z z' hf le hI => ⟨fun i hi e => (spares_free hf).1.1 (hI i hi e), fun j _ y h => h.free hf le⟩)
    (fun i hi e => ?_) flown).mono fun y m' z' h => ⟨h.1, .inr h.2.2⟩
  · have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.next (c j) v.broadcast (v.priv j)) z.2.1
    obtain ⟨x, hc, a, ha, rfl, hd, ho, -, hl, hk, kept, -⟩ := hP'
    refine ⟨CoordRuns.le_append .., fun i hi e => sp.1.1 (hI i hi e), ?_, fun j' _ ne => ⟨fun ⟨x, h2⟩ =>
      ⟨x, h2.other sp (List.subset_append_left _ _) ha ne.symm⟩, fun _ h => h.other sp (List.subset_append_left _ _) ha ne.symm⟩⟩
    obtain ⟨e1, e2, -⟩ := shape _ hj
    have e3 : (if (f' a.party).spread then (v.priv a.party).received false else v.broadcast.list) = hubEntries f v a.party := by rw [e2]; rfl
    have tk := take_cases (tags := z.2.1.tags) (apart := fun _ => False) (r := v.broadcast) (p := v.priv a.party) hk hl
      (bad _) (by rw [e3, list _ (mem_sdiff.1 hj).1 _ hj, hb _ hj]) fun i hi hc => by
        rw [e1] at hi
        have hi' := mem_sdiff.2 ⟨sub (mem_of_mem_erase hi), hc⟩
        exact ⟨not_false, _, hI i hi' (mem_of_mem_erase hi), rfl, hd.symm, by rw [e3, list _ (mem_sdiff.1 hj).1 _ hi']⟩
    dsimp only
    rw [answer_next, ha]
    dsimp only
    rcases tk with tk | ⟨i, hi, tk⟩ <;> rw [tk] <;> dsimp only
    · refine .inr (.inr ⟨trivial, nofun, ?_⟩)
      rw [e3, ← hd]
      exact MoulinHelped.settle_spec (a := a.took v.broadcast) _ (put_get ha _) kept ho (List.mem_append_left _ hc)
    · refine .inr (.inl ⟨⟨i, inter_subset_inter (erase_subset_erase _ (e1 ▸ sub)) (Subset.refl _) hi, rfl⟩, fun _ =>
        ⟨trivial, nofun, List.mem_append_left _ hc, _, put_get ha _, rfl, by rw [← hd]; rfl, ho, .inl kept⟩⟩)
  · obtain ⟨x, -, a, -, -, -, -, -, -, -, -, h⟩ := flown i hi
    rw [hb i hi]
    exact h ((shape i hi).1 ▸ e)
theorem does_fly (hG : G.Ok) {t : Task G} (ok : t.Ok) {o x} {q : Party G → PostCommit G (Option ReadyBatch)} (h : ∀ j, ∃ f k, q j = .send f k) :
    Does g t o q x m z := by
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  obtain ⟨f, k, e⟩ := h j₀
  exact Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ j _ => .inr
    ⟨fun K sh e' => (nomatch e.symm.trans (e' j₀ hj₀)), fun K e' => (nomatch e.symm.trans (e' j₀ hj₀))⟩
theorem summed_list {t : Task G} {a : CorruptReply G} {b : Party G → Message G} (h : ∀ i ∈ t.parties \ G.corrupt, ∀ j ∈ t.parties, (b i).entry j = (b i).entry i) :
    ∀ j ∈ t.parties, ∀ i ∈ t.parties \ G.corrupt, hubEntries {} (summedOverAll t b (formReply t false a b {})) j i = (b i).entry j := fun j hj i hi => by
  rw [h i hi j hj]; simp [hubEntries, summedOverAll, formReply, (mem_sdiff.1 hi).1]

theorem making_rule (early : EarlyRule) (door : KeyDoor) (alike : KeyAlike) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {i : Party G}
    (hi : i ∈ G.members D.committee) (hz : Reached g z) (ph : s₀.phase = .early i) (st : s₀.t = .keygen D.committee) (vs : s₀.views = none) :
    GivesF g D (coordKeygen D i) m z s₀ fun y _ z' s' => z'.2.2 = true ∨ ∀ key ∈ y, Keyed g D key z' s' := by
  obtain ⟨t, ht⟩ : ∃ t : Task G, t = .keygen D.committee := ⟨_, rfl⟩
  have ok : t.Ok := by
    subst ht
    exact ⟨Subset.refl _, ⟨i, hi⟩, ((hG.2 D.committee).2.2.resolve_left (Nonempty.ne_empty ⟨i, hi⟩)).2.1, trivial⟩
  have op : Opens t := ⟨ok, by rw [ht]; rfl⟩
  have old : t.parties = G.members D.committee := by rw [ht]; rfl
  have mk : isKeygen s₀.t := by rw [st]; rfl
  obtain ⟨none', hn⟩ : ∃ key : KeyInfo, G.members key.committee = ∅ :=
    ⟨⟨0, 0, univ.sup G.committee + 1, 0, 0⟩, eq_empty_of_forall_notMem fun j hj =>
      absurd (le_sup (f := G.committee) (mem_univ j)) (by have := (mem_filter.1 hj).2; dsimp only at this; omega)⟩
  have bad {z : St (later G g)} (h : Bad g none' 0 z) : z.2.2 = true := h.resolve_right (by simp [hn])
  have ik : i ∈ t.holders := by rw [ht]; exact hi
  rw [coordKeygen, ← ht]
  refine GivesF.bind ((early G g D t _ i m z s₀ hG hρ op ik hz ph (st.trans ht.symm) vs).both reached_steady hz fun y m₁ z₁ s₁ h₁ h => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact GivesF.pure (.inr nofun)
  obtain ⟨tied, done, f⟩ := h
  have lk := f.like
  obtain ⟨-, no, of, d, hd, dr⟩ := door G g t i h' c κ m₁ z₁ s₀ s₁ hG hρ op ik h₁ (st.trans ht.symm) tied done f _ ht
  refine GivesF.bind (((GivesF.of dr).and (GivesF.unblamed (fun _ => .move _) fun j => clear_reply hG hρ (last_clean f tied.some j))).mono
    fun y m₂ z₂ s₂ ⟨h₂, ga, un⟩ => ?_)
  rcases h₂ with lost | ⟨o, said, hd₂, ho, en, raw⟩
  · exact lost_keeps lost
  refine GivesF.ite (fun _ => GivesF.pure (.inr nofun)) fun h0 => ?_
  have on (j) (hj : j ∈ t.parties \ G.corrupt) := (raw j hj).resolve_left (taken_none hd₂ h0 hj).2.2.1
  have sp := ga.mute.2
  have sd := fun j => ga.said hd₂ (j := j)
  obtain ⟨w, hw, -, hc⟩ := ga
  obtain ⟨rfl, rfl⟩ := says_pass f tied.some ph (st.trans ht.symm) done (fun j k e hj => by
    split_ifs at hj with e
    exact settled_unshown (on j e) _ _ ((sd j (mem_sdiff.1 e).2).symm.trans hj)) hw
  set rid := h'.rounds.head?.elim 0 (·.2.broadcast.sid)
  set nos : Party G → ℕ := fun j => if j ∈ G.corrupt then 0 else no
  set ofs : Party G → ℕ := fun j => if j ∈ G.corrupt then 0 else of
  obtain ⟨f', k', e', sh, k1⟩ : ∃ (f' : Party G → Outgoing G OutputShares) (k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)),
      (∀ j, (fun _ => none) <$> keygenFinish t j rid (nos j) (ofs j) = .send (f' j) (k' j)) ∧ (∀ j, Shaped t {} (f' j) j ((f' j).body (o j))) ∧
      ∀ j r l, k' j r l = (fun _ => none) <$> keyRest t j rid (nos j) (ofs j) r :=
    ⟨_, _, fun _ => rfl, fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  have flown (j) (hj : j ∈ t.parties \ G.corrupt) : Settled o d j (y.2.2 j).2 (.send (f' j) (k' j)) (said j) m₂ z₂.2.1 := by
    have := on j hj
    rwa [show keygenFinish t j rid no of = keygenFinish t j rid (nos j) (ofs j) by simp [nos, ofs, (mem_sdiff.1 hj).2], e'] at this
  have hb (j) (hj : j ∈ t.parties \ G.corrupt) : (y.2.1 j).body = (f' j).body (o j) := by
    obtain ⟨-, a, -, -, -, -, e, -⟩ := flown j hj
    rw [sd j (mem_sdiff.1 hj).2, e]; rfl
  generalize hu : FaithfulState.gone g _ _ _ = u₁
  have ri : Rides g t o s₀ (.send {} fun r _ => (fun _ => none) <$> keyTests t i rid r) (fun j => .send (f' j) (k' j)) u₁ := by
    subst hu
    refine ⟨⟨lk.key, lk.plan, lk.picked, lk.left, lk.fuel, lk.signed, lk.t, lk.pool, fun n => absurd mk n⟩, fun n => absurd mk n,
      fun j hj => ?_⟩
    have e := en j hj
    rw [show keygenFinish t j rid 0 0 = keygenFinish t j rid (nos j) (ofs j) by simp [nos, ofs, (mem_inter.1 hj).2], e'] at e
    exact ⟨congrArg Prod.fst e, congrArg (PartySteps.run g) (congrArg Prod.snd e), fun _ => ⟨_, rfl⟩⟩
  have q1 (v : View G) : (fun j => k' j v.broadcast (hubEntries {} v j)) = fun j => (fun _ => none) <$> keyRest t j rid (nos j) (ofs j) v.broadcast :=
    funext fun j => k1 ..
  refine GivesF.bind ((late_ruleF (s₀ := s₀) (wv := false) (key := none') (u := 0) (fun _ => none) _ (Subset.refl _) false (fun _ => rfl) nofun _
    (door_any (f := {}) _ (empty_subset _) (fun j _ => sh j) hb (summed_list fun i hi j hj => by rw [hb i hi]; exact (sh i).2.2 j hj)
      (fun _ _ hi => (mem_filter.1 hi).1) fun j hj => ⟨_, flown j hj⟩) (fun _ => .move _)
    (fun _ => clear_next (by simp [summedOverAll, formReply, sp])) (reacts_next ri rfl (fun j _ => ⟨rfl, (sh j).2.1⟩) (fun _ => rfl) (absurd mk) _)
    (fun _ => does_fly hG ok fun j => by rw [k1]; exact ⟨_, _, rfl⟩)
    (q1 _ ▸ alike G g t i o rid _ nos ofs hG ok op.2 ho) (.inl ⟨rfl, rfl⟩) nofun hd).mono fun y₃ m₃ z₃ s₃ h₃ => ?_)
  rcases h₃ with lost | ⟨e, -⟩ | h₃
  · exact lost_keeps (bad lost)
  · cases e
  rcases y₃ with y₃ | ⟨_ | b, c₃⟩
  · exact h₃.elim
  · exact GivesF.pure (.inr nofun)
  obtain ⟨ec, -, lead, q, u₃, r₃, rfl, -, ⟨rho, T, share, u, fin⟩, d₃, -, rest⟩ := h₃
  cases ec _ rfl
  set K : KeyInfo := ⟨no, of, t.committee, rho, T⟩
  have hq (j) (hj : j ∈ t.parties \ G.corrupt) : q j = stores t K share := by
    rw [(fin j (mem_sdiff.1 hj).1).1]; simp only [nos, ofs, if_neg (mem_sdiff.1 hj).2]; rfl
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  have home : K.committee = D.committee := congrArg Task.committee ht
  have tf : t.f = G.f K.committee := rfl
  have recs (j) (hj : j ∈ t.parties \ G.corrupt) := ((rest j hj).2.1 K share hq)
  refine GivesF.bind ((GivesF.alone (.move _) (Gives.after (x := .look) (Q := fun a m' z' => a.2.2.head?.map (·.2) = some K ∧ m' = m₃ ∧ z' = z₃)
    ⟨by simpa [State.answer, List.head?_map, Function.comp_def] using (recs j₀ hj₀).2, rfl, rfl⟩)).mono ?_)
  rintro a m₅ z₅ s₅ ⟨⟨ea, e1, e2⟩, e3⟩
  rw [e1, e2, e3]
  have fl (j) (hj : j ∈ t.parties \ G.corrupt) : ∃ x, Settled o d₃ j (y.2.2 j).2 (.send { echo := t.parties } fun _ _ => reports K) x m₃ z₃.2.1 := by
    have := (rest j hj).1
    rw [hq j hj] at this
    exact this
  have does := does_next (g := g) (t := t) (o := o) (f := { echo := t.parties }) (f' := fun _ => { echo := t.parties })
    (k' := fun _ _ _ => reports K) (b := fun _ => {}) (d := d₃) (c := fun j => (y.2.2 j).2) (m := m₃) (z := z₃) y.1 (Subset.refl _)
    (fun _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) fl
  refine GivesF.bind ((((GivesF.gather (R := fun y z' => ∀ j ∈ t.parties \ G.corrupt, (∃ i, (y j).1 = .complaint i) ∨ Did t o _ j z'.2.1)
    (fun _ => .move _) does).and (GivesF.of (door_next (S := t.parties) (key := none') (u := 0) (fr := none) (P := True) (f := { echo := t.parties })
      (f' := fun _ => { echo := t.parties }) (k' := fun _ _ _ => reports K) (b := fun _ => {}) (d := d₃) y.1 (Subset.refl _) trivial
      (fun _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) nofun fun j hj => ⟨nofun, fl j hj⟩))).and
    (GivesF.unblamed (fun _ => .move _) fun _ => clear_next (by simp [formReply, sp]))).both
    (I := fun z => ∀ j ∈ t.parties \ G.corrupt, (j, K, share (o j)) ∈ z.2.1.stored) (fun _ _ h _ hr j hj => (Glob.step_above hr).1 (h j hj))
    (fun j hj => (recs j hj).1) fun y₄ m₄ z₄ s₄ kept ⟨⟨⟨ga, y₁, did, same⟩, _, raw⟩, _, un⟩ => GivesF.pure ?_)
  rcases raw with lost | ⟨said₄, hd₄, raw⟩
  · exact .inl (bad lost)
  refine .inr fun key e => ?_
  cases ea.symm.trans e
  have sd₄ := ga.said hd₄ (mem_sdiff.1 hj₀).2
  refine ⟨home, u, ⟨fun j hj => ?_, j₀, ((did j₀ hj₀).resolve_left fun ⟨i, e⟩ => ?_).2 K fun _ _ => rfl⟩, fun j hj => ?_⟩
  · rw [home, ← old] at hj
    rw [← tf, ← (fin j (mem_sdiff.1 hj).1).2]; exact kept j hj
  · rw [same j₀ hj₀] at e
    rcases raw j₀ hj₀ with h | ⟨⟨i', hi', h⟩, -⟩ | h
    · cases h.1
    · exact un j₀ hj₀ i' (sd₄.trans h) (mem_inter.1 hi').2
    · exact settled_word h.2.2 i (sd₄.symm.trans e)
  · rw [home, ← old] at hj
    obtain ⟨w, hw, -⟩ := ga
    have mu : isKeygen u₃.t := r₃.like.t ▸ mk
    rw [show u₃.placed false i = { u₃ with phase := .load i } from if_pos mu] at hw
    have e := says_goOn hw
    obtain ⟨k1, k2, k3⟩ := r₃.seats j hj
    obtain ⟨y', k3⟩ := k3 mk
    rw [(fin j (mem_inter.1 hj).1).1] at k2 k3
    rw [← tf, ← (fin j (mem_inter.1 hj).1).2, (Prod.mk.inj e).2, FaithfulState.afterOpeningRound, if_pos (by exact mu)]
    simp only [FaithfulState.noted, FaithfulState.gone, mu, if_true, k2, k3]
    rfl
end MoulinHelped.Live
