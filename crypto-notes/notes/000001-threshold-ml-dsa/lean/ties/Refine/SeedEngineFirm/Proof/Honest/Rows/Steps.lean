import Refine.SeedEngineFirm.Proof.Honest.Rows.Mem
/-! # Honest runs: the steps of the machine -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing now_eq)
variable {aes : Cipher} {k : keys.Keys} {x y z : Member}

/-- What no step of a run changes. -/
structure Base (k : keys.Keys) (x : Member) : Prop where
  firm : FirmOk x.plan
  run : x.plan.run = true
  empty : x.link = none ∧ x.crew = none ∧ x.claims = [] ∧ x.coins = none
  me : x.me = k.me.val ∧ k.terms = x.plan.terms ∧ x.Prepares
theorem form_handed (x : Party) : x.form.mem.handed = x.mem.handed := by
  refine List.foldlRecOn (motive := fun a : Mem × List ℕ => a.1.handed = x.mem.handed) _ _ rfl fun a h w _ => ?_
  split
  · rw [← h]; unfold formed; dsimp only; split <;> rfl
  · exact h
theorem engine_run (B : Base k x) {a} (e : x.toParty.prepare = .ok a) (ok : a.1 = .ok ()) :
    x.stage = .Ready ∧ a.2 = { x.toParty.form with stage := .Prepared } := by
  obtain ⟨l, -, cl, co⟩ := B.empty
  unfold Party.prepare at e
  split at e
  · cases e; cases ok
  refine ⟨not_not.1 ‹_›, ?_⟩
  dsimp only at e
  split at e
  · cases e; cases ok
  rw [if_pos (show x.toParty.form.Prepares from B.me.2.2), show x.toParty.form.linkStep = pure (.ok (), x.toParty.form) by
    simp only [Party.linkStep, show x.toParty.form.link = none from l]] at e
  simp only [pure_bind, ne_eq, not_true, if_false] at e
  split at e
  · cases e; cases ok
  have w : x.toParty.form.weighRows = pure x.toParty.form := by simp only [Party.weighRows, show x.toParty.form.coins = none from co]
  simp only [w, ite_self, pure_bind] at e
  obtain rfl := halts_pure.1 (need_bind.1 e).2
  simp [show x.toParty.form.claims = [] from cl]
/-- The claims of u are new, under weights from the last digest. -/
def Weighs (x : Member) (u : Work) : Prop := let t := testAt x.plan u.check u.ring
  IsRing x.plan (u.check, u.ring) ∧ t.weighed.val = x.done ∧ u.level = 0 ∧ Slots.RowsThere x.plan t x.mem ∧
    Spread.first x.plan t x.mem (coinsOf x.views[x.done]! u.check t.ring) = some u.claims
/-- The claims of u give v to place p. -/
def Hands (x : Member) (u : Work) (p : ℕ) (v : Vec) : Prop := let t := testAt x.plan u.check u.ring
  (x.done = t.weighed.val + u.level ∧ u.level < t.levels.val.length ∧ p = (nats t.levels.val)[u.level]! ∧
    v = u.claims.values x.plan t x.mem u.level x.me) ∨ ∃ a ∈ t.lasts.val, p = a.place.val ∧ (step x.plan p).round.val = x.done + 1 ∧
    u.level = t.blocks.val.length ∧ v = u.claims.left x.plan x.mem a.slot.val
theorem halts_loop {α β : Type} (l : List β) (f : α → β → Halts α) (I : α → Prop) {a b : α} (h0 : I a)
    (hs : ∀ a, ∀ c ∈ l, ∀ a', I a → f a c = .ok a' → I a') (e : l.foldlM f a = .ok b) : I b := by
  induction l generalizing a with
  | nil => exact halts_pure.1 e ▸ h0
  | cons c l ih =>
    obtain ⟨a', e1, e2⟩ := halts_bind.1 (List.foldlM_cons (m := Halts) ▸ e)
    exact ih (hs a c (by simp) a' h0 e1) (fun a c hc => hs a c (by simp [hc])) e2
theorem weighs_run (e : ((List.range (tallies x.plan).length).foldlM (init := x) fun u c =>
    (List.range (ringsOf x.plan c).length).foldlM (init := u) fun v i => v.weigh c i) = .ok z) :
    ∃ l, z = { x with works := l } ∧ ∀ u ∈ l, u ∈ x.works ∨ Weighs x u := by
  let I (z : Member) := ∃ l, z = { x with works := l } ∧ ∀ u ∈ l, u ∈ x.works ∨ Weighs x u
  refine halts_loop _ _ I ⟨_, rfl, fun _ => .inl⟩ (fun a c hc a' h e => halts_loop _ _ I h ?_ e) e
  rintro _ i hi a' ⟨l, rfl, I⟩ e
  unfold Member.weigh at e
  dsimp only at e
  split at e
  · obtain ⟨n, e⟩ := need_bind.1 e
    obtain ⟨σ, q, e⟩ := draws_bind.1 e
    refine ⟨_, (halts_pure.1 e).symm, fun u hu => (List.mem_append.1 hu).elim (I u) fun t => .inr ?_⟩
    obtain rfl := List.mem_singleton.1 t
    exact ⟨⟨List.mem_range.1 hc, List.mem_range.1 hi⟩, ‹_›, rfl, n.1, q⟩
  · exact ⟨l, (halts_pure.1 e).symm, I⟩
theorem hands_run {m} (e : x.works.foldlM x.handIn x.mem = .ok m) :
    ∃ hd, m = { x.mem with handed := hd } ∧ ∀ p, hd p = x.mem.handed p ∨ ∃ u ∈ x.works, Hands x u p (hd p) := by
  let J (m : Mem) := ∃ hd, m = { x.mem with handed := hd } ∧ ∀ p, hd p = x.mem.handed p ∨ ∃ u ∈ x.works, Hands x u p (hd p)
  refine halts_loop _ _ J ⟨_, rfl, fun _ => .inl rfl⟩ ?_ e
  intro m u hu m' I e
  have set {m : Mem} {q v} (I : J m) (h : Hands x u q v) : J { m with handed := update m.handed q v } := by
    obtain ⟨hd, rfl, I⟩ := I
    refine ⟨_, rfl, fun p => ?_⟩
    by_cases c : p = q
    · subst c; exact .inr ⟨u, hu, by rwa [update_self]⟩
    · rw [update_of_ne c]; exact I p
  unfold Member.handIn at e
  obtain ⟨le, e⟩ := need_bind.1 e
  extract_lets rest at e
  have last (m) (I : J m) (e : rest m = .ok m') : J m' := by
    refine halts_loop _ _ J I (fun m a ha m' I e => ?_) e
    split at e
    · obtain ⟨n, e⟩ := need_bind.1 e
      refine halts_pure.1 e ▸ set I (.inr ⟨a, ha, rfl, ‹_ ∧ _›.1, n, ?_⟩)
      obtain ⟨hd, rfl, -⟩ := I
      cases u.claims <;> rfl
    · exact halts_pure.1 e ▸ I
  split at e
  · obtain ⟨n, e⟩ := need_bind.1 e
    refine last _ (set I (.inl ⟨by omega, by omega, by rw [n.1], ?_⟩)) e
    obtain ⟨hd, rfl, -⟩ := I
    rw [n.1]
    cases u.claims <;> rfl
  · exact last _ I e
theorem first_handed (P t) (m : Mem) (hd τ) : Spread.first P t { m with handed := hd } τ = Spread.first P t m τ := by
  unfold Spread.first; split <;> rfl
/-- The state before the vectors of a message. -/
def ready (x : Member) (l : List Work) (hd : ℕ → Vec) : Member :=
  { x with toParty := { x.toParty.form with stage := .Prepared, mem.handed := hd }, works := l }
theorem prepare_run (B : Base k x) {u} (e : x.prepare = .ok (.ok u, z)) : x.stage = .Ready ∧ ∃ l hd, z = ready x l hd ∧
    (∀ u ∈ l, u ∈ x.works ∨ Weighs z u) ∧ ∀ p, hd p = x.mem.handed p ∨ ∃ u ∈ l, Hands z u p (hd p) := by
  unfold Member.prepare at e
  obtain ⟨a, e1, e⟩ := halts_bind.1 e
  dsimp only at e
  split at e
  · rename_i n; exact absurd (congrArg (·.1) (halts_pure.1 e)) n
  obtain ⟨s, ea⟩ := engine_run B e1 (not_not.1 ‹_›)
  rw [ea] at e
  obtain ⟨z', e2, e⟩ := halts_bind.1 e
  obtain ⟨l, rfl, W⟩ := weighs_run (x := { x with toParty := { x.toParty.form with stage := .Prepared } }) e2
  obtain ⟨m, e3, e⟩ := halts_bind.1 e
  obtain ⟨hd, rfl, H⟩ := hands_run e3
  obtain rfl := (Prod.mk.inj (halts_pure.1 e)).2
  refine ⟨s, l, hd, rfl, fun u hu => (W u hu).imp_right ?_, fun p => (H p).imp (·.trans (congrFun (form_handed _) p)) ?_⟩
  · rintro ⟨a, b, c, d, f⟩
    exact ⟨a, b, c, d, (first_handed ..).trans f⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, h.imp (fun ⟨a, b, c, d⟩ => ⟨a, b, c, d.trans ?_⟩) fun ⟨a, b, c, d, f, g⟩ => ⟨a, b, c, d, f, g.trans ?_⟩⟩ <;> cases u.claims <;> rfl
theorem vectors_run {w out} (e : x.vectors w = .ok (.ok out, y)) :
    (∀ p ∈ places x.plan (x.done + 1), let s := step x.plan p; x.Owed p ∧ (Sends s x.me →
      ∀ f ∈ s.form, ∀ a ∈ reads f ++ dotWires s ++ nats s.parts.val, (x.mem.points a).There)) ∧
    out = (List.range (loads x.plan (x.done + 1)).length).flatMap (x.vector w (loads x.plan (x.done + 1))) ∧ ∃ l st, y = { x with
      lists := l, mem.handed := fun p => if p ∈ x.parted then .none else x.mem.handed p, mem.stars := st } := by
  unfold Member.vectors at e
  obtain ⟨n, e⟩ := need_bind.1 e
  dsimp only at e
  split at e
  · cases e
  rename_i o
  obtain ⟨e1, e2⟩ := Prod.mk.inj (halts_pure.1 e)
  exact ⟨fun p hp => ⟨not_not.1 fun c => o ⟨p, hp, c⟩, fun s => (n.1 p hp s).2⟩, (Except.ok.inj e1).symm, _, _, e2.symm⟩
/-- The entry b of check c, on the memory m with its blinds and the words w. -/
def Commits (x : Member) (m : Mem) (c : ℕ) (w : List Vec) (b : Bytes) : Prop := ∃ v : List Vec, ∃ salt : Bytes,
  b = (List.zipWith wholeBytes (ringsOf x.plan c) v).flatten ++ salt ∧ salt.length = 32 ∧ v.length = (ringsOf x.plan c).length ∧
  ∀ i < (ringsOf x.plan c).length, let t := testAt x.plan c i
    Slots.BlindsThere x.plan t m ∧ ∃ u ∈ x.works, u.check = c ∧ u.ring = i ∧ u.level = t.blocks.val.length ∧
      v[i]! = u.claims.total x.plan t m x.me .none w[i]!
theorem no_gap (B : Base k x) (m l c i) : ({ x with mem := m, works := l } : Member).gap c i = .none := by
  simp [Member.gap, B.empty.1]
theorem tail_run (B : Base k x) {r w out} (e : x.tail aes k r w = .ok (.ok out, y)) : ∃ m l t, y = { x with mem := m, works := l, tally := t } ∧
    (m = x.mem ∨ ∃ i, ∃ D : ℕ → Prop, (∀ r, D r → (region x.plan r).«name».1.val = i) ∧ m = drawnOn aes x.plan k x.names[i]! D x.mem) ∧ l ⊆ x.works ∧
    (∀ c ∈ commitIn x.plan r, ∀ q ∈ t, Commits x m c (w.drop (worded x.plan r).length) q.entry) ∧
    (commitIn x.plan r = none → (revealIn x.plan r).isSome → ∃ q ∈ x.tally, out = q.entry) := by
  unfold Member.tail at e
  obtain ⟨a, e1, e⟩ := halts_bind.1 e
  replace e := halts_pure.1 e
  have rev {a : Member} {b : Bytes} (e : (if (revealIn x.plan r).isSome then (a.reveal.1.map (b ++ ·), a.reveal.2) else (.ok b, a)) = (.ok out, y)) :
      ∃ t, y = { a with tally := t } ∧ (∀ q ∈ t, ∃ q' ∈ a.tally, q.entry = q'.entry) ∧
        ((revealIn x.plan r).isSome → ∃ q ∈ a.tally, out = b ++ q.entry) := by
    split at e
    swap
    · cases e; exact ⟨_, rfl, fun q hq => ⟨q, hq, rfl⟩, fun c => absurd c ‹_›⟩
    unfold Member.reveal at e
    split at e
    · rename_i q hq
      split at e <;> cases e
      exact ⟨_, rfl, by rintro _ ⟨⟩; exact ⟨q, hq, rfl⟩, fun _ => ⟨q, hq, rfl⟩⟩
    · cases e
  cases q : commitIn x.plan r with
  | none =>
    rw [q] at e1
    obtain rfl := halts_pure.1 e1
    obtain ⟨t, rfl, -, h⟩ := rev e
    exact ⟨_, _, t, rfl, .inl rfl, fun _ h => h, nofun, fun _ => h⟩
  | some c =>
    rw [q] at e1
    obtain ⟨s, e2, e1⟩ := halts_bind.1 e1
    obtain rfl := halts_pure.1 e1
    unfold Member.sums at e2
    obtain ⟨n, e2⟩ := need_bind.1 e2
    obtain rfl := halts_pure.1 e2
    obtain ⟨t, rfl, h, -⟩ := rev e
    simp only [B.run, if_true] at n ⊢
    refine ⟨_, _, t, rfl, .inr ⟨_, _, fun _ h => h.2.2.2, rfl⟩, List.filter_subset_self _, ?_, nofun⟩
    rintro _ ⟨⟩ q hq
    obtain ⟨_, ⟨⟩, eq⟩ := h q hq
    have : Nonempty Work := ⟨⟨0, 0, 0, .k []⟩⟩
    choose! u hu using fun i hi => (n.2 i hi).1
    have one (f : ℕ → Work → Vec) : ((List.range (ringsOf x.plan c).length).flatMap fun i =>
        (x.works.filter fun u => u.check = c ∧ u.ring = i).map (f i)) = (List.range (ringsOf x.plan c).length).map fun i => f i (u i) := by
      rw [List.map_eq_flatMap]
      exact List.flatMap_congr fun i hi => by rw [(hu i (List.mem_range.1 hi)).1]; rfl
    simp only [B.run, if_true, no_gap B, one] at eq
    refine ⟨_, _, eq, by simp [Member.secret, short, Refine.Mldsa.read], by simp, fun i hi => ⟨(n.2 i hi).2.1, u i, ?_⟩⟩
    have := List.mem_filter.1 ((hu i hi).1 ▸ List.mem_singleton_self (u i))
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, this.2.1, this.2.2, (hu i hi).2, by simp [hi]⟩
theorem send_run (ph : x.phase = .Working ∨ x.phase = .Closed) (st : x.stage ≠ .Prepared) {out} (e : x.send aes k = .ok (.ok out, y)) :
    x.phase = .Working ∧ x.done < rounds x.plan ∧ ∃ a b c u vec rest, x.prepare = .ok (.ok u, a) ∧
      a.vectors (x.words aes k (x.done + 1)) = .ok (.ok vec, b) ∧ b.tail aes k (x.done + 1) (x.words aes k (x.done + 1)) = .ok (.ok rest, c) ∧
      let d : Member := { c with stage := .Sent, sent := c.sent ++ [vec ++ rest] }; y = d ∨ y = d.close := by
  unfold Member.send at e
  split at e
  · cases e
  split at e
  · rename_i c; have := (now_eq c.1 nofun).2; simp [this] at ph
  split at e
  · rename_i c; have := (now_eq c nofun).2; simp [this] at ph
  split at e
  swap
  · cases e
  refine ⟨(now_eq ‹x.now = .Working› nofun).2, ?_⟩
  obtain ⟨⟨res, z⟩, e, e'⟩ := halts_map.1 e
  cases res with
  | error _ => cases e'
  | ok _ =>
  cases e'
  unfold Member.round at e
  dsimp only at e
  split at e
  · cases e
  refine ⟨by omega, ?_⟩
  obtain ⟨⟨_ | u, a⟩, e1, e⟩ := halts_bind.1 e
  · cases e
  obtain ⟨⟨_ | vec, b⟩, e2, e⟩ := halts_bind.1 e
  · cases e
  obtain ⟨⟨_ | rest, c⟩, e3, e⟩ := halts_bind.1 e
  · cases e
  refine ⟨a, b, c, u, vec, rest, e1, e2, e3, ?_⟩
  obtain ⟨-, rfl⟩ := Prod.mk.inj (halts_pure.1 e)
  dsimp only
  split
  exacts [.inr rfl, .inl rfl]
/-- The state after the places of a reply. -/
def replied (x : Member) (reply g more : Bytes) : Member :=
  { x with mem := x.afterPlaces reply, g, done := x.done + 1, stage := .Ready, views := x.views ++ [g], more }
theorem takeTail_run (B : Base k x) (r b) : ∃ t p ph, (x.takeTail r b).2 = { x with tally := t, passed := p, phase := ph } ∧
    (∀ q ∈ t, ∃ q' ∈ x.tally, q.entry = q'.entry) ∧ (ph = x.phase ∨ ph = .Closed ∧ (x.takeTail r b).1 ≠ .ok ()) := by
  obtain ⟨a, ea, t, e, h⟩ : ∃ a : Member.Move Unit, (if (commitIn x.plan r).isSome then x.takeRoot b else (.ok (), x)) = a ∧
      ∃ t, a.2 = { x with tally := t } ∧ ∀ q ∈ t, ∃ q' ∈ x.tally, q.entry = q'.entry := by
    refine ⟨_, rfl, ?_⟩
    split
    swap
    · exact ⟨_, rfl, fun q hq => ⟨q, hq, rfl⟩⟩
    unfold Member.takeRoot
    split
    · split
      · rename_i q hq _; exact ⟨_, rfl, by rintro _ ⟨⟩; exact ⟨q, hq, rfl⟩⟩
      · exact ⟨_, rfl, fun q hq => ⟨q, hq, rfl⟩⟩
    · exact ⟨_, rfl, fun q hq => ⟨q, hq, rfl⟩⟩
  unfold Member.takeTail
  dsimp only
  rw [ea]
  split
  · exact ⟨t, _, _, e, h, .inl rfl⟩
  cases q : revealIn x.plan r with
  | none => exact ⟨t, _, _, e, h, .inl rfl⟩
  | some c =>
    rw [e]
    refine ⟨_, _, _, rfl, nofun, ?_⟩
    dsimp only [Option.elim, Member.tallied]
    split
    · exact .inr ⟨rfl, nofun⟩
    · exact .inl (if_pos B.run)
theorem take_run (B : Base k x) (ph : x.phase = .Working ∨ x.phase = .Closed) {reply a} (e : x.take aes k reply = .ok a) (n : a.2.now ≠ .Stopped) :
    a.2 = x ∨ x.phase = .Working ∧ x.stage = .Sent ∧ reply.length = repliedFirm x.plan (x.done + 1) x.me ∧
      (∀ i < (places x.plan (x.done + 1)).length, (x.openedAt reply i).isSome) ∧ ∃ g more t p f l,
      a.2 = { replied x reply g more with tally := t, passed := p, phase := f, works := l } ∧ (∀ q ∈ t, ∃ q' ∈ x.tally, q.entry = q'.entry) ∧
      (f = .Closed ∧ l = x.works ∨ f = .Working ∧ (replied x reply g more).fold (x.done + 1) = .ok (true, l)) := by
  unfold Member.take at e
  split at e
  swap
  · cases e; exact .inl rfl
  rename_i c
  have w : x.now = .Working := c.2.resolve_left fun c => by have := (now_eq c nofun).2; simp [this] at ph
  have w' := (now_eq w nofun).2
  rw [if_neg (by simp [w])] at e
  obtain ⟨b, e', q⟩ := halts_map.1 e
  clear e
  subst q
  rename' e' => e
  have stop {err} {y : Member} (q : y.phase = x.phase) (e : b = (.error err, y)) : False := by
    subst e
    rw [if_pos q] at n
    exact n (if_pos rfl)
  refine .inr ⟨w', ?_⟩
  unfold Member.taken at e
  dsimp only at e
  split at e
  · exact (stop rfl (halts_pure.1 e).symm).elim
  refine ⟨not_not.1 ‹_›, ?_⟩
  split at e
  · exact (stop rfl (halts_pure.1 e).symm).elim
  refine ⟨not_not.1 ‹_›, ?_⟩
  split at e
  · exact (stop (by rfl) (halts_pure.1 e).symm).elim
  rename_i ok
  refine ⟨fun i hi => Option.isSome_iff_ne_none.2 fun c => ok ⟨i, hi, c⟩, ?_⟩
  generalize digest _ _ = g at e
  generalize (if 0 < appended _ _ then _ else _ : Bytes) = more at e
  obtain ⟨o, e1, e⟩ := halts_bind.1 e
  obtain rfl : o = x.link := by
    simp only [Party.weigh, B.empty.1] at e1 ⊢
    exact (halts_pure.1 e1).symm
  generalize hy : Member.takeTail _ _ _ = y at e
  have q := takeTail_run (x := replied x reply g more) ⟨B.firm, B.run, B.empty, B.me⟩ (x.done + 1)
    (reply.drop (repliedTo x.plan (x.done + 1) x.me + appended x.plan (x.done + 1)))
  rw [show (replied x reply g more).takeTail _ _ = y from hy] at q
  obtain ⟨t, p, f, q, ht, hf⟩ := q
  obtain ⟨res, y⟩ := y
  dsimp only at e q hf
  subst q
  split at e
  · obtain rfl := halts_pure.1 e
    rcases hf with rfl | ⟨rfl, -⟩
    · cases res with
      | error _ => exact (stop (by rfl) rfl).elim
      | ok _ => exact absurd rfl ‹_›
    · rw [if_neg (by simp [w'])]
      exact ⟨g, more, t, p, _, _, rfl, ht, .inl ⟨rfl, rfl⟩⟩
  · obtain rfl := hf.resolve_right fun c => c.2 (not_not.1 ‹_›)
    obtain ⟨⟨v, l⟩, e2, e⟩ := halts_bind.1 e
    cases v
    · exact (stop (by rfl) (halts_pure.1 e).symm).elim
    · obtain rfl := halts_pure.1 e
      rw [if_pos (by rfl)]
      exact ⟨g, more, t, p, _, l, rfl, ht, .inr ⟨w', e2⟩⟩
/-- The memory after the masks of the regions from a on. -/
def masksOn (aes : Cipher) (k : keys.Keys) (names : List Bytes) (P : Plan) (a : ℕ) (m : Mem) : Mem :=
  (List.range names.length).foldl (init := m) fun m i => drawnOn aes P k names[i]! (Batch.Among P .RunMask i a P.regions.val.length) m
theorem masks_run {y z : Online} {a u} (e : y.masks aes k a = (.ok u, z)) : z = { y with mem := masksOn aes k y.names y.plan a y.mem } := by
  unfold Online.masks at e
  dsimp only at e
  split at e <;> cases e
  rfl
theorem grow_run {P} (e : x.grow aes k P = (.ok (), y)) : x.phase = .Working ∧ x.stage = .Ready ∧ Extends P x.plan x.done ∧
    y = { x with toOnline := { x.toOnline.room P with mem := masksOn aes k x.names P x.plan.regions.val.length (x.toOnline.room P).mem } } := by
  unfold Member.grow at e
  split at e
  swap
  · cases e
  refine ⟨(now_eq ‹x.now = .Working› nofun).2, ?_⟩
  unfold Online.grow at e
  split at e
  swap
  · cases e
  rename_i c
  generalize ha : Online.masks aes k _ _ = a at e
  obtain ⟨_ | u, z⟩ := a <;> cases e
  exact ⟨c.1, c.2.2, by rw [masks_run ha]; rfl⟩

end Refine.SeedEngineFirm.Honest.Rows
