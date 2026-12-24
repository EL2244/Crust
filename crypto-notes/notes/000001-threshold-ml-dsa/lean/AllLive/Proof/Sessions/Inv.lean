import AllLive.Proof.Sessions.Move
/-! # What holds of the states and records at fixed oracles, and that each request keeps it -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
variable {G : Setting} (g : Tbl G) (b : Fixed G) (γ : Dig)

/-- Where a Flag found the pads of party `j` under the digest `d`: in the cell of a seed that was sent, or by the digest. -/
def Source (K : Kept G) (j : G.Party) (d : Dig) (pad : G.r.Wraps) : Prop :=
  (∃ a e, (j, a, e) ∈ K.opened ∧ a.cm = d ∧ pad = a.sw - cellsOf b.k.a.2 a.y) ∨
  ∃ sd, (Low.s (.commit γ j sd), d) ∈ K.log ∧ pad = g (.pads γ j d)
def Kept.opens (K : Kept G) : List ℕ := K.opened.map (·.2.1.n)
def Kept.tests (K : Kept G) : List ℕ := K.tested.map (·.2.1.n)
/-- What the records hold of state `n`. -/
def Holds (K : Kept G) (n : ℕ) (i : G.Party) : Phase G.r → Prop
  | .committed a => a.n = n ∧ (Low.tok n, a.cm) ∈ K.log ∧ n ∉ K.opens
  | .revealed a e => a.n = n ∧ (i, a, e) ∈ K.opened ∧ n ∉ K.tests
  | .flagged a e lb picks bits => a.n = n ∧ (∀ k, bits k → (picks k).isSome) ∧ ∃ pads, (i, a, e, pads) ∈ K.tested ∧
      picks = picksAt g b e pads ∧ lb = g.value (.s (labelOf e picks))
  | .spent => True
structure Records (s : Front G) (K : Kept G) : Prop where
  true : ∀ e ∈ K.log, e.2 = g.value e.1
  loaded : ∀ i gid, s.loaded i = some gid → i ∉ G.C ∧ gid = γ
  state : ∀ n i gid p, s.states[n]? = some (i, gid, p) → i ∉ G.C ∧ gid = γ ∧ Holds g b K n i p
  openedOnce : K.opens.Nodup
  opened : ∀ i a e, (i, a, e) ∈ K.opened → (Low.tok a.n, a.cm) ∈ K.log ∧ a.n < s.states.length ∧ i ∉ G.C ∧ e.cms i = a.cm ∧
    (Low.s (.session γ e.mu e.cms e.sum), e.ssid) ∈ K.log ∧ ∃ ctx msg, ctx.length < 256 ∧ (i, e.ssid, ctx, msg) ∈ s.bound ∧
      e.mu = muAt g b (format ctx msg) ∧
      (Low.f (muIn g.f b.k.pk (format ctx msg)), head (g.f (muIn g.f b.k.pk (format ctx msg)))) ∈ K.log
  written : ∀ p v, K.written p = some v →
    ∃ i a e, (i, a, e) ∈ K.opened ∧ p = (γ, i, a.sd) ∧ v = (a.cm, a.sw - cellsOf b.k.a.2 a.y)
  testedOnce : K.tests.Nodup
  tested : ∀ i a e pads, (i, a, e, pads) ∈ K.tested → (i, a, e) ∈ K.opened ∧ (∀ j, Source g b γ K j (e.cms j) (pads j)) ∧
    (Low.s (labelOf e (picksAt g b e pads)), g.value (.s (labelOf e (picksAt g b e pads)))) ∈ K.log
/-- The name of the group, once there is one. -/
def gidOf (s : Front G) : Dig := s.dealt.elim 0 fun d => g (.s (.group d.1))
def Front.start : Front G := ⟨false, none, fun _ => none, [], []⟩
structure Inv (s : All G) : Prop where
  fresh : s.2.1.asked = false → s.2.1 = .start ∧ s.2.2 = .empty
  records : Records g s.1 (gidOf g s.2.1) s.2.1 s.2.2

variable {g b γ} {s s' : Front G} {K K' : Kept G}
theorem Source.mono {j d p} (h : Source g b γ K j d p) (o : ∀ e ∈ K.opened, e ∈ K'.opened) (l : ∀ e ∈ K.log, e ∈ K'.log) :
    Source g b γ K' j d p := h.imp (fun ⟨a, c, m, r⟩ => ⟨a, c, o _ m, r⟩) fun ⟨sd, m, r⟩ => ⟨sd, l _ m, r⟩
theorem Holds.later {n i p} (h : Holds g b K n i p) (l : Later g K K') : Holds g b K' n i p := by
  obtain ⟨-, ko, kt, kl, -⟩ := l.fields
  cases p <;> simp only [Holds, Kept.opens, Kept.tests, ko, kt] at h ⊢
  · exact ⟨h.1, kl _ h.2.1, h.2.2⟩
  all_goals exact h
/-- The log may grow. -/
theorem Records.later (h : Records g b γ s K) (l : Later g K K') : Records g b γ s K' := by
  obtain ⟨kw, ko, kt, kl, kn⟩ := l.fields
  refine ⟨fun e he => (kn e he).elim (h.true e) id, h.loaded, fun n i gid p x => ?_, by rw [Kept.opens, ko]; exact h.openedOnce,
    fun i a e x => ?_, by rw [kw, ko]; exact h.written, by rw [Kept.tests, kt]; exact h.testedOnce, fun i a e o x => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h.state n i gid p x; exact ⟨a1, a2, a3.later l⟩
  · obtain ⟨a1, a2, a3, a4, a5, ctx, msg, a6, a7, a8, a9⟩ := h.opened i a e (ko ▸ x)
    exact ⟨kl _ a1, a2, a3, a4, kl _ a5, ctx, msg, a6, a7, a8, kl _ a9⟩
  · obtain ⟨a1, a2, a3⟩ := h.tested i a e o (kt ▸ x)
    exact ⟨ko ▸ a1, fun j => (a2 j).mono (fun _ m => ko ▸ m) kl, kl _ a3⟩
theorem put_cases {n i gid p m x} (h : (s.put n i gid p).states[m]? = some x) :
    (m = n ∧ x = (i, gid, p)) ∨ (m ≠ n ∧ s.states[m]? = some x) := by
  by_cases e : m = n
  · subst e
    simp only [Front.put, List.getElem?_set_self'] at h
    cases e : s.states[m]? <;> simp [e] at h
    exact .inl ⟨rfl, h.symm⟩
  · exact .inr ⟨e, by simpa [Front.put, List.getElem?_set_ne (Ne.symm e)] using h⟩
theorem add_cases {i gid p m x} (h : (s.add i gid p).states[m]? = some x) :
    (m = s.states.length ∧ x = (i, gid, p)) ∨ s.states[m]? = some x := by
  simp only [Front.add, List.getElem?_append] at h
  split_ifs at h with c
  · exact .inr h
  · rw [List.getElem?_singleton] at h
    split_ifs at h; exact .inl ⟨by omega, (Option.some.inj h).symm⟩
theorem Records.add (h : Records g b γ s K) {i gid p} (l : s.loaded i = some gid) (hp : Holds g b K s.states.length i p) :
    Records g b γ (s.add i gid p) K := by
  refine ⟨h.true, h.loaded, fun n j gd q x => ?_, h.openedOnce, fun j a e x => ?_, h.written, h.testedOnce, h.tested⟩
  · rcases add_cases x with ⟨rfl, e⟩ | x
    · cases e; exact ⟨(h.loaded _ _ l).1, (h.loaded _ _ l).2, hp⟩
    · exact h.state _ _ _ _ x
  · obtain ⟨a1, a2, a3⟩ := h.opened j a e x
    exact ⟨a1, by simp only [Front.add, List.length_append]; omega, a3⟩
theorem Records.put (h : Records g b γ s K) {n i gid p p'} (l : s.states[n]? = some (i, gid, p)) (hp : Holds g b K n i p') :
    Records g b γ (s.put n i gid p') K := by
  refine ⟨h.true, h.loaded, fun m j gd q x => ?_, h.openedOnce, fun j a e x => ?_, h.written, h.testedOnce, h.tested⟩
  · rcases put_cases x with ⟨rfl, e⟩ | ⟨-, x⟩
    · cases e; exact ⟨(h.state _ _ _ _ l).1, (h.state _ _ _ _ l).2.1, hp⟩
    · exact h.state _ _ _ _ x
  · obtain ⟨a1, a2, a3⟩ := h.opened j a e x
    exact ⟨a1, by simpa only [Front.put, List.length_set] using a2, a3⟩
theorem Records.tests_sub (h : Records g b γ s K) {n} (x : n ∈ K.tests) : n ∈ K.opens := by
  obtain ⟨⟨i, a, e, o⟩, m, rfl⟩ := List.mem_map.1 x
  exact List.mem_map.2 ⟨_, (h.tested _ _ _ _ m).1, rfl⟩
theorem Records.reveal (h : Records g b γ s K) {n i gid a a' ctx msg} {e : Session G.r} (l : s.states[n]? = some (i, gid, .committed a))
    (an : a'.n = a.n) (ac : a'.cm = a.cm) (hc : e.cms i = a.cm) (lc : (Low.s (.session gid e.mu e.cms e.sum), e.ssid) ∈ K.log)
    (cx : ctx.length < 256) (mu : e.mu = muAt g b (format ctx msg))
    (lm : (Low.f (muIn g.f b.k.pk (format ctx msg)), head (g.f (muIn g.f b.k.pk (format ctx msg)))) ∈ K.log) :
    Records g b γ (s.bind n i gid a' e ctx msg) (K.write b.k.a.2 gid i a' e) := by
  obtain ⟨hi, rfl, t1, t2, t3⟩ := h.state _ _ _ _ l
  have lt : n < s.states.length := (List.getElem?_eq_some_iff.1 l).1
  refine ⟨h.true, h.loaded, fun m j gd q x => ?_, List.nodup_cons.2 ⟨(show a'.n ∉ _ from an ▸ t1 ▸ t3), h.openedOnce⟩,
    fun j a₁ e₁ x => ?_, fun p v x => ?_, h.testedOnce, fun j a₁ e₁ o x => ?_⟩
  · rcases put_cases (s := s) x with ⟨rfl, q⟩ | ⟨ne, x⟩
    · cases q; exact ⟨hi, rfl, an.trans t1, List.mem_cons_self .., fun y => t3 (h.tests_sub y)⟩
    · obtain ⟨a1, a2, a3⟩ := h.state _ _ _ _ x
      refine ⟨a1, a2, ?_⟩
      cases q with
      | committed c => exact ⟨a3.1, a3.2.1, fun y => (List.mem_cons.1 y).elim (fun y => ne (y.trans (an.trans t1))) a3.2.2⟩
      | revealed c d => exact ⟨a3.1, List.mem_cons_of_mem _ a3.2.1, a3.2.2⟩
      | flagged => exact a3
      | spent => trivial
  · have len : (s.bind n i gid a' e ctx msg).states.length = s.states.length := List.length_set
    rw [len]
    rcases List.mem_cons.1 x with q | x
    · cases q
      exact ⟨an ▸ ac ▸ t1 ▸ t2, by omega, hi, hc.trans ac.symm, lc, ctx, msg, cx, List.mem_cons_self .., mu, lm⟩
    · obtain ⟨a1, a2, a3, a4, a5, c, m, a6, a7, a8⟩ := h.opened j a₁ e₁ x
      exact ⟨a1, a2, a3, a4, a5, c, m, a6, List.mem_cons_of_mem _ a7, a8⟩
  · by_cases q : p = (gid, i, a'.sd)
    · subst q; simp only [Kept.write, update_self, Option.some.injEq] at x
      exact ⟨i, a', e, List.mem_cons_self .., rfl, x.symm⟩
    · simp only [Kept.write, update_of_ne q] at x
      obtain ⟨i₁, a₁, c₁, a1, a2⟩ := h.written p v x
      exact ⟨i₁, a₁, c₁, List.mem_cons_of_mem _ a1, a2⟩
  · obtain ⟨a1, a2, a3⟩ := h.tested j a₁ e₁ o x
    exact ⟨List.mem_cons_of_mem _ a1, fun j => (a2 j).mono (fun _ => List.mem_cons_of_mem _) fun _ => id, a3⟩
theorem Records.flag (h : Records g b γ s K) {n i gid a e pads bits} (l : s.states[n]? = some (i, gid, .revealed a e))
    (src : ∀ j, Source g b γ K j (e.cms j) (pads j)) (hb : ∀ k, bits k → (picksAt g b e pads k).isSome)
    (lg : (Low.s (labelOf e (picksAt g b e pads)), g.value (.s (labelOf e (picksAt g b e pads)))) ∈ K.log) :
    Records g b γ (s.put n i gid (.flagged a e (g.value (.s (labelOf e (picksAt g b e pads)))) (picksAt g b e pads) bits))
      (K.test (i, a, e, pads)) := by
  obtain ⟨hi, rfl, t1, t2, t3⟩ := h.state _ _ _ _ l
  refine ⟨h.true, h.loaded, fun m j gd q x => ?_, h.openedOnce, fun j a₁ e₁ x => ?_, h.written,
    List.nodup_cons.2 ⟨(show a.n ∉ _ from t1 ▸ t3), h.testedOnce⟩, fun j a₁ e₁ o x => ?_⟩
  · rcases put_cases (s := s) x with ⟨rfl, q⟩ | ⟨ne, x⟩
    · cases q; exact ⟨hi, rfl, t1, hb, pads, List.mem_cons_self .., rfl, rfl⟩
    · obtain ⟨a1, a2, a3⟩ := h.state _ _ _ _ x
      refine ⟨a1, a2, ?_⟩
      cases q with
      | committed c => exact a3
      | revealed c d => exact ⟨a3.1, a3.2.1, fun y => (List.mem_cons.1 y).elim (fun y => ne (y.trans t1)) a3.2.2⟩
      | flagged => obtain ⟨b1, b2, o, b3, b4⟩ := a3; exact ⟨b1, b2, o, List.mem_cons_of_mem _ b3, b4⟩
      | spent => trivial
  · obtain ⟨a1, a2, a3⟩ := h.opened j a₁ e₁ x
    exact ⟨a1, by simpa only [Front.put, List.length_set] using a2, a3⟩
  · rcases List.mem_cons.1 x with q | x
    · cases q; exact ⟨t2, src, lg⟩
    · exact h.tested j a₁ e₁ o x
/-- The pads that a Flag reads have a source, once the digests at the seeds are those of the session. -/
theorem Records.source (h : Records g b γ s K) {K₁ sds} {cms : G.Party → Dig} (o : Opens g K K₁ γ sds)
    (pass : (fun j => cmAt g K.written γ j (sds j)) = cms) (j) : Source g b γ K₁ j (cms j) (padsAt g K γ sds j) := by
  subst pass
  simp only [padsAt, padAt, cmAt]
  cases q : K.written (γ, j, sds j) with
  | some v =>
    obtain ⟨i₁, a₁, c₁, a1, a2, rfl⟩ := h.written _ v q
    obtain rfl : j = i₁ := congrArg (·.2.1) a2
    exact .inl ⟨a₁, c₁, o.1.fields.2.2.1 ▸ a1, rfl, rfl⟩
  | none => exact .inr ⟨sds j, o.2 j q, rfl⟩
theorem bitsAt_pick {i a picks u} (k : Fin G.r.K) (h : bitsAt b i a picks u k) : (picks k).isSome := by
  unfold bitsAt at h; cases e : picks k <;> simp_all
theorem Inv.move {s : All G} (h : Inv g s) {s' K'} (m : Move g s.1 s.2.1 s.2.2 s' K') : Inv g (s.1, s', K') := by
  obtain ⟨b, s, K⟩ := s
  have R : Records g b (gidOf g s) s K := h.records
  have busy {n : ℕ} {x} (e : s.states[n]? = some x) : s.asked = false → False := fun a => by
    have : s = .start := (h.fresh a).1
    rw [this] at e; simp [Front.start] at e
  have busy' {i x} (e : s.loaded i = some x) : s.asked = false → False := fun a => by
    have : s = .start := (h.fresh a).1
    rw [this] at e; cases e
  cases m with
  | idle => exact h
  | deal d a =>
    obtain ⟨e, e'⟩ : s = .start ∧ K = .empty := h.fresh a
    subst e e'
    refine ⟨nofun, ?_⟩
    constructor <;> simp [Front.start, Kept.empty, Kept.opens, Kept.tests]
  | load i d e c =>
    refine ⟨fun a => ?_, { R with loaded := fun j gd x => ?_ }⟩
    · have : s = .start := (h.fresh a).1
      rw [this] at e; cases e
    · by_cases q : j = i
      · subst q; simp only [update_self, Option.some.injEq] at x
        exact ⟨c, by simp [gidOf, show s.dealt = some d from e, x]⟩
      · exact R.loaded j gd (by simpa only [update_of_ne q] using x)
  | void i gid e => exact ⟨fun a => (busy' e a).elim, R.add e trivial⟩
  | commit i gid sw e =>
    refine ⟨fun a => (busy' e a).elim, (R.later (Grown.note K (.tok s.states.length)).later).add e ⟨rfl, List.mem_cons_self .., fun x => ?_⟩⟩
    obtain ⟨⟨j, a, c⟩, m, q⟩ := List.mem_map.1 x
    exact (R.opened j a c m).2.1.ne q
  | drop n i gid p K' e l => exact ⟨fun a => (busy e a).elim, (R.later l).put e trivial⟩
  | reveal n i gid a ctx msg cms sum sd y e cx hc =>
    have R' := R.later (grown_bindLog (K := K) b gid ctx msg cms sum).later
    exact ⟨fun a => (busy e a).elim, R'.reveal (a' := { a with sd := sd, y := y }) (e := sessionAt g b gid ctx msg cms sum) e rfl rfl hc
      (List.mem_cons_self ..) cx rfl (List.mem_cons_of_mem _ (mem_heard g (by simp [digest, muIn]) K))⟩
  | flag n i gid a c sds K₁ u e o pass =>
    obtain rfl : gid = gidOf g s := (R.state _ _ _ _ e).2.1
    exact ⟨fun a => (busy e a).elim, (R.later (o.1.trans (.note K₁ _)).later).flag e
      (fun j => (R.source o pass j).mono (fun _ => id) fun _ => List.mem_cons_of_mem _) bitsAt_pick (List.mem_cons_self ..)⟩
theorem Move.log (m : Move g b s K s' K') : ∀ e ∈ K.log, e ∈ K'.log := by
  cases m with
  | idle | deal | load | void => exact fun _ => id
  | commit => exact fun _ => List.mem_cons_of_mem _
  | drop _ _ _ _ _ _ l => exact l.fields.2.2.2.1
  | reveal => exact fun _ => (grown_bindLog b ..).mem
  | flag _ _ _ _ _ _ _ _ _ o => exact fun _ x => List.mem_cons_of_mem _ (o.1.mem x)
variable {μ : Masking G}
/-- A message makes a move. -/
theorem reply_move (hμ : μ.Keeps) (x) (s : All G) : ∀ r ∈ (fixed g (reply (masked μ) x s)).support,
    r.2.1 = s.1 ∧ Move g s.1 s.2.1 s.2.2 r.2.2.1 r.2.2.2 := by
  intro r h
  rcases x with (y | x) | x <;> rw [reply, fixed_map, PMF.mem_support_map_iff] at h <;> obtain ⟨y, hy, rfl⟩ := h
  exacts [⟨rfl, .idle⟩, ⟨rfl, .idle⟩, ⟨rfl, step_move _ hμ x y hy⟩]
theorem inv_reply (hμ : μ.Keeps) (x) {s : All G} (h : Inv g s) : ∀ r ∈ (fixed g (reply (masked μ) x s)).support, Inv g r.2 :=
  fun r hr => by
    obtain ⟨e, m⟩ := reply_move hμ x s r hr
    have := h.move m; rwa [← e] at this
theorem apart_reply (hμ : μ.Keeps) (x) (s : All G) : ∀ r ∈ (fixed g (reply (masked μ) x s)).support, r.2.2.2.Apart → s.2.2.Apart :=
  fun r hr a => a.of_sub (reply_move hμ x s r hr).2.log
theorem inv_start (b : Fixed G) : Inv g (b, .start, .empty) :=
  ⟨fun _ => ⟨rfl, rfl⟩, by constructor <;> simp [Front.start, Kept.empty, Kept.opens, Kept.tests]⟩
end AllLive.Proof
