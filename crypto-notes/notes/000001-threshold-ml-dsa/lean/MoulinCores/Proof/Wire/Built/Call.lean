import MoulinCores.Proof.Wire.Built.Step

/-! # Built messages: a call of the game, and the first Open on a view -/
noncomputable section
namespace MoulinCores.Wire.First.Built
open Common Common.KeyOnly Finset Function Classical Mid.Lift Ends Outer
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β : Type} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) (key : Key)
attribute [-instance] instDecidableEqSum

abbrev Said (R : Rings p) (β : Type) := β × Option ((l : Label R) × l.Msg) × Prop
def dress (μ : Name → Vec 6 Fq) (x : Call p) (o : Said R x.Reply × State R) : Said R x.Reply × Left R :=
  ((o.1.1, o.1.2.1.map (strip o.2.desk.book.requests μ x), o.1.2.2), o.2, moves μ x o.1.1)
def goL (named : ℕ → Named R) (pool : ℕ) (reply : Tag R) (u : Left R) (x : Call p) : Code R (Said R x.Reply × Left R) :=
  dress u.2 x <$> (First.move panel C C' N key (.call x (fun i => fit (named i)) pool reply) u.1).via read
def noted (M : Memo R) (x : Call p) (r : x.Reply) : Memo R := { M with requests := proposed M.requests x, terms := moves M.terms x r }
def tail (M : Memo R) (x : Call p) (o : Said R x.Reply) : Player R (Said R x.Reply × Memo R) :=
  match o.2.1 with
  | some ⟨.open a v, y⟩ => if (a, v) ∈ M.seen then pure (o, noted M x o.1) else do
      let M ← univ.toList.foldlM (fun M j => fetch j (.pool v.kit.1) (fun _ => {}) M >>= fetch j (.kit v.kit) fun _ => {}) (noted M x o.1)
      pure ((o.1, some ⟨.open a v, y - (0, if (0 - firstCell p.k v.mask) % 64 ≤ 32 then ∑ j, M.excess v.kit j else 0)⟩, o.2.2),
        { M with seen := insert (a, v) M.seen })
  | m => pure ((o.1, m.map (strip (proposed M.requests x) M.terms x), o.2.2), noted M x o.1)
def goR (named : ℕ → Named R) (pool : ℕ) (reply : Tag R) (M : Memo R) (x : Call p) : Player R (Said R x.Reply × Memo R) :=
  pass (.inr (.call x (fun i => fit (named i)) pool reply)) >>= tail M x

variable {panel C C' N key} {s s' : State R} {M M' : Memo R} {U T U' T' : Tb R} {j : p.Party}
theorem tail_other {x : Call p} {r : x.Reply} {l : Label R} (hl : ∀ a v, l ≠ .open a v) (m : l.Msg) (ok : Prop) :
    tail M x (r, some ⟨l, m⟩, ok) = pure ((r, some (strip (proposed M.requests x) M.terms x ⟨l, m⟩), ok), noted M x r) := by
  cases l with
  | «open» a v => exact (hl a v rfl).elim
  | _ => rfl
theorem admits_other {W : Desk R} (g) (x : Call p) : (other W g).Admits N x ↔ W.Admits N x := by
  cases x with
  | act n x => cases x <;> rfl
  | _ => rfl
theorem note_other (W : Desk R) (g named pool B) (x : Call p) (r : x.Reply) :
    (other W g).note named pool B x r = (other (W.note named pool B x r).1 g, (W.note named pool B x r).2) := by
  cases x with
  | act n x => cases x <;> cases r <;> rfl
  | _ => rfl
theorem note_fitted {W : Desk R} (h : Fitted W) (g : ℕ → Named R) (pool B) (x : Call p) (r : x.Reply) :
    Fitted (W.note (fun i => fit (g i)) pool B x r).1 := by
  cases x with
  | act n x => cases x <;> cases r <;> first | exact h | exact (h.name none g).name _ g
  | _ => exact h
theorem note_open {W : Desk R} {named pool B} {x : Call p} {r : x.Reply} (h : Says W.book B x r) {a v}
    (e : (W.note named pool B x r).2 = some (j, .open a v)) : ∃ n i ph, x = .act n (.release i j) ∧ W.book.phase j (n, i) = some (ph, v) := by
  cases x with
  | act n x =>
    cases r with
    | none => cases x <;> exact nomatch e
    | some r =>
      cases x with
      | top => cases e
      | «open» => simp only [Desk.note] at e; split at e <;> cases e
      | release i j' =>
        obtain ⟨w, a, b⟩ := h
        simp only [Desk.note, b, Option.map_some, Option.some.injEq, Prod.mk.injEq, Label.open.injEq] at e
        obtain ⟨rfl, -, rfl⟩ := e
        exact ⟨n, i, _, rfl, a⟩
      | _ => exact nomatch e
  | _ => exact nomatch e
theorem couple_bind {γ δ : Type} {Rel : α → β → Prop} {Rel₂ : γ → δ → Prop} {μ : PMF α} {μ' : PMF β} {f : α → γ} {g : β → PMF δ}
    (c : Coupled Rel 1 0 μ μ') (h : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (.pure (f a)) (g b)) : Coupled Rel₂ 1 0 (μ.map f) (μ'.bind g) :=
  coupled_seq c h

/-- The message or the test after the step of the book. `s` is the state after this step. -/
theorem after_step (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) {x : Call p} {r : x.Reply} (reply : Tag R)
    (h : Rel panel C C' N key (left s (noted M x r), U) ((noted M x r, s), T)) {sends : Option (p.Party × Label R)} (test)
    (sent : ∀ j a v, sends = some (j, .open a v) → s.desk.book.releases a j = some v ∧ ∃ z, Has T (v.kit.1, 0) z)
    (old : ∀ j a v, sends = some (j, .open a v) → ∃ W, Opens panel C W M.seen U T ∧ W.book.releases a j ≠ some v ∧
      ∀ n z, W.program n = some z → s.desk.program n = some z) :
    Coupled (Step panel C C' N key) 1 0
      (law (dress M.terms x <$> (sending panel C C' key r (lft s M) reply (toSend s.desk.book sends) test).via read) U)
      (law (sending panel C C' key r s reply (toSend s.desk.book sends) test >>= fun o => served panel C C' N key (tail M x o.1) o.2) T) := by
  have G : Good panel C C' N key s (noted M x r) T := h.2.2.1
  have tb : Tabs U T := h.2.1
  have rq : s.desk.book.requests = proposed M.requests x := G.requests.symm
  rcases e : toSend s.desk.book sends with _ | ⟨⟨j, l⟩, q⟩
  · rcases test with _ | ⟨a, j, v⟩
    · exact pure_step h (r, none, False)
    · simp only [Ends.sending, via_map, look, via_call, read, bind_map_left, tail, served_pure, bind_pure_comp, Functor.map_map, law_map, law_call]
      refine Coupled.map (((calm_call (z := .inr .tagKeys) trivial).run tb).mono ?_ le_rfl le_rfl)
      rintro ⟨K, U₁⟩ ⟨_, T₁⟩ ⟨rfl, k⟩
      have G := G.grow k.grows
      exact ⟨rfl, rfl, k.tabs, ⟨G.held.check .., G.fitted, G.born, G.requests, G.got, G.given, G.nonce, G.cached⟩,
        h.2.2.2.next k (fun _ _ e => e) fun _ _ _ e => e⟩
  obtain ⟨⟨_, _⟩, rfl, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, hq, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  simp only [Ends.sending, via_map, Functor.map_map, bind_map_left, lft_send, law_map, law_seq]
  simp only [State.send]
  by_cases hl : ∀ a v, l ≠ .open a v
  · refine couple_bind (send_other panel C C' tb _ _ _ _ _ j hl) ?_
    rintro ⟨m, U₁⟩ ⟨_, T₁⟩ ⟨rfl, k⟩
    have G := G.grow k.grows
    rw [tail_other hl, ← rq]
    exact Coupled.pure ⟨rfl, rfl, k.tabs, ⟨G.held, G.fitted, G.born, G.requests, G.got, G.given, G.nonce, G.cached⟩,
      h.2.2.2.next k (fun _ _ e => e) fun _ _ _ e => e⟩
  obtain ⟨a, v, rfl⟩ : ∃ a v, l = .open a v := by simpa using hl
  obtain ⟨rel, z, hz⟩ := sent j a v rfl
  obtain ⟨W, op, fresh, pr⟩ := old j a v rfl
  obtain ⟨-, hj, n₀, -, -, hk⟩ := G.held.sender (l := .open a v) rel hq
  obtain ⟨⟨n₁, made⟩, -, c, un, -, sg⟩ := hk trivial
  obtain ⟨c', hc⟩ := G.born _ made
  obtain rfl : c = c' := by
    obtain ⟨r', a₁, a₂⟩ := Option.map_eq_some_iff.1 hc
    exact un.unique ((Prod.mk.inj a₂).2 ▸ Book.At.under a₁)
  have cr : s.desk.crew q (.open a v) = c := crewOf_under un (.inr ⟨_, _, rfl⟩)
  replace hj : j ∈ p.signers c \ C := sg ▸ hj
  have ky : s.desk.book.key ≠ none := G.held.kept.active j a.1 (by
    have := Outer.Sent.passed (l := .release a v) G.held.sound rel
    rw [show (base s.desk).book.status j a.1 = _ from this]; simp)
  rw [cr]
  by_cases sn : (a, v) ∈ M.seen
  · obtain ⟨c₀, k, π, π', o₀, t₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := (op a v).2 sn
    obtain rfl : c₀ = c := (Prod.mk.inj (Option.some.inj ((pr _ _ h₁).symm.trans hc))).2
    refine couple_bind (send_open (Rel := fun r r' => r.1 = r'.1 ∧ Keep U T r.2 r'.2) panel C C' tb _ _ _ _ _ j a v
      fun U' T' o t _ y kp e₁ e₂ _ => ?_) ?_
    · obtain rfl : o₀ = o := Option.some.inj ((kp.grows _ _ h₄).symm.trans e₁)
      obtain rfl : t₀ = t := Option.some.inj ((kp.grows _ _ h₅).symm.trans e₂)
      rw [ro_some _ ((kp.opens a v).1.trans h₃), ro_some _ ((kp.opens a v).2.trans h₂), PMF.pure_map, PMF.pure_map]
      refine Coupled.pure ⟨?_, kp⟩
      dsimp only
      rw [h₇ j (mem_erase.2 ⟨by rintro rfl; exact fresh h₆, hj⟩)]; abel
    · rintro ⟨m, U₁⟩ ⟨_, T₁⟩ ⟨rfl, k⟩
      simp only [tail, if_pos sn]
      exact pure_step (h.keep k) _
  refine couple_bind (send_open (Rel := fun r r' => ∃ (o : PoolPads R) (t : KitPads R) (z' : Hidden R),
      r.1 = r'.1 - (0, theta R v * ∑ l ∈ p.signers c \ C, toward panel C c o t l) ∧ Tabs r.2 r'.2 ∧ Grows T r'.2 ∧
      r'.2 (.inr (.hands (.pool v.kit.1))) = some o ∧ r'.2 (.inr (.hands (.kit v.kit))) = some t ∧ Has r'.2 v.kit z' ∧
      Opens panel C s.desk (insert (a, v) M.seen) r.2 r'.2) panel C C' tb _ _ _ _ _ j a v fun U' T' o t z' y kp e₁ e₂ has => ?_) ?_
  · have u₀ := (kp.opens a v).1.trans ((op a v).1 sn).1
    have t₀ := (kp.opens a v).2.trans ((op a v).1 sn).2
    obtain ⟨Δ, d₁, d₂⟩ := exists_star (p.signers c \ C) hj fun l => ((0, theta R v * toward panel C c o t l) : Twin R)
    rw [ro_none _ u₀, ro_none _ t₀, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((flip_unif (f := (· + Δ)) (Equiv.addRight Δ).bijective).mono ?_ le_rfl le_rfl)
    rintro _ π rfl
    have g := grows_new t₀ π
    have op' := (h.2.2.2.next kp (fun _ _ e => e) fun _ _ _ e => e : Opens panel C s.desk M.seen U' T')
    refine ⟨o, t, z', ?_, ⟨fun y hy => ?_, fun n => ?_, fun κ => ?_⟩, fun y w e => g _ _ (kp.grows _ _ e), g _ _ e₁, g _ _ e₂, has.grow g, fun a' v' => ?_⟩ <;>
      dsimp only [comp_def]
    · rw [padSum, d₂, ← add_sum_erase _ _ hj, mul_add, mul_sum]
      refine Prod.ext ?_ ?_ <;> simp only [padSum, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, sum_const_zero] <;> ring
    · rw [update_of_ne (by rintro rfl; exact hy), update_of_ne (by rintro rfl; exact hy), kp.tabs.plain y hy]
    · rw [update_of_ne (by simp), update_of_ne (by simp), kp.tabs.pool]
    · rw [update_of_ne (by simp), update_of_ne (by simp), kp.tabs.kit]
    · by_cases w : (a', v') = (a, v)
      · cases w
        exact ⟨fun n => (n (.inl rfl)).elim, fun _ => ⟨c, j, π, π + Δ, o, t, hc, by simp, by simp, g _ _ e₁, g _ _ e₂, rel, fun l hl => d₁ π l hl⟩⟩
      · rw [update_of_ne (by simpa using w), update_of_ne (by simpa using w)]
        refine ⟨fun n => (op' a' v').1 fun z => n (.inr z), fun z => ?_⟩
        obtain ⟨c₀, k, π₀, π', o₀, t₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := (op' a' v').2 (z.resolve_left w)
        exact ⟨c₀, k, π₀, π', o₀, t₀, h₁, h₂, h₃, g _ _ h₄, g _ _ h₅, h₆, h₇⟩
  · rintro ⟨_, U₁⟩ ⟨m, T₁⟩ ⟨o, t, z', rfl, tb₁, g, e₁, e₂, has, op₁⟩
    obtain ⟨s₂, M₂, l₂, G₂, nr, mm, -, all⟩ := fetch_all univ.toList (G.grow g) n₁ n₀ e₁ e₂ (hz.grow g) has
    have hc₂ : s₂.desk.program v.kit.1 = some (.kits, c) := by rw [nr]; exact hc
    have ex : (if (0 - firstCell p.k v.mask) % 64 ≤ 32 then ∑ i, M₂.excess v.kit i else 0) = theta R v * ∑ l ∈ p.signers c \ C, toward panel C c o t l := by
      have : ∑ i, M₂.excess v.kit i = ∑ l ∈ p.signers c \ C, toward panel C c o t l := by
        rw [← sum_subset (subset_univ ((panel c \ p.signers c) \ C)) fun i _ hi => excess_zero G₂ hc₂ hi]
        simp only [toward]
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        have := all i (by simp) c ⟨hi, ky, hc, by rintro _ ⟨⟩; exact made⟩
        exact excess_eq hs G₂ e₁ e₂ hc₂ this.1 this.2
      rw [this, theta]; split_ifs <;> simp
    have m' : M₂.given = M.given ∧ M₂.terms = moves M.terms x r ∧ M₂.seen = M.seen := by rw [mm]; exact ⟨rfl, rfl, rfl⟩
    simp only [tail, if_neg sn, served_seq, law_seq, keep, Label.shown]
    erw [l₂]
    rw [PMF.pure_bind, ex]
    refine Coupled.pure ⟨rfl, ?_, tb₁, ⟨G₂.held, G₂.fitted, G₂.born, G₂.requests, G₂.got, G₂.given, G₂.nonce, G₂.cached⟩, ?_⟩
    · rw [nr]; simp only [dress, left, lft, other, m'.1, m'.2.1]
    · rw [nr]; dsimp only; rw [m'.2.2]; exact op₁

theorem step_call (ok : p.Ok) (hC : #C ≤ p.f) (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) (h : Rel panel C C' N key (left s M, U) ((M, s), T))
    (named pool reply) (x : Call p)
    (drawn : ∀ n i j ph v, x = .act n (.release i j) → s.desk.book.phase j (n, i) = some (ph, v) → ∃ z, Has T (v.kit.1, 0) z) :
    Coupled (Step panel C C' N key) 1 0 (law (goL panel C C' N key named pool reply (left s M) x) U)
      (law (served panel C C' N key (goR named pool reply M x) s) T) := by
  have G : Good panel C C' N key s M T := h.2.2.1
  have tb : Tabs U T := h.2.1
  rw [show left s M = (lft s M, M.terms) from rfl]
  simp only [goL, goR, served_seq, pass, serve_call, gameHost, Ends.move_call]
  by_cases ad : s.desk.Admits N x
  swap
  · rw [if_neg ad, if_neg (show ¬ (lft s M).desk.Admits N x from mt (admits_other M.given x).1 ad)]
    have : noted M x (Call.refuse x) = M ∧ moves M.terms x (Call.refuse x) = M.terms := by
      cases x with
      | propose => exact (ad trivial).elim
      | act n x => cases x <;> exact ⟨rfl, rfl⟩
      | _ => exact ⟨rfl, rfl⟩
    simp only [pure_bind, tail, this.1, via_pure, map_pure, dress, this.2]
    exact pure_step h _
  have en := ((((G.held.step (key := key) ok hC x ad (fun i => fit (named i)) pool).and (goes_of_ends (facts (N := N) x) _)).and
    (goes_of_ends (step_requests C N x _) _)).and (goes_of_ends (step_made C N x _) _)).ends (Ends.hashWith (R := R))
  rw [if_pos ad, if_pos (show (lft s M).desk.Admits N x from (admits_other M.given x).2 ad)]
  simp only [via_bind, (calm_early key _ _).via, _root_.map_bind, bind_assoc, law_seq, lft_book]
  refine coupled_seq (Pads.coupled_and ((calm_early key _ s.vault).run tb) (en.support _ T)) ?_
  rintro ⟨⟨⟨r, B⟩, V⟩, U₁⟩ ⟨_, T₁⟩ ⟨⟨rfl, k⟩, ⟨⟨⟨bk, mv⟩, -, sy⟩, rq⟩, made⟩
  dsimp only at bk mv sy rq made k ⊢
  rw [show (lft s M).desk = other s.desk M.given from rfl, note_other]
  have fit' := note_fitted G.fitted named pool B x r
  have opn {j a v} (e) := note_open (W := s.desk) (named := fun i => fit (named i)) (pool := pool) (j := j) (a := a) (v := v) sy e
  generalize s.desk.note (fun i => fit (named i)) pool B x r = W at *
  obtain ⟨W, sends⟩ := W
  dsimp only at bk mv fit' opn ⊢
  subst bk
  let s₁ : State R := ⟨W, V, noiseAfter s.vault V s.noise x, s.kept⟩
  have op : Opens panel C s.desk M.seen U₁ T₁ := h.2.2.2.next k (fun _ _ e => e) fun _ _ _ e => e
  have h₁ : Rel panel C C' N key (left s₁ (noted M x r), U₁) ((noted M x r, s₁), T₁) := by
    refine ⟨rfl, k.tabs, ⟨mv.held, fit', fun κ e => ?_, (congrArg (proposed · x) G.requests).trans rq.symm, fun j y => ?_, G.given, G.nonce,
      fun j y d hy e => (G.cached j y d hy e).next hy G.held (s' := s₁) mv.stays k.grows⟩,
      h.2.2.2.next k (fun _ _ => program_stays mv.stays) fun a j v e => (mv.change.sent j (.release a v)).2 (.inl e)⟩
    · have old (e : .kit κ ∈ s.desk.book.made) := let ⟨c, z⟩ := G.born κ e; (⟨c, program_stays mv.stays z⟩ : ∃ c, W.program κ.1 = some (Program.kits, c))
      rcases made with z | ⟨n, q, y, a, ⟨i, -, b⟩, z⟩
      · exact old (z ▸ e)
      · rcases (z ▸ e : .kit κ ∈ insert y s.desk.book.made) with rfl | e
        · refine ⟨q.crew, program_stays mv.stays ?_⟩
          split at b
          · obtain ⟨_, -, b⟩ := b; cases b
          · cases b
          · next pg => cases b; exact Option.map_eq_some_iff.2 ⟨q, a, by rw [pg]⟩
        · exact old e
    · show (j, y) ∈ W.deposited ↔ _
      rw [mv.same.2.2]; exact G.got j y
  have := after_step (sends := sends) hs reply h₁ (testing W.book x r)
    (fun j a v e => ⟨(mv.change.sent j (.release a v)).2 (.inr (by rw [e]; rfl)),
      let ⟨n, i, ph, a₁, a₂⟩ := opn e; let ⟨z, hz⟩ := drawn n i j ph v a₁ a₂; ⟨z, hz.grow k.grows⟩⟩)
    fun j a v e => ⟨s.desk, op, mv.change.once j (.release a v) (by rw [e]; rfl), fun _ _ => program_stays mv.stays⟩
  rw [law_seq] at this
  exact this

end MoulinCores.Wire.First.Built
