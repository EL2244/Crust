import MoulinHelped.Adaptive.OnBytes.Proof.LinkActLater
/-! # A reply keeps the links of the first replies, the seals and the rounds -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (leaves_bind leaves_map leaves_true)
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l L : Link G} {c : ℕ}
namespace Late

theorem hush_facts (x : Cut G) (s' : Wires G) (common) : Hush k g (l.facts x s' common) := by
  unfold Link.facts; split_ifs
  exacts [hush_map (hush_soft trivial), hush_pure, hush_pure]
theorem walks_then {α β : Type} {p : W G α} {f : α → W G β} {P : Option β × Wires G → Mach G → Prop} {Q : Option α × Wires G → Mach G → Prop}
    (h : Walks k g Q (p s) σ) (none' : ∀ s' σ', Q (none, s') σ' → P (none, s') σ')
    (u : ∀ a s' σ', Q (some a, s') σ' → Walks k g P (f a s') σ') : Walks k g P ((p >>= f) s) σ :=
  walks_bind (walks_mono h fun y σ' r => by rcases y with ⟨_ | a, s'⟩; exacts [none' _ _ r, u a s' σ' r])
/-- The steps and the watch stand still but for the seals, where owing may add the link. -/
def Owes (l₁ l' : Link G) (σ σ' : Mach G) : Prop := σ'.1.1 = σ.1.1 ∧ σ'.2.firsts = σ.2.firsts ∧ σ'.2.seconds = σ.2.seconds ∧
  σ'.2.wides = σ.2.wides ∧ σ'.2.pads = σ.2.pads ∧
  (σ'.2.seals = σ.2.seals ∧ l'.ctx = l₁.ctx ∨ ∃ L₀ : Link G, σ'.2.seals = L₀ :: σ.2.seals ∧ L₀.first = l₁.first ∧ L₀.ctx = l'.ctx ∧ l₁.attempts = 0 ∧ l₁.n = 19)
theorem owes_alike {l₁ l' : Link G} {σ₀ σ₁ σ₂ : Mach G} (a : Alike σ₀ σ₁) (h : Owes l₁ l' σ₁ σ₂) : Owes l₁ l' σ₀ σ₂ := by
  obtain ⟨a1, a2⟩ := a; simp only [mu, Prod.mk.injEq] at a2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1.trans a1, h2.trans a2.1, h3.trans a2.2.1, h4.trans a2.2.2.1, h5.trans a2.2.2.2.2, ?_⟩
  rw [← a2.2.2.2.1]; exact h6
theorem owes_of_alike {l₁ : Link G} {σ₀ σ₁ : Mach G} (a : Alike σ₀ σ₁) : Owes l₁ l₁ σ₀ σ₁ := by
  obtain ⟨a1, a2⟩ := a; simp only [mu, Prod.mk.injEq] at a2
  exact ⟨a1, a2.1, a2.2.1, a2.2.2.1, a2.2.2.2.2, .inl ⟨a2.2.2.2.1, rfl⟩⟩
theorem walks_owing (l₁ : Link G) (r : Broadcast G) (s₁ : Wires G) (σ₁ : Mach G) :
    Walks k g (fun (y : Option (Link G) × Wires G) σ' => y.2 = s₁ ∧ (y.1 = none → Alike σ₁ σ') ∧ ∀ l' ∈ y.1,
      Owes l₁ l' σ₁ σ' ∧ ∃ ctx owed extra, l' = { l₁ with ctx := ctx, owed := owed, extra := extra }) (l₁.owing r s₁) σ₁ := by
  unfold Link.owing
  split_ifs with h1 h2 h3
  · refine walks_then (hush_hash (k := k) (g := g) _ _ s₁ σ₁) (fun _ _ r => ⟨r.1, fun _ => r.2.1, nofun⟩) fun ctx s' σ₂ r => ?_
    obtain ⟨rfl, a₂, -⟩ := r
    intro y σ₃ d
    refine ⟨rfl, nofun, fun l' e => ?_⟩
    obtain rfl := Option.some.inj e
    have g3 : σ₃.1 = σ₂.1 := d.1
    refine ⟨owes_alike a₂ ⟨congrArg (·.1) g3, ?_, ?_, ?_, ?_, .inr ⟨{ l₁ with ctx := ctx }, ?_, rfl, rfl, h1.2.1, h1.1⟩⟩, ctx, y, l₁.extra, rfl⟩
    all_goals rw [d.2]; rfl
  · refine ⟨rfl, nofun, fun l' e => ?_⟩
    obtain rfl := Option.some.inj e
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, l₁.ctx, l₁.owed, _, rfl⟩
  · intro y σ' d
    refine ⟨rfl, nofun, fun l' e => ?_⟩
    obtain rfl := Option.some.inj e
    exact ⟨owes_of_alike (l₁ := l₁) ⟨does_core d trivial, does_mu d⟩, l₁.ctx, l₁.owed, _, rfl⟩
  · refine ⟨rfl, nofun, fun l' e => ?_⟩
    obtain rfl := Option.some.inj e
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, l₁.ctx, l₁.owed, l₁.extra, rfl⟩
theorem fast_settle_len [Bad] (c : ℕ) (x : Vals) (p : PostCommit G Unit) :
    ∀ s : State G, Leaves (fun r => r.2.runs.length = s.runs.length) (State.fastSettle bared c x p s) := by
  induction p with
  | ask z k ih =>
    intro s; rw [State.fastSettle]
    rcases s.runs[c]? with _ | a
    · exact rfl
    · exact leaves_bind (serve_runs s a z) fun r e => by have := ih r.1 r.2; rwa [e] at this
  | send f k ih =>
    intro s; rw [State.fastSettle]
    rcases s.runs[c]? with _ | a
    · exact rfl
    · show Leaves _ (_ <$> State.bare a f x s)
      unfold State.bare State.formed
      split_ifs <;> exact List.length_set ..
  | _ => exact fun s => rfl
theorem fast_len {e r v} {z z' : Stand G} {y} (h : Moves g (.fastNext e r v) z y z') : z'.s.runs.length = z.s.runs.length := by
  refine of_leaves _ (P := fun y : _ × Stand G => y.2.s.runs.length = z.s.runs.length) ?_ _ h
  letI := Bad.of z.fallen
  show Leaves _ (fastStep e (.inr r) v z)
  unfold fastStep
  refine leaves_map' (P := fun y : _ × State G => y.2.runs.length = z.s.runs.length) ?_ fun _ h => h
  simp only [State.answer]
  rcases h1 : z.s.runs[e]? with _ | a <;> rcases h2 : z.s.fast.waits.lookup e with _ | kk
  all_goals first | exact rfl | skip
  have := fast_settle_len e v (kk r 0) { z.s with
    runs := z.s.runs.set e { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, fast.waits := z.s.fast.waits.filter (·.1 ≠ e) }
  simp only [List.length_set] at this
  exact this
theorem note_step {l' : Link G} {r p y} (d : Does k g (.step l' r p) σ y σ') :
    σ'.2.seals = σ.2.seals ∧ σ'.2.pads = (if (y matches .sent _) ∧ l'.party ∈ l'.task.signers ∧ l'.fast then
      ((l'.runBelow.getRight?.bind fun e => nextDg σ.1.1 e r).map (l', ·)).toList else []) ++ σ.2.pads := by
  rw [d.2]; constructor
  · simp only [Watch.note]; rcases l'.runBelow with e | e <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> rfl
  · by_cases f : l'.fast <;> rcases hb : l'.runBelow with e | e <;> rcases y with _ | b | _ | _ <;>
      by_cases h : l'.party ∈ l'.task.signers <;> simp [Watch.note, shortOf, sentOf, f, hb, h, Option.filter]
/-- The ctx clause of Later, carried from σ to σ₇. -/
theorem ctx_next {σ₇ : Mach G} {l' : Link G} {y : ℕ × SessionId G × Link G} (h : σ.2.Later y l) (q : y.1 = l.first)
    (sl : (σ₇.2.seals = σ.2.seals ∧ l'.ctx = l.ctx) ∨ ∃ L₀ : Link G, σ₇.2.seals = L₀ :: σ.2.seals ∧ L₀.first = l.first ∧ L₀.ctx = l'.ctx ∧ l.attempts = 0 ∧ l'.n = 19) :
    l'.ctx = (σ₇.2.seals.find? (·.first = y.1)).elim [] (·.ctx) := by
  rcases sl with ⟨e, e'⟩ | ⟨L₀, e, e', e'', -, -⟩
  · rw [e, e']; exact h.2.2.2.2.2.2.2.2.2.2.2.2
  · rw [e, List.find?_cons, q, e']; simp [e'']
theorem seal_off {σ₇ : Mach G} {l' : Link G} (sl : (σ₇.2.seals = σ.2.seals ∧ l'.ctx = l.ctx) ∨ ∃ L₀ : Link G, σ₇.2.seals = L₀ :: σ.2.seals ∧ L₀.first = l.first ∧
    L₀.ctx = l'.ctx ∧ l.attempts = 0 ∧ l'.n = 19) (e' : ℕ) (q : e' ≠ l.first) : σ₇.2.seals.find? (·.first = e') = σ.2.seals.find? (·.first = e') := by
  rcases sl with ⟨e, -⟩ | ⟨L₀, e, e₁, -, -, -⟩
  · rw [e]
  · rw [e, List.find?_cons, e₁]; simp [Ne.symm q]
theorem seal_next {σ₇ : Mach G} {l' : Link G} (t : Lat s σ) (m : s.links[c]? = some l) (f : L.first = l.first) (a : L.attempts = l.attempts)
    (ln : l.n ≤ L.n) (Ln : l'.n = 19 → L.n = 19)
    (sl : (σ₇.2.seals = σ.2.seals ∧ l'.ctx = l.ctx) ∨ ∃ L₀ : Link G, σ₇.2.seals = L₀ :: σ.2.seals ∧ L₀.first = l.first ∧ L₀.ctx = l'.ctx ∧ l.attempts = 0 ∧ l'.n = 19) :
    ∀ l'' ∈ σ₇.2.seals, ∀ x ∈ s.links.set c L, x.attempts = 0 → x.first = l''.first → 19 ≤ x.n := by
  intro l'' ml x mx ax fx
  rcases sl with ⟨hs, -⟩ | ⟨L₀, hs, f₀, -, a0, n19⟩
  · rw [hs] at ml; exact seal_set t m f a ln l'' ml x mx ax fx
  · rw [hs] at ml
    rcases List.mem_cons.1 ml with rfl | ml
    · obtain ⟨n, u⟩ := List.getElem?_of_mem mx
      rcases get_set m u with ⟨-, rfl⟩ | ⟨d, u⟩
      · rw [Ln n19]
      · exact (d (t.2.2.2.2 _ _ _ _ u m ax a0 (fx.trans f₀))).elim
    · exact seal_set t m f a ln l'' ml x mx ax fx
theorem lat_after {σ₆ σ₇ : Mach G} {s₂ : Wires G} {l' : Link G} {r p y} (i : Inv k g s σ) (t : Lat s σ) (m : s.links[c]? = some l) (o : l.isOpen)
    (nr : σ₆.1.1 = σ.1.1 ∧ σ₆.2.firsts = σ.2.firsts ∧ σ₆.2.seconds = σ.2.seconds ∧ σ₆.2.wides = σ.2.wides ∧ σ₆.2.pads = σ.2.pads)
    (sl : (σ₆.2.seals = σ.2.seals ∧ l'.ctx = l.ctx) ∨ ∃ L₀ : Link G, σ₆.2.seals = L₀ :: σ.2.seals ∧ L₀.first = l.first ∧ L₀.ctx = l'.ctx ∧ l.attempts = 0 ∧ l'.n = 19)
    (d : Does k g (.step l' r p) σ₆ y σ₇)
    (h1 : l'.first = l.first ∧ l'.party = l.party ∧ l'.seeds = l.seeds ∧ l'.runBelow = l.runBelow ∧ l'.attempts = l.attempts ∧ l'.n = l.n + 1)
    (h2 : l.n ≠ 0 → l'.sid = l.sid ∧ l'.keys = l.keys ∧ l'.runs = l.runs ∧ l'.apart = l.apart ∧ l'.rid = l.rid)
    (h3 : l.n = 0 → l'.rid = some (ridOf l'.task r)) (h4 : l.n ≠ 1 → l'.ditherSalt = l.ditherSalt)
    (h5 : ¬ (l.n + 1 = 23 ∧ l.task matches .keygen _) → l'.wide = l.wide)
    {n₁ n₂ : ℕ} (b₁ : n₁ = σ₆.1.1.s.runs.length) (b₂ : n₂ = σ₇.1.1.s.runs.length)
    (f : face L = face { l' with runBelow := if n₁ < n₂ then .inr n₁ else l'.runBelow })
    (e₁ : ∀ L, s₂.links.set c L = s.links.set c L) (r₂ : s₂.rounds = σ₇.2.pads.map (·.1))
    (fn : L.n = if n₁ < n₂ ∧ l.task.slots ≠ 0 then 17 else l'.n) : Lat { s₂ with links := s₂.links.set c L } σ₇ := by
  subst b₁ b₂
  have e := e₁ L
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨n1, n2, n3, n4, n5⟩ := nr
  have ml := List.mem_of_getElem? m
  have R := (i.2 l ml).2
  have go := d.1.2
  have sl₇ : (σ₇.2.seals = σ.2.seals ∧ l'.ctx = l.ctx) ∨ ∃ L₀ : Link G, σ₇.2.seals = L₀ :: σ.2.seals ∧ L₀.first = l.first ∧ L₀.ctx = l'.ctx ∧ l.attempts = 0 ∧ l'.n = 19 := by
    rw [(note_step d).1]; exact sl
  have fL : L.first = l'.first ∧ L.rid = l'.rid ∧ L.attempts = l'.attempts ∧ L.ctx = l'.ctx :=
    ⟨congrArg (·.1) f, congrArg (·.2.1) f, congrArg (·.2.2.2.2.2.2.2.2.2.2.2.2) f, congrArg (·.2.2.2.2.2.2.2.2.2.2.2.1) f⟩
  rcases hb : l.runBelow with e₀ | e₀ <;> rw [hb] at R a4 <;> rw [a4] at go <;> simp only [Sum.elim_inl, Sum.elim_inr] at R go
  swap
  · obtain ⟨a, ma, -, -, -, -, ⟨pa, -⟩, -⟩ := R
    have three : 3 ≤ passAt l.task := by cases l.task <;> simp only [passAt] <;> first | omega | (split_ifs <;> omega)
    obtain ⟨b1, b2, b3, b4, b5⟩ := h2 (by omega)
    have w := h5 fun u => by
      rcases ht : l.task with ρ | _ | _ <;> rw [ht] at u pa <;> simp [passAt] at u pa
      omega
    have gr : ¬ σ₆.1.1.s.runs.length < σ₇.1.1.s.runs.length := by
      by_cases fa : l'.fast
      · rw [if_pos fa] at go; obtain ⟨v, go⟩ := go; rw [fast_len go]; exact lt_irrefl _
      · rw [if_neg fa] at go; rw [next_len go]; exact lt_irrefl _
    have fw : (σ₇.2.firsts, σ₇.2.seconds, σ₇.2.wides) = (σ₆.2.firsts, σ₆.2.seconds, σ₆.2.wides) := by
      rw [d.2]; simp only [Watch.note, a4, Sum.elim_inr]
    simp only [Prod.mk.injEq] at fw
    have fc : face L = face l' := by rw [f]; simp only [if_neg gr]
    by_cases at0 : l.attempts = 0
    · refine lat_update t m at0 (fL.2.2.1.trans (a5.trans at0)) (fL.1.trans a1) (fun y my => by rw [fw.1, n2]; exact my)
        (fun y my => .inl (by rw [fw.1, n2] at my; exact my)) (fun e' ne => ⟨by rw [fw.2.1, n3], by rw [fw.2.2, n4], seal_off sl₇ e' ne⟩)
        (fun y my q => ?_) (fun u => ?_) e r₂ (seal_next t m (fL.1.trans a1) (fL.2.2.1.trans a5) (by rw [fn, if_neg fun u => gr u.1]; omega)
          (fun _ => by rw [fn, if_neg fun u => gr u.1]; assumption) sl₇)
      · have h := mine t m at0 (by rw [fw.1, n2] at my; exact my) q
        obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13⟩ := h
        simp only [face, Prod.mk.injEq] at fc
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, -⟩ := fc
        refine ⟨c1 ▸ a1.trans u1, c2 ▸ b5.trans u2, u3, c3 ▸ a2.trans u4, c4 ▸ b1.trans u5, c5 ▸ b2.trans u6, c6 ▸ b3.trans u7, c7 ▸ a3.trans u8,
          c8 ▸ b4.trans u9, ?_, ?_, ?_, c12 ▸ ctx_next ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13⟩ q sl₇⟩
        · rw [c9, h4 (by omega), fw.2.1, n3]; exact u10
        · rw [c10, w, fw.2.2, n4]; exact u11
        · intro w' hw; rw [fw.2.2, n4] at hw; rw [c11, a4, ← hb]; exact u12 w' hw
      · obtain ⟨y, my, h⟩ := t.2.2.2.1 l ml at0 (by rw [← b5, ← fL.2.1]; exact u)
        exact ⟨y, by rw [fw.1, n2]; exact my, h.1.symm⟩
    · have t' : Lat { s₂ with links := s₂.links.set c L, rounds := s.rounds } σ :=
        lat_signing t m at0 (by rw [fL.2.2.1, a5]; exact at0) (by simpa using e) rfl
      refine lat_pads t' ?_ rfl r₂
      rw [fw.1, fw.2.1, fw.2.2, n2, n3, n4]
      rcases sl₇ with ⟨sl, -⟩ | ⟨-, -, -, -, a0, -⟩
      · rw [sl]
      · exact (at0 a0).elim
  obtain ⟨rfl, -, R⟩ := R
  obtain ⟨a, -, W, lp, n0, -, -, salt, sec, wn, wl, -, -⟩ := R o
  have at0 : l.attempts = 0 := W.2.2.2.1
  obtain ⟨named, dd, v, go⟩ := go
  have run := reply_goes go
  rw [← n3] at salt sec; rw [← n4] at wl
  have fs : σ₇.2.firsts = if l.n = 0 then (l.first, ridOf l'.task r, l') :: σ₆.2.firsts else σ₆.2.firsts := by
    rw [d.2]; simp only [Watch.note, a4, Sum.elim_inl, a6]; split_ifs <;> first | rfl | omega
  have ss : σ₇.2.seconds = if l.n = 1 then (l.first, l') :: σ₆.2.seconds else σ₆.2.seconds := by
    rw [d.2]; simp only [Watch.note, a4, Sum.elim_inl, a6]; split_ifs <;> first | rfl | omega
  have ws : σ₇.2.wides = l'.wide.toList.map (l.first, ·, goesOn σ₆.1.1 l.first r p) ++ σ₆.2.wides := by
    rw [d.2]; simp only [Watch.note, a4, Sum.elim_inl, a6]; split_ifs <;> rfl
  have salt' : l'.ditherSalt = (σ₇.2.seconds.lookup l.first).elim [] (·.ditherSalt) := by
    rw [ss]; split_ifs with u
    · rw [List.lookup_cons_self]; rfl
    · rw [h4 u, salt]
  have wide' : σ₇.2.wides.lookup l.first = l'.wide.map (·, goesOn σ₆.1.1 l.first r p) := by
    rw [ws]; rcases l'.wide with _ | x
    exacts [wl, List.lookup_cons_self]
  have tail {y : ℕ × SessionId G × Link G} (q : y.1 = l.first) (u : l'.rid = some y.2.1 ∧ y.2.1.1 = y.2.2.task ∧ l'.party = y.2.2.party ∧ l'.sid = y.2.2.sid ∧
      l'.keys = y.2.2.keys ∧ l'.runs = y.2.2.runs ∧ l'.seeds = y.2.2.seeds ∧ l'.apart = y.2.2.apart)
      (cx : l'.ctx = (σ₇.2.seals.find? (·.first = y.1)).elim [] (·.ctx)) : σ₇.2.Later y L := by
    refine later_face ?_ f
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := u
    refine ⟨a1.trans q.symm, u1, u2, u3, u4, u5, u6, u7, u8, q ▸ salt', ?_, fun w hw => ?_, cx⟩
    · rw [q, wide']; show l'.wide = _; cases l'.wide <;> rfl
    · rw [q, wide'] at hw
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hw
      show (if _ then _ else l'.runBelow) = _
      rw [a4]; exact run
  have pd₇ : σ₇.2.pads = σ₆.2.pads := by
    rw [(note_step d).2]; simp only [a4, Sum.getRight?_inl, Option.bind_none, Option.map_none, Option.toList_none, ite_self, List.nil_append]
  refine lat_update t m at0 (fL.2.2.1.trans (a5.trans at0)) (fL.1.trans a1) (fun y my => ?_) (fun y my => ?_) (fun e' n => ⟨?_, ?_, seal_off sl₇ e' n⟩)
    (fun y my q => ?_) (fun u => ?_) e r₂ (seal_next t m (fL.1.trans a1) (fL.2.2.1.trans a5) ?_ ?_ sl₇)
  · rw [fs]; split_ifs; exacts [List.mem_cons_of_mem _ (n2 ▸ my), n2 ▸ my]
  · rw [fs] at my; split_ifs at my
    exacts [(List.mem_cons.1 my).symm.imp (fun u => n2 ▸ u) fun u => by rw [u], .inl (n2 ▸ my)]
  · rw [ss]; split_ifs; exacts [(lookup_off n ..).trans (by rw [n3]), by rw [n3]]
  · rw [ws, ← n4]; rcases l'.wide with _ | x
    exacts [rfl, lookup_off n ..]
  · rw [fs] at my; split_ifs at my with u
    · rcases List.mem_cons.1 my with rfl | my
      · refine tail rfl ⟨h3 u, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
        rcases sl₇ with ⟨sl, cl⟩ | ⟨-, -, -, -, -, n19⟩
        · have none : σ.2.seals.find? (·.first = l.first) = none := by
            refine List.find?_eq_none.2 fun L₁ m₁ e₁ => ?_
            obtain ⟨y, my, q⟩ := i.1.sealed L₁ m₁
            have := (i.1.firsts.1 y my).2.1 l ml ((show L₁.first = l.first by simpa using e₁).symm.trans q.symm) u
            rw [o] at this; cases this
          rw [sl, cl, none]; exact (n0 u).2.2
        · omega
      · have := (i.1.firsts.1 y (n2 ▸ my)).2.1 l ml q.symm u
        rw [o] at this; cases this
    · have h := mine t m at0 (n2 ▸ my) q
      obtain ⟨-, u1, u2, u3, u4, u5, u6, u7, u8, -⟩ := id h
      obtain ⟨b1, b2, b3, b4, b5⟩ := h2 u
      exact tail q ⟨b5.trans u1, u2, a2.trans u3, b1.trans u4, b2.trans u5, b3.trans u6, a3.trans u7, b4.trans u8⟩ (ctx_next h q sl₇)
  · rw [fs]; split_ifs with n
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨y, my, h⟩ := t.2.2.2.1 l ml at0 ((h2 n).2.2.2.2 ▸ fL.2.1 ▸ u)
      exact ⟨y, n2 ▸ my, h.1.symm⟩
  · rw [fn]; split_ifs with q
    · have := passAt_packed q.2; omega
    · omega
  · intro n19; rw [fn]; split_ifs with q
    · have := passAt_packed q.2; omega
    · exact n19
theorem deposits_sent (l : Link G) (y : Response G) : (l.deposits y matches .sent _) = (y matches .sent _) := by
  cases y <;> rfl
theorem rid_marked (t : Task G) (m : Option Bytes) (r : Broadcast G) : (⟨t, [r]⟩ : Transcript G).sid = some (ridOf t (marked m r)) := by
  cases m <;> rfl
theorem rounds_next {l' : Link G} {r p y} (d : Does k g (.step l' r p) σ y σ') (run : ∀ e, l'.runBelow = .inr e → ∃ a, σ.1.1.s.runs[e]? = some a)
    {R : List (Link G)} (e : R = σ.2.pads.map (·.1)) :
    (if l'.fast ∧ l'.runBelow.isRight ∧ l'.party ∈ l'.task.signers ∧ l'.deposits y matches .sent _ then l' :: R else R) = σ'.2.pads.map (·.1) := by
  rw [(note_step d).2, e]
  rcases hb : l'.runBelow with e₀ | e₀
  · simp
  · obtain ⟨a, ha⟩ := run e₀ hb
    by_cases q1 : l'.fast <;> by_cases q2 : l'.party ∈ l'.task.signers <;> cases y <;> simp [q1, q2, Link.deposits, nextDg, ha]
theorem wk_maybe' {β : Type} {q : Prop} [Decidable q] {u : Wires G → Wires G} {f : Unit → W G β} (hu : ∀ s, (u s).links = s.links ∧ (u s).rounds = s.rounds)
    (h : ∀ s', s'.links = s.links → s'.rounds = s.rounds → Wk k g (f ()) s' σ) : Wk k g (if q then modify u >>= f else f ()) s σ := by
  split_ifs
  exacts [wk_modify (h _ (hu s).1 (hu s).2), h s rfl rfl]
set_option maxHeartbeats 1600000 in
theorem wk_reply (i : Inv k g s σ) (t : Lat s σ) (m : s.links[c]? = some l) (common private') : Wk k g (l.reply k c common private') s σ := by
  unfold Link.reply
  refine wk_get (wk_need t fun o => wk_modify ?_)
  have t₀ : Lat { s with links := s.links.set c { l with isOpen := false } } σ := lat_face t m rfl rfl
  have e₀ : ∀ L, ({ s with links := s.links.set c { l with isOpen := false } } : Wires G).links.set c L = s.links.set c L := fun _ => List.set_set ..
  have r₀ : ({ s with links := s.links.set c { l with isOpen := false } } : Wires G).rounds = s.rounds := rfl
  generalize ({ s with links := s.links.set c { l with isOpen := false } } : Wires G) = s₁ at t₀ e₀ r₀ ⊢
  split
  swap; · exact wk_fail t₀
  rename_i x _
  refine wk_own t₀ fun σ₁ a₁ => ?_
  focus
    have lat {σ' : Mach G} (a : Alike σ σ') : Lat s₁ σ' := lat_congr t₀ a.2
    refine wk_hush (hush_spoiled l x) (lat a₁) fun bad σ₂ a _ => ?_
    have a₂ := a₁.trans a
    refine wk_join (P := fun sid => l.n ≠ 0 → sid = l.sid) (hush_ite (fun u => (hush_hash _ _).mono fun _ _ n => (n u).elim) fun _ => hush_with fun _ => rfl)
      (lat a₂) fun sid σ₃ a hs => ?_
    have a₃ := a₂.trans a
    refine wk_hush (hush_facts x s common) (lat a₃) fun fm σ₃' a _ => ?_
    have a₃' := a₃.trans a
    refine wk_hush (hush_hash _ _) (lat a₃') fun dg σ₄ a _ => ?_
    have a₄ := a₃'.trans a
    refine wk_join (P := fun l₂ => ∃ keys runs apart, l₂ = { l with sid := sid, n := l.n + 1, digest := dg, keys := keys, runs := runs, apart := apart } ∧
      (l.n ≠ 0 → keys = l.keys ∧ runs = l.runs ∧ apart = l.apart)) (hush_ite (fun u => (hush_keyed _ x s).mono fun _ ⟨a, b, c, e⟩ =>
        ⟨a, b, c, e, fun n => (n (Nat.succ.inj u)).elim⟩) fun _ => hush_with ⟨_, _, _, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩) (lat a₄) ?_
    rintro _ σ₅ a ⟨keys, runs, apart, rfl, hk⟩
    have a₅ := a₄.trans a
    refine wk_join (hush_ite (fun _ => hush_down) fun _ => hush_pure) (lat a₅) fun au σ₆ a _ => ?_
    have a₆ := a₅.trans a
    refine wk_join (P := fun w => ¬ (l.n + 1 = 23 ∧ l.task matches .keygen _) → w = l.wide)
      (hush_ite (fun u => (hush_bind hush_down fun _ => hush_map hush_down).mono fun _ _ n => (n u).elim) fun _ => hush_with fun _ => rfl)
      (lat a₆) fun wide σ₇ a hw => ?_
    have a₇ := a₆.trans a
    refine walks_then (walks_owing _ _ s₁ σ₇) (fun _ _ r => by rw [r.1]; exact lat (a₇.trans (r.2.1 rfl))) fun l₃ s' σ₇' r => ?_
    obtain ⟨rfl, -, ow⟩ := r
    obtain ⟨ow, ctx, owed, extra, e₃⟩ := ow _ rfl
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := owes_alike a₇ ow
    have H1 : l₃.first = l.first ∧ l₃.party = l.party ∧ l₃.seeds = l.seeds ∧ l₃.runBelow = l.runBelow ∧ l₃.attempts = l.attempts ∧ l₃.n = l.n + 1 := by
      subst e₃; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have H2 (n : l.n ≠ 0) : l₃.sid = l.sid ∧ l₃.keys = l.keys ∧ l₃.runs = l.runs ∧ l₃.apart = l.apart ∧ l₃.rid = l.rid := by
      subst e₃; exact ⟨hs n, (hk n).1, (hk n).2.1, (hk n).2.2, if_neg fun u => n (Nat.succ.inj u)⟩
    have H4 (n : l.n ≠ 1) : l₃.ditherSalt = l.ditherSalt := by subst e₃; exact if_neg fun u => n (Nat.succ.inj u)
    have H5 (n : ¬ (l.n + 1 = 23 ∧ l.task matches .keygen _)) : l₃.wide = l.wide := by subst e₃; exact hw n
    have SL : (σ₇'.2.seals = σ.2.seals ∧ l₃.ctx = l.ctx) ∨
        ∃ L₀ : Link G, σ₇'.2.seals = L₀ :: σ.2.seals ∧ L₀.first = l.first ∧ L₀.ctx = l₃.ctx ∧ l.attempts = 0 ∧ l₃.n = 19 :=
      o6.imp_right fun ⟨L₀, h6, h7, h8, h9, h10⟩ => ⟨L₀, h6, h7, h8, h9, H1.2.2.2.2.2.trans h10⟩
    refine wk_down fun before σ₈ d₈ => wk_down fun said σ₉ d₉ => wk_down fun now σ' d' => wk_modify ?_
    have c₈ : σ₈.1.1 = σ₇'.1.1 := does_core d₈ trivial
    have m₈ := does_mu d₈
    simp only [mu, Prod.mk.injEq] at m₈
    have b₁ : before.1.length = σ₈.1.1.s.runs.length := by rw [d₈.1.2, c₈]; exact List.length_map ..
    have b₂ : now.1.length = σ₉.1.1.s.runs.length := by rw [d'.1.2]; exact List.length_map ..
    refine wk_maybe' (fun _ => ⟨rfl, rfl⟩) fun s₂ e rr => wk_put _ fun b op => lat_mu (does_mu d') ?_
    refine lat_after i t m o ⟨c₈.trans o1, m₈.1.trans o2, m₈.2.1.trans o3, m₈.2.2.1.trans o4, m₈.2.2.2.2.trans o5⟩
      (m₈.2.2.2.1 ▸ SL) d₉ H1 H2 (fun n => ?_) H4 H5 b₁ b₂ ?_ (fun L => e ▸ e₀ L) ?_ ?_
    · subst e₃; exact (if_pos (congrArg (· + 1) n)).trans (rid_marked _ fm _)
    · by_cases q : before.1.length < now.1.length ∧ l.task.slots ≠ 0
      · simp only [face, if_pos q]
      · simp only [face, if_neg q]
    · refine rr.trans (rounds_next d₉ (fun e₀ hb => ?_) (r₀.trans (t.1.trans (congrArg _ (m₈.2.2.2.2.trans o5).symm))))
      have R := (i.2 l (List.mem_of_getElem? m)).2
      rw [H1.2.2.2.1.symm.trans hb] at R
      obtain ⟨a, ma, -⟩ := R
      exact ⟨a, by rw [c₈, o1]; exact ma⟩
    · by_cases q : before.1.length < now.1.length ∧ l.task.slots ≠ 0
      · simp only [if_pos q]
      · simp only [if_neg q]
end Late
open Late
/-- Each move but a fall keeps Lat. -/
theorem lat_walk (i : Inv k g s σ) (t : Lat s σ) (x : ByteMove G) (nf : ∀ h, x ≠ .fall h) :
    Walks k g (fun y σ' => Lat y.2 σ') (Wires.answer k x s) σ := by
  cases x with
  | ora z => exact fun _ _ d => lat_congr t (does_mu d)
  | fn f =>
    cases f with
    | g w y =>
      refine walks_bind fun z σ' d => ?_
      have t' : Lat s σ' := lat_congr t (does_mu d)
      split_ifs
      exacts [fun _ _ d => lat_congr t' (does_mu d nofun nofun nofun), t']
    | hash y => exact fun _ _ d => lat_congr t (does_mu d)
    | prf key w y => exact fun _ _ d => lat_congr t (does_mu d)
  | committee ρ data =>
    exact wk_get (wk_hush (hush_hash _ _) t fun _ σ' a _ => wk_need (lat_congr t a.2) fun _ => wk_set (wk_end hush_pure (lat_congr t a.2)))
  | outside h ct y a b lo hi =>
    refine wk_get (wk_hush (P := fun _ => True) ?_ t fun _ σ' a _ => wk_need (lat_congr t a.2) fun _ => wk_set (wk_end hush_down (lat_congr t a.2)))
    cases y <;> exact hush_hash _ _
  | start j data => exact wk_start i t j data
  | reply c common private' =>
    refine wk_get ?_
    rcases m : s.links[c]? with _ | l
    exacts [wk_fail t, wk_reply i t m _ _]
  | abort c => exact wk_abort t c
  | sign c data => exact wk_sign i t c data
  | hedge y n => exact wk_end (hush_bind hush_down fun _ => hush_pure) t
  | refused c o =>
    refine wk_get ?_
    rcases s.links[c]? with _ | l
    exacts [wk_fail t, wk_need t fun _ => wk_end (hush_map (hush_mapM (fun _ => by exact hush_down) _)) t]
  | fall h => exact (nf h rfl).elim
/-- The same, joined to a run that keeps another claim. -/
theorem lat_step (i : Inv k g s σ) (t : Lat s σ) (x : ByteMove G) (nf : ∀ h, x ≠ .fall h) {P} (h : Runs k g P (Wires.answer k x s) σ) :
    Runs k g (fun y σ' => P y σ' ∧ Lat y.2 σ') (Wires.answer k x s) σ := h.walks (lat_walk i t x nf)
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
