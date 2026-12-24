import Sylvanite.Proof.Math.Uc.RefuseT9ClashOps
/-! In the runs of the bookkeeper's world in which a ticket is missing, names do not clash unless a query came before its
key or an output has no symbol. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {lim : ℕ∞} {n m : ℕ} {α β : Type} {H : Q → A}
namespace T9c

variable (P H) in
/-- No session accepts the deviation zero. -/
def Sess (g : Ghost C F) : Prop := ∀ e, some e ∈ g.sessions → ∀ r l d st,
  May H (C.finish e.st r) ((l, some d), st) → ∀ a ∈ d, P.dev a ≠ 0

variable (P H) in
/-- An operation that adds no key and no name. -/
def Qt (k k' : GLow C F) : Prop :=
  k'.1.servers.keys = k.1.servers.keys ∧ NG k.2 k'.2 ∧ (Sess P H k.1 → Sess P H k'.1)

variable (hl : Laws U bytes H) {k k' : GLow C F} {b b' : Books F}

theorem Qt.refl : Qt P H k k := ⟨rfl, fun _ _ => id, id⟩

theorem plain_may {c : Comp Q (fun _ => A) β} {u : GTrace Q F} {o} (h : May H (rtr (gplain c) u) o) :
    May H c o.1 ∧ NG u o.2 := (may_rtr_plain (Avoids.false _) h).imp_right .of

theorem srv_qt {q a} (hq : ∀ o, May H (S.servers q k.1.servers) o → o.2 = k.1.servers)
    (h : May H (glow U bytes (op (.srv q)) k) (a, k')) : Qt P H k k' := by
  obtain ⟨x, e, g⟩ := may_srv (Avoids.false _) h
  exact ⟨congrArg _ (hq _ x), .of g, fun s => by unfold Sess; rw [show k'.1 = _ from e]; exact s⟩

include hl in
theorem sess_add {g g' : Ghost C F} (s : Sess P H g) {ck t lens o} {f : Bytes × C.St → GSession C}
    (h : May H (C.start ck t lens) o) (hf : ∀ r, (f r).st = r.2)
    (e : g'.sessions = g.sessions ++ [o.2.map f]) : Sess P H g' := by
  intro x m
  rcases List.mem_append.1 (e ▸ m) with m | m
  · exact s x m
  obtain ⟨l, _ | ⟨req, st⟩⟩ := o <;> simp at m
  subst m
  rw [hf]
  exact hl.dev_ne _ _ _ _ _ _ h

theorem sess_none {g g' : Ghost C F} (s : Sess P H g) (e : g'.sessions = g.sessions ++ [none]) :
    Sess P H g' := fun x m => s x (by simpa [e] using m)

include hl in
theorem sess_set {g g' : Ghost C F} (s : Sess P H g) {st r o j} {x : GSession C}
    (h : May H (C.finish st r) o) (hx : x.st = o.2) (e : g'.sessions = g.sessions.set j (some x)) :
    Sess P H g' := by
  intro y m
  rcases List.mem_or_eq_of_mem_set (e ▸ m) with m | m
  · exact s y m
  cases m
  intro r' l d st' h'
  cases hl.honest.once st r o.1 o.2 h r' _ _ (hx ▸ h')

include hl in
theorem cli_qt {q a} (h : May H (glow U bytes (op (.cli q)) k) (a, k')) : Qt P H k k' := by
  rw [glow_op] at h
  obtain ⟨⟨⟨a', g⟩, u⟩, h', e⟩ := may_map.1 h
  cases e
  rcases q with l | ⟨j, t, xs⟩ | ⟨j, r⟩ <;> rw [ghost] at h'
  · rw [rtr_map] at h'
    obtain ⟨o, x, e⟩ := may_map.1 h'
    cases e; exact ⟨rfl, (plain_may x).2, id⟩
  · split at h'
    · cases of_pure (H := H) h'; exact ⟨rfl, fun _ _ => id, fun s => sess_none s rfl⟩
    rw [rtr_map] at h'
    obtain ⟨o, x, e⟩ := may_map.1 h'
    cases e; exact ⟨rfl, (plain_may x).2, fun s => sess_add hl s (plain_may x).1 (fun _ => rfl) rfl⟩
  · split at h'
    · cases of_pure (H := H) h'; exact .refl
    obtain ⟨x, ng⟩ := plain_may h'
    obtain ⟨⟨⟨l, d⟩, st⟩, y, z⟩ := may_bind.1 x
    rcases d with _ | d
    · cases of_pure (H := H) z; exact ⟨rfl, ng, fun s => sess_set hl s y rfl rfl⟩
    obtain ⟨_, -, z⟩ := may_bind.1 z
    cases of_pure (H := H) z; exact ⟨rfl, ng, fun s => sess_set hl s y rfl rfl⟩

include hl in
theorem start_qt {i pk j t lens a} (h : May H (glow U bytes (op (.start i pk j t lens)) k) (a, k')) :
    Qt P H k k' := by
  rw [glow_op] at h
  obtain ⟨⟨⟨a', g⟩, u⟩, h', e⟩ := may_map.1 h
  cases e
  rw [ghost, rtr_bind] at h'
  obtain ⟨⟨xs, u₁⟩, x, h'⟩ := may_bind.1 h'
  obtain rfl : u₁ = k.2 := by
    split_ifs at x
    · rw [rtr_map, rtr_coin] at x
      obtain ⟨_, x, e⟩ := may_map.1 x
      obtain ⟨_, -, rfl⟩ := may_map.1 x
      cases e; rfl
    · cases of_pure (H := H) x; rfl
  dsimp only at h'
  split at h'
  · cases of_pure (H := H) h'; exact ⟨rfl, fun _ _ => id, fun s => sess_none s rfl⟩
  rw [rtr_map] at h'
  obtain ⟨o, x, e⟩ := may_map.1 h'
  cases e; exact ⟨rfl, (plain_may x).2, fun s => sess_add hl s (plain_may x).1 (fun _ => rfl) rfl⟩

include hl in
theorem finish_qt {j r a} (h : May H (glow U bytes (op (.finish j r)) k) (a, k')) :
    Qt P H k k' ∧ (Sess P H k.1 → ∀ d, a.2 = some d → ∀ δ ∈ d, δ ≠ 0) := by
  rw [glow_op] at h
  obtain ⟨⟨⟨a', g⟩, u⟩, h', e⟩ := may_map.1 h
  cases e
  rw [ghost] at h'
  split at h'
  · cases of_pure (H := H) h'; exact ⟨.refl, by simp⟩
  rename_i e he
  rw [rtr_map] at h'
  obtain ⟨⟨⟨⟨l, d⟩, st⟩, u'⟩, x, e⟩ := may_map.1 h'
  cases e
  refine ⟨⟨rfl, (plain_may x).2, fun s => sess_set hl s (plain_may x).1 rfl rfl⟩, fun s d' hd δ m => ?_⟩
  obtain ⟨d, rfl, rfl⟩ := Option.map_eq_some_iff.1 hd
  obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
  exact s _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 he)) _ _ _ _ (plain_may x).1 a m'

theorem key_may {src} {sv : S.Servers} {o} (h : May H (S.servers (.key src) sv) o) :
    ∃ x, o.2.keys = sv.keys ++ [x] ∧ o.1.2 = x.map fun x => (x.2, S.ref x.1) := by
  obtain ⟨⟨seed, s⟩, h, e⟩ := may_bind.1 h
  have : s.keys = sv.keys := by
    rcases src with _ | ⟨j, l⟩
    · obtain ⟨a, -, e⟩ := may_map.1 h; cases e; rfl
    · simp only [Scheme.newSeed] at h
      split at h
      · cases of_pure (H := H) h; rfl
      obtain ⟨_, -, h⟩ := may_bind.1 h
      obtain ⟨_, -, h⟩ := may_bind.1 h
      cases of_pure (H := H) h; rfl
  rcases seed with _ | seed
  · cases of_pure (H := H) e; exact ⟨none, by simp [this], rfl⟩
  obtain ⟨⟨l, x⟩, -, e⟩ := may_bind.1 e
  cases of_pure (H := H) e; exact ⟨x, by simp [this], rfl⟩

variable (P H n) in
def Inv (s : Books F × GLow C F) : Prop :=
  s.1.f.keys = refs s.2.1.servers.keys ∧ Sess P H s.2.1 ∧ (s.1.short.isSome → s.1.dead = false) ∧
    (s.1.dead = false → (∀ i r, s.1.f.keys[i]? = some (some r) → Own s.2.1.servers.keys r i) ∧
      (s.1.asked.length ≤ n → ¬ Vd P H s.1 s.2.1.servers.keys → J P H s.1 s.2.1.servers.keys s.2.2))

theorem Inv.qt (hi : Inv P n H (b, k)) (hd : b.dead = false) (q : Qt P H k k') (e : b'.f.keys = b.f.keys)
    (e4 : Eq4 b b') (sh : b'.short.isSome → b'.dead = false) : Inv P n H (b', k') := by
  obtain ⟨a1, a2, -, a4⟩ := hi
  obtain ⟨c1, c2⟩ := a4 hd
  dsimp only [Inv] at *
  rw [q.1, e]
  exact ⟨a1, q.2.2 a2, sh, fun _ => ⟨c1, fun l v => (c2 (e4.1 ▸ l) fun x =>
    v (x.mono (.of e4) (List.prefix_refl _))).frame e4 (List.prefix_refl _) q.2.1⟩⟩

theorem Inv.step {w} (hi : Inv P n H (b, k)) (hd : b.dead = false) (s : Step P H n w b k b' k') :
    Inv P n H (b', k') := by
  obtain ⟨a1, a2, -, a4⟩ := hi
  obtain ⟨c1, c2⟩ := a4 hd
  obtain ⟨s1, s2, s3, s4, -, s6⟩ := s
  dsimp only [Inv, Sess] at *
  rw [s1.1, s1.2, s2, s3]
  exact ⟨a1, a2, fun _ => hd, fun _ => ⟨c1, fun l v => s6 l v (c2 (s4.1.trans l) fun x =>
    v (x.mono s4 (List.prefix_refl _)))⟩⟩

include hl in
theorem call_step (ha : Apart U) {q : Call free} {a} (hi : Inv P n H (b, k)) (hd : b.dead = false)
    (hs : b.short = none) (h : May H (glow U bytes (bookCall P bytes lim n m q b) k) ((a, b'), k')) :
    Inv P n H (b', k') ∧ b'.asked.length ≤ b.asked.length := by
  have qt : ∀ {k'} (b' : Books F), Qt P H k k' → b'.f.keys = b.f.keys → Eq4 b b' →
      (b'.short.isSome → b'.dead = false) → Inv P n H (b', k') ∧ b'.asked.length ≤ b.asked.length :=
    fun _ q e e4 s => ⟨hi.qt hd q e e4 s, e4.1 ▸ le_rfl⟩
  have st : ∀ {k' b'}, Step P H n 0 b k b' k' → Inv P n H (b', k') ∧ b'.asked.length ≤ b.asked.length :=
    fun s => ⟨hi.step hd s, s.2.2.2.2.1⟩
  have e4 : Eq4 b b := ⟨rfl, rfl, rfl, rfl⟩
  have ok : ∀ {β} {i} {d : β} {c} o, May H (S.onKey k.1.servers i d c) o → o.2 = k.1.servers :=
    fun _ x => (may_onKey x).1
  have ns : b.short.isSome → False := by simp [hs]
  rcases q with ⟨q, fr⟩ | src | i | i | ⟨i, t, req⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | (⟨pk, w⟩ | ⟨sh, w⟩) | ⟨j, t, xs⟩ | ⟨j, r⟩ <;>
    rw [bookCall] at h
  · rw [glow_map] at h
    obtain ⟨⟨_, _⟩, x, e⟩ := may_map.1 h
    cases e; exact st (pub_step x)
  · rw [glow_bind] at h
    obtain ⟨⟨⟨l, r⟩, k₁⟩, h₁, h₂⟩ := may_bind.1 h
    obtain ⟨x, e, g⟩ := may_srv (Avoids.false _) h₁
    obtain ⟨o, e1, e2⟩ := key_may x
    dsimp only at e e1 e2 g h₂
    have fin : ∀ {k₂} (b₂ : Books F), Qt P H k₁ k₂ → b₂.f.keys = b.f.keys ++ [r.map Prod.snd] → Eq4 b b₂ →
        b₂.short = b.short → (b₂.dead = false → ∀ a, r = some a → some a.2 ∉ b.f.keys) →
        Inv P n H (b₂, k₂) ∧ b₂.asked.length ≤ b.asked.length := by
      intro k₂ b₂ q a1 a2 a3 a4
      obtain ⟨c1, c2, -, c4⟩ := hi
      obtain ⟨c5, c6⟩ := c4 hd
      have p : k.1.servers.keys <+: k₂.1.servers.keys := by rw [q.1, e1]; exact List.prefix_append ..
      have rf : b₂.f.keys = refs k₂.1.servers.keys := by
        rw [a1, q.1, e1, c1, e2]; cases o <;> simp [refs]
      refine ⟨⟨rf, q.2.2 (by unfold Sess; rw [e]; exact c2), fun x => (ns (a3 ▸ x)).elim, fun d =>
        ⟨fun i r' x => ?_, fun l v => (c6 (a2.1 ▸ l) fun x => v (x.mono (.of a2) p)).frame a2 p
          ((NG.of g).trans q.2.1)⟩⟩, a2.1 ▸ le_rfl⟩
      dsimp only at x ⊢
      rw [a1] at x
      by_cases c : i < b.f.keys.length
      · rw [List.getElem?_append_left c] at x; exact (c5 i r' x).mono p
      · rw [List.getElem?_append_right (not_lt.1 c)] at x
        obtain ⟨c', x⟩ := List.getElem?_eq_some_iff.1 x
        obtain rfl : i = b.f.keys.length := by simp at c'; omega
        obtain ⟨a, rfl, rfl⟩ : ∃ a, r = some a ∧ a.2 = r' := by
          simpa using x
        rw [Own, ← rf, a1, List.idxOf?, List.findIdx?_append, ← List.idxOf?,
          List.idxOf?_eq_none_iff.2 (a4 d a rfl)]
        simp
    rcases r with _ | r
    · cases of_pure (H := H) h₂; exact fin _ .refl rfl e4 rfl (by simp)
    simp only [glow_bind] at h₂
    obtain ⟨⟨_, k₂⟩, h₃, h₄⟩ := may_bind.1 h₂
    cases of_pure (H := H) h₄
    exact fin _ (cli_qt hl h₃) rfl e4 rfl fun d a e => by cases e; simp at d; exact d.1
  · split_ifs at h
    · cases of_pure (H := H) h; exact qt _ .refl rfl e4 fun _ => hd
    rw [glow_map] at h
    obtain ⟨⟨_, _⟩, x, e⟩ := may_map.1 h
    cases e; exact qt _ (srv_qt (by simp only [Scheme.servers]; exact ok) x) rfl e4 fun _ => hd
  · rw [glow_map] at h
    obtain ⟨⟨_, _⟩, x, e⟩ := may_map.1 h
    cases e; exact qt _ (srv_qt (by simp only [Scheme.servers]; exact ok) x) rfl e4 fun _ => hd
  · rw [glow_map] at h
    obtain ⟨⟨⟨l, r⟩, _⟩, x, e⟩ := may_map.1 h
    cases e
    cases r
    · exact qt _ (srv_qt (by simp only [Scheme.servers]; exact ok) x) rfl e4 fun _ => hd
    · exact qt _ (srv_qt (by simp only [Scheme.servers]; exact ok) x) (congrArg Fn.keys (grant_eq ..) :) e4 fun _ => hd
  · split at h
    · cases of_pure (H := H) h; exact qt _ .refl rfl e4 fun _ => hd
    rename_i ref e
    rw [glow_map] at h
    obtain ⟨⟨⟨_, _⟩, _⟩, x, e'⟩ := may_map.1 h
    cases e'
    exact st (value_step hl ha ((hi.2.2.2 hd).1 _ _ (Option.join_eq_some_iff.1 e)) x)
  · split at h
    · cases of_pure (H := H) h; exact qt _ .refl rfl e4 fun _ => hd
    rename_i ref e
    rw [glow_bind] at h
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, x, h₂⟩ := may_bind.1 h
    simp only [glow_map] at h₂
    obtain ⟨⟨_, _⟩, y, e'⟩ := may_map.1 h₂
    cases e'
    exact st ((value_step hl ha ((hi.2.2.2 hd).1 _ _ (Option.join_eq_some_iff.1 e)) x).trans (pub_step y))
  · rw [if_neg Bool.false_ne_true, glow_map] at h
    obtain ⟨⟨_, _⟩, x, e⟩ := may_map.1 h
    cases e; exact qt _ (cli_qt hl x) rfl e4 fun _ => hd
  · simp
  · split_ifs at h
    · cases of_pure (H := H) h; exact qt _ .refl rfl e4 fun _ => hd
    rw [glow_map] at h
    obtain ⟨⟨_, _⟩, x, e⟩ := may_map.1 h
    cases e; exact qt _ (cli_qt hl x) rfl e4 fun _ => hd
  · split at h
    swap
    · cases of_pure (H := H) h; exact qt _ .refl rfl e4 fun _ => hd
    dsimp only at h
    split at h
    all_goals
      rw [glow_bind] at h
      obtain ⟨⟨_, _⟩, x, e⟩ := may_bind.1 h
      cases of_pure (H := H) e
    exacts [qt _ (start_qt hl x) rfl e4 fun x => (ns x).elim, qt _ (cli_qt hl x) rfl e4 fun x => (ns x).elim]
  · split at h
    swap
    · cases of_pure (H := H) h; exact qt _ .refl rfl e4 fun _ => hd
    split_ifs at h
    · cases of_pure (H := H) h; exact qt _ .refl rfl e4 fun _ => hd
    rename_i e j' _ _ _
    dsimp only at h
    split at h
    · rw [glow_map] at h
      obtain ⟨⟨r, _⟩, x, e⟩ := may_map.1 h
      cases e
      exact qt _ (cli_qt hl x) (by split_ifs <;> rfl) (by split_ifs <;> exact e4)
        fun _ => by split_ifs <;> exact hd
    rename_i i ow
    rw [glow_bind] at h
    obtain ⟨⟨⟨l, d⟩, k₁⟩, x, h₂⟩ := may_bind.1 h
    obtain ⟨q, z⟩ := finish_qt hl x
    rcases d with _ | d
    · cases of_pure (H := H) h₂; exact qt _ q rfl e4 fun _ => hd
    replace z := z hi.2.1 d rfl
    replace ow : Own k₁.1.servers.keys e.ref i := by rw [Own, q.1, ← hi.1]; exact ow
    have outs : ∀ (b₁ : Books F) n' j, b₁.f.keys = b.f.keys → Eq4 b b₁ → b₁.dead = false →
        ((∀ δ ∈ d, δ = 1) ∨ n' = n) → May H (glow U bytes (Prod.map (l, some ·) id <$>
          bookOuts P bytes n' i e.ref e.tag ((e.inputs.zip d).take j) b₁) k₁) ((a, b'), k') →
        Inv P n H (b', k') ∧ b'.asked.length ≤ b.asked.length := by
      intro b₁ n' j a1 a2 a3 a4 h
      rw [glow_map] at h
      obtain ⟨⟨⟨_, _⟩, _⟩, y, e'⟩ := may_map.1 h
      cases e'
      have s := (outs_step (n := n) hl ha ow (fun a m => by
        have := (List.of_mem_zip (List.mem_of_mem_take m)).2
        exact ⟨z _ this, a4.imp_left (· _ this)⟩) y).1
      exact ⟨(qt b₁ q a1 a2 fun _ => a3).1.step a3 s, a2.1 ▸ s.2.2.2.2.1⟩
    dsimp only at h₂
    by_cases c : ∀ δ ∈ d, δ = 1
    · rw [if_pos c] at h₂
      split at h₂
      · cases of_pure (H := H) h₂; exact qt _ q rfl e4 fun _ => hd
      rename_i f hf
      refine outs _ _ _ ?_ (by exact e4) (by exact hd) (.inl c) h₂
      split_ifs at hf
      · cases hf; rfl
      · rw [spend_eq hf]
    rw [if_neg c] at h₂
    split_ifs at h₂
    · cases of_pure (H := H) h₂; exact qt _ q rfl e4 fun x => (ns x).elim
    · exact outs _ _ _ (by rfl) (by exact e4) (by exact hd) (.inr rfl) h₂

theorem run_count {X σ : Type} {RX : X → Type} {g : ∀ q, σ → PMF (RX q × σ)} {w : X → ℕ} (I : σ → Prop)
    (μ : σ → ℕ) (h : ∀ q s, I s → ∀ o ∈ (g q s).support, I o.2 ∧ μ o.2 ≤ μ s + w q) {c : Comp X RX α} {n}
    (hc : c.Cost w n) (s : σ) (hs : I s) : ∀ o ∈ (c.run g s).support, I o.2 ∧ μ o.2 ≤ μ s + n := by
  induction hc generalizing s with
  | pure a n => intro o ho; simp at ho; subst ho; exact ⟨hs, Nat.le_add_right _ _⟩
  | query q k n _ ih =>
    intro o ho
    obtain ⟨a, ha, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    have x := h q s hs a ha
    have y := ih _ _ x.1 o ho
    exact ⟨y.1, by omega⟩
  | sample p k n _ ih =>
    intro o ho
    obtain ⟨a, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih a s hs o ho

end T9c
open T9c

/-- In a run with a missing ticket, names do not clash unless a query came before its key or an output has no
symbol. -/
theorem g2_clash (hs : Static U bytes free) (hl : Laws U bytes H) (ha : Apart U)
    {Z : Env (Rom Q A) free Leak α}
    (hZ : Z.Cost (Sum.elim (Sum.elim (Rom Q A).cost fun _ => 1) fun | .hash .. => 1 | _ => 0) n) :
    ∀ o ∈ (Z.run (gunder U bytes lim n m H) ({}, {}, [])).support, o.2.1.short.isSome →
      ¬ Late P o.2.1 o.2.2.2 → ¬ Void P H o.2.1 o.2.2.1.servers → ¬ Clash o.2.2.2 := by
  intro o ho sh late void
  have := run_count (Inv P n H) (·.1.asked.length) (fun q s hi o ho => ?_) hZ _
    ⟨rfl, by simp [Sess], by simp, fun _ => ⟨by simp, fun _ _ => ⟨by simp, by simp, by simp⟩⟩⟩ o ho
  · obtain ⟨⟨a1, -, a3, a4⟩, l⟩ := this
    exact ((a4 (a3 sh)).2 (by simpa using l) fun v => void v.void).not_clash hs hl a1 late
  by_cases ov : s.1.over
  · rw [gunder_over ov ho]; exact ⟨hi, Nat.le_add_right ..⟩
  have h := mem_gunder ho
  obtain ⟨d, sh⟩ : s.1.dead = false ∧ s.1.short = none := by simpa [Books.over] using ov
  rcases q with (e | q) | q
  · exact e.elim
  all_goals rw [bookStep, if_neg ov] at h
  · have x := hash_step (n := n) hl ha hi.1 h
    exact ⟨Inv.step hi d x, x.2.2.2.2.1⟩
  · exact (call_step hl ha hi d sh h).imp_right (·.trans (Nat.le_add_right ..))

end Sylvanite.Final.Uc
