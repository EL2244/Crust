import Sylvanite.Proof.Math.Uc.QRealKeysCost
/-! What holds of the keys in the world with simulated clients, under a fixed hash function. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap.Keys
open Model Scheme Privacy
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {C : S.ClientSim}
  {L : S.Last} {K : Kit S O} {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St}
  {M : Model Q R} {cKey cLoad cBlind cEval cFin cVal : ℕ} {lim : ℕ∞} {α β : Type}
  {Z : Env M (fun _ => False) Leak α} {qH u qU qE qV qL qS qF : ℕ}

section out
variable {G σ τ γ : Type} {RG : G → Type} (H : ∀ q, R q) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)
  (g : ∀ q, σ → Comp Q R (RG q × σ))

/-- A possible result of the program against the parties g. -/
def Out (c : M.Adv G RG β) (s : σ) (o : β × σ) : Prop :=
  ∃ t t', (o, t') ∈ ((serve g c s).run (M.at H e t₀).step t).support

variable {H e t₀ g} {s : σ}
theorem Out.bind {c : M.Adv G RG γ} {f : γ → M.Adv G RG β} {o} (h : Out H e t₀ g (c >>= f) s o) :
    ∃ a s', Out H e t₀ g c s (a, s') ∧ Out H e t₀ g (f a) s' o := by
  obtain ⟨t, t', h⟩ := h
  rw [serve_bind] at h
  obtain ⟨⟨⟨a, s'⟩, t₁⟩, h₁, h₂⟩ := (PMF.mem_support_bind_iff ..).1 ((run_bind (M.at H e t₀).step _ _ t) ▸ h)
  exact ⟨a, s', ⟨_, _, h₁⟩, _, _, h₂⟩

theorem Out.pure {a : β} {o} (h : Out H e t₀ g (Pure.pure a) s o) : o = (a, s) := by
  obtain ⟨t, t', h⟩ := h
  exact (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).1

theorem Out.map {c : M.Adv G RG γ} {f : γ → β} {o} (h : Out H e t₀ g (f <$> c) s o) :
    ∃ a s', Out H e t₀ g c s (a, s') ∧ o = (f a, s') := by
  obtain ⟨a, s', h₁, h₂⟩ := Out.bind (f := fun a => Pure.pure (f a)) h
  exact ⟨a, s', h₁, h₂.pure⟩

theorem Out.call {q : G} {o} (h : Out H e t₀ g (call q) s o) : May H (g q s) o := by
  obtain ⟨t, t', h⟩ := h
  rw [serve_call, at_hon] at h
  obtain ⟨a, ha, x⟩ := (PMF.mem_support_map_iff ..).1 h
  cases x; exact ha

theorem Out.hon {p : Comp Q R β} {a s'} (h : Out H e t₀ g (alone (hon p)) s (a, s')) : May H p a ∧ s' = s := by
  obtain ⟨t, t', h⟩ := h
  rw [serve_alone, ← hon_map, at_hon, eval_map] at h
  obtain ⟨_, ha, x⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨a, hb, y⟩ := (PMF.mem_support_map_iff ..).1 ha
  cases y; cases x; exact ⟨hb, rfl⟩

theorem Out.coin {p : PMF β} {a s'} (h : Out H e t₀ g (coin p) s (a, s')) : a ∈ p.support ∧ s' = s := by
  simpa [May] using Out.hon (p := Comp.coin p) h
end out

/-- The simulated clients. -/
abbrev Cls (C : S.ClientSim) := Final.Clients S.CK (S.simulated C.marked false).St
/-- The servers and the simulated clients. -/
abbrev Par (C : S.ClientSim) := S.Servers × Cls C
noncomputable abbrev par (C : S.ClientSim) : ∀ q : Both, Par C → Comp Q R (BothR Leak q × Par C) :=
  both S.servers ((S.simulated C.marked false).clients ⊤)

variable (L) in
/-- Key i permits the tag for inputs of these lengths. -/
def Permits (H : ∀ q, R q) (ks : List (Option (S.SK × Bytes))) (i : ℕ) (t : Bytes) (xs : List Bytes) : Prop :=
  ∃ k, ks[i]? = some (some k) ∧ ∀ x ∈ xs, ∃ l, Gives H (L.permit (S.ref k.1) t x.length) (l, true)

theorem Permits.grow {H ks ks' i t xs} (h : Permits L H ks i t xs) : Permits L H (ks ++ ks') i t xs := by
  obtain ⟨k, a, b⟩ := h
  exact ⟨k, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a], b⟩

variable (S) in
def Names (H : ∀ q, R q) (pk r : Bytes) : Prop :=
  ∃ l ck, Gives H (S.validate pk none) (l, some ck) ∧ S.cref ck = r

variable (L C) in
structure Inv (H : ∀ q, R q) (s : Mid) (p : Par C) : Prop where
  keys : s.keys = p.1.keys.map (pub S)
  refs : s.f.keys = s.keys.map (·.map Prod.snd)
  made : ∀ k, some k ∈ p.1.keys → Made S H k.1 k.2
  masters : ∀ x ∈ p.1.masters, x.2 ∈ S.master.support
  held : s.f.held = p.2.keys.map (·.map S.cref)
  count : p.2.valid.length + p.2.short.length ≤ s.f.held.length
  valid : ∀ v ∈ p.2.valid, Names S H v.2 v.1
  short : ∀ v ∈ p.2.short, ∃ l ck, Gives H (S.stored v.2 v.1) (l, some ck) ∧ S.cref ck = v.1
  named : ∀ v ∈ s.f.named, Names S H v.1 v.2 ∧ (s.m.alien = false → some v.2 ∈ s.f.keys)
  known : s.m.alien = false → ∀ r, some r ∈ s.f.held → some r ∈ s.f.keys
  stale : s.m.stale → s.m.alien = false → Twins s.keys
  other : s.m.other → ∃ k, some k ∈ s.keys ∧ ((∃ pk, (k.2, pk) ∈ p.2.valid ∧ pk ≠ k.1) ∨
    ∃ sh, (k.2, sh) ∈ p.2.short ∧ ¬ Gives H (S.shorten k.1) (some sh))
  sess : ∀ x ∈ s.sessions, x.1 < s.f.sessions.length ∧
    ∀ e, s.f.sessions[x.1]?.join = some e → Permits L H p.1.keys x.2.i e.tag e.inputs
  zero : s.m.zero → ∃ x ∈ s.own, Permits L H p.1.keys x.1 x.2.1 [x.2.2] ∧
    ∀ k, p.1.keys[x.1]? = some (some k) → ∃ l, May H (S.evaluate k.1 x.2.1 x.2.2) (l, none)

variable {τ : Type} {H : ∀ q, R q} {e : ∀ x : M.E, τ → PMF (M.RE x × τ)} {t₀ : τ}

theorem out_srv {q : Srv} {p : Par C} {o} (h : Out H e t₀ (par C) (toS q) p o) :
    May H (S.servers q p.1) (o.1, o.2.1) ∧ o.2.2 = p.2 := by
  have := h.call
  simp only [par, both, May, eval_map, PMF.mem_support_map_iff] at this
  obtain ⟨a, ha, rfl⟩ := this
  exact ⟨ha, rfl⟩

theorem out_cli {q} {p : Par C} {o} (h : Out H e t₀ (par C) (toC q) p o) :
    May H ((S.simulated C.marked false).clients ⊤ q p.2) (o.1, o.2.2) ∧ o.2.1 = p.1 := by
  have := h.call
  simp only [par, both, May] at this
  erw [eval_map] at this
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 this
  exact ⟨ha, rfl⟩

theorem out_same {q : Srv} (hq : q.wKey + q.wSession + q.wFinish = 0) {p : Par C} {a p'}
    (h : Out H e t₀ (par C) (toS q) p (a, p')) : p' = p := by
  obtain ⟨h₁, h₂⟩ := out_srv h
  refine Prod.ext ?_ h₂
  cases q
  case key | session | start | finish => cases hq
  all_goals simp only [servers] at h₁; exact onKey_state h₁

theorem out_values {i t xs} {p : Par C} {vs p'} (h : Out H e t₀ (par C) (values i t xs) p (vs, p')) :
    p' = p ∧ (none ∈ vs → ∃ x ∈ xs, ∀ k, p.1.keys[i]? = some (some k) →
      ∃ l, May H (S.evaluate k.1 t x) (l, none)) := by
  unfold values at h
  induction xs generalizing vs with
  | nil => cases Out.pure h; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a, p₁, h₁, h⟩ := h.bind
    obtain ⟨b, p₂, h₂, h⟩ := h.bind
    obtain ⟨r, _, h₁, x₁⟩ := h₁.map
    cases x₁; cases h.pure
    cases out_same rfl h₁
    obtain ⟨rfl, ih⟩ := ih h₂
    refine ⟨rfl, fun m => ?_⟩
    rcases List.mem_cons.1 m with m | m
    · refine ⟨x, by simp, fun k hk => ?_⟩
      have := (out_srv h₁).1
      simp only [servers, onKey, hk, May, eval_map, PMF.mem_support_map_iff] at this
      obtain ⟨_, ⟨y, hy, rfl⟩, z⟩ := this
      cases z
      exact ⟨y.1, by rw [m]; exact hy⟩
    · obtain ⟨y, hy, z⟩ := ih m
      exact ⟨y, by simp [hy], z⟩

theorem Twins.grow {ks ks'} (h : Twins ks) : Twins (ks ++ ks') := fun a => h (List.pairwise_append.1 a).1

theorem Names.uniq {pk r r'} (a : Names S H pk r) (b : Names S H pk r') : r = r' := by
  obtain ⟨l, ck, a, rfl⟩ := a
  obtain ⟨l', ck', b, rfl⟩ := b
  cases (PMF.mem_support_pure_iff ..).1 ((a.symm.trans b) ▸ (PMF.mem_support_pure_iff ..).2 rfl); rfl

variable (w : Laws C L K reply setLens H)
include w

theorem names_made {sk pk} (m : Made S H sk pk) : Names S H pk (S.ref sk) := by
  obtain ⟨s, hs, l, m⟩ := m
  obtain ⟨l', ck, a, b⟩ := w.honest.loads s hs l sk pk m
  obtain ⟨l'', c⟩ := w.unpinned _ _ _ _ a
  exact ⟨_, _, c, b⟩

theorem may_key {src} {s : S.Servers} {o} (hm : ∀ x ∈ s.masters, x.2 ∈ S.master.support)
    (h : May H (S.servers (.key src) s) o) : (∀ x ∈ o.2.masters, x.2 ∈ S.master.support) ∧
      ∃ k, o.2.keys = s.keys ++ [k] ∧ o.1.2 = pub S k ∧ ∀ x ∈ k, Made S H x.1 x.2 := by
  simp only [servers, May, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨⟨sd, s'⟩, h1, h2⟩ := h
  have k : s'.keys = s.keys := (newSeed_keys h1).1
  have : (∀ x ∈ s'.masters, x.2 ∈ S.master.support) ∧ ∀ x ∈ sd, x ∈ S.seed.support := by
    rcases src with _ | ⟨j, l⟩
    · simp [newSeed] at h1; obtain ⟨a, ha, rfl, rfl⟩ := h1; exact ⟨hm, by simpa using ha⟩
    · simp only [newSeed] at h1
      split_ifs at h1
      · simp at h1; obtain ⟨rfl, rfl⟩ := h1; exact ⟨hm, by simp⟩
      · simp only [eval_bind, eval_coin, PMF.mem_support_bind_iff] at h1
        obtain ⟨⟨m, ms⟩, a, c, b, d⟩ := h1
        simp at d; obtain ⟨rfl, rfl⟩ := d
        have : m ∈ S.master.support ∧ ∀ x ∈ ms, x.2 ∈ S.master.support := by
          cases g : s.masters.get j with
          | some r =>
            rw [ro_of_some _ g] at a; simp at a; obtain ⟨rfl, rfl⟩ := a
            exact ⟨hm _ (Log.mem_of_get g), hm⟩
          | none =>
            rw [ro_of_none _ g] at a; simp only [PMF.mem_support_map_iff] at a
            obtain ⟨r, hr, z⟩ := a; cases z
            exact ⟨hr, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exacts [hr, hm x hx]⟩
        obtain ⟨y, hy, z⟩ := w.derive m this.1 l
        rw [show (S.derive m l).eval H = _ from z] at b
        simp at b; subst b
        exact ⟨this.2, by simpa using hy⟩
  rcases sd with _ | sd
  · simp at h2; subst h2; exact ⟨this.1, none, by simp [← k], rfl, by simp⟩
  · simp only [eval_bind, PMF.mem_support_bind_iff] at h2
    obtain ⟨⟨l, x⟩, h3, h2⟩ := h2
    simp at h2; subst h2
    exact ⟨this.1, x, by simp [← k], rfl, fun y hy => ⟨sd, this.2 _ rfl, l, by rw [← Option.mem_def.1 hy]; exact h3⟩⟩

theorem inv_key {src s p o} (i : Inv C L H s p)
    (h : Out H e t₀ (par C) (mid (M := M) K false lim (.key src) s) p o) : Inv C L H o.1.2 o.2 := by
  obtain ⟨r, p', g, rfl⟩ := Out.map h
  obtain ⟨h₁, h₂⟩ := out_srv g
  obtain ⟨hm, k, e₁, e₂, e₃⟩ := may_key w i.masters h₁
  dsimp only at h₂ e₁ e₂ hm ⊢
  have up : ∀ r', some r' ∈ s.f.keys → some r' ∈ s.f.keys ++ [r.2.map Prod.snd] := fun _ => List.mem_append_left _
  refine ⟨by simp [e₁, e₂, i.keys], by simp [i.refs], fun x hx => ?_, hm, h₂ ▸ i.held, h₂ ▸ i.count,
    h₂ ▸ i.valid, h₂ ▸ i.short, fun v hv => ?_, fun a r' b => up _ (i.known a r' b), fun a b => ?_,
    fun a => ?_, fun x hx => ⟨(i.sess x hx).1, fun z hz => e₁ ▸ ((i.sess x hx).2 z hz).grow⟩, fun a => ?_⟩
  · rw [e₁] at hx
    rcases List.mem_append.1 hx with hx | hx
    exacts [i.made x hx, e₃ x (by simpa [eq_comm] using hx)]
  · rcases List.mem_append.1 hv with hv | hv
    · rw [e₂] at hv
      obtain ⟨x, hx, rfl⟩ : ∃ x, k = some x ∧ (x.2, S.ref x.1) = v := by simpa [pub] using hv
      exact ⟨names_made w (e₃ x hx), fun _ => by simp [e₂, hx, pub]⟩
    · exact ⟨(i.named v hv).1, fun a => up _ ((i.named v hv).2 a)⟩
  · by_cases c : s.m.stale
    · exact (i.stale c b).grow
    obtain ⟨x, hx, a⟩ : ∃ x, r.2 = some x ∧
        (some x.2 ∈ s.f.keys ∨ some x.2 ∈ s.f.held ∨ s.f.named.lookup x.1 ≠ none) := by
      simpa [c, Option.any_eq_true] using a
    have : some x.2 ∈ s.f.keys := by
      rcases a with a | a | a
      · exact a
      · exact i.known b _ a
      · obtain ⟨r', hr⟩ := Option.ne_none_iff_exists'.1 a
        have n := i.named _ (mem_of_lookup hr)
        rw [e₂] at hx
        obtain ⟨y, hy, rfl⟩ : ∃ y, k = some y ∧ (y.2, S.ref y.1) = x := by simpa [pub] using hx
        exact (n.1.uniq (names_made w (e₃ y hy))) ▸ n.2 b
    rw [i.refs] at this
    obtain ⟨y, hy, z⟩ := List.mem_map.1 this
    obtain ⟨y', rfl, z'⟩ := Option.map_eq_some_iff.1 z
    exact fun pw => (List.pairwise_append.1 pw).2.2 _ hy _ (List.mem_singleton_self _) y' rfl x hx z'
  · obtain ⟨x, hx, z⟩ := i.other a
    exact ⟨x, List.mem_append_left _ hx, h₂ ▸ z⟩
  · obtain ⟨x, hx, z, z'⟩ := i.zero a
    refine ⟨x, hx, e₁ ▸ z.grow, fun y hy => z' y ?_⟩
    obtain ⟨y', hy', -⟩ := z
    rw [e₁, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy').1] at hy
    exact hy

theorem may_load {ld} {c c' : Cls C} {a : List Leak × Option Bytes}
    (h : May H ((S.simulated C.marked false).clients ⊤ (.load ld) c) (a, c')) :
    ∃ k : Option S.CK, a.2 = k.map S.cref ∧ c'.keys = c.keys ++ [k] ∧ match (generalizing := false) ld with
      | .full pk _ => c'.valid = c.valid ++ k.toList.map (fun k => (S.cref k, pk)) ∧ c'.short = c.short ∧
          ∀ x ∈ k, Names S H pk (S.cref x)
      | .short sh _ => c'.valid = c.valid ∧ c'.short = c.short ++ k.toList.map (fun k => (S.cref k, sh)) ∧
          ∀ x ∈ k, ∃ l, Gives H (S.stored sh (S.cref x)) (l, some x) := by
  rcases ld with ⟨pk, r⟩ | ⟨sh, r⟩ <;> simp only [clients, May] at h
  · obtain ⟨⟨l, k⟩, g⟩ := w.key.validate pk r
    have g' : ((S.simulated C.marked false).validate pk r).eval H = _ := g
    simp only [eval_bind, g', pure_def, eval_pure] at h
    erw [PMF.pure_bind] at h
    cases (PMF.mem_support_pure_iff ..).1 h
    refine ⟨k, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    cases hx
    obtain ⟨l', a⟩ := w.unpinned _ _ _ _ g
    exact ⟨_, _, a, rfl⟩
  · split_ifs at h
    · obtain ⟨⟨l, k⟩, g⟩ := w.key.stored sh r
      have g' : ((S.simulated C.marked false).stored sh r).eval H = _ := g
      simp only [eval_bind, g', pure_def, eval_pure] at h
      erw [PMF.pure_bind] at h
      cases (PMF.mem_support_pure_iff ..).1 h
      refine ⟨k, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
      cases hx
      exact ⟨l, (w.pinnedShort _ _ _ _ g).symm ▸ g⟩
    · cases (PMF.mem_support_pure_iff ..).1 h
      exact ⟨none, rfl, rfl, rfl, by simp, by simp⟩

theorem inv_load {ld s p o} (i : Inv C L H s p)
    (h : Out H e t₀ (par C) (mid (M := M) K false lim (.cli (.load ld)) s) p o) : Inv C L H o.1.2 o.2 := by
  obtain ⟨r, p', h, h'⟩ := Out.bind h
  obtain ⟨h₁, h₂⟩ := out_cli h
  obtain ⟨k, e₁, e₂, e₃⟩ := may_load w h₁
  dsimp only at h₂ e₁ e₂ e₃
  have : ∃ d : Bool, o = ((r, { s with
      f.held := s.f.held ++ [r.2], f.named := naming ld r.2 ++ s.f.named
      m.alien := s.m.alien || r.2.any fun k => some k ∉ s.f.keys
      m.other := s.m.other || d
      m.odd := s.m.odd || r.2.any fun k => ¬ (s.f.wanted ld).all (· = k) }), p') ∧
      (d → ∃ x, some x ∈ s.keys ∧ r.2 = some x.2 ∧ May H (differs S x.1 ld) true) := by
    split at h' <;> obtain ⟨d, p₂, a, b⟩ := h'.bind
    · rename_i x hx
      obtain ⟨a₁, a'⟩ := a.hon
      cases a'
      refine ⟨d, b.pure, fun z => ⟨x, ?_, ?_, z ▸ a₁⟩⟩
      all_goals
        simp only [Option.bind_eq_some_iff, Option.join_eq_some_iff] at hx
        obtain ⟨j, ⟨y, hy, hj⟩, hx⟩ := hx
      · exact List.mem_of_getElem? hx
      · obtain ⟨l, z, -⟩ := List.idxOf?_eq_some_iff.1 hj
        have := List.getElem?_eq_getElem l
        rw [z, i.refs, List.getElem?_map, hx] at this
        simp at this; rw [hy, this]
    · cases a.pure; exact ⟨false, b.pure, by simp⟩
  obtain ⟨d, rfl, hd⟩ := this
  have al : ∀ {a b : Bool}, (a || b) = false → a = false := fun z => (Bool.or_eq_false_iff.1 z).1
  have sub : p.2.valid ⊆ p'.2.valid ∧ p.2.short ⊆ p'.2.short := by
    cases ld <;> simp [e₃.1, e₃.2.1]
  refine ⟨h₂ ▸ i.keys, i.refs, h₂ ▸ i.made, h₂ ▸ i.masters, by simp [e₁, e₂, i.held], ?_, ?_, ?_, fun v hv => ?_,
    fun a x b => ?_, fun a b => i.stale a (al b), fun a => ?_, h₂ ▸ i.sess, h₂ ▸ i.zero⟩
  · have := i.count
    cases ld <;> cases k <;> simp [e₃.1, e₃.2.1] <;> omega
  · cases ld <;> rw [e₃.1]
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact i.valid v hv
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact e₃.2.2 x (by simpa using hx)
    · exact i.valid
  · cases ld <;> rw [e₃.2.1]
    · exact i.short
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact i.short v hv
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        obtain ⟨l, a⟩ := e₃.2.2 x (by simpa using hx)
        exact ⟨l, x, a, rfl⟩
  · rcases List.mem_append.1 hv with hv | hv
    · rcases ld with ⟨pk, _⟩ | _ <;> rcases k with _ | k <;> simp [e₁, naming] at hv
      subst hv
      exact ⟨e₃.2.2 k rfl, fun a => by simpa [e₁] using (Bool.or_eq_false_iff.1 a).2⟩
    · exact ⟨(i.named v hv).1, fun a => (i.named v hv).2 (al a)⟩
  · rcases List.mem_append.1 b with b | b
    · exact i.known (al a) x b
    · simpa [← List.mem_singleton.1 b] using (Bool.or_eq_false_iff.1 a).2
  · rcases Bool.or_eq_true_iff.1 a with a | a
    · obtain ⟨x, hx, z⟩ := i.other a
      exact ⟨x, hx, z.imp (fun ⟨y, b, c⟩ => ⟨y, sub.1 b, c⟩) fun ⟨y, b, c⟩ => ⟨y, sub.2 b, c⟩⟩
    · obtain ⟨x, hx, b, c⟩ := hd a
      rw [e₁] at b
      obtain ⟨y, rfl, b'⟩ := Option.map_eq_some_iff.1 b
      refine ⟨x, hx, ?_⟩
      rcases ld with ⟨pk, _⟩ | ⟨sh, _⟩
      · exact .inl ⟨pk, by simp [e₃.1, b'], by simpa [differs, May] using c⟩
      · refine .inr ⟨sh, by simp [e₃.2.1, b'], fun g => ?_⟩
        simp [differs, May, show (S.shorten x.1).eval H = _ from g, PMF.pure_map] at c

omit w in
theorem may_other {q} (hq : Cli.wLoad q = 0) {c c' : Cls C} {a}
    (h : May H ((S.simulated C.marked false).clients ⊤ q c) (a, c')) :
    c'.keys = c.keys ∧ c'.valid = c.valid ∧ c'.short = c.short :=
  let a := (leaves_keys (S.simulated C.marked false) ⊤ q hq c).may h; ⟨a.1, a.2.1, a.2.2.1⟩

omit w in
/-- A step that leaves keys and loads alone. -/
theorem Inv.keep {s s' : Mid} {p p' : Par C} (i : Inv C L H s p) (h₁ : p'.1 = p.1)
    (h₂ : p'.2.keys = p.2.keys ∧ p'.2.valid = p.2.valid ∧ p'.2.short = p.2.short)
    (e : s'.keys = s.keys ∧ s'.f.keys = s.f.keys ∧ s'.f.held = s.f.held ∧ s'.f.named = s.f.named ∧
      s'.m.alien = s.m.alien ∧ s'.m.stale = s.m.stale ∧ s'.m.other = s.m.other)
    (sess : ∀ x ∈ s'.sessions, x.1 < s'.f.sessions.length ∧
      ∀ e, s'.f.sessions[x.1]?.join = some e → Permits L H p.1.keys x.2.i e.tag e.inputs)
    (zero : s'.m.zero → ∃ x ∈ s'.own, Permits L H p.1.keys x.1 x.2.1 [x.2.2] ∧
      ∀ k, p.1.keys[x.1]? = some (some k) → ∃ l, May H (S.evaluate k.1 x.2.1 x.2.2) (l, none)) :
    Inv C L H s' p' := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
  obtain ⟨a, b, c⟩ := h₂
  exact ⟨by rw [e₁, h₁, i.keys], by rw [e₁, e₂, i.refs], h₁ ▸ i.made, h₁ ▸ i.masters, by rw [e₃, a, i.held],
    by rw [e₃, b, c]; exact i.count, b ▸ i.valid, c ▸ i.short, by rw [e₄, e₅, e₂]; exact i.named,
    by rw [e₅, e₃, e₂]; exact i.known, by rw [e₆, e₅, e₁]; exact i.stale, by rw [e₇, e₁, b, c]; exact i.other,
    h₁ ▸ sess, h₁ ▸ zero⟩

omit w in
theorem mem_put {s : Mid} {j e x} (h : x ∈ (s.put j e).sessions) : x = (j, e) ∨ x ∈ s.sessions :=
  (List.mem_cons.1 h).imp_right fun a => (List.mem_filter.1 a).1

omit w in
theorem nonces_support {n xs} (h : xs ∈ (nonces K n).support) :
    ∃ ys : List O, ys.length = n ∧ xs = ys.map K.bytes := by
  induction n generalizing xs with
  | zero => exact ⟨[], rfl, by simpa [nonces] using h⟩
  | succ n ih =>
    simp only [nonces, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨y, -, l, hl, rfl⟩ := h
    obtain ⟨ys, a, rfl⟩ := ih hl
    exact ⟨y :: ys, by simp [a], rfl⟩

theorem inv_start (hn : ∀ ys : List O, ys.length = S.nOut → K.okLens (ys.map fun y => (K.bytes y).length))
    {k t xs s p o} (i : Inv C L H s p)
    (h : Out H e t₀ (par C) (mid (M := M) K false lim (.cli (.start k t xs)) s) p o) : Inv C L H o.1.2 o.2 := by
  have old : ∀ a, ∀ x ∈ s.sessions, x.1 < (s.f.sessions ++ [a]).length ∧
      ∀ e, (s.f.sessions ++ [a])[x.1]?.join = some e → Permits L H p.1.keys x.2.i e.tag e.inputs :=
    fun a x hx => ⟨by simpa using Nat.lt_succ_of_lt (i.sess x hx).1,
      by rw [List.getElem?_append_left (i.sess x hx).1]; exact (i.sess x hx).2⟩
  simp only [mid, Bool.false_eq_true, if_false] at h
  split at h
  · obtain ⟨r, p', g, rfl⟩ := h.map
    exact i.keep (out_cli g).2 (may_other rfl (out_cli g).1) (by simp) (old _) i.zero
  rename_i j hj
  split at h
  · obtain ⟨r, p', g, rfl⟩ := h.map
    exact i.keep (out_cli g).2 (may_other rfl (out_cli g).1) (by simp) (old _) i.zero
  rename_i ok
  obtain ⟨xs', _, a, h⟩ := h.bind
  obtain ⟨zs, _, a, z⟩ := a.map
  cases z
  obtain ⟨a₁, a'⟩ := a.coin
  cases a'
  obtain ⟨ys, hy, rfl⟩ := nonces_support a₁
  obtain ⟨r, p', b, h⟩ := h.bind
  have k₁ := (out_cli b).2
  have k₂ := may_other rfl (out_cli b).1
  split at h
  swap
  · cases h.pure; exact i.keep k₁ k₂ (by simp) (old _) i.zero
  rename_i req hr
  obtain ⟨vs, p₂, c₀, h⟩ := h.bind
  obtain ⟨c', c⟩ := out_values c₀
  cases c'
  cases h.pure
  obtain ⟨ref, href, hj⟩ := Option.bind_eq_some_iff.1 hj
  obtain ⟨ck, hck, rfl⟩ : ∃ ck, p.2.keys[k]? = some (some ck) ∧ S.cref ck = ref := by
    rw [i.held, List.getElem?_map] at href
    rcases g : p.2.keys[k]? with _ | _ | ck <;> simp [g] at href
    exact ⟨ck, rfl, href⟩
  obtain ⟨sk, hsk, hrf⟩ : ∃ sk, p.1.keys[j]? = some (some sk) ∧ S.ref sk.1 = S.cref ck := by
    obtain ⟨l, z, -⟩ := List.idxOf?_eq_some_iff.1 hj
    have := List.getElem?_eq_getElem l
    rw [z, i.refs, i.keys, List.map_map, List.getElem?_map] at this
    rcases g : p.1.keys[j]? with _ | _ | sk <;> simp [g, pub] at this
    exact ⟨sk, rfl, this⟩
  obtain ⟨l, st, m⟩ : ∃ l st, May H (C.start ck t (xs.map List.length)) (l, some st) := by
    have := (out_cli b).1
    simp only [clients] at this
    erw [hck] at this
    simp only [Bool.false_eq_true, if_false, simulated, ClientSim.marked, May, eval_bind, eval_map, pure_def, eval_pure] at this
    obtain ⟨_, z₁, z₂⟩ := (PMF.mem_support_bind_iff ..).1 this
    obtain ⟨_, z₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 z₁
    obtain ⟨⟨l, _ | st⟩, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 z₃
    · cases hr.symm.trans (congrArg (·.1.2) ((PMF.mem_support_pure_iff ..).1 z₂))
    · exact ⟨l, st, m⟩
  have p₁ : Permits L H p.1.keys j t xs :=
    ⟨sk, hsk, fun x hx => hrf ▸ (w.start _ _ _ _ _ m).2.2 _ (List.mem_map_of_mem hx)⟩
  have p₂ : ∀ x ∈ (ys.map K.bytes).take S.nOut, Permits L H p.1.keys j t [x] := fun x hx => by
    have := w.relen ck t _ _ (hn ys hy) (w.start _ _ _ _ _ m).2.1
    have m' : May H (C.start ck t (ys.map fun y => (K.bytes y).length)) _ :=
      this ▸ (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
    obtain ⟨y, a, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hx)
    exact ⟨sk, hsk, by simpa [hrf] using (w.start _ _ _ _ _ m').2.2 _ (List.mem_map_of_mem a)⟩
  refine i.keep k₁ k₂ (by simp [Mid.put]) (fun x hx => ?_) fun a => ?_
  · rcases mem_put hx with rfl | hx
    · refine ⟨by simp [Mid.put], fun e he => ?_⟩
      simp [Mid.put, href, hr] at he
      subst he; exact p₁
    · exact old _ x hx
  · rcases Bool.or_eq_true_iff.1 a with a | a
    · obtain ⟨x, hx, z⟩ := i.zero a
      exact ⟨x, List.mem_append_right _ hx, z⟩
    · obtain ⟨x, hx, z⟩ := c (by simpa using a)
      exact ⟨(j, t, x), List.mem_append_left _ (List.mem_map_of_mem hx), p₂ x hx, k₁ ▸ z⟩

omit w in
theorem touch_all (l : List Bytes) (i t) (s : Mid) : let s' := l.foldl (fun s x => s.touch (i, t, x)) s
    s'.keys = s.keys ∧ s'.f = s.f ∧ s'.own = s.own ∧ s'.sessions = s.sessions ∧ s'.m.alien = s.m.alien ∧
      s'.m.stale = s.m.stale ∧ s'.m.other = s.m.other ∧ s'.m.zero = s.m.zero := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => exact ih _

omit w in
theorem inv_finish {j r s p o} (i : Inv C L H s p)
    (h : Out H e t₀ (par C) (mid (M := M) K false lim (.cli (.finish j r)) s) p o) : Inv C L H o.1.2 o.2 := by
  simp only [mid, Bool.false_eq_true, if_false] at h
  split at h
  · cases h.pure; exact i
  rename_i e₀ he
  split at h
  · cases h.pure; exact i
  have old : ∀ x ∈ s.sessions, x.1 < (s.f.sessions.set j (some { e₀ with isOpen := false })).length ∧
      ∀ e, (s.f.sessions.set j (some { e₀ with isOpen := false }))[x.1]?.join = some e →
        Permits L H p.1.keys x.2.i e.tag e.inputs := fun x hx => by
    refine ⟨by simpa using (i.sess x hx).1, fun e a => ?_⟩
    by_cases c : j = x.1
    · subst c
      rw [List.getElem?_set_self (i.sess x hx).1] at a
      cases a; exact (i.sess x hx).2 e₀ he
    · rw [List.getElem?_set_ne c] at a; exact (i.sess x hx).2 e a
  obtain ⟨r, p', b, h⟩ := h.bind
  have k₁ := (out_cli b).2
  have k₂ := may_other rfl (out_cli b).1
  have look : ∀ {o}, s.sessions.lookup j = some o → (j, o) ∈ s.sessions := fun a => by
    obtain ⟨l₁, l₂, a, -⟩ := List.lookup_eq_some_iff.1 a
    simp [a]
  split at h
  · cases h.pure
    split <;> exact i.keep k₁ k₂ (by simp) old i.zero
  · rename_i o ho _
    cases h.pure
    exact i.keep k₁ k₂ (by simp [Mid.put]) (fun x hx => by
      rcases mem_put hx with rfl | hx
      exacts [old _ (look ho), old x hx]) i.zero
  rename_i o ys ho _
  split at h <;>
  · obtain ⟨ok, _, a, h⟩ := h.bind
    cases a.pure
    obtain ⟨vs, p₂, c₀, h⟩ := h.bind
    obtain ⟨c', c⟩ := out_values c₀
    cases c'
    cases h.pure
    refine i.keep k₁ k₂ (by simp [touch_all, Mid.put]) (fun x hx => ?_) fun a => ?_
    · simp only [touch_all] at hx ⊢
      rcases mem_put hx with rfl | hx
      exacts [old (j, o) (look ho), old x hx]
    · simp only [touch_all] at a ⊢
      rcases Bool.or_eq_true_iff.1 a with a | a
      · obtain ⟨x, hx, z⟩ := i.zero a
        exact ⟨x, List.mem_append_right _ hx, z⟩
      · obtain ⟨x, hx, z⟩ := c (by simpa using a)
        obtain ⟨k, hk, g⟩ := (i.sess _ (look ho)).2 e₀ he
        exact ⟨(o.i, e₀.tag, x), List.mem_append_left _ (List.mem_map_of_mem hx),
          ⟨k, hk, by simpa using g x (List.mem_of_mem_take hx)⟩, k₁ ▸ z⟩

theorem inv_step (hn : ∀ ys : List O, ys.length = S.nOut → K.okLens (ys.map fun y => (K.bytes y).length))
    {q s p o} (i : Inv C L H s p)
    (h : Out H e t₀ (par C) (mid (M := M) K false lim q s) p o) : Inv C L H o.1.2 o.2 := by
  rcases q with ⟨_, z⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _)
  · exact z.elim
  · exact inv_key w i h
  iterate 2
    simp only [mid] at h; split at h
    · cases h.pure; exact i
    obtain ⟨r, p', g, rfl⟩ := h.map
    cases out_same rfl g
    exact i.keep rfl ⟨rfl, rfl, rfl⟩ (by simp) i.sess i.zero
  · simp only [mid, Bool.false_eq_true, if_false] at h; split at h
    · cases h.pure; exact i
    obtain ⟨r, p', a, h⟩ := h.bind
    cases out_same rfl a
    split at h <;> cases h.pure
    swap; · exact i
    split
    · rename_i j e₀ hf
      split
      · exact i.keep rfl ⟨rfl, rfl, rfl⟩ (by simp) i.sess i.zero
      · refine i.keep rfl ⟨rfl, rfl, rfl⟩ (by simp [Mid.put]) (fun x hx => ?_) i.zero
        rcases mem_put hx with rfl | hx
        exacts [i.sess (j, e₀) (List.mem_of_find?_eq_some hf), i.sess x hx]
    · exact i.keep rfl ⟨rfl, rfl, rfl⟩ (by simp) i.sess i.zero
  iterate 2
    simp only [mid] at h; split at h
    · cases h.pure; exact i
    obtain ⟨r, p', g, rfl⟩ := h.map
    cases out_same rfl g
    exact i.keep rfl ⟨rfl, rfl, rfl⟩ (by simp [Mid.touch]) i.sess i.zero
  exacts [inv_load w i h, inv_start w hn i h, inv_finish i h]

theorem inv_run (hn : ∀ ys : List O, ys.length = S.nOut → K.okLens (ys.map fun y => (K.bytes y).length)) :
    ∀ o ∈ ((M.at H e t₀).run (dummyProg (M := M) K C lim Z)).support, Inv C L H o.1.2 o.2 := by
  intro o ho
  rw [dummyProg, midAdv, serve_wrap, at_run] at ho
  obtain ⟨o₁, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  rw [run_map] at h₁
  obtain ⟨o₂, h₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
  have at' : ∀ {G σ : Type} {RG : G → Type} (g : ∀ q, σ → M.Prog (RG q × σ)) (A : M.Adv G RG α) (s : σ),
      drive (M := M) g A s = drive (M := M.at H e t₀) g A s := fun g A s => by
    unfold drive; congr 1; funext q s; cases q <;> rfl
  rw [at'] at h₂
  refine drive_inv (M := M.at H e t₀) (fun s : Mid × Par C => Inv C L H s.1 s.2) (fun q s t i o h₃ => ?_) Z
    (s := ({}, {}, {})) (by constructor <;> first | rfl | simp) t₀ o₂ h₂
  erw [through_serve (M := M), run_map] at h₃
  obtain ⟨o₄, h₄, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₃
  exact inv_step (M := M) w hn i ⟨t, o₄.2, h₄⟩

end Sylvanite.Final.Uc.Wrap.Keys
