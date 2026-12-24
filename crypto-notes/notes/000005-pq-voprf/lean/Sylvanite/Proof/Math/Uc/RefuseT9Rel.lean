import Sylvanite.Proof.Math.Uc.RefuseT9Base
/-! The relation between the first hybrid and the bookkeeper on the ghost. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {n m : ℕ} {α β γ δ : Type} {H : Q → A}

namespace T9

theorem lift_heads {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {p : PMF α} {p' : PMF β} {k : α → PMF γ}
    {k' : β → PMF δ} (h : Lift Φ 0 p p') (hk : ∀ a ∈ p.support, ∀ b ∈ p'.support, Φ a b →
      ∀ x ∈ (k a).support, ∀ y ∈ (k' b).support, Ψ x y) : Lift Ψ 0 (p.bind k) (p'.bind k') := by
  simpa using h.bind (δ := 0) fun a ha b hb e => Lift.of_forall (hk a ha b hb e)

theorem head_plain (c : Comp Q (fun _ => A) β) (k) (u : GTrace Q F) : Lift (fun o o' => o.1 = o'.1) 0
    ((low U (plain P c) k).eval H) ((rtr (gplain c) u).eval H) :=
  lift_marginal ((eval_plain c k).trans (eval_rtr_plain c u).symm)

theorem head_srv (q : Srv) {k : Low P} {g : GLow C F} (e : g.1.servers = k.1.1.servers) :
    Lift (fun o o' => (o.1, o.2.1.1.servers) = (o'.1, o'.2.1.servers)) 0
      ((low U (kq P (.srv q)) k).eval H) ((glow U bytes (op (.srv q)) g).eval H) := by
  refine lift_marginal ?_
  rw [eval_srv, e, low_kq, eval_map, PMF.map_comp, ← eval_logged (P := P) (S.servers q k.1.1.servers) k.1.2]
  refine ((PMF.map_comp (g := fun o : _ × Keys P × P.L => (o.1, o.2.1.servers)) (f := Prod.fst) ..).symm.trans ?_)
  rw [eval_tr]
  cases q with
  | key src =>
    simp only [keyCall, eval_bind, PMF.map_bind, pure_def, eval_pure, PMF.pure_map, PMF.bind_const]
    rfl
  | _ => simp only [keyCall, eval_map, PMF.map_comp]; rfl

/-- New plain queries are not last queries. -/
def Calm (P : Shape S C O F) (u u' : GTrace Q F) : Prop :=
  ∀ q, .plain q ∈ u' → .plain q ∈ u ∨ P.read q = none

theorem Calm.refl (u : GTrace Q F) : Calm P u u := fun _ => .inl
theorem Calm.trans {u u' u'' : GTrace Q F} (h : Calm P u u') (h' : Calm P u' u'') : Calm P u u'' :=
  fun q e => (h' q e).elim (h q) .inr
theorem calm_of {u u' : GTrace Q F} (h : Grows' (P.read · ≠ none) u u') : Calm P u u' :=
  fun q e => (h.2 _ e).imp_right fun ⟨_, a, b⟩ => by cases a; exact not_not.1 b
theorem Calm.named {u u' : GTrace Q F} (h : Calm P u u') (q x) : Calm P u (.named q x :: u') :=
  fun q e => h q (by simpa using e)

variable (ha : Apart U) (hl : Laws U bytes H) {g g' : GLow C F} {b b' : Books F}

include ha in
theorem may_search {p r f l o} (h : May H (glow U bytes (search p r f l) g) (o, g')) :
    (∃ t, g'.1 = { g.1 with tested := t }) ∧ Calm P g.2 g'.2 := by
  induction l generalizing g with
  | nil => cases of_pure (H := H) h; exact ⟨⟨_, rfl⟩, .refl _⟩
  | cons a l ih =>
    rw [search, glow_bind] at h
    obtain ⟨⟨x, g₁⟩, h₁, h₂⟩ := may_bind.1 h
    obtain ⟨c, -, -, e, w⟩ := may_test ha h₁
    cases x
    · obtain ⟨⟨t, e'⟩, w'⟩ := ih h₂
      exact ⟨⟨t, by rw [e', e]⟩, (calm_of w).trans w'⟩
    · cases of_pure (H := H) h₂
      exact ⟨⟨_, e⟩, calm_of w⟩

/-- The points at which outputs were filed. -/
abbrev filed (b : Books F) : List Triple := b.ones ++ b.devs.map Prod.fst

/-- The books changed only in the files of outputs, whose new points are in `X`; the ghost changed only in its
tests; and the trace is `Calm`. -/
def Frame (P : Shape S C O F) (X : Triple → Prop) (b : Books F) (g : GLow C F) (b' : Books F)
    (g' : GLow C F) : Prop :=
  (∃ o d, b' = { b with ones := o, devs := d }) ∧ (∀ p ∈ filed b', p ∈ filed b ∨ X p) ∧
    (∃ t, g'.1 = { g.1 with tested := t }) ∧ Calm P g.2 g'.2

theorem Frame.trans {X b₁ g₁} (h : Frame P X b g b₁ g₁) (h' : Frame P X b₁ g₁ b' g') :
    Frame P X b g b' g' := by
  obtain ⟨⟨o, d, rfl⟩, a, ⟨t, e⟩, c⟩ := h
  obtain ⟨⟨o', d', rfl⟩, a', ⟨t', e'⟩, c'⟩ := h'
  exact ⟨⟨_, _, rfl⟩, fun p x => (a' p x).elim (a p) .inr, ⟨t', by rw [e', e]⟩, c.trans c'⟩

theorem Frame.mono {X Y : Triple → Prop} (h : Frame P X b g b' g') (e : ∀ p, X p → Y p) :
    Frame P Y b g b' g' := ⟨h.1, fun p x => (h.2.1 p x).imp_right (e p), h.2.2⟩

theorem Frame.servers {X} (h : Frame P X b g b' g') : g'.1.servers = g.1.servers := by
  obtain ⟨t, e⟩ := h.2.2.1; rw [e]

/-- The value of an output. -/
def val (P : Shape S C O F) (bytes : O → Bytes) (H : Q → A) (r t x : Bytes) (w : F) : Bytes :=
  bytes (P.split (H (P.last (r, t, x, w)))).1

include ha hl in
theorem may_file {p d y r' c nm} {g₁ : GLow C F} {b₁ : Books F} (hc : Sym P H g.1.servers p (some (r', c)))
    (fr : Frame P (· = p) b g b₁ g₁)
    (h : May H (glow U bytes ((fun y => (bytes y, b₁)) <$> op (.out p d nm)) g₁) ((y, b'), g')) :
    y = val P bytes H r' p.2.1 p.2.2 (d * c) ∧ Frame P (· = p) b g b' g' := by
  rw [glow_map] at h
  replace h := may_map.1 h
  obtain ⟨⟨y', g₂⟩, h, e⟩ := h
  cases e
  obtain ⟨c', u, s, e, w, e1, e2⟩ := may_out ha h
  rw [fr.servers] at s
  cases Sym.unique hl s hc
  refine ⟨congrArg bytes e1, fr.trans ⟨⟨_, _, rfl⟩, fun _ => .inl, ⟨_, e⟩, ?_⟩⟩
  rw [e2]; exact (calm_of w).named _ _

include ha hl in
theorem may_bookOut {p r d y r' c} (hc : Sym P H g.1.servers p (some (r', c)))
    (h : May H (glow U bytes (bookOut P bytes n p r d b) g) ((y, b'), g')) :
    y = val P bytes H r' p.2.1 p.2.2 (d * c) ∧ Frame P (· = p) b g b' g' := by
  have same : Frame P (· = p) b g b g := ⟨⟨_, _, rfl⟩, fun _ => .inl, ⟨_, rfl⟩, .refl _⟩
  have f1 : ∀ q ∈ filed { b with ones := p :: b.ones }, q ∈ filed b ∨ q = p := fun q x =>
    (List.mem_cons.1 x).symm
  have f2 : ∀ q ∈ filed { b with devs := (p, d) :: b.devs }, q ∈ filed b ∨ q = p := fun q x => by
    simp only [filed, List.map_cons, List.mem_append, List.mem_cons] at x ⊢; tauto
  unfold bookOut at h
  dsimp only at h
  split_ifs at h
  · exact may_file ha hl hc same h
  · split at h
    · exact may_file ha hl hc same h
    · exact may_file ha hl hc ⟨⟨_, _, rfl⟩, f1, ⟨_, rfl⟩, .refl _⟩ h
  · exact may_file ha hl hc same h
  · rw [glow_bind] at h
    obtain ⟨⟨o, g₁⟩, h₁, h₂⟩ := may_bind.1 h
    obtain ⟨e, w⟩ := may_search ha h₁
    cases o
    · exact may_file ha hl hc ⟨⟨_, _, rfl⟩, f2, e, w⟩ h₂
    · exact may_file ha hl hc ⟨⟨_, _, rfl⟩, fun _ => .inl, e, w⟩ h₂

include ha hl in
theorem may_bookOuts {i r t} {l : List (Bytes × F)} {ys} {c : Bytes → F}
    (hc : ∀ a ∈ l, Sym P H g.1.servers (i, t, a.1) (some (r, c a.1)))
    (h : May H (glow U bytes (bookOuts P bytes n i r t l b) g) ((ys, b'), g')) :
    ys = l.map (fun a => val P bytes H r t a.1 (a.2 * c a.1)) ∧
      Frame P (fun p => ∃ a ∈ l, p = (i, t, a.1)) b g b' g' := by
  induction l generalizing b g ys with
  | nil => cases of_pure (H := H) h; exact ⟨rfl, ⟨_, _, rfl⟩, fun _ => .inl, ⟨_, rfl⟩, .refl _⟩
  | cons a l ih =>
    rw [bookOuts, glow_bind] at h
    obtain ⟨⟨⟨y, b₁⟩, g₁⟩, h₁, h₂⟩ := may_bind.1 h
    obtain ⟨rfl, f₁⟩ := may_bookOut ha hl (hc a (by simp)) h₁
    simp only [glow_map] at h₂
    obtain ⟨⟨⟨ys, b₂⟩, g₂⟩, h₃, e⟩ := may_map.1 h₂
    cases e
    obtain ⟨rfl, f₂⟩ := ih (fun x hx => by rw [f₁.servers]; exact hc x (.tail _ hx)) h₃
    exact ⟨rfl, (f₁.mono fun p e => ⟨a, by simp, e⟩).trans
      (f₂.mono fun p ⟨x, hx, e⟩ => ⟨x, .tail _ hx, e⟩)⟩

theorem sym_of {sv : S.Servers} {i sk pk t x o} (e : sv.keys[i]? = some (some (sk, pk)))
    (h : Gives H (P.symbol (P.key sk) (S.ref sk) t x) o) :
    Sym P H sv (i, t, x) (o.map (S.ref sk, ·)) := by
  unfold Sym symbolAt
  simp only [e, Option.join_some]
  exact may_map.2 ⟨o, Gives.may h, rfl⟩

theorem Sym.congr {sv sv' : S.Servers} {p o} (e : sv'.keys[p.1]? = sv.keys[p.1]?)
    (h : Sym P H sv p o) : Sym P H sv' p o := by
  unfold Sym symbolAt at *; rwa [e]

include ha hl in
theorem may_outputs' {k₀ r t} {nm : Bytes × C.Dev → Index} {xs : List (Bytes × C.Dev)} {ys} {k k' : Low P}
    {c : Bytes → Option F} (hc : ∀ x, Gives H (P.symbol k₀ r t x) (c x))
    (h : May H (low U (xs.mapM fun xd => output bytes k₀ r t xd.1 (P.dev xd.2) (nm xd)) k) (ys, k')) :
    k'.1.1 = k.1.1 ∧ ys = xs.map fun a => (c a.1).map fun c => val P bytes H r t a.1 (P.dev a.2 * c) := by
  induction xs generalizing k ys with
  | nil => cases may_pure.1 h; simp
  | cons a xs ih =>
    rw [List.mapM_cons, low_bind] at h
    replace h := may_bind.1 h; obtain ⟨⟨y, k₁⟩, h, e⟩ := h
    rw [low_bind] at e
    replace e := may_bind.1 e; obtain ⟨⟨ys, k₂⟩, e, e'⟩ := e
    cases may_pure.1 e'
    obtain ⟨b1, rfl⟩ := ih e
    rw [output, low_bind] at h
    clear e
    replace h := may_bind.1 h; obtain ⟨⟨o, k₃⟩, h, e⟩ := h
    replace h := may_plain (Avoids.false _) h; obtain ⟨h, e1, -⟩ := h
    have := Gives.eq (hc a.1) h
    rcases o with _ | w
    · cases may_pure.1 e; exact ⟨b1.trans e1, by simp [← this]⟩
    · simp only [low_map] at e
      replace e := may_map.1 e; obtain ⟨a, e, e'⟩ := e
      cases may_named e; cases e'
      exact ⟨b1.trans e1, by simp [← this, val]⟩

def strip (f : Fn) : Fn := { f with named := [] }

theorem strip_spend (f : Fn) (i t n) : (strip f).spend i t n = (f.spend i t n).map strip := by
  unfold Fn.spend; split_ifs <;> first | rfl | contradiction
theorem strip_grant (f : Fn) (pre n i t r) : (strip f).grant pre n i t r = strip (f.grant pre n i t r) := by
  unfold Fn.grant; split_ifs <;> first | rfl | contradiction

variable (P H) in
structure Rel (s : Hyb C) (k : Keys P) (b : Books F) (g : GLow C F) : Prop where
  f : b.f = strip s.f
  srv : g.1.servers = k.servers
  bought : ∀ p, p ∈ s.bought ↔ (b.known.lookup p).isSome
  maul : b.mauled = s.mauled
  dead : b.dead = false
  short : b.short = none
  ok : ¬ s.flags.refused
  loads : b.loads = g.1.clients.keys.length
  heldLen : b.held.length = s.cks.length
  heldEq : s.f.held = s.cks.map (·.map S.cref)
  held : ∀ (j : ℕ) ck, s.cks[j]?.join = some ck →
    ∃ j' : ℕ, b.held[j]?.join = some j' ∧ g.1.clients.keys[j']?.join = some ck
  valid : ∀ r, r ∈ b.valid ↔ r ∈ k.clients.valid.map Prod.fst
  gvalid : ∀ r ∈ b.valid, r ∈ g.1.clients.valid.map Prod.fst
  ownLen : b.own.length = s.f.keys.length
  own : ∀ (i : ℕ) r, s.f.keys[i]? = some (some r) → ∃ pk, ∃ j : ℕ, ∃ ck, b.own[i]?.join = some (pk, j) ∧
    g.1.clients.keys[j]?.join = some ck ∧ ck ∈ k.cks ∧ S.cref ck = r
  starts : b.starts = g.1.sessions.length
  numLen : b.number.length = s.f.sessions.length
  numLt : ∀ j j' : ℕ, b.number[j]?.join = some j' → j' < b.starts
  numInj : ∀ j₁ j₂ j' : ℕ, b.number[j₁]?.join = some j' → b.number[j₂]?.join = some j' → j₁ = j₂
  sess : ∀ (j : ℕ) e, s.f.sessions[j]?.join = some e → ∃ ge, ∃ j' : ℕ, s.sessions j = some (ge.ck, ge.st) ∧
    b.number[j]?.join = some j' ∧ g.1.sessions[j']?.join = some ge ∧ ge.tag = e.tag ∧
    (s.f.owner e.ref = none → ge.inputs = e.inputs ∧ ge.own = none) ∧
    (e.isOpen = false → ∀ r o, May H (C.finish ge.st r) o → o.1.2 = none) ∧ some e.ref ∈ s.f.held
  late : ∀ q a, .plain q ∈ g.2 → P.read q = some a → Used k a.1 ∧ some a.1 ∉ s.f.keys
  void : ∀ p ∈ filed b, (k.servers.keys[p.1]?.join).isSome ∧ ¬ Sym P H k.servers p none

variable {s s' : Hyb C} {k k' : Keys P}

theorem Rel.calm (h : Rel P H s k b g) {u} (c : Calm P g.2 u) :
    ∀ q a, .plain q ∈ u → P.read q = some a → Used k a.1 ∧ some a.1 ∉ s.f.keys :=
  fun q a x y => (c q x).elim (fun z => h.late q a z y) fun z => by rw [z] at y; cases y

theorem Rel.frame (h : Rel P H s k b g) {X} (fr : Frame P X b g b' g')
    (hX : ∀ p, X p → (k.servers.keys[p.1]?.join).isSome ∧ ¬ Sym P H k.servers p none) :
    Rel P H s k b' g' := by
  obtain ⟨g', u⟩ := g'
  obtain ⟨⟨o, d, rfl⟩, a, ⟨t, rfl⟩, c⟩ := fr
  exact { h with late := h.calm c, void := fun p x => (a p x).elim (h.void p) (hX p) }

/-- A flag other than `refused` is up, or more than `m` responses with a deviation were accepted. -/
def Off (m : ℕ) (s : Hyb C) : Prop :=
  s.flags.odd ∨ s.flags.reused ∨ s.flags.dev ∨ s.flags.zero ∨ m < s.mauled

variable (P H) in
def End (b : Books F) (g : GLow C F) : Prop :=
  b.short.isSome ∧ ¬ Late P b g.2 ∧ ¬ Void P H b g.1.servers

/-- With a missing ticket in place of the rest of the relation. -/
theorem Rel.end (h : Rel P H s k b g) (e1 : b'.short.isSome) (e2 : b'.f.keys = b.f.keys)
    (e3 : filed b' = filed b) (e4 : g'.1.servers = g.1.servers) (c : Calm P g.2 g'.2) : End P H b' g' :=
  ⟨e1, fun ⟨q, a, x, y, z⟩ => (h.calm c q a x y).2 (by rwa [e2, h.f] at z),
    fun ⟨p, x, _, z⟩ => (h.void p (e3 ▸ x)).2 (by rwa [e4, h.srv] at z)⟩

variable (P H m) in
abbrev Good {β} (x : (β × Hyb C) × Low P) (y : (β × Books F) × GLow C F) : Prop :=
  (Off m x.1.2 ∨ x.2.1.1.Bad) ∨ End P H y.1.2 y.2 ∨ (x.1.1 = y.1.1 ∧ Rel P H x.1.2 x.2.1.1 y.1.2 y.2)

end T9
end Sylvanite.Final.Uc
