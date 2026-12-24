import Sylvanite.Proof.Math.Uc.RareKeys
/-! While references are bound to keys, names do not clash and no filter on keys acts. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α β : Type} {H : Q → A}

/-- The function that a reference and a label name. -/
def idx (k : Keys P) (r : Bytes) : Option Bytes → Index
  | none => ((findRef S k.servers.keys r).map Prod.snd).elim (.other r none) .own
  | l => .other r l

theorem idx_inj {k : Keys P} {r r' l l'} (h : idx k r l = idx k r' l') : r = r' ∧ l = l' := by
  rcases l with _ | l <;> rcases l' with _ | l' <;> simp only [idx] at h
  · rcases e : findRef S k.servers.keys r with _ | ⟨a, i⟩ <;>
      rcases e' : findRef S k.servers.keys r' with _ | ⟨a', i'⟩ <;> simp [e, e'] at h
    · exact ⟨h, rfl⟩
    · obtain ⟨rfl, pk, g⟩ := findRef_some e
      obtain ⟨rfl, pk', g'⟩ := findRef_some e'
      rw [h, g'] at g; cases g; exact ⟨rfl, rfl⟩
  · cases e : findRef S k.servers.keys r <;> simp [e] at h
  · cases e : findRef S k.servers.keys r' <;> simp [e] at h
  · cases h; exact ⟨rfl, rfl⟩

theorem label_inj (h : Function.Injective P.enc) {a b : F} (e : P.label a = P.label b) : a = b := by
  unfold Shape.label at e
  split_ifs at e with x y y
  exacts [x.trans y.symm, h (Option.some.inj e)]

/-- What is known of an entry of the trace. -/
def Entry (H : Q → A) (k : Keys P) : RQ Q Point → Prop
  | .plain q => ∀ r t x w, P.read q = some (r, t, x, w) → ∃ K, HasKey k r K ∧
      ∀ k₀, K = some k₀ → Gives H (P.symbol k₀ r t x) none
  | .named q n => ∃ r t x w k₀ c, P.read q = some (r, t, x, w) ∧ HasKey k r (some k₀) ∧
      Gives H (P.symbol k₀ r t x) (some c) ∧ c ≠ 0 ∧ n = (idx k r (P.label (w / c)), t, x)

def Trace (H : Q → A) (k : Low P) : Prop := ∀ x ∈ k.2, Entry H k.1.1 x

theorem Entry.later {k k' : Keys P} (h : Later k k') (hb : ¬ k'.Bad) {x} (a : Entry H k x) :
    Entry H k' x := by
  cases x with
  | plain q =>
    intro r t x w e
    obtain ⟨K, b, c⟩ := a r t x w e
    exact ⟨K, h.hasKey hb b, c⟩
  | named q n =>
    obtain ⟨r, t, x, w, k₀, c, e, b, g, z, rfl⟩ := a
    refine ⟨r, t, x, w, k₀, c, e, h.hasKey hb b, g, z, ?_⟩
    cases P.label (w / c) <;> simp [idx, h.find hb r b.used]

theorem Trace.grows {k k' : Low P} (a : Trace H k) (h : Later k.1.1 k'.1.1) (hb : ¬ k'.1.1.Bad)
    (g : Grows (P.read · ≠ none) k.2 k'.2) : Trace H k' := fun x hx =>
  (g x hx).elim (fun e => (a x e).later h hb) fun ⟨q, e, n⟩ => by
    subst e; intro r t x w e; simp [e] at n

theorem gives_inj {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α} {a b} (h : Gives H c a)
    (h' : Gives H c b) : a = b := Gives.eq h' (Gives.may h)

theorem Trace.not_clash (hs : Static U bytes free) {k : Low P} (hk : KeyInv H k.1.1)
    (hb : ¬ k.1.1.Bad) (a : Trace H k) : ¬ Clash k.2 := by
  rintro (⟨q, n, x, y⟩ | ⟨q, n, q', n', x, y, e⟩)
  · obtain ⟨r, t, x', w, k₀, c, e, b, g, -⟩ := a _ y
    obtain ⟨K, b', g'⟩ := a _ x r t x' w e
    cases gives_inj g (g' _ (hk.unique hb b' b))
  · obtain ⟨r, t, x', w, k₀, c, f, b, g, z, rfl⟩ := a _ x
    obtain ⟨r', t', x'', w', k₀', c', f', b', g', z', rfl⟩ := a _ y
    refine e ⟨?_, fun e => ?_⟩
    · rintro rfl
      cases f.symm.trans f'
      cases hk.unique hb b b'
      cases gives_inj g g'; rfl
    · obtain ⟨e₁, rfl, rfl⟩ : _ ∧ t = t' ∧ x' = x'' := by simpa using e
      obtain ⟨rfl, e₂⟩ := idx_inj e₁
      cases hk.unique hb b b'
      cases gives_inj g g'
      obtain rfl : w = w' := by simpa [div_left_inj' z] using label_inj hs.enc_inj e₂
      exact (hs.last_read _ _ f).symm.trans (hs.last_read _ _ f')

variable (hs : Static U bytes free) (hl : Laws U bytes H) (ha : Apart U) {k k' : Low P}

include hl ha in
theorem may_output {k₀ r t x δ n y} (h : May H (low U (output bytes k₀ r t x δ n) k) (y, k')) :
    k'.1.1 = k.1.1 ∧ (∃ o, Gives H (P.symbol k₀ r t x) o ∧ y.isSome = o.isSome) ∧
      (¬ k.1.1.Bad → HasKey k.1.1 r (some k₀) → n = idx k.1.1 r (P.label δ) → Trace H k → Trace H k') := by
  rw [output, low_bind] at h
  replace h := may_bind.1 h; obtain ⟨⟨o, k₁⟩, h, e⟩ := h
  obtain ⟨h, e1, g⟩ := may_plain ((ha.symbol ..).mono fun _ => .inl) h
  obtain ⟨o', s, hc⟩ := hl.symbol k₀ r t x
  cases Gives.eq s h
  have t₁ : ¬ k.1.1.Bad → Trace H k → Trace H k₁ := fun b a =>
    a.grows (by rw [e1]; exact .refl _) (by rwa [e1]) g
  rcases o with _ | c
  · cases may_pure.1 e; exact ⟨e1, ⟨_, s, rfl⟩, fun b _ _ => t₁ b⟩
  · simp only [low_map] at e
    replace e := may_map.1 e; obtain ⟨a, e, e'⟩ := e
    cases may_named e; cases e'
    refine ⟨e1, ⟨_, s, rfl⟩, fun b hK hn a x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨z, rd⟩ := hc c rfl
      exact ⟨r, t, _, _, k₀, c, rd _, by rwa [e1], s, z, by rw [mul_div_cancel_right₀ _ z, hn, e1]⟩
    · exact t₁ b a x hx

include hl ha in
theorem may_outputs {k₀ r t} {n : C.Dev → Index} {xs : List (Bytes × C.Dev)} {ys}
    (h : May H (low U (xs.mapM fun xd => output bytes k₀ r t xd.1 (P.dev xd.2) (n xd.2)) k) (ys, k')) :
    k'.1.1 = k.1.1 ∧ (none ∈ ys → ∃ xd ∈ xs, Gives H (P.symbol k₀ r t xd.1) none) ∧
      (¬ k.1.1.Bad → HasKey k.1.1 r (some k₀) → (∀ d, n d = idx k.1.1 r (P.label (P.dev d))) →
        Trace H k → Trace H k') := by
  induction xs generalizing k ys with
  | nil => cases may_pure.1 h; simp
  | cons a xs ih =>
    rw [List.mapM_cons, low_bind] at h
    replace h := may_bind.1 h; obtain ⟨⟨y, k₁⟩, h, e⟩ := h
    rw [low_bind] at e
    replace e := may_bind.1 e; obtain ⟨⟨ys, k₂⟩, e, e'⟩ := e
    cases may_pure.1 e'
    obtain ⟨a1, ⟨o, g, a2⟩, a3⟩ := may_output hl ha h
    obtain ⟨b1, b2, b3⟩ := ih e
    refine ⟨b1.trans a1, fun m => ?_, fun b hK hn a => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · obtain rfl : o = none := by simpa using a2
        exact ⟨a, by simp, g⟩
      · obtain ⟨xd, m, g⟩ := b2 m
        exact ⟨xd, by simp [m], g⟩
    · rw [← a1] at b hK hn
      exact b3 b hK hn (a3 (a1 ▸ b) (a1 ▸ hK) (a1 ▸ hn _) a)

include hl ha in
theorem may_value {sk i t x} {s s' : Hyb C} {y} (h : May H (low U (hybValue bytes sk i t x s) k) ((y, s'), k')) :
    k'.1.1 = k.1.1 ∧ (∃ l ok o, May H (P.permit (S.ref sk) t x.length) (l, ok) ∧
      Gives H (P.symbol (P.key sk) (S.ref sk) t x) o ∧
      s' = { s with flags.zero := s.flags.zero ∨ ok ≠ o.isSome }) ∧
      (¬ k.1.1.Bad → findRef S k.1.1.servers.keys (S.ref sk) = some (sk, i) → Trace H k → Trace H k') := by
  rw [hybValue, low_bind] at h
  replace h := may_bind.1 h; obtain ⟨⟨⟨l, ok⟩, k₁⟩, h, e⟩ := h
  obtain ⟨h, e1, g⟩ := may_plain (ha.permit ..) h
  simp only [low_bind] at e
  replace e := may_bind.1 e; obtain ⟨⟨y, k₂⟩, e, e'⟩ := e
  cases may_pure.1 e'
  obtain ⟨a1, ⟨o, g', a2⟩, a3⟩ := may_output hl ha e
  refine ⟨a1.trans e1, ⟨l, ok, o, h, g', by rw [a2]⟩, fun b f a => ?_⟩
  rw [← e1] at b f
  exact a3 b (.inr ⟨sk, i, f, rfl⟩) (by simp [Shape.label, idx, f])
    (a.grows (by rw [e1]; exact .refl _) b g)

variable (U) in
/-- The books of the hybrid agree with the world of keys. -/
structure HybBooks (H : Q → A) (s : Hyb C) (k : Keys P) : Prop where
  keys : s.f.keys = refs k.servers.keys
  held : ∀ r, some r ∈ s.f.held → Used k r
  named : ∀ a ∈ s.f.named, Used k a.2 ∧ ∃ l ck, Gives H (S.validate a.1 none) (l, some ck) ∧
    S.cref ck = a.2
  cks : ∀ ck, some ck ∈ s.cks → Held U k ck
  sess : ∀ j e ck st, s.f.sessions[j]? = some (some e) → s.sessions j = some (ck, st) →
    Held U k ck ∧ e.ref = S.cref ck ∧ ∃ l st₀,
      May H (C.start ck e.tag (e.inputs.map List.length)) (l, some (e.req, st₀)) ∧ (e.isOpen → st = st₀)
  answers : ∀ a ∈ s.f.answers, ∃ sk pk l, k.servers.keys[a.1.1]? = some (some (sk, pk)) ∧
    May H (S.blindEval sk a.1.2.1 a.1.2.2) (l, some a.2)

theorem HybBooks.index {s : Hyb C} {k : Keys P} (h : s.f.keys = refs k.servers.keys) (r l) :
    s.f.index r l = idx k r l := by
  cases l <;> simp [Fn.index, idx, Fn.owner, h, idxOf_refs]

/-- Only the listed fields matter. -/
theorem HybBooks.of {s s' : Hyb C} {k k' : Keys P} (h : HybBooks U H s k) (hL : Later k k')
    (e : k'.servers.keys = k.servers.keys) (e1 : s'.f.keys = s.f.keys) (e2 : s'.f.held = s.f.held)
    (e3 : s'.f.named = s.f.named) (e4 : s'.cks = s.cks) (e5 : s'.f.sessions = s.f.sessions)
    (e6 : s'.sessions = s.sessions) (e7 : s'.f.answers = s.f.answers) : HybBooks U H s' k' :=
  ⟨by rw [e1, e, h.keys], fun r a => hL.used (h.held r (e2 ▸ a)),
    fun a m => (h.named a (e3 ▸ m)).imp_left hL.used, fun ck a => hL.held (h.cks ck (e4 ▸ a)),
    fun j e ck st a b => (h.sess j e ck st (e5 ▸ a) (e6 ▸ b)).imp_left hL.held,
    fun a m => e ▸ h.answers a (e7 ▸ m)⟩

theorem spend_eq {f g : Fn} {i t n} (h : f.spend i t n = some g) : g = { f with tickets := g.tickets } := by
  unfold Fn.spend at h; split_ifs at h <;> cases h <;> rfl

theorem settle_eq {f : Fn} {pre e resp ls} {g} (h : f.settle pre v e resp ls = some g) :
    g.2 = { f with tickets := g.2.tickets } := by
  unfold Fn.settle at h
  dsimp only at h
  split_ifs at h
  all_goals
    obtain ⟨ls, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · split_ifs at h
      · cases h; rfl
      · obtain ⟨_, h', h⟩ := Option.bind_eq_some_iff.1 h
        cases h; exact spend_eq h'
    · cases h; rfl

theorem grant_eq (f : Fn) (pre n i t req) : f.grant pre n i t req =
    { f with tickets := (f.grant pre n i t req).tickets } := by
  unfold Fn.grant; split_ifs <;> rfl

variable (U) in
def HybInv (H : Q → A) (s : Hyb C × Low P) : Prop :=
  KeyInv H s.2.1.1 ∧ HybBooks U H s.1 s.2.1.1 ∧ (¬ s.2.1.1.Bad → ¬ s.1.flags.odd ∧ Trace H s.2)

variable {s s' : Hyb C}

include hl ha in
theorem inv_hash {q a} (hi : HybInv U H (s, k)) (h : May H (low U (hybHash P q s) k) ((a, s'), k')) :
    HybInv U H (s', k') ∧ Later k.1.1 k'.1.1 ∧ s'.flags.zero = s.flags.zero := by
  obtain ⟨hk, hb, ht⟩ := hi
  have pl : ∀ {k₁ : Low P}, May H (low U ((·, s) <$> plain P (Comp.ask q)) k₁) ((a, s'), k') →
      s' = s ∧ k'.1.1 = k₁.1.1 ∧ ∀ x ∈ k'.2, x ∈ k₁.2 ∨ x = .plain q := by
    intro k₁ h₁
    rw [low_map] at h₁
    obtain ⟨o, h₂, e⟩ := may_map.1 h₁
    cases e
    have av : Avoids (A := A) (Comp.ask q) (· ≠ q) := (Cost.ask q).mono (by simp)
    obtain ⟨-, e, g⟩ := may_plain av h₂
    exact ⟨rfl, e, fun x hx => (g x hx).imp_right fun ⟨_, e, n⟩ => by rw [e, not_not.1 n]⟩
  unfold hybHash at h
  split at h
  swap
  · rename_i hn
    obtain ⟨rfl, e, g⟩ := pl h
    refine ⟨⟨e ▸ hk, e ▸ hb, fun b => ⟨(ht (e ▸ b)).1, fun x hx => ?_⟩⟩, e ▸ .refl _, rfl⟩
    rcases g x hx with m | rfl
    · exact e ▸ (ht (e ▸ b)).2 x m
    · exact fun r t x w e => (hn _ _ _ _ e).elim
  rename_i r t x w hr
  rw [low_bind] at h
  replace h := may_bind.1 h; obtain ⟨⟨⟨i, K⟩, ⟨k₁, L₁⟩, u₁⟩, h, e⟩ := h
  obtain ⟨h, g⟩ := may_kq (avoids_probe ha ..) h
  obtain ⟨hk₁, hL, es, hK, hi⟩ := may_probe hk h
  have hb₁ : HybBooks U H s k₁ := hb.of hL (by rw [es]) rfl rfl rfl rfl rfl rfl rfl
  have ht₁ : ¬ k₁.Bad → ¬ s.flags.odd ∧ Trace H ((k₁, L₁), u₁) := fun b =>
    (ht (mt hL.bad b)).imp_right fun a => a.grows hL b g
  have fin : ∀ {k₂ : Low P}, k₂.1.1 = k₁ → Grows (P.read · ≠ none) u₁ k₂.2 →
      (∀ k₀, K = some k₀ → Gives H (P.symbol k₀ r t x) none) →
      May H (low U ((·, s) <$> plain P (Comp.ask q)) k₂) ((a, s'), k') →
      HybInv U H (s', k') ∧ Later k.1.1 k'.1.1 ∧ s'.flags.zero = s.flags.zero := by
    intro k₂ e₂ g₂ hn h
    obtain ⟨rfl, e, g⟩ := pl h
    replace e := e.trans e₂
    refine ⟨⟨e ▸ hk₁, e ▸ hb₁, fun b => ⟨(ht₁ (e ▸ b)).1, fun y hy => ?_⟩⟩, e ▸ hL, rfl⟩
    rcases g y hy with m | rfl
    · have := (ht₁ (e ▸ b)).2.grows (k' := k₂) (e₂ ▸ .refl _) (by rwa [e₂, ← e]) g₂ y m
      rwa [e₂, ← e] at this
    · intro _ _ _ _ f
      cases hr.symm.trans f
      exact ⟨K, .inl (e ▸ hK), hn⟩
  rcases K with _ | k₀
  · exact fin rfl (fun _ => .inl) (by simp) e
  simp only [low_bind] at e
  replace e := may_bind.1 e; obtain ⟨⟨o, k₂⟩, h₂, e⟩ := e
  obtain ⟨h₂, e₂, g₂⟩ := may_plain ((ha.symbol ..).mono fun _ => .inl) h₂
  obtain ⟨o', gs, hc⟩ := hl.symbol k₀ r t x
  cases Gives.eq gs h₂
  rcases o with _ | c
  · exact fin e₂ g₂ (by rintro _ ⟨⟩; exact gs) e
  have nm : ∀ {n} {s₁ : Hyb C}, n = idx k₁ r (P.label (w / c)) → HybBooks U H s₁ k₁ →
      s₁.flags.odd = s.flags.odd → s₁.flags.zero = s.flags.zero →
      May H (low U ((·, s₁) <$> named P q (n, t, x)) k₂) ((a, s'), k') →
      HybInv U H (s', k') ∧ Later k.1.1 k'.1.1 ∧ s'.flags.zero = s.flags.zero := by
    intro n s₁ hn b₁ o₁ z₁ h
    rw [low_map] at h
    replace h := may_map.1 h; obtain ⟨o, h, e⟩ := h
    cases may_named h; cases e
    dsimp only at e₂
    refine ⟨⟨e₂ ▸ hk₁, e₂ ▸ b₁, fun b => ⟨o₁ ▸ (ht₁ (e₂ ▸ b)).1, fun y hy => ?_⟩⟩, e₂ ▸ hL, z₁⟩
    rcases List.mem_cons.1 hy with rfl | m
    · exact ⟨r, t, x, w, k₀, c, hr, .inl (e₂ ▸ hK), gs, (hc c rfl).1, by rw [hn, ← e₂]⟩
    · exact (ht₁ (e₂ ▸ b)).2.grows (k' := k₂) (e₂ ▸ .refl _) b g₂ y m
  rw [← es] at hi
  dsimp only at e hi
  rcases hw : P.label (w / c) with _ | l <;> rw [hw] at e nm
  swap
  · cases i <;> exact nm rfl hb₁ rfl rfl e
  rcases i with _ | i
  · exact nm (by simp [idx, ← hi]) hb₁ rfl rfl e
  refine nm (by simp [idx, ← hi]) ?_ ?_ ?_ e
  all_goals split_ifs; on_goal 2 => split
  any_goals rfl
  · exact hb₁
  · rename_i hf; rw [spend_eq hf]; exact hb₁.of (.refl _) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact hb₁.of (.refl _) rfl rfl rfl rfl rfl rfl rfl rfl

variable (P) in
/-- The key and the points at which a call may find no value. -/
def suspect (s : Hyb C) (k : Keys P) : Call free → Option ((Bytes × Bytes) × List (Bytes × Bytes))
  | .value i t x | .check i t x _ => k.servers.keys[i]?.join.map fun a => ((a.2, S.ref a.1), [(t, x)])
  | .cli (.finish j _) => s.f.sessions[j]?.join.bind fun e =>
      (k.clients.valid.lookup e.ref).map fun pk => ((pk, e.ref), e.inputs.map (e.tag, ·))
  | _ => none

variable (P) in
def Undef (H : Q → A) (c : (Bytes × Bytes) × List (Bytes × Bytes)) : Prop :=
  Gives H (S.undefined P.toLast c) true ∧ c.2.length ≤ S.nOut + 1

include hl in
theorem undef_of {pk r l ck} {ps : List (Bytes × Bytes)}
    (g : Gives H (S.validate pk (some r)) (l, some ck)) (hn : ps.length ≤ S.nOut + 1)
    (hp : ∀ a ∈ ps, ∃ l, Gives H (P.permit (S.cref ck) a.1 a.2.length) (l, true))
    (hz : ∃ a ∈ ps, Gives H (P.symbol (U.keyOf ck) (S.cref ck) a.1 a.2) none) :
    Undef P H ((pk, r), ps) := by
  refine ⟨?_, hn⟩
  choose y hy using fun a : Bytes × Bytes => hl.key.fn pk (S.cref ck) a.1 a.2
  have e := eval_every (H := H) (l := ps) (v := fun a => (y a).isSome) (c := fun tx => do
      let (_, ok) ← P.permit (S.cref ck) tx.1 tx.2.length
      (fun y => !ok || y.isSome) <$> S.fn pk (S.cref ck) tx.1 tx.2) fun a m => by
    obtain ⟨l, h⟩ := hp a m
    simp [Gives, show _ = _ from h, show _ = _ from hy a, PMF.pure_map]
  obtain ⟨a, m, z⟩ := hz
  have : y a = none := gives_inj (hy a) <|
    (hl.honest.names.full pk _ l ck (Gives.may g) a.1 a.2).symm.trans (hl.fn ck C.one a.1 a.2 none z)
  have : (ps.all fun a => (y a).isSome) = false := List.all_eq_false.2 ⟨a, m, by simp [this]⟩
  rw [this] at e
  simp [Gives, Scheme.undefined, show _ = _ from g, show _ = _ from e, PMF.pure_map]

theorem mem_lookup {l : List (Bytes × Bytes)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

theorem avoids_keys {p} (s) : Avoids (keyCall U .keys s) p := .pure _

/-- What one call preserves. -/
def Step (U : Aux P) (H : Q → A) (q : Call free) (s : Hyb C) (k : Low P) (s' : Hyb C) (k' : Low P) : Prop :=
  HybInv U H (s', k') ∧ Later k.1.1 k'.1.1 ∧
    (s'.flags.zero → s.flags.zero ∨ k'.1.1.Bad ∨ ∃ c ∈ suspect P s k.1.1 q, Undef P H c)

include hl ha in
theorem step_value {q : Call free} {i t x y} {k₁ : Low P} {sk pk} (hi : HybInv U H (s, k))
    (hq : suspect P s k.1.1 q = some ((pk, S.ref sk), [(t, x)]))
    (hk₁ : May H (low U (kq P .keys) k) (k.1.1.servers.keys, k₁))
    (hs : k.1.1.servers.keys[i]? = some (some (sk, pk)))
    (h : May H (low U (hybValue bytes sk i t x s) k₁) ((y, s'), k')) : Step U H q s k s' k' := by
  obtain ⟨hk, hb, ht⟩ := hi
  replace hk₁ := may_kq (p := (P.read · ≠ none)) (avoids_keys _) hk₁; obtain ⟨e, g⟩ := hk₁
  obtain e : k₁.1 = k.1 := congrArg Prod.snd (may_pure.1 e)
  replace h := may_value hl ha h; obtain ⟨e₁, ⟨l, ok, o, hp, gs, rfl⟩, tr⟩ := h
  rw [e] at e₁ tr
  refine ⟨⟨e₁ ▸ hk, e₁ ▸ hb.of (.refl _) rfl rfl rfl rfl rfl rfl rfl rfl, fun b => ?_⟩, e₁ ▸ .refl _,
    fun z => z.imp_right fun z => .inr ⟨_, hq, ?_⟩⟩
  · rw [e₁] at b
    exact (ht b).imp_right fun a => tr b (hk.first b _ _ _ hs)
      (a.grows (by rw [e]; exact .refl _) (by rwa [e]) g)
  · obtain ⟨m, l', ck, -, gv, ec⟩ := hk.made sk pk (List.mem_of_getElem? hs)
    obtain ⟨o', gp, -, _, l₂, ok', -, gq, im, -⟩ := hl.last.point sk t x
    cases Gives.eq gq hp
    cases gives_inj gp (hl.point sk t x o gs)
    obtain ⟨rfl, rfl⟩ : o = none ∧ ok = true := by cases o <;> cases ok <;> simp_all
    refine undef_of hl gv (by simp) ?_ ⟨(t, x), by simp, ?_⟩
    · simpa [ec] using ⟨_, gq⟩
    · rwa [hl.keyOf _ _ _ _ m gv, ec]

theorem Step.of {q : Call free} (hi : HybInv U H (s, k)) (hk : KeyInv H k'.1.1) (hL : Later k.1.1 k'.1.1)
    (g : Grows (P.read · ≠ none) k.2 k'.2) (hb : HybBooks U H s' k'.1.1)
    (ho : ¬ k'.1.1.Bad → s'.flags.odd → s.flags.odd) (hz : s'.flags.zero = s.flags.zero) :
    Step U H q s k s' k' :=
  ⟨⟨hk, hb, fun b => (hi.2.2 (mt hL.bad b)).imp (mt (ho b)) fun a => a.grows hL b g⟩, hL,
    fun z => .inl (hz ▸ z)⟩

include hl in
theorem named_eq {k : Keys P} (hb : HybBooks U H s k) {pk r w l ck} (m : s.f.named.lookup pk = some r)
    (g : Gives H (S.validate pk w) (l, some ck)) : Used k r ∧ S.cref ck = r := by
  obtain ⟨u, l', ck', g', e⟩ := hb.named (pk, r) (mem_lookup m)
  obtain ⟨_, g⟩ := hl.unpinned _ _ _ _ g
  cases gives_inj g g'
  exact ⟨u, e⟩

include hl ha in
theorem step_key {src r} (hi : HybInv U H (s, k))
    (h : May H (low U (hybCall U bytes v lim (.key src : Call free) s) k) ((r, s'), k')) :
    Step U H (.key src : Call free) s k s' k' := by
  rw [hybCall, low_map] at h
  obtain ⟨⟨r, ⟨k₁, L₁⟩, u⟩, h₁, e⟩ := may_map.1 h
  cases e
  replace h₁ := may_kq (avoids_key ha ..) h₁; obtain ⟨h₂, g⟩ := h₁
  replace h₂ := may_key hl hi.1 h₂; obtain ⟨hk, hL, o, e, er, st⟩ := h₂
  have hb := hi.2.1
  dsimp only at hb er e st
  have nw : ∀ a, o = some a → Used k₁ (S.ref a.1) ∧ ∃ l ck,
      Gives H (S.validate a.2 (some (S.ref a.1))) (l, some ck) ∧ S.cref ck = S.ref a.1 := by
    rintro a rfl
    obtain ⟨-, l, ck, -, g⟩ := hk.made a.1 a.2 (by simp [e])
    exact ⟨.inr fun n => findRef_none.1 n (by simp [e]), l, ck, g⟩
  refine .of hi hk hL g ⟨?_, fun r a => hL.used (hb.held r a), fun a m => ?_,
    fun ck a => hL.held (hb.cks ck a), fun j e ck st a b => (hb.sess j e ck st a b).imp_left hL.held,
    fun a m => ?_⟩ (fun b => (·.elim id fun ⟨a, m, n⟩ => (b ?_).elim)) rfl
  · simp only [hb.keys, e, er, refs, List.map_append]; cases o <;> rfl
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨a, rfl, rfl⟩ : ∃ x, o = some x ∧ (x.2, S.ref x.1) = a := by simpa [er] using m
      obtain ⟨u, l, ck, g, e⟩ := nw a rfl
      obtain ⟨l, g⟩ := hl.unpinned _ _ _ _ g
      exact ⟨u, l, ck, g, e⟩
    · exact (hb.named a m).imp_left hL.used
  · obtain ⟨sk, pk, l, a, b⟩ := hb.answers a m
    exact ⟨sk, pk, l, hL.get a, b⟩
  · obtain ⟨a, rfl, rfl⟩ : ∃ x, o = some x ∧ (x.2, S.ref x.1) = a := by simpa [er] using m
    refine st a rfl ?_
    rcases n with n | n | n
    · exact .inr fun c => findRef_none.1 c (hb.keys ▸ n)
    · exact hb.held _ n
    · obtain ⟨r, n⟩ := Option.ne_none_iff_exists'.1 n
      obtain ⟨-, l, ck, g, e⟩ := nw a rfl
      obtain ⟨u, e'⟩ := named_eq hl hb n g
      rwa [← e, e']

include hl ha in
theorem step_load {ld r} (hi : HybInv U H (s, k))
    (h : May H (low U (hybCall U bytes v lim (.cli (.load ld) : Call free) s) k) ((r, s'), k')) :
    Step U H (.cli (.load ld) : Call free) s k s' k' := by
  rw [hybCall, low_map] at h
  obtain ⟨⟨⟨⟨l, r⟩, o⟩, ⟨k₁, L₁⟩, u⟩, h₁, e⟩ := may_map.1 h
  cases e
  replace h₁ := may_kq (avoids_load ha ..) h₁; obtain ⟨h₂, g⟩ := h₁
  replace h₂ := may_load hl hi.1 h₂; obtain ⟨hk, hL, es, er, hc⟩ := h₂
  obtain rfl : r = o.map S.cref := er
  have hb := hi.2.1
  have us : ∀ ck, o = some ck → Used k₁ (S.cref ck) := fun ck e =>
    .inl (List.mem_map_of_mem (f := Prod.fst) (hc ck e).1.2.1)
  refine .of hi hk hL g ⟨by rw [es]; exact hb.keys, fun r a => ?_, fun a m => ?_,
    fun ck a => ?_, fun j e ck st a b => (hb.sess j e ck st a b).imp_left hL.held,
    fun a m => by rw [es]; exact hb.answers a m⟩ (fun b => (·.elim id fun ⟨a, m, w, n, ne⟩ => (ne ?_).elim)) rfl
  · rcases List.mem_append.1 a with a | a
    · exact hL.used (hb.held r a)
    · obtain ⟨ck, e, rfl⟩ : ∃ ck, o = some ck ∧ S.cref ck = r := by simpa [eq_comm] using a
      exact us ck e
  · rcases List.mem_append.1 m with m | m
    · rcases ld with ⟨pk, w⟩ | _ <;> rcases o with _ | ck <;> simp [naming] at m
      subst m
      obtain ⟨l, g⟩ := (hc ck rfl).2.1 pk w rfl
      obtain ⟨l, g⟩ := hl.unpinned _ _ _ _ g
      exact ⟨us ck rfl, l, ck, g, rfl⟩
    · exact (hb.named a m).imp_left hL.used
  · rcases List.mem_append.1 a with a | a
    · exact hL.held (hb.cks ck a)
    · exact (hc ck (by simpa [eq_comm] using a)).1
  · obtain ⟨ck, rfl, rfl⟩ : ∃ ck, o = some ck ∧ S.cref ck = a := by simpa using m
    rcases ld with ⟨pk, w'⟩ | ⟨sh, w'⟩
    · obtain ⟨l, g⟩ := (hc ck rfl).2.1 pk w' rfl
      rcases List.mem_append.1 n with n | n
      · obtain rfl : w' = some w := by simpa using n
        exact (hl.pinned _ _ _ _ g).symm
      · exact (named_eq hl hb (by simpa using n) g).2.symm
    · obtain rfl : w = w' := by simpa [Fn.wanted] using n
      exact ((hc ck rfl).2.2 sh w rfl).symm

include ha in
theorem step_start {j t xs r} (hi : HybInv U H (s, k))
    (h : May H (low U (hybCall U bytes v lim (.cli (.start j t xs) : Call free) s) k) ((r, s'), k')) :
    Step U H (.cli (.start j t xs) : Call free) s k s' k' := by
  have hb := hi.2.1
  have old : ∀ {j e} {a : Option Session}, (s.f.sessions ++ [a])[j]? = some (some e) →
      (j < s.f.sessions.length ∧ s.f.sessions[j]? = some (some e)) ∨
        (j = s.f.sessions.length ∧ a = some e) := by
    intro j e a h
    by_cases c : j < s.f.sessions.length
    · exact .inl ⟨c, by rwa [List.getElem?_append_left c] at h⟩
    · rw [List.getElem?_append_right (not_lt.1 c)] at h
      obtain ⟨n, h⟩ := List.getElem?_eq_some_iff.1 h
      exact .inr ⟨by simp at n; omega, by simpa using h⟩
  rw [hybCall] at h
  split at h
  · cases may_pure.1 h
    exact .of hi hi.1 (.refl _) (fun _ => .inl) ⟨hb.keys, hb.held, hb.named, hb.cks,
      fun j e ck st a b => (old a).elim (fun a => hb.sess j e ck st a.2 b) (by simp), hb.answers⟩
      (fun _ => id) rfl
  rename_i ck hc
  rw [low_map] at h
  obtain ⟨⟨⟨l, o⟩, k₁⟩, h₁, e⟩ := may_map.1 h
  cases e
  replace h₁ := may_plain (ha.start ..) h₁; obtain ⟨h₂, e, g⟩ := h₁
  dsimp only at e
  refine .of hi (e ▸ hi.1) (e ▸ .refl _) g (e ▸ ⟨hb.keys, hb.held, hb.named, hb.cks,
      fun j e ck' st a b => ?_, hb.answers⟩) (fun _ => id) rfl
  rcases old a with ⟨n, a⟩ | ⟨rfl, a₁⟩
  · exact hb.sess j e ck' st a (by simpa [Function.update_of_ne n.ne] using b)
  · obtain ⟨⟨req, st₀⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 a₁
    obtain ⟨rfl, rfl⟩ : ck = ck' ∧ st₀ = st := by simpa using b
    exact ⟨hb.cks ck (List.mem_of_getElem? (Option.join_eq_some_iff.1 hc)), rfl, l, st₀, h₂, fun _ => rfl⟩

include hs hl ha in
theorem step_finish {j resp r} (hi : HybInv U H (s, k))
    (h : May H (low U (hybCall U bytes v lim (.cli (.finish j resp) : Call free) s) k) ((r, s'), k')) :
    Step U H (.cli (.finish j resp) : Call free) s k s' k' := by
  have hb := hi.2.1
  have same : Step U H (.cli (.finish j resp) : Call free) s k s k :=
    .of hi hi.1 (.refl _) (fun _ => .inl) hb (fun _ => id) rfl
  rw [hybCall] at h
  split at h
  swap
  · cases may_pure.1 h; exact same
  split_ifs at h
  · cases may_pure.1 h; exact same
  rename_i e ck st he hc _
  replace he := Option.join_eq_some_iff.1 he
  obtain ⟨hh, er, l₀, st₀, gs, ho⟩ := hb.sess j e ck st he hc
  rw [low_bind] at h
  obtain ⟨⟨⟨⟨l, d⟩, st'⟩, k₁⟩, h₁, h₂⟩ := may_bind.1 h
  replace h₁ := may_plain (ha.finish ..) h₁; obtain ⟨gf, e₁, g⟩ := h₁
  dsimp only at gf e₁ g h₂
  have books : ∀ s₁ : Hyb C, s₁.f.keys = s.f.keys → s₁.f.held = s.f.held → s₁.f.named = s.f.named →
      s₁.cks = s.cks → s₁.f.sessions = s.f.sessions.set j (some { e with isOpen := false }) →
      s₁.sessions = Function.update s.sessions j (some (ck, st')) → s₁.f.answers = s.f.answers →
      HybBooks U H s₁ k.1.1 := fun s₁ a1 a2 a3 a4 a5 a6 a7 => by
    refine ⟨a1 ▸ hb.keys, a2 ▸ hb.held, a3 ▸ hb.named, a4 ▸ hb.cks, fun j' e' ck' st'' a b => ?_,
      a7 ▸ hb.answers⟩
    rw [a5] at a; rw [a6] at b
    by_cases c : j' = j
    · subst c
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1] at a
      simp only [Function.update_self] at b
      cases a; cases b
      exact ⟨hh, er, l₀, st₀, gs, by simp⟩
    · rw [List.getElem?_set_ne (Ne.symm c)] at a
      exact hb.sess _ _ _ _ a (by simpa [Function.update_of_ne c] using b)
  have odd : ¬ k.1.1.Bad → ¬ ((e.isOpen ∧ ∃ i ∈ s.f.owner e.ref, ((i, e.tag, e.req), resp) ∈ s.f.answers) ∧
      d.map (·.map fun d => P.label (P.dev d)) ≠ some (e.inputs.map fun _ => none)) := by
    rintro b ⟨⟨op, i, ow, an⟩, ne⟩
    obtain ⟨sk, pk, l₂, a, ev⟩ := hb.answers _ an
    rw [Fn.owner, hb.keys, idxOf_refs] at ow
    obtain ⟨⟨sk', i'⟩, f, rfl⟩ := Option.map_eq_some_iff.1 ow
    obtain ⟨rf, pk', a'⟩ := findRef_some f
    cases a.symm.trans a'
    obtain ⟨⟨sd, m, l₃, gk⟩, l₄, ck', c, gv, ec⟩ := hi.1.made sk pk (List.mem_of_getElem? a)
    obtain rfl : ck = ck' := by
      by_contra n; exact b (.inr (.inr ⟨ck, hh.1, ck', c, by rw [ec, rf, er], n⟩))
    obtain ⟨a, -, -, a1, a2⟩ := hl.honest.answer sd m l₃ sk pk gk l₄ ck gv _ _ _ _ _ gs
    cases a1 _ ev
    obtain rfl : d = _ := a2 _ (ho op ▸ gf)
    exact ne (by simp [Shape.label, (hs.dev_one C.one).2 rfl, Function.comp_def])
  rcases d with _ | d
  · cases may_pure.1 h₂
    exact .of hi (e₁ ▸ hi.1) (e₁ ▸ .refl _) g (e₁ ▸ books _ rfl rfl rfl rfl rfl rfl rfl)
      (fun b => (·.resolve_right (odd (e₁ ▸ b)))) rfl
  simp only [low_bind] at h₂
  obtain ⟨⟨ys, k₂⟩, h₃, h₄⟩ := may_bind.1 h₂
  cases may_pure.1 h₄
  obtain ⟨e₂, z, tr⟩ := may_outputs (n := fun d => s.f.index e.ref (P.label (P.dev d))) hl ha h₃
  clear h₂ h₃ h₄ h
  rw [e₁] at e₂ tr
  refine ⟨⟨e₂ ▸ hi.1, ?_, fun b => ?_⟩, e₂ ▸ .refl _, fun z' => z'.imp_right fun z' => ?_⟩
  · dsimp only at e₂ ⊢; rw [e₂]
    have : ∀ (f : Fn) (pre e resp ls), ∃ tk, (f.settle pre v e resp ls).elim f Prod.snd =
        { f with tickets := tk } := fun f pre e resp ls => by
      cases hg : f.settle pre v e resp ls
      exacts [⟨_, rfl⟩, ⟨_, settle_eq hg⟩]
    obtain ⟨tk, ht⟩ := this { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) }
      S.reqId e resp (some (d.map fun d => P.label (P.dev d)))
    exact books _ (congrArg Fn.keys ht :) (congrArg Fn.held ht :) (congrArg Fn.named ht :) rfl
      (congrArg Fn.sessions ht :) rfl (congrArg Fn.answers ht :)
  · replace b : ¬ k.1.1.Bad := e₂ ▸ b
    refine ⟨fun o => o.elim (hi.2.2 b).1 (odd b), tr b (.inl (er ▸ hh.2.1))
      (fun d => HybBooks.index hb.keys ..) ((hi.2.2 b).2.grows (e₁ ▸ .refl _) (e₁ ▸ b) g)⟩
  · by_cases b : k.1.1.Bad
    · exact .inl (e₂ ▸ b)
    obtain ⟨pk, hp⟩ : ∃ pk, k.1.1.clients.valid.lookup e.ref = some pk := by
      obtain ⟨a, m, ea⟩ := List.mem_map.1 hh.2.2
      exact Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨a, m, by simp [er, ea]⟩)
    obtain ⟨l₂, w, ck', c, gv, ec⟩ := hi.1.valid _ (mem_lookup hp)
    obtain rfl : ck = ck' := by
      by_contra n; exact b (.inr (.inr ⟨ck, hh.1, ck', c, by rw [ec, er], n⟩))
    obtain ⟨l₃, gv⟩ := hl.repinned _ _ _ _ gv
    obtain ⟨n, -, pm⟩ := hl.start _ _ _ _ _ gs
    obtain ⟨xd, m, gz⟩ := z z'
    refine .inr ⟨((pk, e.ref), e.inputs.map (e.tag, ·)), by simp [suspect, he, hp],
      undef_of hl (by rw [er]; exact gv) (by simp at n ⊢; omega) (fun a m => ?_)
        ⟨(e.tag, xd.1), List.mem_map_of_mem (List.of_mem_zip m).1, er ▸ gz⟩⟩
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    exact pm _ (List.mem_map_of_mem m')

include hs hl ha in
theorem step_call {q : Call free} {r} (hi : HybInv U H (s, k))
    (h : May H (low U (hybCall U bytes v lim q s) k) ((r, s'), k')) : Step U H q s k s' k' := by
  have hb := hi.2.1
  have same : ∀ {k₁ : Low P}, May H (low U (kq P .keys) k) (k.1.1.servers.keys, k₁) →
      Step U H q s k s k₁ := fun h => by
    replace h := may_kq (p := (P.read · ≠ none)) (avoids_keys _) h; obtain ⟨e, g⟩ := h
    replace e := congrArg (·.2.1) (may_pure.1 e)
    exact .of hi (e ▸ hi.1) (e ▸ .refl _) g (e ▸ hb) (fun _ => id) rfl
  have ks : ∀ {o}, May H (low U (kq P .keys) k) o → o.1 = k.1.1.servers.keys := fun h =>
    congrArg Prod.fst (may_pure.1 (may_kq (p := fun _ => False) (avoids_keys _) h).1)
  rcases q with ⟨q, fr⟩ | src | i | i | ⟨i, t, req⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | _ | _ | _
  · rw [hybCall, low_map] at h
    obtain ⟨o, h₁, e⟩ := may_map.1 h
    cases e
    have av : Avoids (A := A) (Comp.ask q) (P.read · ≠ none) :=
      (Cost.ask q).mono (by simp [(hs.free q fr).1])
    replace h₁ := may_plain av h₁; obtain ⟨-, e, g⟩ := h₁
    exact .of hi (e ▸ hi.1) (e ▸ .refl _) g (e ▸ hb) (fun _ => id) rfl
  · exact step_key hl ha hi h
  · rw [hybCall, low_map] at h
    obtain ⟨⟨r, ⟨k₁, L₁⟩, u⟩, h₁, e⟩ := may_map.1 h
    cases e
    replace h₁ := may_kq (q := .srv (.corrupt i)) (k := k) (avoids_corrupt (U := U) i k.1) h₁; obtain ⟨h₂, g⟩ := h₁
    simp only [keyCall, Scheme.servers] at h₂
    obtain rfl : k₁ = k.1.1 := (may_same (k := k.1.1) (L := k.1.2) h₂).1
    refine .of hi hi.1 (.refl _) g ?_ (fun _ => ?_) ?_ <;> split_ifs
    any_goals first | rfl | exact id
    exacts [hb, hb.of (.refl _) rfl rfl rfl rfl rfl rfl rfl rfl]
  · rw [hybCall, low_map] at h
    obtain ⟨⟨r, ⟨k₁, L₁⟩, u⟩, h₁, e⟩ := may_map.1 h
    cases e
    replace h₁ := may_kq (q := .srv (.upkeep i)) (k := k) (avoids_upkeep ha i k.1) h₁; obtain ⟨h₂, g⟩ := h₁
    simp only [keyCall, Scheme.servers] at h₂
    obtain rfl : k₁ = k.1.1 := (may_same (k := k.1.1) (L := k.1.2) h₂).1
    exact .of hi hi.1 (.refl _) g hb (fun _ => id) rfl
  · rw [hybCall, low_map] at h
    obtain ⟨⟨⟨l, r⟩, ⟨k₁, L₁⟩, u⟩, h₁, e⟩ := may_map.1 h
    cases e
    replace h₁ := may_kq (q := .srv (.eval i t req)) (k := k) (avoids_eval ha i t req k.1) h₁; obtain ⟨h₂, g⟩ := h₁
    simp only [keyCall, Scheme.servers] at h₂
    obtain ⟨e, a⟩ := may_same (k := k.1.1) (L := k.1.2) h₂
    obtain rfl : k₁ = k.1.1 := e
    rcases r with _ | resp
    · exact .of hi hi.1 (.refl _) g hb (fun _ => id) rfl
    refine .of hi hi.1 (.refl _) g ?_ (fun _ => id) rfl
    simp only [Option.elim_some]
    rw [grant_eq]
    refine ⟨hb.keys, hb.held, hb.named, hb.cks, hb.sess, fun b m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨sk, pk, a', b⟩ := a.resolve_left (by simp)
      replace b := may_map.1 b; obtain ⟨⟨l, o⟩, b, e⟩ := b
      cases e; exact ⟨sk, pk, l, a', b⟩
    · exact hb.answers b m
  · rw [hybCall, low_bind] at h
    obtain ⟨⟨o, k₁⟩, h₁, h₂⟩ := may_bind.1 h
    cases ks h₁
    dsimp only at h₂
    split at h₂
    · rename_i sk pk e
      rw [low_map] at h₂
      obtain ⟨⟨⟨y, s₁⟩, k₂⟩, h₃, e'⟩ := may_map.1 h₂
      cases e'
      exact step_value hl ha hi (by simp [suspect, e]) h₁ (Option.join_eq_some_iff.1 e) h₃
    · cases may_pure.1 h₂; exact same h₁
  · rw [hybCall, low_bind] at h
    obtain ⟨⟨o, k₁⟩, h₁, h₂⟩ := may_bind.1 h
    cases ks h₁
    dsimp only at h₂
    split at h₂
    · rename_i sk pk e
      rw [low_bind] at h₂
      obtain ⟨⟨⟨y', s₁⟩, k₂⟩, h₃, h₄⟩ := may_bind.1 h₂
      simp only [low_map] at h₄
      obtain ⟨o, h₅, e'⟩ := may_map.1 h₄
      cases e'
      obtain ⟨-, e₂, g⟩ := may_plain (ha.verdict ..) h₅
      obtain ⟨a1, a2, a3⟩ := step_value (q := (.check i t x y : Call free)) hl ha hi
        (by simp [suspect, e]) h₁ (Option.join_eq_some_iff.1 e) h₃
      exact ⟨(Step.of (q := (.check i t x y : Call free)) a1 (e₂ ▸ a1.1) (e₂ ▸ .refl _) g
        (e₂ ▸ a1.2.1) (fun _ => id) rfl).1, e₂ ▸ a2, e₂ ▸ a3⟩
    · cases may_pure.1 h₂; exact same h₁
  · exact step_load hl ha hi h
  · exact step_start ha hi h
  · exact step_finish hs hl ha hi h

theorem inv_init : HybInv U H (({} : Hyb C), (({}, []), [])) :=
  ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, ⟨rfl, by simp, by simp, by simp, by simp, by simp⟩,
    fun _ => ⟨id, by simp [Trace]⟩⟩

include hs hl ha in
theorem inv_step (q) (s : Hyb C × Low P) (hi : HybInv U H s) :
    ∀ o ∈ (under U (hybStep U bytes v lim (free := free)) H q s).support, HybInv U H o.2 := by
  intro o ho
  rcases q with (e | q) | q
  exacts [e.elim, (inv_hash hl ha hi (mem_under ho)).1, (step_call hs hl ha hi (mem_under ho)).1]

theorem clash_bad [Fintype O] [Nonempty O] {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
    (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
    (Z : Env (Rom Q A) free Leak α) : ∀ x ∈ (hybA U bytes v lim Z).support,
    Clash x.2 ∨ x.1.1.2.flags.odd → x.1.2.1.Bad := by
  have : Pr (hybA U bytes v lim Z)
      (fun x => (Clash x.2 ∨ x.1.1.2.flags.odd) ∧ ¬ x.1.2.1.Bad) ≤ 0 := rom_le_const fun H => by
    rw [eval_closed, Privacy.Pr_map]
    refine (pr_eq_zero fun o ho ⟨a, b⟩ => ?_).le
    have := run_inv _ (HybInv U H) (inv_step h.static (h.laws H) h.apart) Z _ inv_init o ho
    exact a.elim ((this.2.2 b).2.not_clash h.static this.1 b) (this.2.2 b).1
  intro x hx a
  by_contra b
  exact Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 (le_zero_iff.1 this)) hx ⟨a, b⟩

end Sylvanite.Final.Uc
