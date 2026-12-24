import Sylvanite.Proof.Math.Uc.RefuseT9Rel
/-! The coupling for hash queries and calls of the servers. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {n m : ℕ} {α β γ δ : Type} {H : Q → A}

namespace T9
variable (hs : Static U bytes free) (ha : Apart U) (hl : Laws U bytes H) {g g' : GLow C F}
  {b b' : Books F} {s s' : Hyb C} {k k' : Low P}

theorem Rel.later {k k' : Keys P} (h : Rel P H s k b g) (hL : Later k k') (e : k'.servers = k.servers)
    (e' : k'.clients = k.clients) : Rel P H s k' b g :=
  { h with
    srv := h.srv.trans e.symm, valid := e' ▸ h.valid, void := e ▸ h.void
    own := fun i r x => by
      obtain ⟨pk, j, ck, a, b, c, d⟩ := h.own i r x
      exact ⟨pk, j, ck, a, b, hL.cks c, d⟩
    late := fun q a x y => (h.late q a x y).imp_left hL.used }

theorem owner_eq (hi : HybInv U H (s, k)) (r) :
    s.f.owner r = (findRef S k.1.1.servers.keys r).map Prod.snd := by
  rw [Fn.owner, hi.2.1.keys, idxOf_refs]

/-- The books after a last query with the correct symbol. -/
def paid (s : Hyb C) (i : ℕ) (t x : Bytes) : Hyb C :=
  if (i, t, x) ∈ s.bought then s else
    match s.f.spend i t 1 with
    | some f => { s with f := f, bought := (i, t, x) :: s.bought }
    | none => { s with flags.refused := True }

include hl in
theorem may_hybHash {q a} (hi : HybInv U H (s, k)) (h : May H (low U (hybHash P q s) k) ((a, s'), k')) :
    a = H q ∧ Later k.1.1 k'.1.1 ∧ k'.1.1.servers = k.1.1.servers ∧ k'.1.1.clients = k.1.1.clients ∧
    (P.read q = none → s' = s) ∧ ∀ r t x w, P.read q = some (r, t, x, w) → Used k'.1.1 r ∧
      (s.f.owner r = none → s' = s) ∧ ∀ i o, s.f.owner r = some i → Sym P H k.1.1.servers (i, t, x) o →
        s' = if o.map Prod.snd = some w then paid s i t x else s := by
  have pl : ∀ {k₁ : Low P}, May H (low U ((·, s) <$> plain P (Comp.ask q)) k₁) ((a, s'), k') →
      a = H q ∧ s' = s ∧ k'.1.1 = k₁.1.1 := by
    intro k₁ h₁
    rw [low_map] at h₁
    obtain ⟨o, h₂, e⟩ := may_map.1 h₁
    cases e
    obtain ⟨x, e, -⟩ := may_plain (Avoids.false _) h₂
    exact ⟨by simpa [May] using x, rfl, e⟩
  have nm : ∀ {k₁ : Low P} {s₁ : Hyb C} {x}, May H (low U ((·, s₁) <$> named P q x) k₁) ((a, s'), k') →
      a = H q ∧ s' = s₁ ∧ k'.1.1 = k₁.1.1 := by
    intro k₁ s₁ x h₁
    rw [low_map] at h₁
    obtain ⟨o, h₂, e⟩ := may_map.1 h₁
    cases may_named h₂; cases e
    exact ⟨rfl, rfl, rfl⟩
  unfold hybHash at h
  split at h
  swap
  · rename_i hn
    obtain ⟨e, rfl, e'⟩ := pl h
    exact ⟨e, e' ▸ .refl _, by rw [e'], by rw [e'], fun _ => rfl, fun r t x w e => (hn _ _ _ _ e).elim⟩
  rename_i r t x w hr
  rw [low_bind] at h
  replace h := may_bind.1 h; obtain ⟨⟨⟨i, K⟩, ⟨k₁, L₁⟩, u₁⟩, h, e⟩ := h
  replace h := (may_kq (Avoids.false _) h).1
  obtain ⟨hk₁, hL, es, hK, ei⟩ := may_probe hi.1 h
  have ec : k₁.clients = k.1.1.clients ∧ ∀ sk j, findRef S k.1.1.servers.keys r = some (sk, j) →
      K = some (P.key sk) := by
    obtain ⟨⟨⟨_, _⟩, _⟩, h', e⟩ := may_map.1 h
    cases e
    refine ⟨rfl, fun sk j x => ?_⟩
    unfold Shape.keyFor at h'
    simp only [x] at h'
    cases may_pure.1 h'; rfl
  rw [← owner_eq hi] at ei
  have fin : ∀ s₁, (a = H q ∧ s' = s₁ ∧ k'.1.1 = k₁) → (i = none → s₁ = s) →
      (∀ j o, i = some j → Sym P H k.1.1.servers (j, t, x) o →
        s₁ = if o.map Prod.snd = some w then paid s j t x else s) →
      a = H q ∧ Later k.1.1 k'.1.1 ∧ k'.1.1.servers = k.1.1.servers ∧ k'.1.1.clients = k.1.1.clients ∧
      (P.read q = none → s' = s) ∧ ∀ r t x w, P.read q = some (r, t, x, w) → Used k'.1.1 r ∧
      (s.f.owner r = none → s' = s) ∧ ∀ i o, s.f.owner r = some i → Sym P H k.1.1.servers (i, t, x) o →
        s' = if o.map Prod.snd = some w then paid s i t x else s := by
    rintro s₁ ⟨e1, rfl, e3⟩ a1 a2
    refine ⟨e1, e3 ▸ hL, e3 ▸ es, e3 ▸ ec.1, fun e => by simp [e] at hr, fun _ _ _ _ e => ?_⟩
    cases hr.symm.trans e
    exact ⟨e3 ▸ .inl (List.mem_map_of_mem (f := Prod.fst) hK), fun e => a1 (ei.trans e),
      fun j o e => a2 j o (ei.trans e)⟩
  have sy : ∀ j o, i = some j → Sym P H k.1.1.servers (j, t, x) o → ∃ k₀, K = some k₀ ∧
      ∀ c, Gives H (P.symbol k₀ r t x) c → o.map Prod.snd = c := by
    intro j o e so
    obtain ⟨⟨sk, _⟩, f, rfl⟩ := Option.map_eq_some_iff.1 ((owner_eq hi r).symm.trans (ei.symm.trans e))
    obtain ⟨rfl, pk, g⟩ := findRef_some f
    refine ⟨_, ec.2 _ _ f, fun c gc => ?_⟩
    rw [Sym.unique hl so (sym_of g gc)]; cases c <;> rfl
  rcases K with _ | k₀
  · exact fin s (pl e) (fun _ => rfl) fun j o x y => by obtain ⟨_, z, -⟩ := sy j o x y; cases z
  simp only [low_bind] at e
  replace e := may_bind.1 e; obtain ⟨⟨o, k₂⟩, h₂, e⟩ := e
  replace h₂ := may_plain (Avoids.false _) h₂; obtain ⟨h₂, e₂, -⟩ := h₂
  obtain ⟨o', gs, hc⟩ := hl.symbol k₀ r t x
  cases Gives.eq gs h₂
  have sy' : ∀ j o', i = some j → Sym P H k.1.1.servers (j, t, x) o' → o'.map Prod.snd = o :=
    fun j o' x y => by obtain ⟨_, z, z'⟩ := sy j o' x y; cases z; exact z' _ gs
  dsimp only at e₂
  rcases o with _ | c
  · exact fin s (e₂ ▸ pl e) (fun _ => rfl) fun j o x y => by simp [sy' j o x y]
  have z := (hc c rfl).1
  dsimp only at e
  by_cases hw : w = c
  · subst hw
    have : P.label (w / w) = none := by simp [Shape.label, z]
    rw [this] at e
    rcases i with _ | i
    · exact fin s (e₂ ▸ nm e) (fun _ => rfl) (by simp)
    · exact fin (paid s i t x) (e₂ ▸ nm e) (by simp) fun j o x y => by
        rw [sy' j o x y, if_pos rfl]; cases x; rfl
  · have : P.label (w / c) = some (P.enc (w / c)) := by simp [Shape.label, div_eq_one_iff_eq z, hw]
    rw [this] at e
    refine fin s (e₂ ▸ nm (x := (.other r _, t, x)) (by cases i <;> exact e)) (fun _ => rfl) fun j o x y => ?_
    rw [sy' j o x y, if_neg (by simpa [eq_comm] using hw)]

include ha hl in
theorem hash_step {q a a'} (hi : HybInv U H (s, k)) (h : Rel P H s k.1.1 b g)
    (hL : May H (low U (hybHash P q s) k) ((a, s'), k'))
    (hR : May H (glow U bytes (bookHash P q b) g) ((a', b'), g')) :
    Good P m H ((a, s'), k') ((a', b'), g') := by
  obtain ⟨rfl, lt, e1, e2, a1, a2⟩ := may_hybHash hl hi hL
  replace h := h.later lt e1 e2
  have pl : (∀ a, P.read q = some a → Used k'.1.1 a.1 ∧ some a.1 ∉ s.f.keys) → s' = s →
      May H (glow U bytes ((·, b) <$> pub (Comp.ask q)) g) ((a', b'), g') →
      Good P m H ((H q, s'), k') ((a', b'), g') := by
    rintro x rfl y
    rw [glow_map] at y
    obtain ⟨o, y, e⟩ := may_map.1 y
    cases may_pub_ask y; cases e
    refine .inr (.inr ⟨rfl, { h with late := fun q' a m r => ?_ }⟩)
    rcases List.mem_cons.1 m with m | m
    · cases m; exact x a r
    · exact h.late q' a m r
  unfold bookHash at hR
  split at hR
  swap
  · rename_i hn
    have : P.read q = none := by
      rcases e : P.read q with _ | ⟨r, t, x, w⟩
      exacts [rfl, (hn _ _ _ _ e).elim]
    exact pl (by simp [this]) (a1 this) hR
  rename_i r t x w hr
  obtain ⟨us, b1, b2⟩ := a2 _ _ _ _ hr
  have ow : b.f.owner r = s.f.owner r := by rw [h.f]; rfl
  rw [ow] at hR
  rcases eo : s.f.owner r with _ | i <;> rw [eo] at hR
  · refine pl (fun a e => ?_) (b1 eo) hR
    cases hr.symm.trans e
    exact ⟨us, List.idxOf?_eq_none_iff.1 eo⟩
  simp only [glow_bind] at hR
  replace hR := may_bind.1 hR; obtain ⟨⟨y, g₁, u₁⟩, h₁, hR⟩ := hR
  obtain ⟨o, so, rfl, rfl, w₁⟩ := may_test ha h₁
  rw [h.srv, e1] at so
  obtain rfl := b2 i o eo so
  have la : ∀ {b₁ nm} {g₂ : GLow C F}, May H (glow U bytes ((·, b₁) <$> op (.last q nm)) g₂) ((a', b'), g') →
      a' = H q ∧ b' = b₁ ∧ g' = (g₂.1, .named q nm :: g₂.2) := by
    intro b₁ nm g₂ y
    rw [glow_map] at y
    obtain ⟨o, y, e⟩ := may_map.1 y
    cases may_last y; cases e; exact ⟨rfl, rfl, rfl⟩
  by_cases hw : o.map Prod.snd = some w
  · simp only [hw, decide_true, if_true] at hR ⊢
    obtain ⟨rfl, rfl, rfl⟩ := la hR
    have c := (calm_of w₁).named q
    unfold paid
    by_cases hb : (i, t, x) ∈ s.bought
    · rw [if_pos hb, if_pos ((h.bought _).1 hb)]
      exact .inr (.inr ⟨rfl, { h with late := h.calm (c _) }⟩)
    rw [if_neg hb, if_neg (mt (h.bought _).2 hb), h.f, strip_spend]
    rcases e : s.f.spend i t 1 with _ | f
    · exact .inr (.inl (h.end rfl (by rw [h.f]; rfl) rfl rfl (c _)))
    rw [spend_eq e]
    refine .inr (.inr ⟨rfl, { h with f := rfl, late := h.calm (c _), bought := fun p => ?_ }⟩)
    show p ∈ _ :: s.bought ↔ (List.lookup p (_ :: b.known)).isSome
    rw [List.mem_cons, h.bought, List.lookup_cons]
    by_cases p' : p = (i, t, x)
    · simp [p']
    · rw [beq_false_of_ne p']; simp [p']
  · simp only [hw, decide_false, if_false, Bool.false_eq_true, glow_bind] at hR ⊢
    replace hR := may_bind.1 hR; obtain ⟨⟨y, g₂, u₂⟩, h₂, hR⟩ := hR
    obtain ⟨⟨_, rfl⟩, w₂⟩ := may_search ha h₂
    obtain ⟨rfl, rfl, rfl⟩ := la hR
    exact .inr (.inr ⟨rfl, { h with late := h.calm (((calm_of w₁).trans w₂).named _ _) }⟩)

include hs in
theorem free_step {q fr a a'} (h : Rel P H s k.1.1 b g)
    (hL : May H (low U (hybCall U bytes v lim (.hash q fr : Call free) s) k) ((a, s'), k'))
    (hR : May H (glow U bytes (bookCall P bytes lim n m (.hash q fr : Call free) b) g) ((a', b'), g')) :
    Good P m H ((a, s'), k') ((a', b'), g') := by
  rw [hybCall, low_map] at hL
  rw [bookCall, glow_map] at hR
  obtain ⟨o, x, e⟩ := may_map.1 hL
  obtain ⟨o', y, e'⟩ := may_map.1 hR
  cases may_pub_ask y; cases e; cases e'
  obtain ⟨x, e, -⟩ := may_plain (Avoids.false _) x
  refine .inr (.inr ⟨by simpa [May] using x, ?_⟩)
  dsimp only; rw [e]
  have c : Calm P g.2 (.plain q :: g.2) := fun q' m => (List.mem_cons.1 m).symm.imp_right fun e => by
    cases e; exact (hs.free _ fr).1
  exact { h with late := h.calm c }

/-- A call of the servers that changes no key. -/
theorem srv_step (q : Srv) (hq : ∀ src, q ≠ .key src) (hk : ∀ o, May H (S.servers q k.1.1.servers) o →
      o.2 = k.1.1.servers) (av : Avoids (S.servers q g.1.servers) (P.read · ≠ none))
    (h : Rel P H s k.1.1 b g) {f : q.Ans Leak → β × Hyb C} {f' : q.Ans Leak → β × Books F}
    (hf : ∀ r, (f r).1 = (f' r).1 ∧ ∀ u, Rel P H s k.1.1 b (g.1, u) → Rel P H (f r).2 k.1.1 (f' r).2 (g.1, u)) :
    Lift (Good P m H) 0 ((low U (f <$> kq P (.srv q)) k).eval H)
      ((glow U bytes (f' <$> op (.srv q)) g).eval H) := by
  rw [low_map, glow_map, eval_map, eval_map]
  refine Lift.map_iff ((head_srv q h.srv).mono_support ?_)
  rintro ⟨r, k₁⟩ x ⟨r', g₁, u⟩ y e
  obtain ⟨rfl, e⟩ : r = r' ∧ _ := Prod.mk.inj e
  obtain ⟨y, e', w⟩ := may_srv av y
  have y' := hk _ (h.srv ▸ y)
  dsimp only at y' e e'
  have : k₁.1.1 = k.1.1 := by
    have : keyCall U (.srv q) k.1 = (fun o => (o.1.1, { k.1.1 with servers := o.1.2 }, o.2)) <$>
        P.logged (S.servers q k.1.1.servers) k.1.2 := by
      cases q <;> first | rfl | exact absurd rfl (hq _)
    replace x := (may_kq (Avoids.false _) x).1
    rw [this] at x
    obtain ⟨o, x, e⟩ := may_map.1 x
    have := hk _ (may_logged x)
    rw [← congrArg (·.2.1) e, this]
  obtain rfl : g₁ = g.1 := by rw [e', y', ← h.srv]
  refine .inr (.inr ⟨(hf r).1, ?_⟩)
  dsimp only; rw [this]
  exact (hf r).2 u { h with late := h.calm (calm_of w) }

theorem keys_get (hi : HybInv U H (s, k)) (i : ℕ) :
    s.f.keys[i]?.join = k.1.1.servers.keys[i]?.join.map (S.ref ·.1) := by
  rw [hi.2.1.keys, refs, List.getElem?_map]
  rcases k.1.1.servers.keys[i]? with _ | _ | _ <;> rfl

theorem may_output' {k₀ r t x d nm y c} (hc : Gives H (P.symbol k₀ r t x) c)
    (h : May H (low U (output bytes k₀ r t x d nm) k) (y, k')) :
    k'.1.1 = k.1.1 ∧ y = c.map fun c => val P bytes H r t x (d * c) := by
  rw [output, low_bind] at h
  replace h := may_bind.1 h; obtain ⟨⟨o, k₃⟩, h, e⟩ := h
  replace h := may_plain (Avoids.false _) h; obtain ⟨h, e1, -⟩ := h
  cases Gives.eq hc h
  rcases o with _ | w
  · cases may_pure.1 e; exact ⟨e1, rfl⟩
  · simp only [low_map] at e
    replace e := may_map.1 e; obtain ⟨a, e, e'⟩ := e
    cases may_named e; cases e'
    exact ⟨e1, rfl⟩

include hs ha hl in
theorem value_step {i t x sk pk y y'} (h : Rel P H s k.1.1 b g)
    (e : k.1.1.servers.keys[i]? = some (some (sk, pk)))
    (hL : May H (low U (hybValue bytes sk i t x s) k) ((y, s'), k'))
    (hR : May H (glow U bytes (bookValue P bytes i (S.ref sk) t x b) g) ((y', b'), g')) :
    s'.flags.zero ∨ (y = y' ∧ Rel P H s' k'.1.1 b' g' ∧ ∀ z, ∃ l, Gives H
      (P.verdict (S.ref sk) t x.length z.length (decide (y.2 = some z))) l) := by
  obtain ⟨o, go, -⟩ := hl.symbol (P.key sk) (S.ref sk) t x
  obtain ⟨o', gp, -, _, l, ok, -, gq, -, -, gv⟩ := hl.last.point sk t x
  cases gives_inj gp (hl.point sk t x o go)
  rw [hybValue, low_bind] at hL
  replace hL := may_bind.1 hL; obtain ⟨⟨_, k₁⟩, h₁, hL⟩ := hL
  replace h₁ := may_plain (Avoids.false _) h₁; obtain ⟨h₁, e₁, -⟩ := h₁
  cases Gives.eq gq h₁
  simp only [low_bind] at hL
  replace hL := may_bind.1 hL; obtain ⟨⟨z, k₂⟩, h₂, hL⟩ := hL
  cases may_pure.1 hL
  obtain ⟨e₂, rfl⟩ := may_output' go h₂
  by_cases z : ok = o.isSome
  swap
  · exact .inl (.inr (by simpa using z))
  rw [bookValue, glow_bind] at hR
  replace hR := may_bind.1 hR; obtain ⟨⟨_, g₁, u₁⟩, h₃, hR⟩ := hR
  replace h₃ := may_pub (ha.permit ..) h₃; obtain ⟨h₃, rfl, w⟩ := h₃
  cases Gives.eq gq h₃
  have r₁ : Rel P H s k.1.1 b (g.1, u₁) := { h with late := h.calm (calm_of w) }
  have vd : ∀ z', ∃ l, Gives H (P.verdict (S.ref sk) t x.length z'.length
      (decide ((o.map fun c => val P bytes H (S.ref sk) t x (1 * c)) = some z'))) l := fun z' => by
    obtain ⟨l, -, a⟩ := gv z'
    refine ⟨l, ?_⟩
    convert a (by simpa using z) using 3
    cases o <;> simp [val, hs.out]
  dsimp only at e₁ e₂ ⊢
  rw [e₂, e₁]
  rcases o with _ | c <;> subst z
  · cases of_pure (H := H) hR
    exact .inr ⟨rfl, { r₁ with }, vd⟩
  simp only [Option.isSome_some, if_true, glow_map] at hR
  replace hR := may_map.1 hR; obtain ⟨⟨⟨y, b₂⟩, g₂⟩, hR, e'⟩ := hR
  cases e'
  have sy := sym_of e go
  obtain ⟨rfl, fr⟩ := may_bookOut ha hl (g := (g.1, u₁)) (h.srv ▸ sy) hR
  have := r₁.frame fr fun p x => by
    subst x; exact ⟨by simp [e], fun a => by cases Sym.unique hl a sy⟩
  exact .inr ⟨rfl, { this with }, vd⟩

theorem may_keys {o} (h : May H (low U (kq P .keys) k) o) : o.1 = k.1.1.servers.keys ∧ o.2.1 = k.1 :=
  Prod.mk.inj (may_pure.1 (may_kq (p := fun _ => False) (avoids_keys _) h).1)

include hs ha hl in
theorem value_call {i t x a a'} (hi : HybInv U H (s, k)) (h : Rel P H s k.1.1 b g)
    (hL : May H (low U (hybCall U bytes v lim (.value i t x : Call free) s) k) ((a, s'), k'))
    (hR : May H (glow U bytes (bookCall P bytes lim n m (.value i t x : Call free) b) g) ((a', b'), g')) :
    Good P m H ((a, s'), k') ((a', b'), g') := by
  rw [hybCall, low_bind] at hL
  replace hL := may_bind.1 hL; obtain ⟨⟨_, k₁, u₁⟩, h₁, hL⟩ := hL
  obtain ⟨rfl, rfl⟩ := may_keys h₁
  have : b.f.keys[i]?.join = _ := (by rw [h.f]; rfl : _ = s.f.keys[i]?.join).trans (keys_get hi i)
  simp only [bookCall, this] at hR
  rcases e : k.1.1.servers.keys[i]? with _ | _ | ⟨sk, pk⟩ <;> simp only [e] at hL hR
  iterate 2 cases may_pure.1 hL; cases of_pure (H := H) hR; exact .inr (.inr ⟨rfl, h⟩)
  simp only [Option.join_some, Option.map_some, low_map, glow_map] at hL hR
  replace hL := may_map.1 hL; obtain ⟨⟨⟨y, s₁⟩, k₂⟩, hL, e₁⟩ := hL
  replace hR := may_map.1 hR; obtain ⟨⟨⟨y', b₁⟩, g₂⟩, hR, e₂⟩ := hR
  cases e₁; cases e₂
  rcases value_step hs ha hl (k := (k.1, u₁)) h e hL hR with z | ⟨rfl, r, -⟩
  exacts [.inl (.inl (.inr (.inr (.inr (.inl z))))), .inr (.inr ⟨rfl, r⟩)]

include hs ha hl in
theorem check_call {i t x z a a'} (hi : HybInv U H (s, k)) (h : Rel P H s k.1.1 b g)
    (hL : May H (low U (hybCall U bytes v lim (.check i t x z : Call free) s) k) ((a, s'), k'))
    (hR : May H (glow U bytes (bookCall P bytes lim n m (.check i t x z : Call free) b) g) ((a', b'), g')) :
    Good P m H ((a, s'), k') ((a', b'), g') := by
  rw [hybCall, low_bind] at hL
  replace hL := may_bind.1 hL; obtain ⟨⟨_, k₁, u₁⟩, h₁, hL⟩ := hL
  obtain ⟨rfl, rfl⟩ := may_keys h₁
  have : b.f.keys[i]?.join = _ := (by rw [h.f]; rfl : _ = s.f.keys[i]?.join).trans (keys_get hi i)
  simp only [bookCall, this] at hR
  rcases e : k.1.1.servers.keys[i]? with _ | _ | ⟨sk, pk⟩ <;> simp only [e] at hL hR
  iterate 2 cases may_pure.1 hL; cases of_pure (H := H) hR; exact .inr (.inr ⟨rfl, h⟩)
  simp only [Option.join_some, Option.map_some, low_bind, glow_bind, low_map, glow_map] at hL hR
  replace hL := may_bind.1 hL; obtain ⟨⟨⟨y, s₁⟩, k₂⟩, hL, e₁⟩ := hL
  replace hR := may_bind.1 hR; obtain ⟨⟨⟨y', b₁⟩, g₂⟩, hR, e₂⟩ := hR
  replace e₁ := may_map.1 e₁; obtain ⟨⟨l, k₃⟩, x₁, e₁⟩ := e₁
  replace e₂ := may_map.1 e₂; obtain ⟨⟨l', g₃, u₃⟩, x₂, e₂⟩ := e₂
  cases e₁; cases e₂
  rcases value_step hs ha hl (k := (k.1, u₁)) h e hL hR with z | ⟨rfl, r, vd⟩
  · exact .inl (.inl (.inr (.inr (.inr (.inl z)))))
  obtain ⟨l₀, vd⟩ := vd z
  obtain ⟨y₁, e₁, -⟩ := may_plain (Avoids.false _) x₁
  obtain ⟨y₂, rfl, w⟩ := may_pub (ha.verdict ..) x₂
  cases Gives.eq vd y₁; cases Gives.eq vd y₂
  refine .inr (.inr ⟨rfl, ?_⟩)
  dsimp only at e₁ ⊢; rw [e₁]
  exact { r with late := r.calm (calm_of w) }

theorem same_onKey {sv : S.Servers} {i} {d : β} {c o} (h : May H (S.onKey sv i d c) o) : o.2 = sv :=
  (may_onKey h).1

include ha in
theorem upkeep_step {i} (h : Rel P H s k.1.1 b g) : Lift (Good P m H) 0
    ((low U (hybCall U bytes v lim (.upkeep i : Call free) s) k).eval H)
    ((glow U bytes (bookCall P bytes lim n m (.upkeep i : Call free) b) g).eval H) :=
  srv_step (.upkeep i) (by simp) (by simp only [Scheme.servers]; exact fun _ => same_onKey)
    (by simp only [Scheme.servers]; exact avoids_onKey fun _ _ => (ha.upkeep _).map _) h fun _ => ⟨rfl, fun _ => id⟩

include ha in
theorem eval_step {i t r} (h : Rel P H s k.1.1 b g) : Lift (Good P m H) 0
    ((low U (hybCall U bytes v lim (.eval i t r : Call free) s) k).eval H)
    ((glow U bytes (bookCall P bytes lim n m (.eval i t r : Call free) b) g).eval H) :=
  srv_step (.eval i t r) (by simp) (by simp only [Scheme.servers]; exact fun _ => same_onKey)
    (by simp only [Scheme.servers]; exact avoids_onKey fun _ _ => (ha.blindEval ..).map _) h fun ⟨l, a⟩ => ⟨rfl, fun u x => by
      cases a
      · exact x
      simp only [Option.elim_some, x.f, strip_grant]
      rw [grant_eq]
      exact { x with f := rfl }⟩

theorem corrupt_step {i} (hi : HybInv U H (s, k)) (h : Rel P H s k.1.1 b g) : Lift (Good P m H) 0
    ((low U (hybCall U bytes v lim (.corrupt i : Call free) s) k).eval H)
    ((glow U bytes (bookCall P bytes lim n m (.corrupt i : Call free) b) g).eval H) := by
  have e : b.f.keys = s.f.keys := by rw [h.f]; rfl
  simp only [hybCall, bookCall, e]
  split_ifs with c
  · refine Lift.of_forall fun x hx y hy => ?_
    cases of_pure (H := H) hy
    rw [low_map] at hx
    obtain ⟨⟨r, ⟨k₁, L⟩, u⟩, h₁, rfl⟩ := may_map.1 hx
    replace h₁ := (may_kq (Avoids.false _) h₁).1
    simp only [keyCall, Scheme.servers] at h₁
    obtain ⟨rfl, a⟩ := may_same (k := k.1.1) (L := k.1.2) h₁
    rw [keys_get hi] at c
    exact .inr (.inr ⟨a.resolve_right fun ⟨_, _, e, _⟩ => by simp [e] at c, h⟩)
  · exact srv_step (.corrupt i) (by simp) (by simp only [Scheme.servers]; exact fun _ => same_onKey) (by simp only [Scheme.servers]; exact avoids_onKey fun _ _ => .pure _) h
      fun _ => ⟨rfl, fun _ x => { x with f := by simp [x.f, strip] }⟩

end T9
end Sylvanite.Final.Uc
