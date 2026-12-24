import Sylvanite.Proof.Math.Uc.RefuseT9Srv
/-! The coupling for new keys and loads. -/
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

theorem lift_head_map {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {p : PMF α} {p' : PMF β} {f : α → γ}
    {k' : β → PMF δ} (h : Lift Φ 0 p p') (hk : ∀ a ∈ p.support, ∀ b ∈ p'.support, Φ a b →
      ∀ y ∈ (k' b).support, Ψ (f a) y) : Lift Ψ 0 (p.map f) (p'.bind k') :=
  lift_heads h fun a ha b hb e x hx y hy => by
    obtain rfl : x = f a := by simpa using hx
    exact hk a ha b hb e y hy

theorem join_append {l : List (Option α)} {j : ℕ} {a x} (h : l[j]?.join = some a) :
    (l ++ [x])[j]?.join = some a := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 h)).1]

theorem join_snoc {l : List (Option α)} {j : ℕ} {a x} (h : (l ++ [x])[j]?.join = some a) :
    l[j]?.join = some a ∨ (j = l.length ∧ x = some a) := by
  rcases lt_trichotomy j l.length with c | c | c
  · exact .inl (by rwa [List.getElem?_append_left c] at h)
  · subst c; exact .inr ⟨rfl, by simpa using h⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

theorem join_last (l : List (Option α)) (x) : (l ++ [x])[l.length]?.join = x := by simp

def loader (S : Scheme Q (fun _ => A) Leak) : Load → Comp Q (fun _ => A) (Leak × Option S.CK)
  | .full pk r => S.validate pk r
  | .short sh r => S.stored sh r

include hl in
theorem may_clients {ld} {c cl : S.Clients} {r} (h : May H (S.clients ⊤ (.load ld) c) (r, cl)) :
    (∃ sh w, ld = .short sh w ∧ w ∉ c.valid.map Prod.fst ∧ r = ([], none) ∧ cl.keys = c.keys ++ [none] ∧
      cl.valid = c.valid) ∨
    ((∀ sh w, ld = .short sh w → w ∈ c.valid.map Prod.fst) ∧ ∃ l o, Gives H (loader S ld) (l, o) ∧
      r = ([l], o.map S.cref) ∧ cl.keys = c.keys ++ [o] ∧
      ∀ x, x ∈ cl.valid.map Prod.fst ↔ x ∈ c.valid.map Prod.fst ∨ o.map S.cref = some x) := by
  rcases ld with ⟨pk, w⟩ | ⟨sh, w⟩
  · replace h := may_bind.1 h; obtain ⟨⟨l, o⟩, h, e⟩ := h
    cases may_pure.1 e
    obtain ⟨_, g⟩ := hl.key.validate pk w
    cases Gives.eq g h
    exact .inr ⟨by simp, l, o, g, rfl, rfl, fun x => by cases o <;> simp [eq_comm]⟩
  · simp only [Scheme.clients] at h
    split at h
    · cases may_pure.1 h; exact .inl ⟨_, _, rfl, ‹_›, rfl, rfl, rfl⟩
    rename_i hw
    replace h := may_bind.1 h; obtain ⟨⟨l, o⟩, h, e⟩ := h
    cases may_pure.1 e
    obtain ⟨_, g⟩ := hl.key.stored sh w
    cases Gives.eq g h
    refine .inr ⟨fun _ _ e => by cases e; exact not_not.1 hw, l, o, g, rfl, rfl,
      fun x => ⟨.inl, fun y => y.elim id fun y => ?_⟩⟩
    obtain ⟨ck, rfl, rfl⟩ := Option.map_eq_some_iff.1 y
    rw [hl.pinnedShort _ _ _ _ g]; exact not_not.1 hw

include ha hl in
theorem key_step {src} (hi : HybInv U H (s, k)) (h : Rel P H s k.1.1 b g) : Lift (Good P m H) 0
    ((low U (hybCall U bytes v lim (.key src : Call free) s) k).eval H)
    ((glow U bytes (bookCall P bytes lim n m (.key src : Call free) b) g).eval H) := by
  rw [hybCall, bookCall, low_map, glow_bind, eval_map, eval_bind]
  refine lift_head_map (head_srv _ h.srv) ?_
  rintro ⟨r, ⟨k₁, L₁⟩, u₁⟩ x ⟨r', g₁, u⟩ y e z hz
  replace e := Prod.mk.inj e
  obtain ⟨rfl, e⟩ : r = r' ∧ _ := e
  replace x := (may_kq (Avoids.false _) x).1
  obtain ⟨hk, hL, o, ek, er, st⟩ := may_key hl hi.1 x
  have ec : k₁.clients = k.1.1.clients := by
    obtain ⟨_, -, x⟩ := may_bind.1 x
    obtain ⟨_, -, x⟩ := may_bind.1 x
    cases may_pure.1 x; rfl
  obtain ⟨-, e', w⟩ := may_srv (gavoids_key ha ..) y
  dsimp only at e e' er ek st hL ec w
  by_cases bad : k₁.Bad
  · exact .inl (.inr bad)
  have void : ∀ p ∈ filed b, (k₁.servers.keys[p.1]?.join).isSome ∧ ¬ Sym P H k₁.servers p none := by
    intro p m
    obtain ⟨a, c⟩ := h.void p m
    obtain ⟨x, a⟩ := Option.isSome_iff_exists.1 a
    replace a := Option.join_eq_some_iff.1 a
    exact ⟨by simp [hL.get a], fun y => c (Sym.congr (a.trans (hL.get a).symm) y)⟩
  have late : ∀ {u'}, Calm P g.2 u' → ∀ q a, .plain q ∈ u' → P.read q = some a →
      Used k₁ a.1 ∧ some a.1 ∉ s.f.keys ++ [r.2.map Prod.snd] := fun c q a x y => by
    obtain ⟨a1, a2⟩ := h.calm c q a x y
    refine ⟨hL.used a1, fun m => (List.mem_append.1 m).elim a2 fun m => bad ?_⟩
    rcases o with _ | o <;> simp [er] at m
    exact st o rfl (m ▸ a1)
  have own : ∀ {r'} {x}, Fn.owner { s.f with keys := s.f.keys ++ [x], named := r' } = fun r =>
      (s.f.keys ++ [x]).idxOf? (some r) := rfl
  have none_of : ∀ {x r}, (s.f.keys ++ [x]).idxOf? (some r) = none → s.f.owner r = none := fun e =>
    List.idxOf?_eq_none_iff.2 fun m => List.idxOf?_eq_none_iff.1 e (List.mem_append_left _ m)
  have old : ∀ {i : ℕ} {x r'}, (s.f.keys ++ [x])[i]? = some (some r') → s.f.keys[i]? = some (some r') ∨
      (i = s.f.keys.length ∧ x = some r') := fun e =>
    (join_snoc (Option.join_eq_some_iff.2 e)).imp_left Option.join_eq_some_iff.1
  obtain ⟨l, r⟩ := r
  obtain rfl : r = _ := er
  rcases o with _ | ⟨sk, pk⟩
  · cases of_pure (H := H) hz
    refine .inr (.inr ⟨rfl, ?_⟩)
    dsimp only; rw [e']
    exact { h with
      f := by simp [h.f, strip], srv := e.symm, ok := h.ok, valid := ec ▸ h.valid
      ownLen := by simp [h.ownLen], late := late (calm_of w), void := void
      own := fun i r x => by
        obtain ⟨pk, j, ck, a, b, c, d⟩ := h.own i r ((old x).resolve_right (by simp))
        exact ⟨pk, j, ck, join_append a, b, hL.cks c, d⟩
      sess := fun j e x => by
        obtain ⟨ge, j', a1, a2, a3, a4, a5, a6⟩ := h.sess j e x
        exact ⟨ge, j', a1, a2, a3, a4, fun y => a5 (none_of y), a6⟩ }
  simp only [Option.map_some, glow_bind] at hz
  replace hz := may_bind.1 hz; obtain ⟨⟨r₂, g₂, u₂⟩, y₂, hz⟩ := hz
  cases of_pure (H := H) hz
  obtain ⟨y₃, e₂, w₂⟩ := gmay_load ha y₂
  obtain ⟨-, l', ck, mc, gv, er⟩ := hk.made sk pk (by simp [ek])
  obtain ⟨_, _, x, -⟩ | ⟨-, l₁, o, go, -, a1, a2⟩ := may_clients hl y₃
  · cases x
  cases gives_inj gv go
  by_cases odd : some (S.ref sk) ∈ s.f.keys ∨ some (S.ref sk) ∈ s.f.held
  · exact .inl (.inl (.inl (.inr ⟨_, rfl, odd.imp_right .inl⟩)))
  have ec₁ : g₁.clients = g.1.clients := by rw [e']
  dsimp only at a1 a2 e₂ w₂
  rw [ec₁] at a1 a2
  refine .inr (.inr ⟨rfl, ?_⟩)
  dsimp only; rw [e₂, e']
  exact { h with
    f := by simp [h.f, strip], srv := e.symm, ok := h.ok, valid := ec ▸ h.valid
    dead := by simpa [h.f, strip] using odd
    loads := by simp [a1, h.loads]
    held := fun j c x => by
      obtain ⟨j', a, b⟩ := h.held j c x
      exact ⟨j', a, a1 ▸ join_append b⟩
    gvalid := fun r x => (a2 r).2 (.inl (h.gvalid r x))
    ownLen := by simp [h.ownLen], late := late ((calm_of w).trans (calm_of w₂)), void := void
    own := fun i r x => by
      rcases old x with x' | ⟨rfl, x'⟩
      · obtain ⟨pk, j, ck, a, b, c, d⟩ := h.own i r x'
        exact ⟨pk, j, ck, join_append a, a1 ▸ join_append b, hL.cks c, d⟩
      · cases x'
        exact ⟨pk, _, ck, h.ownLen ▸ join_last .., by rw [a1, h.loads]; exact join_last .., mc, er⟩
    sess := fun j e x => by
      obtain ⟨ge, j', a1, a2, a3, a4, a5, a6⟩ := h.sess j e x
      exact ⟨ge, j', a1, a2, a3, a4, fun y => a5 (none_of y), a6⟩ }

include ha hl in
theorem load_step {ld a a'} (hi : HybInv U H (s, k)) (h : Rel P H s k.1.1 b g)
    (hL : May H (low U (hybCall U bytes v lim (.cli (.load ld) : Call free) s) k) ((a, s'), k'))
    (hR : May H (glow U bytes (bookCall P bytes lim n m (.cli (.load ld) : Call free) b) g) ((a', b'), g')) :
    Good P m H ((a, s'), k') ((a', b'), g') := by
  rw [hybCall, low_map] at hL
  replace hL := may_map.1 hL; obtain ⟨⟨⟨r, o⟩, ⟨k₁, L₁⟩, u⟩, x, e⟩ := hL
  cases e
  replace x := (may_kq (Avoids.false _) x).1
  obtain ⟨-, lt, es, -⟩ := may_load hl hi.1 x
  obtain ⟨x', eo⟩ : May H (S.clients ⊤ (.load ld) k.1.1.clients) (r, k₁.clients) ∧
      o = k₁.clients.keys.getLast?.join := by
    obtain ⟨⟨⟨_, _⟩, _⟩, y, x⟩ := may_bind.1 x
    cases may_pure.1 x; exact ⟨may_logged y, rfl⟩
  dsimp only at lt es
  have own : ∀ (i : ℕ) r, s.f.keys[i]? = some (some r) → ∃ pk, ∃ j : ℕ, ∃ ck, b.own[i]?.join = some (pk, j) ∧
      g.1.clients.keys[j]?.join = some ck ∧ ck ∈ k₁.cks ∧ S.cref ck = r := fun i r x => by
    obtain ⟨pk, j, ck, a, b, c, d⟩ := h.own i r x
    exact ⟨pk, j, ck, a, b, lt.cks c, d⟩
  have late : ∀ {u'}, Calm P g.2 u' → ∀ q a, .plain q ∈ u' → P.read q = some a →
      Used k₁ a.1 ∧ some a.1 ∉ s.f.keys := fun c q a x y => (h.calm c q a x y).imp_left lt.used
  have sess : ∀ x (j : ℕ) e, s.f.sessions[j]?.join = some e → ∃ ge, ∃ j' : ℕ,
      s.sessions j = some (ge.ck, ge.st) ∧
      b.number[j]?.join = some j' ∧ g.1.sessions[j']?.join = some ge ∧ ge.tag = e.tag ∧
      (s.f.owner e.ref = none → ge.inputs = e.inputs ∧ ge.own = none) ∧
      (e.isOpen = false → ∀ r o, May H (C.finish ge.st r) o → o.1.2 = none) ∧
      some e.ref ∈ s.f.held ++ [x] := fun x j e y => by
    obtain ⟨ge, j', a1, a2, a3, a4, a5, a6, a7⟩ := h.sess j e y
    exact ⟨ge, j', a1, a2, a3, a4, a5, a6, List.mem_append_left _ a7⟩
  rw [bookCall.eq_def] at hR
  dsimp only at hR
  obtain ⟨sh, w, rfl, nv, rfl, a1, a2⟩ | ⟨hv, l, o', go, rfl, a1, a2⟩ := may_clients hl x'
  · rw [if_pos (by simpa [h.valid] using nv)] at hR
    cases of_pure (H := H) hR
    obtain rfl : o = none := by simp [eo, a1]
    exact .inr (.inr ⟨rfl, { h with
      f := by simp [h.f, strip], srv := h.srv.trans es.symm, ok := h.ok, valid := a2 ▸ h.valid
      heldLen := by simp [h.heldLen], heldEq := by simp [h.heldEq]
      held := fun j c x => by
        obtain ⟨j', a, b⟩ := h.held j c ((join_snoc x).resolve_right (by simp))
        exact ⟨j', join_append a, b⟩
      own := own, sess := sess _, late := late (.refl _), void := es ▸ h.void }⟩)
  obtain rfl : o = o' := by simp [eo, a1]
  rw [if_neg (by rcases ld with _ | ⟨sh, w⟩ <;> simp; exact (h.valid w).2 (hv _ _ rfl)), glow_map] at hR
  replace hR := may_map.1 hR; obtain ⟨⟨r₂, g₂, u₂⟩, y, e⟩ := hR
  cases e
  obtain ⟨y', e₂, w₂⟩ := gmay_load ha y
  obtain ⟨sh, w, rfl, nv, -⟩ | ⟨-, l', o', go', rfl, c1, c2⟩ := may_clients hl y'
  · exact (nv (h.gvalid w ((h.valid w).2 (hv _ _ rfl)))).elim
  cases gives_inj go go'
  refine .inr (.inr ⟨rfl, ?_⟩)
  dsimp only at c1 c2 e₂ w₂ ⊢; rw [e₂]
  exact { h with
    f := by simp [h.f, strip], srv := h.srv.trans es.symm, ok := h.ok
    valid := fun r => by rw [a2, ← h.valid, List.mem_append, or_comm]; simp
    gvalid := fun r x => (c2 r).2 ((List.mem_append.1 x).symm.imp (h.gvalid r) (by simp))
    loads := by simp [c1, h.loads]
    heldLen := by simp [h.heldLen], heldEq := by simp [h.heldEq]
    held := fun j c x => by
      rcases join_snoc x with x | ⟨rfl, rfl⟩
      · obtain ⟨j', a, b⟩ := h.held j c x
        exact ⟨j', join_append a, c1 ▸ join_append b⟩
      · exact ⟨_, h.heldLen ▸ join_last .., by rw [c1, h.loads]; exact join_last ..⟩
    own := fun i r x => by
      obtain ⟨pk, j, ck, a, b, c⟩ := own i r x
      exact ⟨pk, j, ck, a, c1 ▸ join_append b, c⟩
    sess := sess _, late := late (calm_of w₂), void := es ▸ h.void }

end T9
end Sylvanite.Final.Uc
