import Sylvanite.Proof.Math.Uc.RefuseT9Base
/-! The invariant on the names that the bookkeeper gives. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {lim : ℕ∞} {n m : ℕ} {α β : Type} {H : Q → A}
namespace T9c

abbrev Ks (S : Scheme Q (fun _ => A) Leak) := List (Option (S.SK × Bytes))

variable (P H) in
/-- Key p.1 has reference r and the symbol o at p. -/
def Sy (ks : Ks S) (p : Triple) (r : Bytes) (o : Option F) : Prop :=
  ∃ k, ks[p.1]? = some (some k) ∧ S.ref k.1 = r ∧ Gives H (P.symbol (P.key k.1) r p.2.1 p.2.2) o

theorem Sy.unique {ks : Ks S} {p r r' o o'} (a : Sy P H ks p r o) (b : Sy P H ks p r' o') :
    r = r' ∧ o = o' := by
  obtain ⟨k, e, rfl, g⟩ := a
  obtain ⟨k', e', rfl, g'⟩ := b
  cases e.symm.trans e'
  exact ⟨rfl, gives_inj g g'⟩

theorem get_prefix {ks ks' : Ks S} (h : ks <+: ks') {i : ℕ} {a} (e : ks[i]? = some a) : ks'[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

theorem Sy.mono {ks ks' : Ks S} (h : ks <+: ks') {p r o} (a : Sy P H ks p r o) : Sy P H ks' p r o :=
  let ⟨k, e, x⟩ := a; ⟨k, get_prefix h e, x⟩

theorem Sy.ne (hl : Laws U bytes H) {ks : Ks S} {p r c} (a : Sy P H ks p r (some c)) :
    c ≠ 0 ∧ ∀ v, P.read (P.last (r, p.2.1, p.2.2, v)) = some (r, p.2.1, p.2.2, v) := by
  obtain ⟨k, -, rfl, g⟩ := a
  obtain ⟨o, g', h⟩ := hl.symbol (P.key k.1) (S.ref k.1) p.2.1 p.2.2
  exact h c (gives_inj g' g)

/-- The first key with reference r has number i. -/
def Own (ks : Ks S) (r : Bytes) (i : ℕ) : Prop := (refs ks).idxOf? (some r) = some i

theorem Own.get {ks : Ks S} {r i} (h : Own ks r i) : ∃ k, ks[i]? = some (some k) ∧ S.ref k.1 = r := by
  rw [Own, idxOf_refs] at h
  obtain ⟨⟨sk, j⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, pk, b⟩ := findRef_some e
  exact ⟨_, b, a⟩

theorem Own.mono {ks ks' : Ks S} (h : ks <+: ks') {r i} (a : Own ks r i) : Own ks' r i := by
  obtain ⟨t, rfl⟩ := h
  rw [Own, refs, List.map_append, List.idxOf?, List.findIdx?_append, ← List.idxOf?]
  rw [show _ = _ from a]; rfl

theorem sy_of (hl : Laws U bytes H) {sv : S.Servers} {p r c} (ho : Own sv.keys r p.1)
    (h : Sym P H sv p c) : ∃ o, Sy P H sv.keys p r o ∧ c = o.map (r, ·) := by
  obtain ⟨k, e, rfl⟩ := ho.get
  simp only [Sym, symbolAt, e, Option.join_some] at h
  obtain ⟨o, x, rfl⟩ := may_map.1 h
  obtain ⟨o', g, -⟩ := hl.symbol (P.key k.1) (S.ref k.1) p.2.1 p.2.2
  cases Gives.eq g x
  exact ⟨_, ⟨k, e, rfl, g⟩, rfl⟩

def Filed (b : Books F) (p : Triple) (δ : F) : Prop := (δ = 1 ∧ p ∈ b.ones) ∨ (p, δ) ∈ b.devs

def Wit (b : Books F) (p : Triple) (o : Option F) (v : F) : Prop :=
  (o = some v ∧ (b.known.lookup p).isSome) ∨ (o ≠ some v ∧ (p, v) ∈ b.asked)

variable (P H) in
def Ent (b : Books F) (ks : Ks S) (q : Q) (nm : Name Q F) : Prop :=
  ∃ r i t x v o, P.read q = some (r, t, x, v) ∧ Own ks r i ∧ Sy P H ks (i, t, x) r o ∧
    ((nm = .inl q ∧ Wit b (i, t, x) o v ∧
      ∀ δ c, Filed b (i, t, x) δ → o = some c → v ≠ δ * c) ∨
    ∃ δ c, nm = .inr ((i, t, x), δ) ∧ o = some c ∧ v = δ * c ∧ Filed b (i, t, x) δ)

variable (P H) in
structure J (b : Books F) (ks : Ks S) (u : GTrace Q F) : Prop where
  ent : ∀ q nm, .named q nm ∈ u → Ent P H b ks q nm
  known : ∀ p v, b.known.lookup p = some v → ∃ r, Sy P H ks p r (some v)
  devs : ∀ a ∈ b.devs, a.2 ≠ 0 ∧ a.2 ≠ 1

variable (P H) in
def Vd (b : Books F) (ks : Ks S) : Prop := ∃ p ∈ b.ones ++ b.devs.map Prod.fst, ∃ r, Sy P H ks p r none

theorem Vd.void {b : Books F} {sv : S.Servers} (h : Vd P H b sv.keys) : Void P H b sv := by
  obtain ⟨p, m, r, k, e, rfl, g⟩ := h
  refine ⟨p, m, by simp [e], ?_⟩
  simp only [Sym, symbolAt, e, Option.join_some]
  exact may_map.2 ⟨none, Gives.may g, rfl⟩

theorem J.not_clash (hs : Static U bytes free) (hl : Laws U bytes H) {b : Books F} {ks : Ks S} {u}
    (hk : b.f.keys = refs ks) (h : J P H b ks u) (late : ¬ Late P b u) : ¬ Clash u := by
  rintro (⟨q, nm, x, y⟩ | ⟨q, nm, q', nm', x, y, e⟩)
  · obtain ⟨r, i, t, x', v, o, e, ow, -⟩ := h.ent _ _ y
    obtain ⟨k, g, rfl⟩ := ow.get
    exact late ⟨q, _, x, e, hk ▸ List.mem_map.2 ⟨_, List.mem_of_getElem? g, rfl⟩⟩
  obtain ⟨r, i, t, x₁, v, o, rd, ow, sy, a⟩ := h.ent _ _ x
  obtain ⟨r', i', t', x₂, v', o', rd', ow', sy', a'⟩ := h.ent _ _ y
  refine e ⟨?_, fun e => ?_⟩
  · rintro rfl
    cases rd.symm.trans rd'
    cases ow.symm.trans ow'
    obtain ⟨-, rfl⟩ := sy.unique sy'
    rcases a with ⟨rfl, -, a⟩ | ⟨δ, c, rfl, rfl, rfl, a⟩ <;>
      rcases a' with ⟨rfl, -, a'⟩ | ⟨δ', c', rfl, e', e'', a'⟩
    · rfl
    · exact absurd e'' (a _ _ a' e')
    · exact absurd rfl (a' _ _ a rfl)
    · cases e'; rw [mul_right_cancel₀ (sy.ne hl).1 e'']
  · rcases a with ⟨rfl, -⟩ | ⟨δ, c, rfl, rfl, rfl, -⟩ <;>
      rcases a' with ⟨rfl, -⟩ | ⟨δ', c', rfl, rfl, rfl, -⟩ <;> cases e
    · rfl
    · obtain ⟨rfl, e⟩ := sy.unique sy'
      cases e
      exact (hs.last_read _ _ rd).symm.trans (hs.last_read _ _ rd')

/-- No new named query. -/
def NG (u u' : GTrace Q F) : Prop := ∀ q nm, .named q nm ∈ u' → .named q nm ∈ u

theorem NG.of {p} {u u' : GTrace Q F} (h : Grows' p u u') : NG u u' := fun _ _ e =>
  (h.2 _ e).resolve_right (by rintro ⟨_, ⟨⟩, -⟩)
theorem NG.trans {u u' u'' : GTrace Q F} (h : NG u u') (h' : NG u' u'') : NG u u'' :=
  fun q nm e => h q nm (h' q nm e)

/-- The fields that the invariant reads. -/
def Eq4 (b b' : Books F) : Prop :=
  b'.asked = b.asked ∧ b'.known = b.known ∧ b'.ones = b.ones ∧ b'.devs = b.devs

theorem J.frame {b b' : Books F} {ks ks' : Ks S} {u u'} (h : J P H b ks u) (e : Eq4 b b')
    (p : ks <+: ks') (g : NG u u') : J P H b' ks' u' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  refine ⟨fun q nm x => ?_, fun a v x => (h.known a v (e2 ▸ x)).imp fun _ => .mono p, e4 ▸ h.devs⟩
  obtain ⟨r, i, t, x, v, o, rd, ow, sy, a⟩ := h.ent _ _ (g _ _ x)
  refine ⟨r, i, t, x, v, o, rd, ow.mono p, sy.mono p, ?_⟩
  simpa only [Filed, Wit, e1, e2, e3, e4] using a

/-- The lists grow. -/
structure Up (b b' : Books F) : Prop where
  asked : b.asked.length ≤ b'.asked.length
  ones : b.ones ⊆ b'.ones
  devs : b.devs ⊆ b'.devs

theorem Up.of {b b' : Books F} (e : Eq4 b b') : Up b b' :=
  ⟨by rw [e.1], e.2.2.1 ▸ .refl _, e.2.2.2 ▸ .refl _⟩
theorem Up.trans {b b' b'' : Books F} (h : Up b b') (h' : Up b' b'') : Up b b'' :=
  ⟨h.1.trans h'.1, List.Subset.trans h.2 h'.2, List.Subset.trans h.3 h'.3⟩

theorem Vd.mono {b b' : Books F} {ks ks' : Ks S} (h : Vd P H b ks) (e : Up b b') (p : ks <+: ks') :
    Vd P H b' ks' := by
  obtain ⟨a, x, r, s⟩ := h
  exact ⟨a, List.mem_append.2 ((List.mem_append.1 x).imp (e.2 ·) (List.map_subset _ e.3 ·)), r, s.mono p⟩

/-- A new entry, with larger lists. -/
theorem J.add {b b' : Books F} {ks : Ks S} {u u' q nm} (h : J P H b ks u) (g : NG u u')
    (a1 : b.asked ⊆ b'.asked) (a2 : ∀ p, (b.known.lookup p).isSome → (b'.known.lookup p).isSome)
    (a3 : ∀ p δ, Filed b p δ → Filed b' p δ)
    (a4 : ∀ p δ r c v, Filed b' p δ → Sy P H ks p r (some c) →
      Wit b p (some c) v → v = δ * c → Filed b p δ)
    (a5 : ∀ p v, b'.known.lookup p = some v → ∃ r, Sy P H ks p r (some v))
    (a6 : ∀ a ∈ b'.devs, a.2 ≠ 0 ∧ a.2 ≠ 1) (new : Ent P H b' ks q nm) :
    J P H b' ks (.named q nm :: u') := by
  refine ⟨fun q' nm' x => ?_, a5, a6⟩
  rcases List.mem_cons.1 x with e | x
  · cases e; exact new
  obtain ⟨r, i, t, x, v, o, rd, ow, sy, a⟩ := h.ent _ _ (g _ _ x)
  refine ⟨r, i, t, x, v, o, rd, ow, sy, a.imp ?_ fun ⟨δ, c, e1, e2, e3, e4⟩ => ⟨δ, c, e1, e2, e3, a3 _ _ e4⟩⟩
  rintro ⟨e, w, nf⟩
  refine ⟨e, ?_, ?_⟩
  · exact w.imp (And.imp_right (a2 _)) (And.imp_right (a1 ·))
  · rintro δ c f rfl e
    exact nf δ c (a4 _ _ _ _ _ f sy w e) rfl e

end T9c
end Sylvanite.Final.Uc
