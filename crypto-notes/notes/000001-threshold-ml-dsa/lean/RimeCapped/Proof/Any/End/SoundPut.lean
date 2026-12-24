import RimeCapped.Proof.Any.End.Terms
/-! # Any T of N: a new stage of an attempt and the aim of a team keep the invariant -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {g : Bytes → Out} {u : Joint S} {T : Table}

theorem Grows.loaded {y T'} (h : Grows T y T') (l : Loaded g T) : Loaded g T' := by
  obtain rfl | ⟨e, o, rfl⟩ := h
  · exact l
  · intro z hz
    have : z ≠ y := by rintro rfl; cases (l z hz).symm.trans e
    rw [update_of_ne this]; exact l z hz
theorem Grows.table {y T'} (h : Grows T y T') {met : List Bytes} (l : ∀ z, z.length ≠ 48 → (T z).isSome → z ∈ met) :
    ∀ z, z.length ≠ 48 → (T' z).isSome → z ∈ y :: met := fun z hz hs => by
  by_cases e : z = y
  · exact e ▸ List.mem_cons_self
  · refine List.mem_cons_of_mem _ (l z hz ?_)
    obtain rfl | ⟨-, o, rfl⟩ := h
    exacts [hs, by simpa only [update_of_ne e] using hs]
theorem update_some {α β : Type} [DecidableEq α] {f : α → Option β} {n k : α} {v w : β} (h : update f n (some v) k = some w) :
    k = n ∧ w = v ∨ k ≠ n ∧ f k = some w := by
  by_cases e : k = n
  · subst e; rw [update_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [update_of_ne e] at h; exact .inr ⟨e, h⟩

/-- The attempt n moves to another stage, and the box keeps its counts, arms and leads. -/
theorem Sound.put (h : Sound g (u, T)) {n : Name G} {v v' : Attempt G} {fl : List Bytes} {b : Box.State S}
    (hv : u.s.log.attempts n = some v) (ht : v'.team = v.team) (ha : v.stage ≠ .answered)
    (hb : ∀ i, (b.books i).att = (u.b.books i).att) (hsub : ∀ y ∈ u.s.log.flagged, y ∈ fl)
    (hfl : ∀ m t z, u.s.log.teams m = some t → t.aim = some z → Member t n → Sent v'.stage →
      (∀ n', Member t n' → n' ≠ n → ∃ w, u.s.log.attempts n' = some w ∧ Sent w.stage) → z.2 ∈ fl)
    (harm : ∀ m y, b.armed m = some y → ∃ y0, u.b.armed m = some y0 ∧ y.arm = y0.arm ∧ y.plan = y0.plan)
    (hent : ∀ k e, b.entries k = some e → ∃ e0, u.b.entries k = some e0 ∧ e.lead = e0.lead ∧
      (e.responded → e0.responded ∨ k = n ∧ v'.stage = .answered)) :
    Sound g (⟨{ u.s with log := { u.s.log with attempts := update u.s.log.attempts n (some v'), flagged := fl } }, b⟩, T) := by
  have back {k w} (hw : update u.s.log.attempts n (some v') k = some w) : ∃ w0, u.s.log.attempts k = some w0 ∧ w.team = w0.team := by
    obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := update_some hw
    exacts [⟨v, hv, ht⟩, ⟨w, e, rfl⟩]
  have forth {k w0} (hw : u.s.log.attempts k = some w0) : ∃ w, update u.s.log.attempts n (some v') k = some w ∧ w.team = w0.team := by
    by_cases e : k = n
    · subst e; cases hv.symm.trans hw; exact ⟨v', update_self .., ht⟩
    · exact ⟨w0, (update_of_ne e _ _).trans hw, rfl⟩
  refine ⟨h.loaded, h.table, fun k w hw => ?_, fun k w m hw e => ?_, fun m t e => ⟨(h.member m t e).1, fun k hk => ?_⟩, h.met, h.unique,
    h.written, fun m t z h1 h2 all => ?_, fun m y e => ?_, fun k e m h1 h2 => ?_, fun m y e => ?_, fun k e h1 h2 => ?_⟩
  · obtain ⟨w0, h0, -⟩ := back hw
    exact (h.drawn k w0 h0).trans_eq (hb _).symm
  · obtain ⟨w0, h0, e0⟩ := back hw
    exact h.team k w0 m h0 (e0.symm.trans e)
  · obtain ⟨w0, h0, e0⟩ := (h.member m t e).2 k hk
    obtain ⟨w, hw, e'⟩ := forth h0
    exact ⟨w, hw, e'.trans e0⟩
  · have old (k) (hk : Member t k) (ne : k ≠ n) : ∃ w, u.s.log.attempts k = some w ∧ Sent w.stage := by
      obtain ⟨w, hw, s⟩ := all k hk
      exact ⟨w, (update_of_ne ne _ _).symm.trans hw, s⟩
    by_cases hn : Member t n
    · obtain ⟨w, hw, s⟩ := all n hn
      cases (update_self ..).symm.trans hw
      exact hfl m t z h1 h2 hn s old
    · exact hsub _ (h.flagged m t z h1 h2 fun k hk => old k hk fun e => hn (e ▸ hk))
  · obtain ⟨y0, h0, -, e0⟩ := harm m y e
    exact e0.trans (h.plan m y0 h0)
  · obtain ⟨e0, h0, l, -⟩ := hent k e h1
    obtain ⟨w0, hw, e1⟩ := h.lead k e0 m h0 (l.symm.trans h2)
    obtain ⟨w, hw, e'⟩ := forth hw
    exact ⟨w, hw, e'.trans e1⟩
  · obtain ⟨y0, h0, e0, -⟩ := harm m y e
    rw [e0]; exact h.armed m y0 h0
  · obtain ⟨e0, h0, -, r⟩ := hent k e h1
    obtain r' | ⟨rfl, r'⟩ := r h2
    · obtain ⟨w, hw, s⟩ := h.responded k e0 h0 r'
      have ne : k ≠ n := by rintro rfl; cases hv.symm.trans hw; exact ha s
      exact ⟨w, (update_of_ne ne _ _).trans hw, s⟩
    · exact ⟨v', update_self .., r'⟩

/-- The team t with the name m is aimed at the input y, while the flag of its member n was not sent. -/
theorem Sound.aim (h : Sound g (u, T)) {n m : Name G} {v : Attempt G} {t : Team G} {I : Places G.ρ.m} {mu y : Bytes} {c : Challenge} {T' : Table}
    (hv : u.s.log.attempts n = some v) (hs : ¬ Sent v.stage) (hm : v.team = some m) (ht : u.s.log.teams m = some t) (ha : t.aim = none)
    (hy : ∃ w, y = mu ++ w1Encode w) (hc : t.val.o.isSome → c = t.val.c) (hT : Grows T y T') :
    Sound g (⟨{ u.s with
      log := { u.s.log with
        teams := update u.s.log.teams m (some { t with aim := some (I, y), val := { t.val with c := c } }), aimed := mu :: u.s.log.aimed }
      written := t.val.o.elim u.s.written fun o => update u.s.written y (some o), met := y :: u.s.met
      lost := u.s.lost || y ∈ u.s.met }, u.b⟩, T') := by
  have aimed {k t' z} (h1 : u.s.log.teams k = some t') (h2 : t'.aim = some z) : k ≠ m := by
    rintro rfl; cases ht.symm.trans h1; cases ha.symm.trans h2
  refine ⟨hT.loaded h.loaded, hT.table h.table, h.drawn, fun k w m' hw e => ?_, fun k t' e => ?_, fun k t' z h1 h2 => ?_,
    fun l k t1 z k' t2 z' h1 h2 h3 h4 e => ?_, fun z hz => ?_, fun k t' z h1 h2 all => ?_, h.plan, h.lead, fun k x e => ?_, h.responded⟩
  · obtain ⟨t', h1, h2⟩ := h.team k w m' hw e
    by_cases e' : m' = m
    · subst e'; cases ht.symm.trans h1; exact ⟨_, update_self .., h2⟩
    · exact ⟨t', (update_of_ne e' _ _).trans h1, h2⟩
  · obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := update_some e
    exacts [h.member _ t ht, h.member k t' e]
  · obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := update_some h1
    · cases h2; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.met k t' z e h2)
  · have l' : ¬ u.s.lost ∧ y ∉ u.s.met := by simpa using l
    obtain ⟨rfl, rfl⟩ | ⟨-, e1⟩ := update_some h1 <;> obtain ⟨rfl, rfl⟩ | ⟨-, e2⟩ := update_some h3
    · rfl
    · cases h2; exact (l'.2 ((show y = z'.2 from e) ▸ h.met k' t2 z' e2 h4)).elim
    · cases h4; exact (l'.2 ((show z.2 = y from e) ▸ h.met k t1 z e1 h2)).elim
    · exact h.unique l'.1 k t1 z k' t2 z' e1 h2 e2 h4 e
  · have old (hz : (u.s.written z).isSome) : (∃ mu' ∈ mu :: u.s.log.aimed, ∃ w, z = mu' ++ w1Encode w) ∧ ∃ k t' I', update u.s.log.teams m
        (some { t with aim := some (I, y), val := { t.val with c := c } }) k = some t' ∧ t'.aim = some (I', z) ∧ t'.val.o.isSome := by
      obtain ⟨⟨mu', h1, h2⟩, k, t', I', h3, h4, h5⟩ := h.written z hz
      exact ⟨⟨mu', List.mem_cons_of_mem _ h1, h2⟩, k, t', I', (update_of_ne (aimed h3 h4) _ _).trans h3, h4, h5⟩
    dsimp only at hz
    cases eo : t.val.o with
    | none => rw [eo] at hz; exact eo ▸ old hz
    | some o =>
      rw [eo, Option.elim_some] at hz
      by_cases ez : z = y
      · subst ez; exact ⟨⟨mu, List.mem_cons_self, hy⟩, m, _, I, update_self .., rfl, congrArg Option.isSome eo⟩
      · rw [update_of_ne ez] at hz; exact eo ▸ old hz
  · obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := update_some h1
    · obtain ⟨t', h3, h4⟩ := h.team n v _ hv hm
      cases ht.symm.trans h3
      obtain ⟨w, hw, s⟩ := all n h4
      cases hv.symm.trans hw; exact (hs s).elim
    · exact h.flagged k t' z e h2 all
  · obtain ⟨t', h1, h2, h3, h4⟩ := h.armed k x e
    by_cases e' : k = m
    · subst e'; cases ht.symm.trans h1; exact ⟨_, update_self .., h2, h3.trans (hc h2).symm, h4⟩
    · exact ⟨t', (update_of_ne e' _ _).trans h1, h2, h3, h4⟩
end RimeCapped.Any.End
