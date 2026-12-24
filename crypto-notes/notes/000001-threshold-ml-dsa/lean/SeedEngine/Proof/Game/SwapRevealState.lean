import SeedEngine.Proof.Game.SwapKeeps
/-! The tests and the invariant after values are revealed. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
namespace Reveal
variable {s : Vault G} {rid : G.Dg} {B : G.Record} {S : Finset G.Spot} {v : G.Seen} {zc : ℕ → G.K.Λ} {ask : Finset G.Place}
  {m : G.Msg} {hit : Bool → Prop}

theorem log_shown_ne {n : G.Dg} (h : n ≠ rid) : (s.shown rid S v zc ask m hit).log n = s.log n := update_of_ne h _ _

theorem log_shown (hS : ∀ y ∈ S, s.log rid y = none) (y : G.Spot) :
    (s.shown rid S v zc ask m hit).log rid y = if y ∈ S then some (v, zc, m y) else s.log rid y := by
  simp only [Vault.shown, update_self]
  split_ifs with h
  · rw [hS y h]; rfl
  · rfl

theorem left_shown (hB : s.F.records rid = some B) (hS : ∀ y ∈ S, s.log rid y = none) (ω : Omega G) :
    Left M (plug (s.shown rid S v zc ask m hit) ω) ↔ Left M (plug s ω) ∧
      ∀ y ∈ S, ∀ x, actual B.req.prog ((plug s ω).world rid B) (B.privs x) v zc y = m y := by
  constructor
  · intro h
    refine ⟨fun n C hC => ⟨(h n C hC).1, fun y l x hy => (h n C hC).2.1 y l x ?_, (h n C hC).2.2⟩, fun y hy x => ?_⟩
    · show (s.shown rid S v zc ask m hit).log n y = some l
      by_cases e : n = rid
      · subst e
        have : y ∉ S := fun k => by
          have a : s.log n y = some l := hy
          rw [hS y k] at a; cases a
        rw [log_shown hS, if_neg this]; exact hy
      · rw [log_shown_ne e]; exact hy
    · exact (h rid B hB).2.1 y (v, zc, m y) x (by
        show (s.shown rid S v zc ask m hit).log rid y = _
        rw [log_shown hS, if_pos hy])
  · rintro ⟨h, h'⟩ n C hC
    refine ⟨(h n C hC).1, fun y l x hy => ?_, (h n C hC).2.2⟩
    have hy : (s.shown rid S v zc ask m hit).log n y = some l := hy
    by_cases e : n = rid
    · subst e
      obtain rfl : C = B := Option.some.inj ((show s.F.records n = some C from hC).symm.trans hB)
      rw [log_shown hS] at hy
      split_ifs at hy with k
      · cases hy; exact h' y k x
      · exact (h n C hC).2.1 y l x hy
    · rw [log_shown_ne e] at hy
      exact (h n C hC).2.1 y l x hy

theorem right_shown (hB : s.F.records rid = some B) (hS : ∀ y ∈ S, s.log rid y = none)
    (ha : ∀ p, s.asked rid p → (s.log rid (.prog p)).isSome) (hask : ∀ p ∈ ask, .prog p ∈ S) (ω : Omega G) :
    Right M (plug (s.shown rid S v zc ask m hit) ω) ↔ Right M (plug s ω) ∧ ∀ p ∈ ask, ∀ x,
      B.req.prog.truth (B.hand ((plug s ω).F.streams B.req.prog rid)) (B.privs x)
        (B.run ((plug s ω).F.streams B.req.prog rid) x) p = m (.prog p) := by
  constructor
  · intro h
    refine ⟨fun n C hC => ⟨(h n C hC).1, fun p l x hp hy => (h n C hC).2 p l x (.inl hp) ?_⟩, fun p hp x => ?_⟩
    · show (s.shown rid S v zc ask m hit).log n _ = some l
      by_cases e : n = rid
      · subst e
        have : .prog p ∉ S := fun k => by
          have a : s.log n (.prog p) = some l := hy
          rw [hS _ k] at a; cases a
        rw [log_shown hS, if_neg this]; exact hy
      · rw [log_shown_ne e]; exact hy
    · exact (h rid B hB).2 p (v, zc, m (.prog p)) x (.inr ⟨rfl, hp, hask p hp⟩) (by
        show (s.shown rid S v zc ask m hit).log rid _ = _
        rw [log_shown hS, if_pos (hask p hp)])
  · rintro ⟨h, h'⟩ n C hC
    refine ⟨(h n C hC).1, fun p l x hp hy => ?_⟩
    have hy : (s.shown rid S v zc ask m hit).log n (.prog p) = some l := hy
    by_cases e : n = rid
    · subst e
      obtain rfl : C = B := Option.some.inj ((show s.F.records n = some C from hC).symm.trans hB)
      rw [log_shown hS] at hy
      rcases hp with hp | ⟨-, hp, k⟩
      · have : .prog p ∉ S := fun k => by simpa [hS _ k] using ha p hp
        rw [if_neg this] at hy
        exact (h n C hC).2 p l x hp hy
      · rw [if_pos k] at hy
        cases hy; exact h' p hp x
    · rw [log_shown_ne e] at hy
      exact (h n C hC).2 p l x (hp.resolve_right fun k => e k.1) hy

theorem inv_shown (hs : Inv X M s) (hB : s.F.records rid = some B) (hj : B.Joined) (hk : s.kside.isSome)
    (hS : ∀ y ∈ S, s.log rid y = none ∧ Serves B.req.prog y v)
    (hask : ∀ p ∈ ask, .prog p ∈ S ∧ B.req.prog.round p ≤ B.stage + 1) :
    Inv X M (plug (s.shown rid S v zc ask m hit) blankΩ) := by
  have hS' : ∀ y ∈ S, s.log rid y = none := fun y hy => (hS y hy).1
  refine ⟨⟨hs.tables.salt, hs.tables.store, hs.tables.made, hs.tables.went⟩, fun n hn => ?_, fun n C hC => ?_⟩
  · have hn : s.F.records n = none := hn
    have e : n ≠ rid := fun e => by rw [e, hB] at hn; cases hn
    obtain ⟨a, b, c, d⟩ := hs.empty n hn
    refine ⟨a, fun y => ?_, fun p k => k.elim (c p) fun k => e k.1, d⟩
    show (s.shown rid S v zc ask m hit).log n y = none
    rw [log_shown_ne e]; exact b y
  · have K := hs.kept n C hC
    refine ⟨K.known, K.parse, K.values, K.pin, K.own, K.spoiled, fun y l hy => ?_, fun p hp => ?_, K.opened,
      fun hf ω ω' a b => K.late hf ω ω' ((left_shown hB hS' ω).1 a).1
        ((right_shown hB hS' (fun p k => ((hs.kept rid B hB).asked p k).1) (fun p k => (hask p k).1) ω').1 b).1⟩
    · have hy : (s.shown rid S v zc ask m hit).log n y = some l := hy
      by_cases e : n = rid
      · subst e
        obtain rfl : C = B := Option.some.inj ((show s.F.records n = some C from hC).symm.trans hB)
        rw [log_shown hS'] at hy
        split_ifs at hy with k
        · cases hy; exact ⟨hj, hk, (hS y k).2⟩
        · exact K.log y l hy
      · rw [log_shown_ne e] at hy
        exact K.log y l hy
    · show ((s.shown rid S v zc ask m hit).log n (.prog p)).isSome ∧ _
      by_cases e : n = rid
      · subst e
        obtain rfl : C = B := Option.some.inj ((show s.F.records n = some C from hC).symm.trans hB)
        rw [log_shown hS']
        rcases hp with hp | ⟨-, hp, k⟩
        · refine ⟨?_, (K.asked p hp).2⟩
          split_ifs
          exacts [rfl, (K.asked p hp).1]
        · rw [if_pos k]; exact ⟨rfl, (hask p hp).2⟩
      · rw [log_shown_ne e]
        exact K.asked p (hp.resolve_right fun k => e k.1)
end Reveal

end SeedEngine.Proof.Game.Swap
