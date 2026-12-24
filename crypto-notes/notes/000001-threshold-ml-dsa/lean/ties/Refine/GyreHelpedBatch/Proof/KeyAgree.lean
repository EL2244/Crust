import Refine.GyreHelpedBatch.Proof.KeyForms
import Refine.GyreHelpedBatch.Proof.KeyShares
/-! # The two forms at the end of key generation -/
noncomputable section
namespace Refine.GyreHelpedBatch.KeyJoin
open Rust Classical Finset Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
set_option maxRecDepth 100000

/-- With at most h corrupt helpers, the honest points fix both polynomials. -/
theorem fixes (c : Committee) (v : c.Valid) (Ch : Finset (Fin c.M)) (hC : #Ch ≤ c.h) (x : (Fin c.M → Fq) × (ℕ → Fin c.M → Fq))
    (h : Key.Formed c.h [c.l] (univ \ Ch) x) :
    (Lagrange.interpolate (univ \ Ch) helperPt x.1).natDegree ≤ c.h ∧
    (Lagrange.interpolate (univ \ Ch) helperPt (x.2 c.l)).natDegree ≤ c.l + c.h - 1 ∧ ∀ s < c.l,
      (Lagrange.interpolate (univ \ Ch) helperPt (x.2 c.l)).eval (-(s : Fq)) = (Lagrange.interpolate (univ \ Ch) helperPt x.1).eval 0 := by
  obtain ⟨P, p1, p2, hq⟩ := h
  obtain ⟨Q, q1, q2, q3⟩ := hq c.l (by simp)
  obtain ⟨-, ⟨v1, v2, v3, v4⟩, ⟨-, v5⟩, -⟩ := v
  have inj := (Deal.helper_inj (M := c.M) (by omega)).injOn (s := ((univ \ Ch : Finset _) : Set _))
  have card : c.l + c.h ≤ #(univ \ Ch) := by rw [Finset.card_univ_diff, Fintype.card_fin]; omega
  have e1 : P = Lagrange.interpolate (univ \ Ch) helperPt x.1 :=
    Lagrange.eq_interpolate_of_eval_eq _ inj (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega))) p2
  have e2 : Q = Lagrange.interpolate (univ \ Ch) helperPt (x.2 c.l) :=
    Lagrange.eq_interpolate_of_eval_eq _ inj (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega))) q2
  rw [← e1, ← e2]
  exact ⟨p1, q1, q3⟩
variable {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256}
section
variable {w : Member} {j : Fin w.c.M}
theorem hear_view {y y₁ : Party w.c} {b} (e : y.hear O w j b = .ok y₁) : y.view <+: (y₁.toss O w j).view := by
  have v₂ : y₁.view <+: (y₁.toss O w j).view := by
    rcases tosses (O := O) (w := w) (j := j) y₁ with ⟨_, _, _, -, q⟩ | q <;> rw [q]
    exact List.prefix_append ..
  refine List.IsPrefix.trans ?_ v₂
  rcases hears e with ⟨_, _, _, -, -, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, rfl⟩
  · exact List.prefix_append y.view _
  · exact List.prefix_append y.view _
  · unfold sealedAs; dsimp only; split_ifs <;> exact List.prefix_append y.view _
theorem Turn.keeps {y : Party w.c} {b z} (t : Turn O w j y b z) (h : Past1 y) : z.2.got = y.got ∧ z.2.runKey = y.runKey ∧ y.view <+: z.2.view := by
  cases t with
  | same | fails | two | finish | ends => exact ⟨rfl, rfl, List.prefix_rfl⟩
  | early _ _ _ _ _ hp => rcases hp with hp | hp | hp <;> simp [Past1, Past2, Past3, hp] at h
  | deals _ _ hp | one _ hp | drawn _ _ _ hp => simp [Past1, Past2, Past3, hp] at h
  | middle r y₁ y' hp e s =>
    have s1 := hear_still e
    have s2 := (toss_still (O := O) (j := j) y₁).1
    rcases spoken s with rfl | rfl <;> exact ⟨s2.got.trans s1.got, s2.runKey.trans s1.runKey, hear_view e⟩
theorem keeps (hj : j.val = w.me) {m l : List Bytes} (h : m <+: l) (p : Past1 (w.after O K raw m)) :
    (w.after O K raw l).got = (w.after O K raw m).got ∧ (w.after O K raw l).runKey = (w.after O K raw m).runKey ∧
      (w.after O K raw m).view <+: (w.after O K raw l).view := by
  obtain ⟨Z, rfl⟩ := h
  induction Z using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact ⟨rfl, rfl, List.prefix_rfl⟩
  | append_singleton Z b ih =>
    rw [← List.append_assoc, after_snoc']
    have t := (turn (O := O) hj K (w.after O K raw (m ++ Z)) b).keeps ((later hj (List.prefix_append m Z)).one p).1
    exact ⟨t.1.trans ih.1, t.2.1.trans ih.2.1, ih.2.2.trans t.2.2⟩
theorem waited (hj : j.val = w.me) (l : List Bytes) (p : (w.after O K raw l).phase = .products ∨ (w.after O K raw l).phase = .final ∨
    (w.after O K raw l).phase = .done) : ∃ m, m <+: l ∧ (w.after O K raw m).Waits O w j 1 := by
  induction l using List.reverseRecOn with
  | nil => simp [Member.after, Member.start] at p
  | append_singleton m b ih =>
    have gd := after_good (O := O) K raw hj m
    have t := turn (O := O) hj K (w.after O K raw m) b
    have old := fun q => let ⟨m₀, a, c⟩ := ih q; (⟨m₀, a.trans (List.prefix_append m [b]), c⟩ : ∃ m', m' <+: m ++ [b] ∧ (w.after O K raw m').Waits O w j 1)
    have now : (w.after O K raw m).Waits O w j 1 → ∃ m', m' <+: m ++ [b] ∧ (w.after O K raw m').Waits O w j 1 := fun q => ⟨m, List.prefix_append .., q⟩
    rw [after_snoc'] at p
    clear ih
    generalize w.after O K raw m = y at *
    generalize y.round O K w b = z at *
    cases t with
    | same e hp => exact old p
    | fails | deals => simp at p
    | early r ph lk la rk hp hq => rcases hq with rfl | rfl | rfl <;> simp at p
    | one r hp => simp [hp] at p
    | two r hp | finish hp => exact old (.inl hp)
    | ends hp => exact old (.inr (.inl hp))
    | drawn r r₁ y' hp _ _ s =>
      rcases speaks s with ⟨_, _, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, -, -, rfl⟩ | ⟨a, c, k, n, -⟩
      iterate 3 simp [Party.absorb] at p
      exfalso
      rw [Party.node, show Party.view _ = y.view from rfl, view_nil gd hp, Party.rest] at n
      generalize Party.drawn O w _ j = o at n
      cases o <;> cases n
    | middle r y₁ y' hp e s =>
      have ph : (y₁.toss O w j).phase = .middle := ((toss_still (O := O) (j := j) y₁).1.phase.trans (hear_still e).phase).trans hp
      rcases speaks s with ⟨_, _, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, -, -, rfl⟩ | ⟨a, c, k, n, -⟩
      iterate 3 simp [ph] at p
      have g := gd
      unfold Good at g
      rw [hp] at g
      have s1 : y.seals w = 1 := by
        obtain ⟨o, ho, ⟨s0, -⟩ | ⟨s1, -⟩⟩ := id g.2
        · exact (not_deal g.2 s0 e n).elim
        · exact s1
      obtain ⟨v, k, nn⟩ := seals_le gd hp s1
      exact now ⟨hp, by rw [nn]; exact s1.symm⟩
end
theorem formsAgree_holds : FormsAgree := by
  intro c Ch hC F
  obtain ⟨bad, few, h⟩ := formsTrue_holds c Ch F
  refine ⟨bad, few, fun O K raw u l m₁ hF ap tm j hj dn hb i e => ⟨fun a ha => by rw [← hF a ha]; rfl, fun d => ?_⟩⟩
  obtain ⟨m, pm, wt⟩ := waited (O := O) (K := K) (raw := raw) (w := u.member j) (j := j) rfl (l j) (.inr (.inr dn))
  have := (h O K raw u l m₁ (fun a ha m pm ph => by
      have k := keeps (O := O) (K := K) (raw := raw) (w := u.member a) (j := a) rfl pm (.inl ph)
      rw [← hF a ha]
      exact (forms_eq k.2.1 k.1).symm) ap tm j hj m pm wt
    fun δ hδ => hb δ ((keeps (O := O) (K := K) (raw := raw) (w := u.member j) (j := j) rfl pm (.inl wt.1)).2.2.subset hδ)).1
    (finProdFinEquiv (finProdFinEquiv (i, e), d)) (Fin.is_lt _)
  have fl (x : Fin c.N → Fin 284 → Fin 11 → Fq) : Key.flat x (finProdFinEquiv (finProdFinEquiv (i, e), d) : Fin _) = x i e d := by
    unfold Key.flat
    rw [dif_pos (Fin.is_lt _)]
    simp only [Fin.eta, Equiv.symm_apply_apply]
  simp only [formsAt, fl] at this
  obtain ⟨p, q, r⟩ := fixes c u.valid Ch hC _ this
  refine ⟨p, q, fun s => (r s s.2).trans ?_⟩
  show _ = Polynomial.eval (-((0 : ℕ) : Fq)) _
  rw [Nat.cast_zero, neg_zero]
end Refine.GyreHelpedBatch.KeyJoin
