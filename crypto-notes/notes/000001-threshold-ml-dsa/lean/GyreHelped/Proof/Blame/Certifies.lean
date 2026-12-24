import GyreHelped.Statement.Blame
import LowerBounds.Exact.Proof.Law
/-! # Public blame: a lie that a test catches leaves a certificate

A checker whose test fails publishes the statement that it tested. The statement is signed by a corrupt party, so its
signature is valid, and the judge evaluates the test that failed. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)

variable {N r : ℕ}

/-- A step that ends in one result shows that result. -/
theorem certifies_of_pure {f : Final N r} {x : Ask N r} {o : x.Reply} {b : ℕ} {v p : Party N} {s : Stmt N r}
    {st : State N r}
    (h : parties (Q := Empty) (R := fun _ => Unit) (R₀ := fun _ : Empty => Unit) (fun y => call y) f.Γ
      (trueEngine f.Γ.a.2 f.share) (.inr x) (f.st, f.X) = pure (o, st, f.X))
    (hs : ∃ B, st[b]? = some B ∧ B.cert v = some s ∧ judge f.Γ st s = some p) : f.Certifies x o b v s p := by
  intro y hy
  rw [h, LowerBounds.Exact.law_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨rfl, hs⟩

theorem find_parts {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} (h : find st b a = some (B, t)) :
    st[b]? = some B ∧ B.attempts[a]? = some t := by
  obtain ⟨B', hB, h'⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t', ht, e⟩ := Option.map_eq_some_iff.1 h'
  cases e
  exact ⟨hB, ht⟩

/-- Publishing a statement keeps the attempts of the batch. -/
theorem find_cert {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} (h : find st b a = some (B, t))
    (cert : Party N → Option (Stmt N r)) :
    (st.set b { B with cert := cert })[b]? = some { B with cert := cert } ∧
      find (st.set b { B with cert := cert }) b a = some ({ B with cert := cert }, t) := by
  obtain ⟨hb, ha⟩ := find_parts h
  have e : (st.set b { B with cert := cert })[b]? = some { B with cert := cert } :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1
  exact ⟨e, by unfold find; rw [e]; simp [ha]⟩

/-- A sum of a corrupt coordinator whose tag fails names the coordinator, once its checker has published it. -/
theorem judge_sum {Γ : Setting N} {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hf : find st b a = some (B, t)) (hh : B.honest = false) {i : Fin N} (hi : i ∈ B.S) {row : Row} {c : Fin 256 → ℤ}
    {M : Vec 6 Fq} {tag : Tag r} (hs : tag ≠ sumTag B t i row c M) :
    ∃ B', (drop st b B i (.sum b a row c i M tag)).2[b]? = some B' ∧ B'.cert (some i) = some (.sum b a row c i M tag) ∧
      judge Γ (drop st b B i (.sum b a row c i M tag)).2 (.sum b a row c i M tag) = some none := by
  obtain ⟨e, hf'⟩ := find_cert hf (update B.cert (some i) (some (.sum b a row c i M tag)))
  refine ⟨_, e, update_self .., ?_⟩
  refine if_pos ⟨fun B' t' h h' => ?_, _, t, hf', hi, hs⟩
  have h2 := hf'.symm.trans h
  cases h2
  exact absurd (hh.symm.trans h') (by decide)

theorem sumTag_off {B : Batch N r} {t : Attempt N r} {i : Fin N} {row : Row} (h : row ≠ .nonce) (c : Fin 256 → ℤ)
    (M : Vec 6 Fq) : sumTag B t i row c M = sumTag B t i row 0 M := by
  unfold sumTag rowChal; rw [if_neg h, if_neg h]

/-- **A false sum that a test catches leaves a certificate.** -/
theorem falseSumCertifies : FalseSumCertifies := by
  intro N r f b a B t hf hh i hi hu hc fails seed told
  have hS : i ∈ B.S := (mem_sdiff.1 hi).1
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hu
  have told0 : ∀ row s, row ≠ .nonce → told row s = .sum b a row 0 i s.1 s.2 := fun row s h => by
    simp only [told, rowChal, if_neg h]
  have toldN : ∀ s, told .nonce s = .sum b a .nonce (t.chalOf f.Γ i) i s.1 s.2 := fun s => by
    simp only [told, rowChal, if_true]
  refine ⟨fun s ht hs => ?_, fun s s' hE ht => ⟨fun h₂ => ?_, fun h₂ h₃ => ?_⟩, fun s hm hv ht hs => ?_⟩
  · have hs' : s.2 ≠ sumTag B t i .digits 0 s.1 := sumTag_off (row := .digits) (by decide) _ s.1 ▸ hs
    rw [told0 .digits s (by decide)]
    refine certifies_of_pure ?_ (judge_sum hf hh hS hs')
    simp [parties, hf, hβ, received, hh, hc, ht, hs', drop, seed]
  · obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hE
    have h₂' : s.2 ≠ sumTag B t i .nonce (t.chalOf f.Γ i) s.1 := h₂
    rw [toldN]
    refine certifies_of_pure ?_ (judge_sum hf hh hS h₂')
    simp [parties, hf, hβ, hE, received, hh, hc, ht, h₂', drop, seed]
  · obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hE
    have h₂' : s.2 = sumTag B t i .nonce (t.chalOf f.Γ i) s.1 := not_not.1 h₂
    have h₃' : s'.2 ≠ sumTag B t i .rounding (t.chalOf f.Γ i) s'.1 := h₃
    have h₃'' : s'.2 ≠ sumTag B t i .rounding 0 s'.1 := sumTag_off (row := .rounding) (by decide) _ s'.1 ▸ h₃'
    rw [told0 .rounding s' (by decide)]
    refine certifies_of_pure ?_ (judge_sum hf hh hS h₃'')
    simp [parties, hf, hβ, hE, received, hh, hc, ht, h₃', ← h₂', drop, seed]
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hv
    have hs' : s.2 ≠ sumTag B t i .mask 0 s.1 := sumTag_off (row := .mask) (by decide) _ s.1 ▸ hs
    rw [told0 .mask s (by decide)]
    refine certifies_of_pure ?_ (judge_sum hf hh hS hs')
    simp [parties, hf, hβ, hm, hv, received, hh, hc, ht, hs', drop, seed]

/-- **A false message that a test catches leaves a certificate.** -/
theorem falseShareCertifies : FalseShareCertifies := by
  intro N r f b a B t hf hh hc j hj row m hd hg hm
  obtain ⟨hS, hC⟩ := mem_inter.1 hj
  have hm' : m.2.2 ≠ shareTag B t j row (rowChal row (t.chal0 f.Γ B.S)) m.1 m.2.1 := by
    have e : rowChal row (rowChal row (t.chal0 f.Γ B.S)) = rowChal row (t.chal0 f.Γ B.S) := by
      unfold rowChal; split <;> rfl
    unfold shareTag at hm ⊢
    rw [e]; exact hm
  obtain ⟨e, hf'⟩ := find_cert hf (update B.cert none (some (.share b a row (rowChal row (t.chal0 f.Γ B.S)) j m)))
  refine certifies_of_pure ?_ ⟨_, e, by simp, ?_⟩
  · simp [parties, hf, hC, hS, hh, hc, hd, hg, hm']
  · exact if_pos ⟨Or.inl hC, _, t, hf', hS, hm'⟩

end GyreHelped.Blame
