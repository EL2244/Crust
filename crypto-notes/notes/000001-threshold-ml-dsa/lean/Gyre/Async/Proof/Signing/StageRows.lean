import Mathlib
import Gyre.Async.Proof.Signing.From
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rows
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A}

theorem rowsF (c : Ctx K A P) : Opening.RowsF c :=
  ⟨c.always_oneProcessF, c.always_oneDecisionF, c.always_oneProofF c.always_oneProcessF c.always_joinedOkF,
    c.always_joinedOkF, c.noLuck_oneFamilyF, c.always_keysBoundF, c.always_pointsOnHeldF⟩

theorem premises (hG : c.Good) (hR : c.From Faults.none σ) (hN : c.NoLuck σ) : Opening.Premises c σ :=
  have R := rowsF c
  ⟨hG, Opening.inv_reachF R hG σ hR hN, R.oneProcess hG σ hR, R.oneDecision hG σ hR, R.oneProof hG σ hR,
    R.joinedOk hG σ hR, R.oneFamily hG σ hR hN, R.keysBound hG σ hR, R.pointsOnHeld hG σ hR⟩

variable (hG : c.Good) (hR : c.From Faults.none σ) (hN : c.NoLuck σ)
  (hS : ∀ s j sh, σ.Had (.joined s j sh) → s.hd.kind = .sign)
include hG hR hN hS

omit hN hS in
theorem heldDec_of_mem {x : Proc P A} (hx : x ∈ σ.procs) {s : Sid P A} {k : Dec} {e : Entry P A}
    (he : .held e ∈ x.mem) (hd : e.dec = some (s, k)) : x.heldDec s k = some e := by
  cases h : x.heldDec s k with
  | none =>
    have := List.findSome?_eq_none_iff.1 h _ he
    simp [hd] at this
  | some e' =>
    obtain ⟨y, hy, hf⟩ := List.exists_of_findSome?_eq_some h
    split at hf
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
      obtain ⟨k1, rfl⟩ := hf
      rw [c.always_oneDecisionF hG σ hR _ _ ⟨x, hx, hy⟩ ⟨x, hx, he⟩ (k1.trans hd.symm)]
    · cases hf

omit hN hS in
theorem frame_to_corrupt {y} (hy : y ∈ σ.net) {fr : Frame P A} (e : y.x.2 = .frame fr) (hc : c.cor y.x.1 = true) :
    c.honest fr.sid fr.dst = false ∧ (∀ i b k lf, fr.pay = .help i b k lf → c.honest fr.sid i = false) ∧
      ∀ lf ∈ fr.pay.leavesIn, (lf.h ≠ 0 ∧ c.honest fr.sid lf.h = false) ∨ c.honest fr.sid lf.i = false ∨
        c.honest fr.sid lf.l = false := by
  have h := Dealing.inv_reachF hG hR
  have hO := Top.oneDecision c hG
  obtain ⟨h1, h2⟩ := h.net y hy fr e
  have hd : c.honest fr.sid fr.dst = false := by simp [Ctx.honest, h1, hc]
  rcases h2 with h2 | ⟨x, hx, sh, -, hm⟩
  · exact ⟨hd, by simp [h2], by simp [h2, Pay.leavesIn]⟩
  have k : Dealing.MadeOk c x fr.sid fr.dst fr.pay := h.facts x hx _ hm
  refine ⟨hd, fun i b k' lf e => ?_, fun lf hlf => ?_⟩
  · rw [e] at k
    exact k.1 hO
  · cases hp : fr.pay <;> rw [hp] at k hlf <;> simp only [Pay.leavesIn, List.mem_singleton, List.not_mem_nil] at hlf
    · refine Or.inl ⟨fun e0 => ?_, (k lf hlf).2 ▸ hd⟩
      rw [← (k lf hlf).2, e0] at h1
      simp [Sid.party, Committee.party] at h1
    · subst hlf
      exact Or.inr (Or.inr (k.2 ▸ hd))
    · exact Or.inr (Or.inl ((k.2 lf hlf).2 ▸ k.1 hO))
    · obtain ⟨k1, j, sh', sts, H, key, item, -, -, -, -, -, e⟩ := k
      subst hlf
      exact Or.inr (Or.inl (by rw [e]; exact k1 hO))

end Gyre.Async.Rows
