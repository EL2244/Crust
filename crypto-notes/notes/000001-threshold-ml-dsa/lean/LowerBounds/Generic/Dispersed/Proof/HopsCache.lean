import LowerBounds.Generic.Dispersed.Proof.HopsBook
/-! # The book agrees with the circuit under the real functions -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal
namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F)

/-- The layer below the run, from the keys. -/
def realLow (k : S.Γ.PK × S.Γ.SK) (key eta : Key F) : (x : ω.Low) → Game x.Ans
  | .sign msg => pure (ω.sigAt (k.2, key) (S.rep k.1 msg))
  | .cell (.wrap mu) => pure (ω.master key (.wrap mu))
  | .cell (.token i x) => pure (ω.token (ω.master key (.key eta i)) x)
  | .cell (.helper ..) | .block _ => pure 0

omit [Fintype F] in
theorem wrapKey_names {B : Finset (Fin ω.N)} (h : ω.Names B) (w : Key F) (tk : Finset (Fin ω.N) → Fin ω.N → Key F) :
    ω.wrapKey w (tk B) = ω.wrapKey w (tk ∅) := by
  unfold wrapKey
  split_ifs with hn
  · rfl
  · rw [show B = ∅ by simpa [Names, hn] using h]

omit [Fintype F] in
theorem opened_eq (A : ω.Opener) (k : S.Γ.PK × S.Γ.SK) (key eta : Key F) :
    mean (lawWith nil (ω.opened A k key eta) ()) (fun r => ind r.1) =
      mean (lawWith nil ((ω.judged A k.1 eta fun i => ω.master key (.key eta i)).via (ω.realLow k key eta)) ())
        fun r => ind r.1 := by
  rw [opened, judged, via_bind, mean_lawWith_seq, mean_lawWith_seq, played, via_serve, mean_lawWith_serve, mean_lawWith_serve]
  refine Match.run (Rel := fun (u₁ : List ω.Ask × Unit) (u₂ : ω.Book × Unit) => u₁.1 = u₂.1.given ∧
    ∀ mu e, u₂.1.kept mu = some e → e.sig = ω.sigAt (k.2, key) mu ∧ e.wrapped = (ω.circuit (k.2, key) eta mu ∅).1)
    ?_ _ ⟨rfl, fun _ _ h => by simp at h⟩ _ _ ?_
  · rintro x ⟨_, ⟨⟩⟩ ⟨bk, ⟨⟩⟩ ⟨rfl, hb⟩ ψ₁ ψ₂ hψ
    rw [under, under, mean_map, mean_map]
    rcases x with ⟨msg, B⟩ | x
    · by_cases h : ω.formed msg ∧ ω.Names B
      · have e := ω.wrapKey_names h.2 (ω.master key (.wrap (S.rep k.1 msg)))
          fun B i => ω.token (ω.master key (.key eta i)) (S.rep k.1 msg, B)
        rw [replies_out _ _ _ _ _ _ h]
        simp only [cells, via_bind, via_each, via_call, via_pure, lift, realLow, each_pure, pure_bind, if_pos h,
          mean_lawWith_pure]
        rcases hk : bk.kept (S.rep k.1 msg) with _ | c
        · simp only [Option.elim, via_bind, via_call, via_pure, realLow, pure_bind, mean_lawWith_pure]
          refine hψ _ _ _ ⟨rfl, fun mu c hc => ?_⟩
          by_cases hm : mu = S.rep k.1 msg
          · subst hm
            simp only [Book.enter, update_self, Option.some.injEq] at hc
            subst hc
            exact ⟨rfl, by simp only [circuit, e]⟩
          · exact hb mu c (by simpa only [Book.enter, update_of_ne hm] using hc)
        · simp only [Option.elim, via_pure, mean_lawWith_pure, (hb _ c hk).2]
          have : (ω.circuit (k.2, key) eta (S.rep k.1 msg) ∅).1 = (ω.circuit (k.2, key) eta (S.rep k.1 msg) B).1 := by
            simp only [circuit, e]
          rw [this]
          exact hψ _ _ _ ⟨rfl, hb⟩
      · simp only [replies, if_neg h, via_pure, mean_lawWith_pure]
        exact hψ _ _ _ ⟨rfl, hb⟩
    · by_cases h : ω.Gives A.corrupt x
      · simp only [replies, approve, if_pos h, via_bind, via_call, via_pure, realLow, pure_bind, mean_lawWith_pure]
        exact hψ _ _ _ ⟨rfl, hb⟩
      · simp only [replies, approve, if_neg h, via_pure, mean_lawWith_pure]
        exact hψ _ _ _ ⟨rfl, hb⟩
  · rintro out ⟨_, ⟨⟩⟩ ⟨bk, ⟨⟩⟩ ⟨rfl, hb⟩
    simp only [via_bind, via_via]
    rcases hk : bk.kept (S.rep k.1 out.1) with _ | c
    · simp only [Option.elim, via_call, realLow, pure_bind, lawWith_empty, lawWith_nil]
    · simp only [Option.elim, via_pure, pure_bind, lawWith_empty, lawWith_nil, (hb _ c hk).1]

end Wrap
end LowerBounds.Generic.Dispersed
