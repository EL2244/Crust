import Sylvanite.Proof.Impl.Tokens.WholeHide
/-! The claim `Ungated` from `Unlinkable`. -/
open ENNReal
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Whole Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {S : Scheme Q R Leak} {k : Kind} {c : ℕ}

theorem ungated (hM : M.Pointwise fun _ => True) (h : Laws S c) {good w ε δ}
    (u : Unlinkable (S.play good M) S k w ε δ) : Ungated (freePlay S M) S k w ε δ := by
  refine ⟨?_, fun mac hm _ _ _ own l _ _ _ _ a b hT => ungated_hide mac own hM h u hm l a b hT⟩
  intro mac hm ι _ _ own l A n m t T hδ h₁ h₂ h₃ r B core tags hT
  have s : Calls A Un.wStep m := h₂.mono_weight fun q => by cases q <;> rfl
  have g b : adv (game S mac own l k b A) (S.withClients r (realTokens k r b (armed mac own l A))) ≤
      ∑ j, macAdv mac (forger S mac own l k b j A) := by
    have e : ∀ lim, S.withClients lim (realTokens k lim b (armed mac own l A)) =
        M.run (Prod.fst <$> Gate.game S k lim b (armed mac own l A)) := fun lim => by
      simp only [realTokens, Scheme.withClients, Gate.game, serve_map, Functor.map_map]
    rw [e, armed, Gt.noLimit S l false k r b _ hδ le_rfl, ← armed, ← e]
    exact (adv_le_of_close (free_close hM h b _)).trans (Wh.gated_le S mac own k b l A)
  have a₁ : Model.Hashes B (n + m) := by simpa using Wh.armed_hashes own l hm h₁ s
  have a₂ := Wh.armed_calls (mac := mac) own l (fun _ _ _ _ => rfl) h₂
  have a₃ := Wh.armed_calls (mac := mac) own l (fun _ _ _ _ => rfl) h₃
  have p := u.pair r B (n + m) m t T a₁ a₂ a₃ hT
  refine ⟨fun b hb => (Vault.adv_trans (game S mac own l k b A) _ (S.withClients r (idealTokens S k r B))).trans
    ((add_le_add (g b) (u.ideal r b B (n + m) m t T a₁ a₂ a₃ hb hT)).trans_eq (add_comm ..)), ?_⟩
  refine (Vault.adv_trans (game S mac own l k false A) _ (game S mac own l k true A)).trans
    ((add_le_add (g false) ((Vault.adv_trans _ _ _).trans
      (add_le_add p ((adv_comm ..).trans_le (g true))))).trans_eq ?_)
  simp only [core, tags]; ring

end Sylvanite.Impl.Tok
