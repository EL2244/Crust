import Refine.PingoHelped.Statement.Draws
import Refine.PingoHelped.Proof.Low.Joins
/-! # The code's own calls meet the premises of the steps -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open _root_.Pingo
open Refine.Pingo.Ow Jn

theorem ownRest : OwnRest := by
  intro _ _ hp hm hw key r k hr hk
  obtain ⟨hs, ha⟩ := own_table hw hr hk.1 hk.2
  refine ⟨twistOf, fun w => decide (vecOf w).Void, fun w => (vecOf w).matrix, steerOf (.spec r.active r.dev2) k,
    fun w => (⟨w.shift.val, w.shift.bv.isLt⟩, keptOf w), fun O live he =>
    ⟨⟨he.start, he.verdict, he.step⟩, own_twist hw hp hm, fun mu cells h1 h2 => ?_⟩, fun tr b k p w hw' => ?_, steer_model _ _, steer_fit _ _⟩
  · have := steer_code hs mu cells key.group.val.d.row.active (hr.1.active ▸ ha) h1 h2
    rwa [hr.1.active] at this
  · obtain ⟨g1, g2⟩ := own_vectors hw hp tr b k p w hw'
    exact ⟨g1, g2, congrArg Nat.cast (Nat.mod_eq_of_lt g1), rfl, decide_eq_true_iff.symm⟩

theorem joined_draws : Joined := fun hp hw _ _ _ _ _ _ _ hr ha ht hk =>
  ⟨⟨⟨ha.start, ha.verdict, ha.step⟩, ha.twist, ha.steer⟩, own_fix hw, own_latent hw ht, fun d f i n t l g hd hn hg h =>
    own_nonce hw ht hr hp (hk n t hn).1 (hk n t hn).2 d f i l g hd hg h⟩

theorem IsKey.parts {Γ : Family} {key : key.Key} {K : Signer Γ} (h : IsKey key K) : IsParts (partsOf key) K.toSigner K.turns := by
  refine ⟨⟨_, h.group.row.1, ?_⟩, by simpa [partsOf] using h.set.2.2.1, h.set.2.2.2, h.seeds, by simpa [partsOf] using h.pairs.1⟩
  have := h.group.engine
  unfold Signer.turns
  split_ifs at this ⊢
  exacts [.inr ⟨rfl, this⟩, .inl ⟨rfl, this⟩]

theorem own_calls (he : OwnEngine) : OwnCalls := by
  intro _ _ hp hm hq hw Γ key K k A S hk hs hd
  obtain ⟨start, step, verdict, live, h1, -⟩ := he hw Γ _ _ _ hk.parts
  obtain ⟨twist, void, matrix, steer, toW, h2, h3, -⟩ := ownRest hp hm hw key Γ.row k hk.group.row.1 hs
  let O : Outside := ⟨start, step, verdict, fun _ _ => none, twist, void, matrix, fun _ _ _ _ => none, fun _ _ _ _ => none, steer⟩
  exact ⟨_, live, joined_draws hq hw key Γ.row O live (fun w => Scores.vectors (toW w).2) S A hk.group.row.1 (h2 O live (h1 O))
    (fun tr b k p w m => ⟨(h3 tr b k p w m).1, (h3 tr b k p w m).2.1⟩) hd⟩

end Refine.PingoHelped
