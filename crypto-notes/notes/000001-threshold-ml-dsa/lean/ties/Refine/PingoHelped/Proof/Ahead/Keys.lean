import Refine.PingoHelped.Statement.AheadKeys
import Refine.PingoHelped.Proof.Whole
import Refine.PingoHelped.Proof.Opened
import Refine.PingoHelped.Proof.Ahead.Brief
import Refine.PingoHelped.Proof.Ahead.DeskKeeps
/-! # Helpers ahead on a key and a group that the code gives -/
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open _root_.Pingo

theorem loaded : Loaded := fun {X} _ C ho hp hm hq hw desc stored cert filed s e => by
  obtain ⟨y, k, -, -, hs, hd, h⟩ := composes C ho hp hm hq hw desc stored cert filed.1 filed.2 s e
  refine ⟨y, k, hs, fun Γ hc hr hl set active z ez => ?_⟩
  obtain ⟨eg, S, j, -, -, hk, O, T, live, -, hO⟩ := h Γ hc hr hl set active z ez
  obtain ⟨a, b, l, h1, h2⟩ := @briefly { toPingo := X.toExt } hw Γ z _ _ live hk hO
  exact ⟨eg ▸ hd, _, hk, rfl, _, l, h1, h2⟩

theorem desks : Desks := by
  intro _ C hC hw desc record cert kid g e
  have h := (Kg.loads C hC hw desc record cert).1 kid
  rw [e] at h
  obtain ⟨⟨⟨x, y⟩, t⟩, -, rc, -⟩ := Wh.gave h
  refine ⟨x, y, rc, fun ho Γ τ π counts B set signers s co out hπ hr op en => ?_⟩
  obtain ⟨ro, -, -, pk⟩ := glues hw _ _ _ rc ho
  obtain ⟨steer, ps⟩ := ownPicks hw g.val _ _ ro (pk 0) rc.steering
  obtain ⟨-, vf, ex, fin⟩ := rc.verifying hw ho
  obtain ⟨r, er, hp⟩ := spec_imp_exists (placing hw g.val x set signers rc.plan.1 rc.plan.2)
  have big : 0 < Γ.row.T ∧ Γ.row.T ≤ Γ.row.N := hr ▸ (by decide : ∀ r ∈ PingoHelped.rows, 0 < r.T ∧ r.T ≤ r.N) _ ro.2
  let mk (S : Place Γ ↪ Party Γ) : Signer Γ := ⟨⟨S, ⟨0, big.1⟩, bytes g.val.kid.val, bytes g.val.public.tr.val, fun _ => [], fun _ => [], fun _ => none,
    0, 0⟩, x.named, decide (x.forms = 0), decide x.IsOpen, x.approvers, fun _ => []⟩
  have grp (S) : IsGroup g.val (mk S) := rc.isGroup ho hr hπ _ ⟨rfl, by simp [mk], by simp [mk], rfl, rfl, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, ∀ o, r = .Ok o → nats o.val = List.ofFn (mk S).party ∧ nats set.val = (mk S).signers ∧ nats signers.val = (mk S).active := by
    split at hp <;> rename_i c
    · obtain ⟨S, eS, hS⟩ := placed_map rc.plan.2 hr c
      obtain ⟨s1, s2⟩ := hS (mk S) rfl rfl
      exact ⟨S, fun o eo => by subst eo; exact ⟨hp.trans eS.symm, s1.symm, s2.symm⟩⟩
    · exact ⟨Fin.castLEEmb big.2, fun o eo => by subst eo; exact hp.elim⟩
  have run := op Γ ⟨mk S, τ, π, counts, _⟩ g set signers s r (grp S) rfl er hS
  dsimp only at run
  rw [en, spec_ok] at run
  exact ⟨mk S, _, steer, run.2.2.2.1, run.2.2.1, ps, vf, ex, fin⟩

end Refine.PingoHelped.Ahead
