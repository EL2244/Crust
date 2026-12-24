import Refine.OutsideTables.Proof.Joined.Flows.Inv
import Refine.OutsideTables.Proof.Joined.Ends
/-! # A batch and a helper run on -/
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Joined
variable [outside_tables.Ext]

theorem flows_holds : Joined.Flows := Flows.flows
theorem runsOn_holds : Joined.RunsOn := by
  intro aes A rich dense
  have W := A.1.words
  have idle {H : helper.Helper} (h : FitHelper H) (e : H.work = none) : Running aes H := ⟨h, fun B m => by rw [e] at m; cases m⟩
  refine ⟨fun sh k x hs hk hx => spec_mono (helperStarts_holds W sh k x hs hk hx) fun r h H e => ?_, fun H b h => ?_⟩
  · split at h
    · obtain ⟨H', e', f, -, -, -, -, w, -⟩ := h
      cases e.symm.trans e'
      exact idle f w
    · cases e.symm.trans h
  have f := h.1
  have off {s} (hs : s = none ∨ s = H.salt) {w u} : FitHelper { H with salt := s, work := w, used := u } :=
    ⟨f.share, f.keys, f.layer, fun x m => f.salt x (hs.elim (fun e => by rw [e] at m; cases m) fun e => e ▸ m)⟩
  obtain ⟨-, -, ab, en, sa, jo⟩ := helperJoins_holds aes A.1 H f
  have F := flows_holds aes A H.share H.keys f.share f.keys.1 f.keys.2
  refine ⟨ab ▸ .ret (idle (off (.inl rfl)) rfl), fun S => ?_, ?_, fun fresh => ?_, fun small => ?_, ?_, fun fresh => ?_⟩
  · have := en S
    split at this
    · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (((ends_holds rich).1 H.share (layerKeys H)).1 S.val)
      exact (spec_imp_exists (this y e)).imp fun _ h => h.1
    · exact ⟨_, this⟩
  · rcases e : H.work with _ | B
    · exact ⟨_, ((helperHands_holds aes A.1 H b default f).1 e).1⟩
    · obtain ⟨a, r, er, -⟩ := let ⟨_, i⟩ := Flows.reaches_inv A f.share f.keys.1 f.keys.2 (h.2 B e); i.finish A f.share f.keys.2 b
      exact ⟨_, ((helperHands_holds aes A.1 H b default f).2 B e).1.trans (finishes_holds W H.share B b a r).1⟩
  · have := sa fresh
    split at this
    · exact this ▸ .ret h
    · refine spec_mono this ?_
      rintro ⟨_, _⟩ ⟨s, -, g, -, t⟩
      split at t <;> [obtain ⟨-, rfl⟩ := t; obtain ⟨_, -, -, rfl⟩ := t] <;> exact ⟨g, h.2⟩
  · have := jo b
    split at this
    · exact this ▸ .ret h
    rename_i r o s e
    obtain ⟨-, w, fq, -, -, eo, -⟩ := Helping.joined_ok e
    obtain ⟨y, ey⟩ := F.1 s r o H.without fq
    replace this := this y ey
    rcases y with ⟨B, out⟩ | x
    · refine spec_mono (this small) ?_
      rintro ⟨_, H'⟩ ⟨-, e', -⟩
      show Running aes H'
      rw [show H' = _ from e']
      refine ⟨off (.inl rfl), ?_⟩
      rintro _ ⟨⟩
      exact .start s r o _ B out fq (Helping.ordered_fits eo) ey
    · exact this ▸ .ret (idle (off (.inl rfl)) w)
  · rcases e : H.work with _ | B
    · exact ((helperHands_holds aes A.1 H b default f).1 e).2.1 ▸ .ret h
    · obtain ⟨-, -, -, st, wet, -⟩ := F.2 B b (h.2 B e)
      obtain ⟨⟨y, B'⟩, ey⟩ := st (wet dense)
      rw [((helperHands_holds aes A.1 H b default f).2 B e).2.1 y B' ey]
      rcases y with out | x
      · refine .ret ⟨off (.inr rfl), ?_⟩
        rintro _ ⟨⟩
        exact .step B b out B' (h.2 B e) (wet dense) ey
      · exact .ret (idle (off (.inr rfl)) rfl)
  · rcases e : H.work with _ | B
    · exact ((helperHands_holds aes A.1 H b fresh f).1 e).2.2 ▸ .ret h
    · obtain ⟨y, ey, hy⟩ := spec_imp_exists (F.2 B b (h.2 B e)).2.2.2.2.2
      have := ((helperHands_holds aes A.1 H b fresh f).2 B e).2.2 y ey
      rcases y with m | x
      · obtain ⟨sent, es⟩ := Option.isSome_iff_exists.1 (((ends_holds rich).1 H.share (layerKeys H)).2 m (bytes fresh.val))
        refine spec_mono (this (hy m rfl) sent es) ?_
        rintro ⟨_, _⟩ ⟨-, rfl⟩
        exact idle (off (.inr rfl)) rfl
      · exact this ▸ .ret (idle (off (.inr rfl)) rfl)

end Refine.OutsideTables.Proof
