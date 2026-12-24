import Refine.MoulinMajorityFull.Proof.KeyRunEarly
open Common _root_.Rust MoulinMajority
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Classical Shared.Games
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem generate_on_meets (hok : G.Ok) (hw : System.Platform.numBits = 64) (laws : ring.HeldLaws X) (home : Bytes → Option ℕ) {ρ : ℕ} {j : Party G} {parts : List Bytes} {d : Duty G}
    (x : link.Link) (task : moulin_majority_full.task.Task) (roster : key_share.Committee)
    (hx : LinkIs x (Here.begin j (.keygen ρ) parts) .early) (hb : link.line.Line.bare x.line = false)
    (ha : AskedIs X.toTables home (asked task) (Task.keygen (G := G) ρ)) (hparts : parts = (asked task).parts)
    (hr : bytes roster.val = d.committee) (hfits : CommitteeFits d.committee) (hlaid : Laid G ρ d.committee)
    (hhome : home (X.hashed "cohort" [d.committee]) = some ρ)
    (hkey : ∀ i, d.hostKey i = hostAt d.committee (G.point i - 1)) (hpoint : d.point = G.point j) (horigin : d.origin = [])
    (hkeys : d.keys = fun _ => []) (hkem : ∀ y, X.valid y = decide (X.K.key y))
    (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y) (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
    (hout : x.line.out = none) (hhostl : x.line.host.isSome) (hshort : ShortLine x.line) (hled : x.passed.bv = 0)
    (hrk : x.run_keys.val = []) (hseats : task.parties.val.length < 2 ^ 20) (hj : j ∈ (Task.keygen ρ : MoulinMajority.Task G).parties)
    (htok : (Task.keygen ρ : MoulinMajority.Task G).Ok) (hnp : NewPoints (Task.keygen ρ : MoulinMajority.Task G)) (hsm : Small (Task.keygen ρ : MoulinMajority.Task G))
    (hlf : LinkFits (Task.keygen ρ : MoulinMajority.Task G))
    (hpt : ∀ i ∈ allParties (Task.keygen ρ : MoulinMajority.Task G), 1 ≤ G.point i ∧ G.point i ≤ committeeSize d.committee)
    (hnamed : bytes task.committee.val = X.hashed "cohort" [d.committee]) (hgap : Gapless G) :
    Meets X.toTables (fun y : link.Link => y.line) endKind (moulin_majority_full.key.generate_on x task roster)
      ((keyRun X.K d).run (Here.begin j (.keygen ρ) parts)) x.line
      (fun r _ v => ∃ b, r = .Ok b ∧ v.1 = .done (bytes b.val)) := by
  rw [keyRun_split, StateT.run_bind]
  unfold moulin_majority_full.key.generate_on
  refine meets_bind_pair (keyed_early_meets hok hw laws home x task roster hx hb ha hparts hr hfits hlaid hhome hkey hpoint
    horigin hkeys hkem hct henc hout hhostl hshort hled hrk hseats hj htok hnp hsm hlf hpt hnamed hgap) ?_ ?_
  · rintro t x' ⟨lv, H'⟩ h
    rcases lv with keep | m
    · obtain ⟨made, wide, rfl, hL, hsf⟩ := h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      exact keyed_late_meets hok hw d keep made wide hL roster hsf
    · exact absurd h id
  · intro t L1 h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, ?_, ?_⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · cases e with
      | Failed x => cases x <;> exact hk
      | _ => exact hk

end Refine.MoulinMajorityFull
