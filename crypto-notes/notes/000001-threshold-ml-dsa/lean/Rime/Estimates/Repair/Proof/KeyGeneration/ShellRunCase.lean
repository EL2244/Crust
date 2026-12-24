import Rime.Estimates.Repair.Proof.KeyGeneration.ShellCorr
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunGo
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
def after {G : Setting} {T : Signer G} (S : Kept T) (m : ℕ) (i : Party G) (x : Repair.Run G × Reply G × Message G × Dig) (next : Option (Repair.Run G))
    (sg : List (Party G × Signed)) (l : Seen (Below T)) : Kept T :=
  (({ S.1.1 with runs := S.1.1.runs.set m (i, next) },
    { S.1.2 with signed := sg ++ S.1.2.signed, past := S.1.2.past.modify m fun q => { q with steps := q.steps ++ [x] } }), l)
def Case (k : ∀ {G}, Repair.Run G → Prop) : Prop :=
  ∀ G (T : Signer G) C' ld w g r (S : Kept T) (u : Up T) (b : Box' T) p R i a e msg next gid sg l (F : Kept T) ms D,
  Fit T C' ld w → r < G.W.qG → Inv g S → Corr g C' ld r S (u, b) → u.run = some R → Honest i → S.1.1.description = some p →
  S.1.1.runs[R.ms i]? = some (i, some a) → k a → spot S.1 (Hop.eval g ((brought S.1.1 (.step (R.ms i) e)).run.via base)) = none →
  Hop.eval (reads g i) (a.step p 0 i e).run = some (msg, next) → let S' := after S (R.ms i) i (a, e, msg, gid) next sg l
  Inv g S' → Ext S S' → Ext S' F → Inv g F → Fine r F → Cert r F.1 ms D.gid → Whole F.1 ms D → (∀ j, Honest j → ms j = R.ms j) →
  let a' := blank (fun j => ¬ Honest j) (fun j => R.rest j i) a
  (∀ y ∈ (fixed g ((onRun C' ld p i (R.ms i) R a' e).run.serve (answer C' ld 0) b)).support, y.2.won) ∨
  ∃ next' R' b', wr g C' ld (onRun C' ld p i (R.ms i) R a' e) b = some ((msg, next', R'), b') ∧
    Corr g C' ld r S' ({ u with insts := u.insts.set (R.ms i) (i, next'), run := some R' }, b')
end Rime.Estimates.Repair.Still.Keygen.Shell.On
