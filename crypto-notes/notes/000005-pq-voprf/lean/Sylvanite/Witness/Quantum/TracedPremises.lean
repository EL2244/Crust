import Sylvanite.Witness.Quantum.OmuAll
import Sylvanite.Proof.Leak.Code.Top
/-! The contexts and dictionaries over which the claims with traces range exist, and the first quantum bound on forgery with
traces is below 1. -/
open ENNReal
namespace Sylvanite.Witness.QOmu
open Final Final.Model Final.Scheme Bridge Suites Quantum Cost Claim Impl.Code
set_option maxRecDepth 8000

theorem loads (s : SuiteId) : ∃ cx, s.row.Loads cx := let ⟨cx, e, _⟩ := @SuiteId.codeShows _ (Hashing.oracle fun _ => 0) s; ⟨cx, e⟩
theorem dict : Nonempty Leak.Dict := ⟨Leak.Dict.sponge⟩

/-- On the code with traces: the claim applies, and its right side is at most 1/4, for a quantum forger that misses the winning
length with one key, `2 ^ 22` requests and `2 ^ 94` hash queries (a test counts as eight), and without upkeep, loads, direct
evaluations or honest sessions. -/
theorem traced_small (s : SuiteId) [Leak.Dict] {cx} (e : s.row.Loads cx) (M : Reg Bytes) (pk : s.row.cl.Picks)
    (κ₁ : (Seeding.carve (s.q.thin pk).β (s.q.thin pk).E).dom M ↪ ℕ) (κ₂ : M.D ↪ ℕ) (m) {A} {n : Count}
    (h : Misses (Parses s.D) s.P.nMain A) (a : AtServers A n) (hk : n.key = 1) (hu : n.upkeep = 0) (hv : n.value = 0)
    (hs : n.session = 0) (hc : n.close = 0) (hl : n.load = 0) (he : n.eval ≤ 2 ^ 22) (hh : n.hash + 8 * n.check ≤ 2 ^ 94) :
    let E := completeIn cx s.row.P s.row.lo s.row.hi (2 ^ 20) m
    let b := s.row.qtraced.qserver s.q.g (hardSum s.row.P ((s.q.thin pk).play κ₁ κ₂ (2 ^ 95) (s.row.D.forgerL n.key (Tell.srv.told E A))))
      n.key n.eval (n.told (2 ^ 20)).sharp (2 ^ 95)
    (qtracedPlay s.row.D cx M m).servers ((s.row.D.specL.addLeak E).omu A) ≤ b ∧ b ≤ 1 / 4 := by
  obtain ⟨_, t⟩ := traced s
  refine ⟨(((((t cx e).2.2.2.2 M).1 pk).1 κ₁ κ₂ m).1 A n (2 ^ 95) a (by omega) hv hs hc (by simp only [Count.told]; omega)).1, ?_⟩
  rw [hk]
  refine le_trans (le_of_eq ?_) (le₉₅ s (h := (n.told (2 ^ 20)).sharp) he (by simp only [Count.told, Count.sharp]; omega) le_rfl)
  exact congrArg (fun x => s.row.plain.qserver s.q.g x 1 n.eval (n.told (2 ^ 20)).sharp (2 ^ 95)) (zero_traced s M pk κ₁ κ₂ _ _ h)

end Sylvanite.Witness.QOmu
