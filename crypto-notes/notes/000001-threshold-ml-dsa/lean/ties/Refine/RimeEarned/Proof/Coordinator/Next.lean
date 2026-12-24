import Refine.RimeEarned.Proof.Coordinator.Base
/-! # The relation after a late step -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

/-- The relation after a step from Ready on, which leaves the file, the signers, the commitments, the sums and the seeds sd. -/
theorem next (hu : IsDesk φ s F u t) (h3 : 3 ≤ t.stage.rank) {b st i n e E vw V high H w f ctx X msg M j J k A la La wa Wa gi Gi}
    (hs : stage b = st ∧ 3 ≤ st.rank) (hr : i.val = n ∧ n ≤ st.rank + 1 + A) (hk : k.val = A ∧ A ≤ 4)
    (he : e.val.map (bytes ·.val) = E ∧ E.length = s.ρ.T) (hv : bytes vw.val = V) (hh : Same high H ∧ (5 ≤ st.rank → H.length = 48 * s.ρ.T))
    (hw : Plays φ s.ρ w.val f) (hc : Same ctx X ∧ X.length < 256) (hm : Same msg M ∧ M.length < 2 ^ 31) (hj : j.val = J ∧ J < s.ρ.K)
    (hl : owned la.val = La ∧ wa.val.map (bytes ·.val) = Wa ∧ owned gi.val = Gi ∧
      (st.Asking → La.length = s.ρ.T ∧ Wa.length = s.ρ.T ∧ Gi.length = s.ρ.T)) :
    IsDesk φ s F
      { u with stage := b, rounds := i, echoes := e, vw := vw, high_seeds := high, attempts := w, ctx := ctx, msg := msg, asked := j, asks := k,
               last := la, waits := wa, given := gi }
      { t with stage := st, rounds := n, echoes := E, vw := V, high := H, attempts := f, ctx := X, msg := M, asked := J, asks := A,
               last := La, waits := Wa, given := Gi } :=
  ⟨hu.fd, hs.1, hu.set, hu.signers, hu.seed, hr, hk, he, ⟨hu.commits.1, fun _ => hu.commits.2 (by omega)⟩,
    ⟨hu.list.1, by rw [hu.listed (by omega), if_pos (by have := hs.2; show 1 ≤ st.rank; omega)]⟩, hv,
    ⟨hu.sums.1, fun _ => hu.sums.2 (by omega)⟩, ⟨hu.low.1, fun _ => hu.low.2 (by omega)⟩, hh,
    fun z => absurd z (by have := hs.2; show ¬ st.rank < 2; omega), fun _ => hw, hc, hm, hj, hl,
    by rintro rfl; exact absurd hs.2 (by decide)⟩
theorem rank_ge {a : Stage} (h : t.stage = a) {n : ℕ} (hn : n ≤ a.rank) : n ≤ t.stage.rank := h ▸ hn
/-- The last requests and replies at a stage at which no request of Respond is open. -/
theorem idle (hu : IsDesk φ s F u t) {st : Stage} (h : ¬ st.Asking) : owned u.last.val = t.last ∧ u.waits.val.map (bytes ·.val) = t.waits ∧
    owned u.given.val = t.given ∧ (st.Asking → t.last.length = s.ρ.T ∧ t.waits.length = s.ρ.T ∧ t.given.length = s.ρ.T) :=
  ⟨hu.last.1, hu.last.2.1, hu.last.2.2.1, fun z => absurd z h⟩
theorem tag_le (ρ : Row) : ρ.tagLen ≤ 32 := by unfold Row.tagLen; split <;> omega
end Refine.RimeEarned.Co
