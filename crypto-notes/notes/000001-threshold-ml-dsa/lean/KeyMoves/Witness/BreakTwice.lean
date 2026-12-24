import KeyMoves.Witness.BreakTruth

/-! # A control for the list of preparers

This is one course on one table, beside one named preparer. It refutes no chance. -/
namespace KeyMoves.Witness
open Finset Function Common

/-- The steps of the model, but sendTerm takes a preparer that is named twice. -/
def twice (k : ℕ → F × F) (x : Act T₀) (st : State T₀) : Step T₀ := match x with
  | .sendTerm p o => do
    let (K, j, G) ← st.member D₁ p; let (s, _, y) ← st.admitted D₁ p o.su; let x := st.place p; let R := D₁.at p
    let (nc, source, su) ← some? x.salt; let row ← some? (x.rows.lookup o.source); let P := o.preparers
    guard (o.gen = D₁.H (.genesis G) ∧ o.K = K ∧ (o.source, o.su) = (source, su) ∧ (∀ l ∈ P, l ∈ s.L) ∧ 2 * y.degree + 1 ≤ P.length ∧
      o.salts.length = P.length ∧ (j, nc) ∈ P.zip o.salts)
    let name := D₁.H (.order o); let wire := row.point - (← s.drawn D₁ R su y j (.mask name) (·.1.1))
    pure ([ofVec (R.weight P.toFinset j 0 • wire + (← s.padding D₁ su P j (.pad name) (·.1.1)))],
      st.put p { x with salt := none, loads := update x.loads name (some { order := o, wire }) })
  | x => steps₁ k x st
/-- Line 4 is named twice. All values come from replies and from looks under the known pair key. Only symbols and counts are read from the state. -/
def twiceOrder {α : Type} (send : Act T₀ → Script T₀ α) : Script T₀ (Order T₀ × Key T₀ × α) := do
  let (z, G) ← born
  let su := z.su D₁
  let n := ((← look).place 1).count; let _ ← pass (.drawSalt 1 G.kid su)
  let o : Order T₀ := ⟨name (.genesis G), K₀, G.kid, su, [1, 4, 4], [(1, n), (4, 0), (4, 1)]⟩
  let key := ((((← look).place 1).setups su).map (·.pair 4)).getD (.own 0)
  pure (o, key, ← send (.sendTerm 1 o))
/-- The cheater takes both pads off, picks a reply and a sum for Verdict, and signs beside the honest preparer. -/
def cheat : Script T₀ ℕ := do
  let (o, key, out) ← twiceOrder pass
  let nm := name (.order o)
  let pad := vec (← pass (.look key (.link o.su 1 4 (.pad nm))))
  let e : F × F := (3 * small 4 : F) • (vec out - pad - pad)
  let _ ← pass (.sendVerdict 1 nm e)
  let g := name (.chain nm e)
  let v := check (← pass (.look key (.link o.su 1 4 (.verdict g 1))))
  let _ ← pass (.testVerdict 1 nm (- (v + v)))
  each [1, 2, 3] fun p => .holdPadded p o e {1, 4}
  pure (name (.padded g))
/-- **A preparer stands once.** Else one honest preparer passes Verdict on a false reply, and three honest places hold a false shift. -/
theorem twice_false : ∃ r ∈ cheat.ends twice table, ∀ p ∈ [1, 2, 3], val table (falseShift D₁ r.2.2 r.2.1 p r.1) = some () := by decide +kernel
/-- The step of the model refuses this request. -/
theorem twice_refused : ((twiceOrder refuse).ends steps₁ table).isSome := by decide +kernel

end KeyMoves.Witness
