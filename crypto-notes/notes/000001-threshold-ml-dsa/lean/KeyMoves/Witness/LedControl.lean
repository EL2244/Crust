import KeyMoves.Witness.LedRows

/-! # Faults and links in a resharing, and the coordinator of a bare load

* `rows_restart`: a good old place restarts during the run. It is silent, and it is not identified.
* `good_named`: if an honest invited line has no link to the coordinator, a good role is identified. So `NobodyFramed` needs its premise.
* `load_passes`: beside a false point the bare load gives the three good places one working key with a true shift.

Each is one course on one table. -/
namespace KeyMoves.Witness
open Finset Function Common

namespace Unlinked
variable (st : State T₀) (kid : ℕ)
def v : Invite T₀ := .rows K₀ K₀.all kid K₁ {1, 2, 3} 0
def task : Task T₀ := .rows K₀.all {1, 2, 3} 1 false
/-- What an honest run sends, formed from the state before the run. The named line 4 takes strings of its own. -/
def nonce (i : Role) : Nonce := let p := (v kid).owner i; (p, if D₁.named p then 0 else (st.place p).count)
def leaf (i l : Role) : Leaf T₀ := let p := (v kid).owner i
  let ct : Ct T₀ := if D₁.named p then ⟨(v kid).owner l, .own 0⟩ else (st.place p).toward p ((v kid).side l.new) l.index
  let h := halves D₁ ct.secret (v kid) (nonce st kid i) i l ct; ⟨i, l, ct.target, ct, h.1, h.2⟩
def talked : Talk T₀ := ⟨[], (v kid).invited, (v kid).invited.map fun i => (i, nonce st kid i), leaf st kid, fun i => (nonce st kid i).2⟩
def seed (i : ℕ) : Key T₀ := if i = 4 then .own 4 else .seed i (st.place i).count
def clear (i : ℕ) (l : Role) : List (Cell T₀) × F := (val table (dealt D₁ rings (seed st i) 1 1 l)).getD ([], 0)
def deals (i : ℕ) (l : Role) : List (Cell T₀) × F := let x := clear st i l
  let p := (val table (((talked st kid).replay D₁ (v kid) task (old i)).pads D₁ l (old i) l x.1.length)).getD ([], 0)
  (List.zipWith (· + ·) x.1 p.1, x.2 + p.2)
def coin (l : ℕ) : F := rings.joinCoin 3 (rings.outputs K₀.all 3 fun i => (clear st i (old l)).2)
def checks (l : Role) : List F := (List.range (if l.new then 2 else 1)).map fun h =>
  rings.Comb ((rings.fit [1, 2] (coin st)).headD 0) (rings.joinCell 3 (rings.outputs K₀.all 3 fun i => (clear st i l).1.getD h 0))
/-- The adversary makes the honest place 3 take all steps up to the echo of round 6, and then restart. -/
def drive (x : ℕ) : List (Act T₀) := let n := (st.place 3).count; let y := talked st kid
  [[.invite 3 (v kid) false], [], [.hear 3 n y.list (y.leaf · (old 3))], [], [.takeTask 3 n task, .deal 3 n], [.bind 3 n (seed st) (deals st kid · (old 3))],
    [.openCoin 3 n fun j u => .honest (saltOf D₁ (K₁.owner j) (y.replay D₁ (v kid) task (old 3)).rid K₁ u)], [.combine 3 n (rings.fit [1, 2] (coin st))],
    [.commit 3 n (rings.fit [1, 2] fun i => (checks st (old i)).headD 0) fun j => checks st ⟨true, j⟩], [.restart 3]].getD x []
/-- Nobody is late. In round 7 the adversary speaks for the lines 3 and 4, on a false line through the share of line 1. -/
def speaker : Cheats T₀ (ℕ × List (Val T₀)) :=
  { player (v kid) (fun _ _ => false) 0 true none with
    acts x l := making (drive st kid x.1) (.ret (x.1 + 1, l)), keys _ j := some (nonce st kid j, leaf st kid j), deals _ i := some (seed st i, deals st kid i)
    checks x j := some (if x.1 = 7 then [coin st j.index] else checks st j), vector x i := some ((x.2.headD 0).1.1 + ((i : F) - 1, 0)) }
end Unlinked

/-- The good old place 3 restarts after its echo of round 6, and it is silent in round 7. If it restarts one turn later, its share still helps to identify line 4. -/
theorem rows_restart : report [] {1, 2, 3} K₀.all {1, 2, 3} K₀.all (fun _ _ => false) 1 true (some 8) = some ⟨true, true, [(old 3, false)], false, [], [0, 0, 0]⟩ ∧
    report [] {1, 2, 3} K₀.all {1, 2, 3} K₀.all (fun _ _ => false) 1 true (some 9) = some ⟨true, true, [(old 4, true)], false, [], [0, 0, 0]⟩ := by decide +kernel
/-- One old line is named, and the honest line 3 sits and stores the source, but it is not good. The coordinator identifies the good role 2. -/
theorem good_named : ∃ r ∈ (handed []).ends steps₁ table, let z : Move T₀ := ⟨K₀, K₁, r.1, 1, 0, {1, 2}, {1, 2, 3}, K₀.all, {1, 2, 3}⟩
    K₀.bad D₁ = {4} ∧ Seated r.2.1 K₀ {3} ∧ Stores r.2.1 K₀ r.1 3 ∧ ¬ z.Linked D₁ ∧
    (tabVal table (z.run D₁ (picks D₁) (Unlinked.speaker r.2.1 r.1) ((0, []), r.2))).map (·.1) = some ([(old 2, true)], none) := by decide +kernel
/-- The premise of `LoadEnds` holds after the repair (`mended_true`). Line 4 sends a false point, and the decoder takes the polynomial of the good ones. -/
theorem load_passes : ∃ r ∈ mended.ends steps₁ table, let R := r.1.2.1; let su := r.1.2.2.su D₁
    let c := rings.fit [1, 2] fun j => (val table (r.2.1.barePoint D₁ (K₁.owner j) R su)).getD 0
    ∃ st ∈ tabVal table (loadBare D₁ K₁ {1, 2, 3} R su (fun _ => some (1, 1)) r.2.1), ∀ j ∈ ({1, 2, 3} : Finset ℕ),
      ∃ w ∈ (st.place (K₁.owner j)).works (name (.bare (name (.genesis r.1.1)) K₁ R su (c.headD 0) (name (.rest c.tail)))),
        w.su = su ∧ w.use = .shift R ∧ val table (allPieces D₁ st (K₁.owner j) R su) = some ((5, 7) - w.shift) := by
  simp only [mended, moved, born, setUp, toRoots, reshare, toEcho, keyRun, inviteAll_count]
  decide +kernel

end KeyMoves.Witness
