import LedgerRules.StateSize
import LedgerRules.QuadSlotFurtherDuties
/-! Join for the built slot (hQuad, with two = false): the whole pool state. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {cv : Bool} {d m R : Nat}
theorem ch_some (hP : P.Ok) {vs s} (r : Run o P (hQuad P false cv d m R) vs s) :
    (P.E + P.lag / 2 < vs.length → s.2.base.isSome = true ∧ s.2.last.isSome = true) ∧ (P.x vs.length ≠ 0 → s.2.cur.isSome = true) := by
  induction r with
  | nil => exact ⟨nofun, fun h => absurd (by simp [Par.x]) h⟩
  | @snoc vs s _ _ _ _ e ih =>
    obtain ⟨w, _, rfl⟩ := stepQd_inv e
    have := hP.lag
    obtain ⟨x1, x2⟩ := P.x_turn vs.length
    have k : shuts P false vs.length = false → P.E + P.lag / 2 < vs.length + 1 → P.E + P.lag / 2 < vs.length := fun c l =>
      Nat.lt_of_le_of_ne (by omega) fun q => by
        rw [← q] at c; simp [shuts, Nat.mod_eq_of_lt (show P.lag / 2 < P.E by omega)] at c
    have t : P.turn vs.length = true → P.E + P.lag / 2 < vs.length + 1 := fun c => by
      have := Nat.le_mul_of_pos_left P.E (show 0 < P.x (vs.length + 1) by simp [x1, c]); have := x2 c; omega
    simp only [List.length_append, List.length_singleton, Ch.step, x1]
    cases c : shuts P false vs.length <;> cases u : P.turn vs.length <;> simp [nxt]
    · exact ⟨fun l => ih.1 (k c (by omega)), ih.2⟩
    · exact ⟨fun l => ih.1 (k c (by omega)), (ih.1 (k c (t u))).2⟩
    · exact ih.2
variable (o P) in
def rebuildQuad (n k : Nat) (hr : W) (rec : List (View W)) : Win W × Ch W :=
  let x := P.x n; let y := if x < nlink P false n then linkQuad (val o) hr (.ofNat x) (.ofNat x) (topQuad o (sortW o (setFrom P false k rec x))) else hr
  ((PrunedWindows.rebuild o P false n k [] rec).strip, ⟨some y, some y, some hr⟩)
/-- headers, openings of two anchors (two frontiers, six words) and the pairs of two epochs give the state -/
theorem join_hQuad (hP : P.Ok) (law : Sound o P (hQuad P false cv d m R)) {vs as} {s : St W (Win W × Ch W)}
    (h : Spec o P (hQuad P false cv d m R) vs as s) {D} (nc : NC o.H (zero o) D) (c : ancsC o P as ⊆ D)
    {fr fr' : Fr W} {e hr old cur e' hr' old' cur' k} (sh : fr.map (·.isSome) = bitsOf P.dH s.n)
    (sh' : fr'.map (·.isSome) = bitsOf P.dH (P.x s.n * P.E + P.lag))
    (q : (as[s.n]?).map (·.word o P) = some (openW o P e (fr.root o DomainTagNumber.nd) hr old cur))
    (q' : (as[P.x s.n * P.E + P.lag]?).map (·.word o P) = some (openW o P e' (fr'.root o DomainTagNumber.nd) hr' old' cur'))
    (d1 : openWC o e (fr.root o DomainTagNumber.nd) hr old cur ⊆ D) (d2 : openWC o e' (fr'.root o DomainTagNumber.nd) hr' old' cur' ⊆ D)
    (d3 : frCalls o DomainTagNumber.nd none fr ⊆ D) (d4 : frCalls o DomainTagNumber.nd none s.fr ⊆ D) (d5 : frCalls o DomainTagNumber.nd none fr' ⊆ D)
    (d6 : frCalls o DomainTagNumber.nd none (frOf o DomainTagNumber.nd P.dH ((vs.take (P.x s.n * P.E + P.lag)).map (·.root))) ⊆ D) (z : P.x s.n ≠ 0)
    (hk : k ≤ ((s.n - 1) / P.E - 1) * P.E) :
    rebuild o P s.n s.ancs fr old (rebuildQuad o P s.n k hr (vs.drop k)) (fr'.filterMap id ++ [hr', old']) = s := by
  obtain ⟨a, b⟩ := h.join hP law nc c sh sh' q q' d1 d2 d3 d4 d5 d6 z
  refine (congrArg (rebuild o P s.n s.ancs fr old · _) ?_).trans a
  rw [h.n] at z hk ⊢
  obtain ⟨j1, j2, j3⟩ := hQuad_join hP h.run hk
  obtain ⟨u, v⟩ := ch_some hP h.run
  have := P.x_lo vs.length; have := Nat.le_mul_of_pos_left P.E (Nat.pos_of_ne_zero z); have := P.E_pos
  obtain ⟨y1, e1⟩ := Option.isSome_iff_exists.1 (u (by omega)).1
  obtain ⟨y2, e2⟩ := Option.isSome_iff_exists.1 (u (by omega)).2
  obtain ⟨y3, e3⟩ := Option.isSome_iff_exists.1 (v z)
  rw [← b] at j3
  have b : hr = s.hs.2.cur.getD (zero o) := b
  refine Prod.ext j1.symm ?_
  show (⟨some _, some _, some hr⟩ : Ch W) = ⟨s.hs.2.base, s.hs.2.last, s.hs.2.cur⟩
  rw [← j3, b]; rw [e1, e2] at j2; rw [e1, e2, e3]; exact congrArg (Ch.mk · _ _) (congrArg some j2.symm)
end LedgerRules.ChainCircuits
