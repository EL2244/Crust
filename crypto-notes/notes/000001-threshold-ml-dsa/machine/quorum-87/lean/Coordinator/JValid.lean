import Coordinator.JRun
import Coordinator.Pit
import Honest.BEnd
/-! A signature of the coordinator passes the verifier. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO E2E.Hon Fields Spec Classical Lang Hon
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
open Sig.Assemble Sig.Encode

attribute [local irreducible] E2E.Key.pk Fips.expandA useHints Orc.rowsOf Fips.matrix
  Fips.challenge w1Of hOf zOf Fips.verify in
theorem verdict_true {O : Oracle} {o : Ops} (hO : Tied O o) (k : Key) (M : Bytes) (hM : M ≠ []) (w : Nat → Nat → Int) (p : Nat → Rq) (κ : Nat) {ct : Bytes}
    (hct : ct = (bytesOf (o.H (bytesOf (evalH o.H (muProg k M)) ++ w1Encode w))).take 64) (lw : (w1Encode w).length = 1024)
    (h49 : Sig.IsChallenge 60 (o.E.sib ct)) (hA : ∀ a ∈ Orc.rowsOf O (rhoBytes k.ρ), 256 ≤ a.length)
    (ne : AsmCode.verdict (o.E.xa k.ρ) (high1 k) (o.E.sib ct) (zOf p (fun _ => 0) κ) w ct ≠ []) :
    Gives O (Fips.verify k.pk M (AsmCode.verdict (o.E.xa k.ρ) (high1 k) (o.E.sib ct) (zOf p (fun _ => 0) κ) w ct)) (some true) := by
  have lp := (Orc.pk_facts k).1
  have e : ct = bytesOf (Vecs.cut48 (O (.shake256, bytesOf (O (.shake256, bytesOf (O (.shake256, k.pk, 0)) ++ M, 0)) ++ w1Encode w, 0))) := by
    rw [hct, asm_cut, hO.H k.pk (by omega), hO.H (bytesOf (o.H k.pk) ++ M) (by have := List.length_pos_iff.2 hM; rw [List.length_append, length_bytesOf]; omega),
      hO.H _ (by rw [List.length_append, length_bytesOf, lw]; omega)]
    rfl
  clear hct
  generalize hy : Vecs.cut48 _ = y at e
  subst e
  have hd := asm_head (length_bytesOf y) (E2E.bytesOf_isBytes y) ne
  have eA : o.E.xa k.ρ = Fips.matrix (Orc.rowsOf O (rhoBytes k.ρ)) := by rw [← hO.xa]; unfold Pf.matA Orc.rowsOf tab; rfl
  have gc : Gives O (Fips.challenge (bytesOf y)) (o.E.sib (bytesOf y)) := hO.sib y ▸ Prog.gives_challenge O _
  have fin := verify_ends k M (AsmCode.verdict (o.E.xa k.ρ) (high1 k) (o.E.sib (bytesOf y)) (zOf p (fun _ => 0) κ) w (bytesOf y)) hA
    (by rw [hd, hO.sib]; exact h49)
  refine Or.resolve_right ?_ fin
  unfold AsmCode.verdict at ne ⊢
  split at ne
  case isFalse => exact absurd rfl ne
  next c =>
  rw [if_pos c]
  exact Orc.valid_encoded O k M hM y _ w _ _ gc c.2.1 (inRange_of_short _ _ _ c.1) c.1
    (fun i hi j hj => by rw [← eA, useHints]; exact c.2.2 i hi j hj) hy
attribute [local irreducible] pickPts wShift AsmCode.verdict offsetOf w1Of in
theorem asm_valid {O : Oracle} {o : Ops} (hO : Tied O o) {s : Sheet} {D : PhaseCoord} {z L} (h1 : D.picks = flatP L) (h2 : D.chalIx < 2 * s.n)
    (h3 : (evalH o.H (pickSeed o.E (o.E.xa s.k.ρ) (s.mu o) (val D 0 0) (tab s.n s.w).zipIdx)).mapM id = some L)
    (hA : ∀ a ∈ Orc.rowsOf O (rhoBytes s.k.ρ), 256 ≤ a.length) (ne : asm o s D z ≠ []) (hM : s.M ≠ []) :
    Gives O (Fips.verify s.k.pk s.M (asm o s D z)) (some true) := by
  have e := lb_mapM h3
  rw [(lb_seed o.H ..).2] at e
  have l := congrArg List.length e
  simp only [List.length_map, List.length_zipIdx, tab, List.length_range] at l
  obtain ⟨p, hp, hv⟩ := (lb_flat (0 : Sig.NP Int) L).2 D.chalIx (by omega)
  have g := congrArg (·[D.chalIx / 2]?) e
  simp only [List.getElem?_map, List.getElem?_zipIdx, tab, List.getElem?_range (show D.chalIx / 2 < s.n by omega), hp, Option.map_some,
    Nat.zero_add, Option.some.injEq] at g
  have m := lb_sel g
  have ps : rowL.Passes p.1 ∧ rowL.Passes p.2 := by
    unfold selOf at g
    split at g
    · have a := lb_pair _ _ g
      exact ⟨a.1.elim (fun b => nomatch b) fun b => of_decide_eq_true (List.mem_filter.1 b).2, of_decide_eq_true (List.mem_filter.1 a.2).2⟩
    · cases g
  rw [← h1] at hv
  have c : Sig.IsChallenge 60 (chalAt o s.k s.M (wShift (o.E.xa s.k.ρ) (s.w (D.chalIx / 2)) (o.H (gPt (val D 0 0) (D.chalIx / 2))))
      (offsetOf o s.k s.M (wShift (o.E.xa s.k.ρ) (s.w (D.chalIx / 2)) (o.H (gPt (val D 0 0) (D.chalIx / 2)))) (D.picks.getD D.chalIx 0))) := by
    rcases hv with v | v <;> rw [v]
    · rw [(lb_off o s.k s.M _ m.1).1]; exact ps.1.1
    · rw [(lb_off o s.k s.M _ m.2).1]; exact ps.2.1
  exact verdict_true hO s.k s.M hM _ _ _ rfl (by rw [Pm.w1Encode_eq, Pm.length_pack (by decide)]) c hA ne
set_option maxRecDepth 8000 in
theorem rows_full (Ω : Pt → Big) (E : Env) {pad : Orc.Pad} (hp : Orc.goodPads.Supp pad) (ρ : Rho) :
    ∀ a ∈ Orc.rowsOf (oracleOf Ω E pad) (rhoBytes ρ), 256 ≤ a.length := by
  rw [(Orc.gives_expandA (oracleOf Ω E pad) (rhoBytes ρ)).unique
    (Orc.gives_of_tr (fun z => (route z).2 (Ω (route z).1)) (Orc.tr_expandA id E hp ρ))]
  intro a ha
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 ha
  rw [Orc.hats, tab, List.length_map, List.length_range]
end Threshold.Moulin.Out
