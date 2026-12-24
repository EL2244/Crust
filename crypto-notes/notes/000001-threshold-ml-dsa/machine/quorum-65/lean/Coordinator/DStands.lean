import Coordinator.DFaceC
import Coordinator.DBase
import Honest.BAsm
/-! The report, and the outcome that it tells. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {b : Bat} {i : Place}
variable {D : PhaseCoord}

theorem report_head : (report s D).head? = some D.chalIx ∧ (report s D).getD 1 0 = D.done.toNat ∧ (report s D).getD 2 0 = D.over.toNat ∧
    (report s D).getD 3 0 = D.void.toNat ∧ (report s D).drop 516 = D.sig := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold report
  exact List.drop_left' (by simp only [List.length_append, PB.Alg.tab_len, List.length_cons, List.length_nil])
theorem ds_at (g : PartySlot → Nat) (k : Nat) : (s.S[k]?.map fun i => g (D.partySlot i)).getD 0 = if k < s.S.length then g (D.partySlot (s.at k)) else 0 := by
  unfold Sheet.at
  split
  · next c => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c]; rfl
  · next c => rw [List.getElem?_eq_none (by omega)]; rfl
theorem ds_mid (a c : Bytes) (g : Nat → Nat) {n k : Nat} (h : a.length = n) (hk : k < 128) : (a ++ (tab 128 g ++ c)).getD (n + k) 0 = g k := by
  rw [Hon.asm_right _ _ h, Hon.asm_left _ _ (by rw [PB.Alg.tab_len]; exact hk), PB.Alg.tab_getD, if_pos hk]
theorem report_at {k : Nat} (hk : k < 128) :
    (report s D).getD (4 + k) 0 = (if k < s.S.length then (D.partySlot (s.at k)).named.toNat else 0) ∧
    (report s D).getD (132 + k) 0 = (if k < s.S.length then (D.partySlot (s.at k)).late.toNat else 0) ∧
    (report s D).getD (388 + k) 0 = if k < s.S.length then (D.partySlot (s.at k)).sent.toNat else 0 := by
  rw [← ds_at (·.named.toNat), ← ds_at (·.late.toNat), ← ds_at (·.sent.toNat)]
  unfold report
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]; exact ds_mid _ _ _ rfl hk
  · rw [List.append_assoc, List.append_assoc, List.append_assoc]
    exact ds_mid _ _ _ (by simp only [List.length_append, PB.Alg.tab_len, List.length_cons, List.length_nil]) hk
  · rw [List.append_assoc]
    exact ds_mid _ _ _ (by simp only [List.length_append, PB.Alg.tab_len, List.length_cons, List.length_nil]) hk
open Sig.Assemble in
/-- The tests read z below 1,280 only. -/
theorem ds_tests {A : Mat} {k : Key} {wt : Nat → Nat → Int} {κ : Nat} {c : Sig.NP Int} {z z' : Nat → Fq} (e : ∀ n, n < 1280 → z' n = z n)
    (h : Hon.Tests A k wt κ c z) : Hon.Tests A k wt κ c z' := by
  have a : ∀ l, l < 5 → zOf (polyQ z' 0) (fun _ => 0) κ l = zOf (polyQ z 0) (fun _ => 0) κ l := fun l hl => funext fun j => by
    have : polyQ z' 0 l = polyQ z 0 l := Hon.lb_poly fun j hj => by
      rw [e _ (by omega)]
      refine Eq.trans ?_ (Sig.NP.coeff_ofCoeffs _ hj).symm
      simp only [Nat.zero_add]
    unfold zOf; rw [this]
  have p : ∀ t, approx A t (toq c) (zOf (polyQ z' 0) (fun _ => 0) κ) = approx A t (toq c) (zOf (polyQ z 0) (fun _ => 0) κ) :=
    fun t => funext fun i => by
      generalize zOf (polyQ z' 0) (fun _ => 0) κ = u at a
      generalize zOf (polyQ z 0) (fun _ => 0) κ = v at a
      have m : matVec A (fun l => ofInts (u l)) i = matVec A (fun l => ofInts (v l)) i := by
        unfold matVec
        exact Sig.sumTo_congr fun l hl => by simp only [a l hl]
      unfold approx
      rw [m]
  unfold Hon.Tests useHints hOf at h ⊢
  simp only [p]
  exact ⟨fun l hl => by rw [a l hl]; exact h.1 l hl, h.2⟩
theorem stands (B : Base o U s hon P b) (w : Wf o s D) (t : True' o s hon (tru o U s hon P b) D) (d : D.done = true) :
    StandsS o s b (report s D) := by
  have g8 : D.chalIx < 8 := by
    rcases w.chalIx with c | c | c | c
    · rw [d] at c; cases c.2
    all_goals omega
  have eg : D.chalIx = b.chalIx o s := t.chalIx.2 g8
  refine ⟨report_head.1.trans (congrArg some eg), fun L lt e => ?_⟩
  intro c T
  rw [report_head.2.2.2.2]
  refine t.sig d (eg ▸ lt) ?_
  obtain ⟨k0, k1, -, kn⟩ := w.known (eg ▸ lt)
  obtain ⟨c0, e0⟩ := Option.ne_none_iff_exists'.1 k0
  obtain ⟨rfl, i, h⟩ := t.C 0 c0 e0
  obtain ⟨z0, -, zz⟩ := at_zero B h
  have v : val D 0 0 = b.seed s := by unfold val; rw [e0]; exact z0
  have pk := (w.picks (.inl k1)).2
  have e' : (evalH o.H (pickSeed o.E (o.E.xa s.k.ρ) (s.mu o) (b.seed s) (tab s.n s.w).zipIdx)).mapM id = some L := e
  rw [v, e'] at pk
  have cs : b.cs o s = flatP L := by unfold Bat.cs; rw [e]
  have ch := (Hon.lb_off o s.k s.M _ ((fc_picks e').2 (b.chalIx o s) (by omega))).1
  unfold asm
  dsimp only
  rw [v, pk.1, eg, zz, cs]
  refine Hon.asm_verdict (fun _ _ => rfl) (fun x => ?_) ?_
  · have := congrArg List.length x
    rw [List.length_take, Hon.lb_bytes] at this
    cases this
  · have T' := ds_tests (z' := fun m => (zShare b.a b.ka ((nonces s.I).getD (b.chalIx o s / 2) 0) c).getD m 0 + s.yp (b.chalIx o s / 2) m +
      ((offs (o.H (gPt (b.seed s) (b.chalIx o s / 2))) m : Int) : Fq)) (fun n hn => by unfold zShare; rw [PB.Alg.tab_getD, if_pos hn]) T
    unfold Hon.chalAt Env.chal at ch
    unfold Sheet.mu
    rw [ch]
    exact T'
end Threshold.Moulin.Out
