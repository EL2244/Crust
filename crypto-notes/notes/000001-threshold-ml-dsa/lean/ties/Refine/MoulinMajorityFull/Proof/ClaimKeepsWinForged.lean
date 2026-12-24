import Common.OracleGames.Proof.WholeTop
import Refine.MoulinMajorityFull.Proof.ClaimTie
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StreamHash
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β B W : Type}

theorem pmf_eq_pure_of_one {γ : Type} (p : PMF γ) (a : γ) (h : p a = 1) : p = PMF.pure a := by
  rw [PMF.apply_eq_one_iff] at h
  exact PMF.ext fun b => by
    by_cases hb : b = a
    · subst hb; rw [PMF.pure_apply_self]; exact (PMF.apply_eq_one_iff p b).2 h
    · rw [PMF.pure_apply_of_ne _ _ hb]; exact (PMF.apply_eq_zero_iff p b).2 (by rw [h]; simpa using hb)

theorem win_unapproved (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (pq : QParts B W) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) X) (t : Beside k N fin out last) (ht : Tied k N fin out last X pq n hist w t)
    (hko : ∀ y ∈ t.state.stored, ∀ y' ∈ t.state.stored, y.2.1.keyNo = y'.2.1.keyNo → y.2.1.rho = y'.2.1.rho ∧ y.2.1.t = y'.2.1.t)
    (h : Party G) (a : Dig) (m : Bytes) (σ : Sig) (hw : Won k X (.forged h a m σ) w) (u : Bool × Win) :
    fixed (fun z => X.ora z) (unapproved ((t.st.placeOf h a, m, σ), u, t.held) t.state) true = 1 := by
  obtain ⟨r, hr, hv, hall⟩ := hw
  obtain ⟨y, hy, -, hrho, hT⟩ := ht.ledger.shares h a r hr
  have hQ : ∀ y' ∈ t.state.sessions, y'.1 = y.2.1.keyNo → y'.2.2.1 = m → ∃ j ∈ y'.2.1.task.parties \ G.corrupt, (j, m) ∉ t.held.opened := by
    intro y' hy' hof hm
    obtain ⟨x, hx, dd, hrun, hxm, hseats, a', rec, hrec, hq, z, hz, hzof⟩ := ht.ledger.phases y' hy'
    obtain ⟨z', hz', -, hrho', hT'⟩ := ht.ledger.shares x.1 a' rec hrec
    have hzz : z = z' := Option.some.inj (hz.symm.trans hz')
    subst hzz
    have hyy := hko z (List.mem_of_getElem? hz) y (List.mem_of_getElem? hy) (hzof.trans hof)
    obtain ⟨j, hj, hjc, hno⟩ := hall x hx (hxm.trans hm) dd hrun ⟨a', rec, hrec, hrho'.symm.trans (hyy.1.trans hrho),
      hT'.symm.trans (hyy.2.trans hT), hq⟩
    refine ⟨j, Finset.mem_sdiff.2 ⟨(hseats j).1 hj, hjc⟩, fun hop => ?_⟩
    obtain ⟨yy, hyy', hyy1, hl⟩ := ht.ledger.opened j m hop
    exact hno yy hyy' hyy1 hl
  simp only [unapproved, hy, Option.elim]
  have hpk : y.2.1.pk (X.ora (.a y.2.1.rho)) = Saved.pk X r := by unfold KeyInfo.pk Saved.pk; rw [hrho, hT]
  have hv' : fixed (fun z => X.ora z) (verify MoulinMajority.hash (Saved.pk X r) m σ) = PMF.pure True :=
    pmf_eq_pure_of_one _ _ hv
  show fixed (fun z => X.ora z) ((verify MoulinMajority.hash (y.2.1.pk (X.ora (.a y.2.1.rho))) m σ).bind fun ok =>
    Prog.ret (decide (ok ∧ ∀ y_1 ∈ t.state.sessions, y_1.1 = y.2.1.keyNo → y_1.2.2.1 = m →
      ∃ j ∈ y_1.2.1.task.parties \ G.corrupt, (j, m) ∉ t.held.opened))) true = 1
  rw [fixed_bind', hpk, hv', PMF.pure_bind]
  simp only [fixed]
  simp only [true_and, Prod.forall]
  rw [decide_eq_true (fun a d m' mu hmem ha hm => hQ (a, d, m', mu) hmem ha hm)]
  exact PMF.pure_apply_self _
end Refine.MoulinMajorityFull
