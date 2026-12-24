import Refine.MoulinMajorityFull.Proof.ClaimFedCombined
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreFreshGate
import Refine.MoulinMajorityFull.Proof.ClaimSideStep
import MoulinMajority.Proof.PostPlan
open MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

theorem keeps_of_steps (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
    {win : (g : Tables) → α → World (partyQ (G := G) pq) g → Prop}
    (hstep : ∀ d x, StepKeepsS k N fin out last pq r M d x)
    (hwin : ∀ d n hist w t a, Tied k N fin out last (Tables.of k r d) pq n hist w t → Side k N fin out last pq (Tables.of k r d) w t →
      win (Tables.of k r d) a w → (fedQ k N fin out last).won (Tables.of k r d) a t) :
    Keeps k N (partyQ pq) r M (fedQ k N fin out last) win := by
  intro d
  refine ⟨fun n w t hist => Tied k N fin out last (Tables.of k r d) pq n hist w t ∧ Side k N fin out last pq (Tables.of k r d) w t ∧
      NamesSeen (Tables.of k r d) hist t,
    fun s hc t ht => ⟨tied_first k N fin out last pq r d s hc t ht, side_first k N fin out last pq r d s t ht,
      names_first k N fin out last _ s t ht⟩,
    fun x n w t hist u ht hn res hres hst => ?_, fun n w t _ ht => ht.1.broke, fun a n w t hist ht hw => hwin d n hist w t a ht.1 ht.2.1 hw⟩
  obtain ⟨e, ht'⟩ := hstep d x n w t hist u ht.1 ht.2.1 ht.2.2 hn res hres hst
  exact ⟨e, ht', side_step k N fin out last pq x u ht.1 ht.2.1 res hres e ht',
    names_step k N fin out last x u ht.2.2 res hres hst⟩

theorem keeps_of_stepsCombined (k : Kit G) (N : ℕ) (pq : QParts B W) (r : Rest) (M : ℕ) {fin1 : α → St G → Dn G (End G)}
    {out1 : End G → D G (Bool × Win)} {win : (g : Tables) → α → World (partyQ (G := G) pq) g → Prop}
    (hstep : ∀ d x, StepKeepsS k N fin1 out1 (lost 0) pq r M d x)
    (hwin : ∀ d n hist w t a, Tied k N fin1 out1 (lost 0) (Tables.of k r d) pq n hist w t →
      Side k N fin1 out1 (lost 0) pq (Tables.of k r d) w t →
      win (Tables.of k r d) a w → (besideFedCombined k (relayPlain k N fin1) out1).won (Tables.of k r d) a t) :
    Keeps k N (partyQ pq) r M (besideFedCombined k (relayPlain k N fin1) out1) win := by
  intro d
  refine ⟨fun n w t hist => Tied k N fin1 out1 (lost 0) (Tables.of k r d) pq n hist w t ∧
      Side k N fin1 out1 (lost 0) pq (Tables.of k r d) w t ∧ NamesSeen (Tables.of k r d) hist t,
    fun s hc t ht => ⟨tied_first k N fin1 out1 (lost 0) pq r d s hc t ht, side_first k N fin1 out1 (lost 0) pq r d s t ht,
      names_first k N fin1 out1 (lost 0) _ s t ht⟩,
    fun x n w t hist u ht hn res hres hst => ?_, fun n w t _ ht => ht.1.broke, fun a n w t hist ht hw => hwin d n hist w t a ht.1 ht.2.1 hw⟩
  obtain ⟨e, ht'⟩ := hstep d x n w t hist u ht.1 ht.2.1 ht.2.2 hn res hres hst
  exact ⟨e, ht', side_step k N fin1 out1 (lost 0) pq x u ht.1 ht.2.1 res hres e ht',
    names_step k N fin1 out1 (lost 0) x u ht.2.2 res hres hst⟩
end Refine.MoulinMajorityFull
