import Refine.MoulinMajorityFull.Proof.ClaimCombinedVerdict
import Refine.MoulinMajorityFull.Proof.ClaimKeepsAll
import Refine.MoulinMajorityFull.Proof.ClaimUnsignedStep
open MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α B W : Type}

theorem keeps_of_stepsCombinedU (k : Kit G) (N : ℕ) (pq : QParts B W) (r : Rest) (M : ℕ) {fin1 : α → St G → Dn G (End G)}
    {out1 : End G → D G (Bool × Win)} {win : (g : Tables) → α → World (partyQ (G := G) pq) g → Prop}
    (hstep : ∀ d x, StepKeepsS k N fin1 out1 (lost 0) pq r M d x)
    (hwin : ∀ d n hist w t a, Tied k N fin1 out1 (lost 0) (Tables.of k r d) pq n hist w t →
      Side k N fin1 out1 (lost 0) pq (Tables.of k r d) w t → SignTie k N fin1 out1 (lost 0) pq (Tables.of k r d) w t →
      win (Tables.of k r d) a w → (besideFedCombined k (relayPlain k N fin1) out1).won (Tables.of k r d) a t) :
    Keeps k N (partyQ pq) r M (besideFedCombined k (relayPlain k N fin1) out1) win := by
  intro d
  refine ⟨fun n w t hist => Tied k N fin1 out1 (lost 0) (Tables.of k r d) pq n hist w t ∧
      Side k N fin1 out1 (lost 0) pq (Tables.of k r d) w t ∧ SignTie k N fin1 out1 (lost 0) pq (Tables.of k r d) w t ∧
      NamesSeen (Tables.of k r d) hist t,
    fun s hc t ht => ⟨tied_first k N fin1 out1 (lost 0) pq r d s hc t ht, side_first k N fin1 out1 (lost 0) pq r d s t ht,
      sign_first k N fin1 out1 (lost 0) pq r d s t ht, names_first k N fin1 out1 (lost 0) _ s t ht⟩,
    fun x n w t hist u ht hn res hres hst => ?_, fun n w t _ ht => ht.1.broke,
    fun a n w t hist ht hw => hwin d n hist w t a ht.1 ht.2.1 ht.2.2.1 hw⟩
  obtain ⟨e, ht'⟩ := hstep d x n w t hist u ht.1 ht.2.1 ht.2.2.2 hn res hres hst
  exact ⟨e, ht', side_step k N fin1 out1 (lost 0) pq x u ht.1 ht.2.1 res hres e ht',
    sign_step k N fin1 out1 (lost 0) pq x u ht.1 ht.2.1 ht.2.2.1 res hres e ht',
    names_step k N fin1 out1 (lost 0) x u ht.2.2.2 res hres hst⟩

theorem verdict_unsigned (k : Kit G) (N : ℕ) (X : Tables) (pq : QParts B W) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) X) (t : Beside k N (finEnd (G := G)) outEnd (lost 0))
    (ht : Tied k N finEnd outEnd (lost 0) X pq n hist w t) (hg : SignTie k N finEnd outEnd (lost 0) pq X w t)
    (hko : ∀ y ∈ t.state.stored, ∀ y' ∈ t.state.stored, y.2.1.keyNo = y'.2.1.keyNo → y.2.1.rho = y'.2.1.rho ∧ y.2.1.t = y'.2.1.t)
    (h : Party G) (a : Dig) (m : Bytes) (σ : Sig) (hu : Unsigned k X (.forged h a m σ) w) :
    fixed (fun z => X.ora z) (adversaryWins false (.forged (t.st.placeOf h a) m σ) t.state) true = 1 := by
  obtain ⟨r, hr, hv, hall⟩ := hu
  obtain ⟨y, hy, -, hrho, hT⟩ := ht.ledger.shares h a r hr
  have hQ : ∀ y' ∈ t.state.sessions, y'.1 = y.2.1.keyNo → t.state.Signed y'.2.1 → y'.2.2.1 ≠ m := by
    intro y' hy' hof hsig hm
    obtain ⟨x, hx, dd, hrun, hxm, hseats, a', rec, hrec, hq, z, hz, hzof⟩ := ht.ledger.phases y' hy'
    obtain ⟨z', hz', -, hrho', hT'⟩ := ht.ledger.shares x.1 a' rec hrec
    have hzz : z = z' := Option.some.inj (hz.symm.trans hz')
    subst hzz
    have hyy := hko z (List.mem_of_getElem? hz) y (List.mem_of_getElem? hy) (hzof.trans hof)
    obtain ⟨hop0, S, key, K, hSK, hkof⟩ := hg.phases y' hy'
    have hop : y'.2.1.Opens m := hm ▸ hop0
    refine hall _ hrun ⟨a', rec, hrec, hrho'.symm.trans (hyy.1.trans hrho), hT'.symm.trans (hyy.2.trans hT), hq⟩ ?_
    intro j hj hjc
    obtain ⟨τ, hτ, hτ1, hτ2⟩ := hsig j (Finset.mem_sdiff.2 ⟨(hseats j).1 hj, hjc⟩)
    obtain ⟨x', hx', hx1, hx2, dd', hrun', hseats', a'', rec'', hrec'', hq'', hz''⟩ :=
      hg.tagged τ hτ (hτ1 ▸ hjc) m (hτ2 ▸ hop)
    obtain ⟨z'', hz''1, hz''r, hz''T, hz''of⟩ := hz'' S key K (by rw [hτ2]; exact hSK)
    have hyy'' := hko z'' hz''1 y (List.mem_of_getElem? hy) (hz''of.trans (hkof.trans hof))
    exact ⟨x', hx', hτ1 ▸ hx1, hx2, dd', hrun', fun i => (hseats' i).trans (by rw [hτ2]; exact (hseats i).symm),
      a'', rec'', hrec'', hz''r.symm.trans (hyy''.1.trans hrho), hz''T.symm.trans (hyy''.2.trans hT), hq''⟩
  have hpk : y.2.1.pk (X.ora (.a y.2.1.rho)) = Saved.pk X r := by unfold KeyInfo.pk Saved.pk; rw [hrho, hT]
  have hv' : fixed (fun z => X.ora z) (verify MoulinMajority.hash (Saved.pk X r) m σ) = PMF.pure True :=
    pmf_eq_pure_of_one _ _ hv
  simp only [adversaryWins, hy, Option.elim]
  show fixed (fun z => X.ora z) ((verify MoulinMajority.hash (y.2.1.pk (X.ora (.a y.2.1.rho))) m σ).bind fun ok =>
    (digest MoulinMajority.hash (y.2.1.pk (X.ora (.a y.2.1.rho))) m).bind fun mu =>
      Prog.ret (decide (ok ∧ ∀ y_1 ∈ t.state.sessions, y_1.1 = y.2.1.keyNo → t.state.Signed y_1.2.1 → y_1.2.2.1 ≠ m))) true = 1
  rw [fixed_bind', hpk, hv', PMF.pure_bind, fixed_bind']
  refine bind_eq_one _ _ fun mu _ => ?_
  have hP : ∀ (a : ℕ) (a_1 : Transcript G) (a_2 b : Bytes), (a, a_1, a_2, b) ∈ t.state.sessions → a = y.2.1.keyNo →
      t.state.Signed a_1 → ¬a_2 = m := fun a a1 a2 b hm hof hsig => hQ _ hm hof hsig
  simp only [fixed]
  simp
  exact fun x x1 hm hsig => hP _ x m x1 hm rfl hsig rfl

theorem win_unsigned (k : Kit G) (N : ℕ) (X : Tables) (pq : QParts B W) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) X) (t : Beside k N (finEnd (G := G)) outEnd (lost 0))
    (ht : Tied k N finEnd outEnd (lost 0) X pq n hist w t) (hs : Side k N finEnd outEnd (lost 0) pq X w t)
    (hg : SignTie k N finEnd outEnd (lost 0) pq X w t) (o : Out G) (hu : Unsigned k X o w) :
    (besideFedCombined k (relayPlain k N finEnd) outEnd).won X (.inl o) t := by
  obtain ⟨aim, hfin⟩ := finEnd_pure (.inl o) t.1
  by_cases hm : NamesMatch t.below
  · rcases o with ⟨h, a, m, σ⟩ | _ | _ | _
    · refine won_mono k N finEnd outEnd X _ t (won_one_of k N X t _ (.inl (.forged (t.1.placeOf h a) m σ)) rfl
        fun u d hd => lost_of_wins _ _ _ _ _ ?_)
      show fixed _ (Prog.bind ((· || ·) <$> adversaryWins false (.forged (t.1.placeOf h a) m σ) t.state) fun f =>
        f <$> unapproved ((t.1.placeOf h a, m, σ), u, d) t.state) true = 1
      have hq : fixed (fun z => X.ora z) (adversaryWins false (.forged (St.placeOf t.1 h a) m σ) t.state) = PMF.pure true :=
        pmf_eq_pure_of_one _ _ (verdict_unsigned k N X pq n hist w t ht hg (keyOf_of_matches hs.keysMade hm) h a m σ hu)
      rw [fixed_bind', fixed_fmap, hq, PMF.pure_map, PMF.pure_bind, fixed_fmap]
      simp only [Bool.true_or]
      show (PMF.map (Function.const _ true) _) true = 1
      rw [PMF.map_const]
      exact PMF.pure_apply_self _
    all_goals exact hu.elim
  · exact won_of_unmatched k N finEnd outEnd X _ t _ hfin (small_tested _ t.2.1).2.1 (Or.inr hm)

theorem keeps_lostUnsigned (k : Kit G) (N : ℕ) (pq : QParts B W) (r : Rest) (M : ℕ) (hG : G.Ok) (hk : k.Ok)
    (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M) :
    Keeps k N (partyQ pq) r M (besideFedCombined k (relayPlain k N (finEnd (G := G))) outEnd) (fun g o w => LostUnsigned k g o w) :=
  keeps_of_stepsCombinedU k N pq r M (keeps_step k N finEnd outEnd (lost 0) pq r M hG hk hkt hw64 hpq hR)
    fun d n hist w t a ht hs hg hl => by
      rcases hl with hl | hu
      · exact win_combined k N (Tables.of k r d) pq n hist w t ht hs a hl
      · rcases a with o | c | x
        · exact win_unsigned k N (Tables.of k r d) pq n hist w t ht hs hg o hu
        · exact hu.elim
        · exact hu.elim
end Refine.MoulinMajorityFull
