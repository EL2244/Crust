import MoulinMajority.Proof.Packed.FindRunAll
import MoulinMajority.Witness.PackedCoordinator.RunFly
import MoulinMajority.Witness.PackedCoordinator.RunStage
import MoulinMajority.Witness.Runs.HandNfM
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair}

theorem squared_ok (ht : Ok t) (hr3 : #(rH 3).audited = t.audits ∧ (rH 3).audited ⊆ range t.candidates)
    (hun : ¬ Unlucky t (values t (pointsOf t (oH t rH T δ)))) {h : RoundLog G} {v : View G} (hs : Stage t rH T δ 2 h v) :
    h.SquaresOk t (sd t rH T δ 3) := by
  have htrue := true_all ht causal trueRun (sizes _ _ ht) hr3 hun
  have hsq := (trueRun G t ht _ _ 17 (by omega) htrue hun).1
  intro g hg s hs'
  have e : h.read t 3 (sd t rH T δ 3) = (past t (γH t rH T δ) (oH t rH T δ)).read t 3 (sd t rH T δ 3) :=
    ((hs.alike (by omega) _).1 le_rfl).trans ((pastAt_alike (n := 2) le_rfl _).1 le_rfl)
  rw [e]
  exact hsq g hg s hs'

theorem told_four (hrows : (γH t rH T δ 3).rows = fun _ _ => false) (i : Party G) : (sd t rH T δ 4 i).toCoordinator = 0 := by
  simp only [sd, said, sentAt, show ¬ (4 ≤ 1) by omega, show ¬ ((4 : ℕ) = 2) by omega, show ¬ ((4 : ℕ) = 3) by omega,
    show (4 : ℕ) < 11 by omega, if_false, if_true]
  funext n
  simp [Plan.audit, hrows, cut]

theorem audit_ok (ht : Ok t) (hC : G.corrupt = ∅) (hrows : (γH t rH T δ 3).rows = fun _ _ => false) (h : RoundLog G)
    (v : View G) (hv : v.broadcast = γH t rH T δ 3) :
    (h.audit t v.broadcast (sd t rH T δ 4)).1 = [] ∧ (h.audit t v.broadcast (sd t rH T δ 4)).2 := by
  refine ⟨List.filter_eq_nil_iff.2 fun i _ => by simp [hC], ?_⟩
  have h0 : (fun i => (sd t rH T δ 4 i).toCoordinator) = fun _ => 0 := funext (told_four hrows)
  have hsz := (sizes _ _ ht).sizes
  have hcard : t.f + 1 ≤ #t.signers := by omega
  obtain ⟨c, hc⟩ := fit_zero_some G.point t.signers t.f
  have hc0 : c 0 = 0 := fit_zero_at _ _ (((ht.setup.2 t.committee).1.injOn).mono fun a ha => ht.task.1 (hsz.2.2.2.2.2.2.1 ha))
    (fun a _ => (ht.setup.1 a).2) _ hcard (fun _ _ => rfl) hc
  refine ⟨c, by rw [h0]; exact hc, fun g _ => ?_⟩
  simp [hv, hrows, hc0]
  positivity

theorem word_ok {h : RoundLog G} {v : View G} (hs : Stage t rH T δ 6 h v) (A : Mat) :
    h.word t A = (pastAt t rH T δ 6).word t A := by
  obtain ⟨y1, e1, -⟩ := hs.get 1 (by omega)
  obtain ⟨y2, e2, hy2⟩ := hs.get 2 (by omega)
  obtain ⟨y5, e5, -⟩ := hs.get 5 (by omega)
  have r6 := (alike_of (rH := rH) (T := T) (δ := δ) (h := h) (h' := pastAt t rH T δ 6) (n := 6) (by omega)
    (fun _ => ⟨_, _, e1, pastAt_get t rH T δ (by omega)⟩)
    (fun _ => ⟨_, _, _, _, e2, pastAt_get t rH T δ (by omega), hy2⟩) (sd t rH T δ 6)).1 (by omega)
  have hdy : h.roundingSum t = (pastAt t rH T δ 6).roundingSum t := by
    funext n; simp only [RoundLog.roundingSum, e2, pastAt_get t rH T δ (show 2 < 6 by omega), Option.elim]
  simp only [RoundLog.word, hdy, e2, e5, pastAt_get t rH T δ (show 2 < 6 by omega), pastAt_get t rH T δ (show 5 < 6 by omega),
    Option.elim, hy2, r6, Nat.reduceAdd]

theorem γH_word {n : ℕ} (hn : n + 1 ≤ 17) (h11 : n + 1 ≠ 11) : (γH t rH T δ (n + 1)).word = (rH (n + 1)).word := by
  rw [γH, γOf, build_fst_le t rH T _ le_rfl hn, build_fst_new]
  simp only [replyOf, if_neg h11]

theorem clear_ok (ht : Ok t) (hg : Goes t (γH t rH T δ) 17) {h : RoundLog G} {v : View G} (hs : Stage t rH T δ 10 h v) :
    h.clear t (sd t rH T δ 11) = (γH t rH T δ 11).word := by
  have hp : past t (γH t rH T δ) (oH t rH T δ) = past t (build t rH T (dithOf t δ) 10).1 (build t rH T (dithOf t δ) 10).2 := by
    unfold γH oH γOf oOf
    rw [past_stage ht causal (show 3 ≤ 17 by omega) (show 2 ≤ 17 by omega),
      past_stage ht causal (show 3 ≤ 10 by omega) (show 2 ≤ 10 by omega)]
  have hs11 : sd t rH T δ 11 = said t (build t rH T (dithOf t δ) 10).1 (build t rH T (dithOf t δ) 10).2 11 :=
    funext fun j => said_stage ht causal (by omega) (by omega) (by omega) (hg.mono (by omega)) j
  have hw : (γH t rH T δ 11).word = (past t (γH t rH T δ) (oH t rH T δ)).clear t (sd t rH T δ 11) := by
    rw [γH, γOf, build_fst_le t rH T _ (m := 11) (n := 11) le_rfl (by omega), show (11 : ℕ) = 10 + 1 from rfl, build_fst_new]
    simp only [replyOf, if_true]
    rw [← hp, ← hs11]; rfl
  rw [hw]
  have e := ((hs.alike (by omega) (sd t rH T δ 11)).1 (by omega)).trans ((pastAt_alike (n := 10) (by omega) _).1 (by omega))
  simp only [RoundLog.clear, e]

theorem viewP_p (hC : G.corrupt = ∅) {h : RoundLog G} {n : ℕ} (a : CorruptReply G) (r : Broadcast G)
    (hgv : h.gives t (n + 1) (sd t rH T δ (n + 1)) = (pastAt t rH T δ n).gives t (n + 1) (sd t rH T δ (n + 1))) :
    (viewP t h n a (sd t rH T δ (n + 1)) r).priv = (hv t rH T δ n).priv := by
  funext j
  simp [viewP, formReply, hv, hC, hgv]
end MoulinMajority.Packed.CoordinatorWitness.Run
