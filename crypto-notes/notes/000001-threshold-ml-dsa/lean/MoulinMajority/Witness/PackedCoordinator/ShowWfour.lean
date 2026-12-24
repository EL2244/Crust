import MoulinMajority.Witness.PackedCoordinator.RunFly
import MoulinMajority.Witness.PackedCoordinator.ShowPass
import MoulinMajority.Witness.PackedCoordinator.ShowWthree
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair} {i : Party G} {Δ : Vals}

theorem squaredW {h : RoundLog G} {v : View G} (hs : StageW t rH T δ i Δ 2 h v)
    (hsq : (pastM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ).SquaresOk t
      (saidM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ 3)) :
    h.SquaresOk t (sW t rH T δ i Δ 3) := by
  intro g hg s hs'
  have e : h.read t 3 (sW t rH T δ i Δ 3) =
      (pastM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ).read t 3 (sW t rH T δ i Δ 3) :=
    ((hs.alike (by omega) _).1 le_rfl).trans ((pastW_alike (n := 2) le_rfl _).1 le_rfl)
  rw [e]
  exact hsq g hg s hs'

theorem auditW (hG : G.Ok) (ht : Ok t) (hs : Sized t) (hR : ∀ j ∈ G.corrupt, j ∉ t.rounders) {γ : ℕ → Broadcast G}
    {o : Party G → PartyState G} (hr : (γ 3).rows = fun _ _ => false) (h : RoundLog G) :
    (h.audit t (γ 3) (saidM t γ o i 11 Δ 4)).1 = [] ∧ (h.audit t (γ 3) (saidM t γ o i 11 Δ 4)).2 := by
  refine ⟨List.filter_eq_nil_iff.2 fun j _ => ?_, ?_⟩
  · simp only [decide_eq_true_eq, not_and, mem_inter]
    intro ⟨h1, h2⟩; exact absurd h1 (hR j h2)
  · rw [saidM_off (by decide)]
    have h0 : (fun j => (said t γ o 4 j).toCoordinator) = fun _ => 0 := funext (said4_told hr)
    have hcard : t.f + 1 ≤ #t.signers := by have := hs.sizes.2.2.2.2.2.1; omega
    have hsub : t.signers ⊆ G.members t.committee := fun a ha => ht.task.1 (hs.sizes.2.2.2.2.2.2.1 ha)
    obtain ⟨c, hc⟩ := fit_zero_some G.point t.signers t.f
    have hc0 : c 0 = 0 := fit_zero_at _ _ (((hG.2 t.committee).1.injOn).mono fun a ha => hsub ha) (fun a _ => (hG.1 a).2) _
      hcard (fun _ _ => rfl) hc
    refine ⟨c, by rw [h0]; exact hc, fun g _ => ?_⟩
    simp [hr, hc0]
    positivity

theorem wordW {h : RoundLog G} {v : View G} (hs : StageW t rH T δ i Δ 6 h v) (A : Mat) :
    h.word t A = (pastW t rH T δ i Δ 6).word t A := by
  obtain ⟨y1, e1, -, -⟩ := hs.get 1 (by omega)
  obtain ⟨y2, e2, hy2, -⟩ := hs.get 2 (by omega)
  obtain ⟨y5, e5, -, -⟩ := hs.get 5 (by omega)
  have r6 := (readsAlike G t h (pastW t rH T δ i Δ 6) 6 (sW t rH T δ i Δ 6) (sW t rH T δ i Δ 6) (by omega)
    (fun _ k _ => by rw [e1, pastW_get t rH T δ i Δ (show 1 < 6 by omega)]; rfl)
    (fun _ => by rw [e2, pastW_get t rH T δ i Δ (show 2 < 6 by omega)]; exact hy2) fun _ _ => ⟨rfl, rfl⟩).1 (by omega)
  have hdy : h.roundingSum t = (pastW t rH T δ i Δ 6).roundingSum t := by
    funext n; simp only [RoundLog.roundingSum, e2, pastW_get t rH T δ i Δ (show 2 < 6 by omega), Option.elim]
  simp only [RoundLog.word, hdy, e2, e5, pastW_get t rH T δ i Δ (show 2 < 6 by omega), pastW_get t rH T δ i Δ (show 5 < 6 by omega),
    Option.elim, hy2, r6, Nat.reduceAdd]
theorem clearW (ht : Ok t) (hg : Goes t (γW t rH T δ i Δ) 10) {h : RoundLog G} {v : View G} (hs : StageW t rH T δ i Δ 10 h v) :
    h.clear t (sW t rH T δ i Δ 11) = (γW t rH T δ i Δ 11).word := by
  have hs11 : sW t rH T δ i Δ 11 =
      saidM t (buildM t rH T (dithOf t δ) i Δ 10).1 (buildM t rH T (dithOf t δ) i Δ 10).2 i 11 Δ 11 :=
    funext fun j => saidM_stage ht causal (show 1 ≤ 11 by omega) (by omega) (hg.mono (by omega)) j
  have hp : pastM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ =
      pastM t (buildM t rH T (dithOf t δ) i Δ 10).1 (buildM t rH T (dithOf t δ) i Δ 10).2 i 11 Δ :=
    pastM_stage ht causal (show 3 ≤ 10 by omega) (by omega)
  have hγ : γW t rH T δ i Δ 11 =
      replyM t rH i Δ (buildM t rH T (dithOf t δ) i Δ 10).1 (buildM t rH T (dithOf t δ) i Δ 10).2 11 :=
    γM_fin (show 1 ≤ 11 by omega) (show 11 ≤ 17 by omega)
  have hw : (γW t rH T δ i Δ 11).word = (pastM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ).clear t (sW t rH T δ i Δ 11) := by
    rw [hγ, hp, hs11]; rfl
  rw [hw]
  have e := ((hs.alike (by omega) (sW t rH T δ i Δ 11)).1 (by omega)).trans ((pastW_alike (n := 10) (by omega) _).1 (by omega))
  simp only [RoundLog.clear, e]

theorem viewP_pW {h : RoundLog G} {n : ℕ} (a : CorruptReply G) (ha : a.streams = 0) (hsp : ∀ j, a.spoil j = ∅) (r : Broadcast G)
    (hgv : h.gives t (n + 1) (sW t rH T δ i Δ (n + 1)) = (pastW t rH T δ i Δ n).gives t (n + 1) (sW t rH T δ i Δ (n + 1))) :
    (Run.viewP t h n a (sW t rH T δ i Δ (n + 1)) r).priv = (hvW t rH T δ i Δ n).priv := by
  funext j
  simp [Run.viewP, formReply, hvW, ha, hsp, hgv]
  rfl

theorem formed_rW (ht : Ok t) (hold : t.parties = univ) {n : ℕ} (hn : n + 1 ≤ 17) (hg : Goes t (γW t rH T δ i Δ) n)
    (a : CorruptReply G) (r : Broadcast G) (hr : r = { rH (n + 1) with word := (γW t rH T δ i Δ (n + 1)).word }) :
    (formReply t false a (sW t rH T δ i Δ (n + 1)) r).broadcast = γW t rH T δ i Δ (n + 1) := by
  have hfin : γW t rH T δ i Δ (n + 1) =
      replyM t rH i Δ (buildM t rH T (dithOf t δ) i Δ n).1 (buildM t rH T (dithOf t δ) i Δ n).2 (n + 1) := by
    show γM t rH T (dithOf t δ) i Δ (n + 1) = _
    rw [γM_fin (by omega) hn, Nat.add_sub_cancel]
  have hs : sW t rH T δ i Δ (n + 1) =
      saidM t (buildM t rH T (dithOf t δ) i Δ n).1 (buildM t rH T (dithOf t δ) i Δ n).2 i 11 Δ (n + 1) :=
    funext fun j => by
      have := saidM_stage (r := rH) (T := T) (δ := dithOf t δ) (i := i) (Δ := Δ) ht causal (show 1 ≤ n + 1 by omega)
        hn (by simpa using hg) j
      simpa using this
  subst hr
  rw [hfin]
  simp only [formReply, replyM, hs, hold, if_neg ht.packed, mem_univ, true_and, Bool.false_eq_true, not_false_eq_true, if_true]
end MoulinMajority.Packed.CoordinatorWitness.Show
