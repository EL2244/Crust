import HostLayer.QuietLosses
import LedgerRules.StreamingAllGames
import LedgerRules.StreamingNodeLoss
/-! The node without asks: order, delegAll, agg are lost on quiet plays. -/
namespace LedgerRules.ChainCircuits.Late
open Safe List SortingForm
open Boxed (ord)
variable [Stream] {P : Par} {Hs : Hist} {em : Bool} {cap : Option Nat} {mde : Mode}
theorem orderNQ [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (r : ready (QuietNodeDuties.kind P Hs em cap) mde = true) : ¬ QuietG (nodeN P Hs em cap) mde .order :=
  let ⟨law, du, _⟩ := h.law _ ord
  lost_Q (Y := QuietNodeDuties.kind P Hs em cap) (Variants.lvN.prof cap) h.ok h.live law du (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b e ru => by
      obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨_, _, m, u⟩ := has_S h.ok b e'
      obtain ⟨s, r, k⟩ := runs_own ru _ _ (mem_filter.2 ⟨m, rfl⟩)
      obtain ⟨_, rfl⟩ := u s r; exact freeSig k) r
theorem delegNQ {mde} (hv : P.vt.on = false) (nf : ∀ a b, sec (Hs.Nf (val symOps) a b) = false) (rp : LedgerRules.Solo (nodeN P Hs em cap) mde .reprove)
    (t : (run env (World.start _) (depositMoves (nodeN P Hs em cap Term symOps))).any (readyD (fun p => p) mde) = true) :
    ¬ QuietG (nodeN P Hs em cap) mde .delegAll := fun h => by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true _ _).1 t
  simp only [readyD, Bool.and_eq_true, Option.any_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, bne_iff_ne] at t
  obtain ⟨⟨f, t0⟩, x, hx, ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, c, hc, z, mz, sz⟩ := t
  have hn : w.nodes[0]? = some _ := pre_get (run_ok inv_start r).1.le.nodes rfl
  have won : ∀ g, winAt env w 0 _ g = true → win mde env w g = true := fun g a => Bool.and_eq_true_iff.2
    ⟨by rw [f, (fair_fair0 f).1]; simp, List.any_eq_true.2 ⟨(_, 0), List.mem_zipIdx_iff_getElem?.2 hn, a⟩⟩
  cases e : (step env w (.prove 0 0 0 x.req.cap 0 [])).bind fun w' => tryMine env w' 0 [w.packs.length] with
  | none =>
    refine Bool.eq_false_iff.1 (rp _ _ _ _ w ord r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx, ?_⟩))
    have d : 0 ∈ diskIds w x.p := by simp [diskIds]
    simp only [t1, t2, t3, t4, t5, hn, bne_iff_ne.2 t6, List.zipIdx_cons, List.zipIdx_nil, List.any_cons, List.any_nil, List.all_nil,
      List.map_nil, Option.any_some, beq_self_eq_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self, Bool.true_and,
      Bool.or_false]
    exact List.any_eq_true.2 ⟨0, d, by rw [e]; rfl⟩
  | some b =>
    obtain ⟨x', k, _, _, _, a, _, ⟨st, _, _, pr, _⟩, _⟩ := (prove_mine hn rfl hn).1 e
    cases hx.symm.trans a
    obtain ⟨_, p1, q⟩ := Option.map_eq_some_iff.1 pr
    obtain ⟨y, pr', rfl⟩ := Option.map_eq_some_iff.1 p1
    cases q
    obtain ⟨cs, hc⟩ := List.head?_eq_some_iff.1 hc
    obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (List.isEmpty_eq_false_iff.1 t8)
    obtain ⟨s, v, m, bl⟩ := prove_s pr' hc hu
    refine Bool.eq_false_iff.1 (h _ _ _ _ w ord rfl r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx,
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨t1, t2⟩, Bool.or_eq_true_iff.2 (.inr ((Option.any_eq_true _ _).2
        ⟨_, pr, List.any_eq_true.2 ⟨_, m, (Bool.not_eq_true' _).mpr (Bool.and_eq_false_iff.2 (.inl (Bool.eq_false_iff.2 fun g => ?_)))⟩⟩))⟩⟩))
    have op : Key.Open symOps P Hs (sec · = false) := ⟨fun _ _ t => sec_tag ⟨t.2.1, t.2.2.1⟩,
      fun _ _ => by unfold sec; split <;> first | rfl | (rename_i e; cases e), fun _ _ _ => rfl, fun _ => rfl, nf,
      fun on => nomatch hv.symm.trans on⟩
    refine Bool.eq_false_iff.1 (sec_known (all_app (all_app (job (low := fun _ => 0) (ss := []) op hv t7 fun _ => rfl) fun _ m => absurd m List.not_mem_nil)
      (List.forall_mem_map.2 fun i _ => ?_)) (can_iff.1 g z ?_)) sz
    · show sec (.coin (3 * w.t) i) = false
      unfold sec; split <;> first | rfl | (rename_i e; injection e; try omega)
    · show z ∈ (dWit (.s v)).words
      have : (dWit (.s v)).Cl (· ∈ (dWit (.s v)).words) := fun _ => id
      generalize (dWit (.s v)).words = l at this ⊢
      unfold dWit at this; open Key in cl_simp at this
      exact this.2.1 z (bl ▸ mz)

open Fast in
theorem aggNQ (law : Law symOps P Hs) (h : loseN P Hs = true) : ¬ QuietG (nodeN P Hs true none) mde .agg := fun q => by
  unfold loseN fastN at h; rw [srt_eq, Rf_eq _ P Hs law] at h
  obtain ⟨w, r, a, -⟩ := lose_readQ (c := nodeN P Hs true none Term symOps) h mde
  exact Bool.eq_false_iff.1 (q _ _ _ _ w Boxed.ord (by kernel_rfl) r) a
end LedgerRules.ChainCircuits.Late
