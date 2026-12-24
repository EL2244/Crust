import LedgerRules.AllGames
import LedgerRules.SignThenProveLosses
/-! With the thin job (V only), the soft game delegAll is lost: L needs the blinds. -/
namespace LedgerRules.ChainCircuits.Late
open Safe List SortingForm
open Boxed (ord)
variable {P : Par} {Hs : Hist} {em : Bool}
theorem deleg_ofB [SvOrd] {mde} (hv : P.vt.on = false) (nf : ∀ a b, sec (Hs.Nf (val symOps) a b) = false) (rp : LedgerRules.Solo (nodeHE P Hs em false) mde .reprove)
    (t : (run env (World.start _) (depositMoves (nodeHE P Hs em false Term symOps))).any (readyD (Plan.fin symOps P) mde) = true) :
    ¬ LedgerRules.Solo (nodeHE P Hs em false) mde .delegAll := fun h => by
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
    obtain ⟨y, pr', q⟩ := Option.map_eq_some_iff.1 pr
    cases q
    obtain ⟨cs, hc⟩ := List.head?_eq_some_iff.1 hc
    have m0 : _ ∈ (Plan.fin symOps P x.plan).links symOps P := mem_map_of_mem (a := ((c, c), 0)) (by simp [hc])
    have m := mem_append_right ((y.2.1.filter noS).map stepB) (mem_map_of_mem (f := fun z : FactW Term × WitW Term => (Step.own z.1 z.2 : Step _ _ (OpB Term)))
      ((mem_flatMap (f := rowsB symOps)).2 ⟨_, m0, .head _⟩))
    refine Bool.eq_false_iff.1 (h _ _ _ _ w ord r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx,
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨t1, t2⟩, Bool.or_eq_true_iff.2 (.inr ((Option.any_eq_true _ _).2
        ⟨_, pr, List.any_eq_true.2 ⟨_, m, (Bool.not_eq_true' _).mpr (Bool.and_eq_false_iff.2 (.inl (Bool.eq_false_iff.2 fun g => ?_)))⟩⟩))⟩⟩))
    have op : Key.Open symOps P Hs (sec · = false) := ⟨fun _ _ t => sec_tag ⟨t.2.1, t.2.2.1⟩,
      fun _ _ => by unfold sec; split <;> first | rfl | (rename_i e; cases e), fun _ _ _ => rfl, fun _ => rfl, nf,
      fun on => nomatch hv.symm.trans on⟩
    refine Bool.eq_false_iff.1 (sec_known (all_app (all_app (all_app (job (low := fun _ => 0) (ss := []) op hv t7 fun _ => rfl) fun _ m => absurd m List.not_mem_nil) fun _ m => absurd m List.not_mem_nil)
      (List.forall_mem_map.2 fun i _ => ?_)) (can_iff.1 g z ?_)) sz
    · show sec (.coin (3 * w.t) i) = false
      unfold sec; split <;> first | rfl | (rename_i e; injection e; try omega)
    · exact mem_append_right _ <| mem_append_left _ (mem_append_right _ (mem_append_left _ (dq_ws (Q := (· ∈ (Doc.ws c.blinds).words)).1 (fun _ => id) z mz)))
theorem deleg_lostB (s : Sw) (mde) : ¬ Meets (nodeHE s.par (hGap s.par s.two s.rows) true false) mde .delegAll ∧
    ¬ Meets (@nodeHE endOrd s.par (hQuad s.par s.two false 13 8 16384).ended true false) mde .delegAll :=
  have sm : s.par.maxN < 32768 := by obtain ⟨_ | _, _, _, _⟩ := s <;> exact (by decide : 4095 < 32768)
  ⟨fun k => deleg_ofB (nv s.ok) (fun _ _ => rfl) ((solo_iff).2 (Variants.CoreGames.node_B sm s.ok.ok s.ok.toLive s.ok.lag _ nofun))
    (by clear k sm; obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> cases mde <;> decide +kernel) ((solo_iff).2 k),
   fun k => @deleg_ofB _ _ _ endOrd _ (nv s.ok) (fun _ _ => rfl) ((solo_iff).2 (Variants.CoreGames.node_Bb sm (s.quadOk false _) _ nofun))
    (by clear k sm; obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> cases mde <;> decide +kernel) ((solo_iff).2 k)⟩
end LedgerRules.ChainCircuits.Late
#print axioms LedgerRules.ChainCircuits.Late.deleg_lostB
