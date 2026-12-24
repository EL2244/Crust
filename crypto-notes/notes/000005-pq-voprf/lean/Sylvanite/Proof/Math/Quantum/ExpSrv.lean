import Sylvanite.Proof.Math.Quantum.ExpHand
/-! The server's calls and the extractor's own calls in the two searches. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (E : (C.suite N).cl.Thin) {u : ℕ} {M : Reg Bytes} {α : Type}
  (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (g : (C.suite N).SymQ → (C.suite N).P.F)
  (τ : ∀ x, EntR (C.suite N) u x) (Hc : ∀ q, (C.suite N).cl.R q) (H : ∀ q, R₂ C N q)
  (Hr : ∀ q, T.β.SideR q) (ctx : ClSt (C.suite N).H → (C.suite N).P.FullKey) (i : Fin u) (two : Bool)

variable {La : Log E.T E.TD} {Lb : Log (HC (C.suite N) u) (RC (C.suite N) u)}
  {L : Log (In E u) (InR E u)}

theorem wp_perform_κT {γ} [Fintype γ] (A : γ → Lin (Bas E.TD (M.on (dTree T E M)))) (h st n V F ψ) :
    wp ((perform (M := regX T E M) A h).sim (κT T E K G g τ H i two) (st, .inl (n, V, Lb))) F ψ =
      ∑ a, F (a, st, .inl (n, V, Lb)) (inner (A a) ψ) := by
  erw [perform, sim_query, wp_bind, wp_κT_act]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((Fintype.equivFin γ).symm.sum_comp _)
  exact congrArg (F _) (onW_toMatrix (i := Classical.decEq _) _ ψ)

theorem wp_tAt_κT {γ} (c : Comp E.TQ E.TR γ) (La st n V F ψ) :
    wp ((CProg.run (c.sim (E.tAt (M := regF T M) Hc) La)).sim (κT T E K G g τ H i two)
      (st, .inl (n, V, Lb))) F ψ =
    wp (liftK (M := M) (c.sim (E.tK Hc) La)) (fun o => F (o, st, .inl (n, V, Lb))) ψ := by
  induction c generalizing La ψ with
  | pure a => rfl
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b La ψ)
  | query x k ih =>
    erw [sim_query, sim_query, CProg.run_bind, sim_bind, wp_bind, liftK, subst_bind, wp_bind]
    rcases x with q | t | m
    · exact ih _ _ ψ
    · simp only [ProofSys.Thin.tAt, ProofSys.Thin.tK, peekC, cpeek, AP.compile]
      cases La.get t with
      | some r => exact ih _ _ ψ
      | none =>
        dsimp only
        split_ifs
        · erw [CProg.run_map, CProg.run_map, wp_sim_map, wp_sim_map, CProg.run_cop, COp.run,
            wp_perform_κT, subst_map, wp_map, wp_liftK_measure]
          exact Finset.sum_congr rfl fun o _ => by cases o <;> exact ih _ _ _
        · exact tsum_congr fun b => congrArg _ (ih _ _ ψ)
    · erw [ProofSys.Thin.tAt, CProg.run_map, wp_sim_map, CProg.run_cop]
      refine (wp_sim_map ..).trans ((wp_perform_κT T E K G g τ H i two _ _ st n V _ ψ).trans ?_)
      refine Eq.trans (Finset.sum_congr rfl fun o _ => ih _ _ _) (Eq.symm ?_)
      refine (congrArg (wp · _ ψ) ((liftK_map ..).trans (congrArg _ (liftK_map ..)))).trans ?_
      exact (wp_map ..).trans ((wp_map ..).trans (wp_liftK_measure ..))

/-- The extractor's own calls on strings. -/
noncomputable def ownS : ∀ x : E.TQ, EM T E u M (E.TR x)
  | .inl q => strs T E (T.β.read (.inl (.inr (.inl q))))
  | .inr (.inl t) => peekT T E t
  | .inr (.inr m) => measT T E m

theorem krel_own {γ} (c : Comp E.TQ E.TR γ) (h : Quantum.Both La Lb L) :
    KRel (un T E K) (fun o o' => o.1 = o'.1 ∧ Quantum.Both o.2 Lb o'.2.1)
      (liftK (M := M) (c.sim (E.tK Hc) La))
      ((c.subst (ownS T E)).sim (kS T E g τ Hc H Hr) (L, ())) := by
  rw [liftK, subst_sim, sim_subst]
  refine KRel.sim (I := fun La (s : LE E u) => Quantum.Both La Lb s.1) ?_ c h
  rintro (q | t | m) La s h
  · exact (KRel.pure (a := (Hc q, La)) (a' := (Hc q, s)) ⟨rfl, h⟩).congr (fun _ _ => rfl) fun F ψ =>
      (wp_strs ..).trans (by rw [eval_read_strOf, ex_pure]; rfl)
  · exact ((krel_peek h t).map (f := id) (f' := fun o => (o.1, o.2, ())) fun _ _ h => h).congr
      (fun _ _ => (wp_map ..).symm) fun F ψ => (wp_peekT ..).trans (wp_map ..).symm
  · refine ((krel_measA h (f := (Sum.inl : _ → E.Tab ⊕ Chunks (C.suite N))) Sum.inl_injective m).map
      (f := (·, La)) (f' := fun o => (Sum.elim id (fun _ => m fun _ => none) o, s)) ?_).congr
      (fun _ _ => congrArg (wp · _ _) (liftK_map ..)) fun F ψ => ?_
    · rintro a _ rfl; exact ⟨rfl, h⟩
    · erw [ownS, measT, wp_sim_map, wp_op, wp_map, wp_map]

theorem krel_askC (p) (h : Quantum.Both La Lb L) :
    KRel (un T E K) (fun o o' => o.1 = o'.1 ∧ Quantum.Both La o.2 o'.2.1)
      (cread (M := regB T E K M) p Lb) ((askC T E p).sim (kS T E g τ Hc H Hr) (L, ())) :=
  ((krel_read h p).map (f := id) (f' := fun o => (o.1, o.2, ())) fun _ _ h => h).congr
    (fun _ _ => (wp_map ..).symm) fun _ _ => (wp_askC ..).trans (wp_map ..).symm

theorem krel_srv (y : IQ (C.suite N) u) (V) (h : Quantum.Both La Lb L) :
    KRel (un T E K) (fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ Quantum.Both La o.2.2 o'.2.2.1)
      (hT (M := M) T E K G g τ H i (.srv y) (V, Lb))
      (hS T E K G g τ Hc H Hr ctx i (.inr y) (V, L, ())) := by
  have p : ∀ {γ} (a : γ) (V : VL C N u), KRel (un (M := M) T E K)
      (fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ Quantum.Both La o.2.2 o'.2.2.1)
      (pure (a, V, Lb)) (pure (a, V, L, ())) := fun a V => .pure ⟨rfl, rfl, h⟩
  cases y with
  | ht x => exact (p _ V).congr (fun _ _ => rfl) fun _ _ =>
      (wp_map ..).trans ((wp_sim_map ..).trans (wp_entryM ..))
  | out x => exact (p _ V).congr (fun _ _ => rfl) fun _ _ =>
      (wp_map ..).trans ((wp_sim_map ..).trans (wp_entryM ..))
  | reveal => exact p _ V
  | sym j q =>
    by_cases e : j = i
    · refine (p (g q) V).congr (fun _ _ => ?_) fun _ _ => ?_
      · simp only [hT, kcomp, Suite.QPrf.exec, if_pos e]; rfl
      · simp only [hS, kcomp, execF, if_pos e]
        exact (wp_map ..).trans ((wp_sim_map ..).trans ((wp_symsM ..).trans (ex_pure ..)))
    · refine (p (G j q) V).congr (fun _ _ => ?_) fun _ _ => ?_
      · simp only [hT, kcomp, Suite.QPrf.exec, if_neg e]; rfl
      · simp only [hS, kcomp, execF, if_neg e]; rfl
  | hc s x c =>
    refine ((krel_askC T E K g τ Hc H Hr (x.pt c) h).map (f := fun o => (o.1, V, o.2))
      (f' := fun o => (o.1, V, o.2)) fun _ _ h => ⟨h.1, rfl, h.2⟩).congr (fun _ _ => ?_) fun _ _ => ?_
    · erw [wp_map, wp_sim_map, sim_ask, wp_map]; rfl
    · exact (wp_map ..).trans ((wp_sim_map ..).trans (wp_map ..).symm)
  | hide s x => exact KRel.sample _ fun d => p d _
  | unveil x c =>
    simp only [hT, hS, kcomp, Suite.QPrf.exec, execF]
    cases V.lookup x with
    | none => exact KRel.pure ⟨trivial, rfl, h⟩
    | some d => exact KRel.pure ⟨trivial, rfl, h.consB _ _⟩

theorem sum_readOut {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {M : Reg Q} (t : M.W → ℝ≥0∞) (ψ : Vec (Bas R M)) :
    ∑ j : Fin (Fintype.card M.W), t ((Fintype.equivFin _).symm j) *
      nsq (onW ((Instr.readOut M.W).K j) ψ) = wsq (fun b => t b.1) ψ := by
  simp only [onW_basis, nsq, wsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (Fintype.equivFin M.W b.1)] <;> simp +contextual [proj, eq_comm]

theorem wp_fin₁ (x s ψ) : wp (finT (M := M) T E K g τ H i false x s) (Quantum.out ind) ψ =
    wsq (fun b => Ex ((test1 K (etaOf τ) i (some x) b.1).eval g) ind) ψ := by
  erw [finT, wp_map, finP, if_neg nofun, sim_bind, wp_bind, sim_ask]
  exact (Finset.sum_congr rfl fun j _ => (wp_syms ..).trans (ex_mul_const ..)).trans
    (sum_readOut (M := (Suite.QPrf.reg K (regX T E M)).left)
      (fun w => Ex ((test1 K (etaOf τ) i (some x) w).eval g) ind) ψ)

theorem wsq_const {B} [Fintype B] (c : ℝ≥0∞) (ψ : Vec B) : wsq (fun _ => c) ψ = c * nsq ψ := by
  simp only [wsq, nsq, Finset.mul_sum]

theorem wp_out_testE (s c) (L : LE E u) (ψ) :
    wp (Prod.fst <$> (testE (M := M) T E K i s c).sim (kS T E g τ Hc H Hr) L) (Quantum.out ind) ψ =
      Ex ((testHit K (etaOf τ) i s c).eval g) ind * nsq ψ :=
  (wp_map ..).trans ((wp_testE ..).trans (ex_mul_const ..))

theorem wp_fin₂ (x s ψ) : wp (finT (M := M) T E K g τ H i true x s) (Quantum.out ind) ψ =
    wp (cmeas (M := regB T E K M) (knownChunks (some x)) s.2)
      (fun l φ => Ex ((test2 i (some x) l).eval g) ind * nsq φ) ψ := by
  refine (wp_map ..).trans ?_
  rw [finP, if_pos rfl]
  refine (congrArg (wp · _ ψ) (sim_bind ..)).trans ((wp_bind ..).trans ?_)
  refine (congrArg (wp · _ ψ) (sim_ask ..)).trans ?_
  exact (wp_map ..).trans (congrArg (wp _ · ψ) (funext fun l => funext fun φ =>
    (wp_syms ..).trans (ex_mul_const ..)))

theorem fin_hide (h : Quantum.Both La Lb L) (s x V ψ) :
    wp (finT (M := M) T E K g τ H i true (.srv (.hide s x)) (V, Lb)) (Quantum.out ind) ψ =
    wp (finS T E K g τ Hc H Hr i true (.inr (.hide s x)) (V, L, ())) (Quantum.out ind)
      (un T E K ψ) := by
  rw [wp_fin₂, finS, wp_map, finalE]
  split_ifs with c
  · rw [sim_bind, wp_bind]
    refine Eq.trans ?_ ((wp_op ..).trans (wp_map ..)).symm
    refine krel_measB h (f := (Sum.inr : _ → E.Tab ⊕ Chunks (C.suite N))) Sum.inr_injective
      (knownChunks (RR := RR C N) (M := regX T E M) (some (.srv (.hide s x)))) _ _ ?_ ψ
    rintro l _ φ rfl
    refine Eq.trans ?_ ((wp_sim_map ..).trans (wp_symsM ..)).symm
    rw [test2, if_pos c, eval_map, ex_map, ← ex_mul_const]
    simp only [Quantum.out, nsq_unn]; rfl
  · rw [wp_cmeas]
    refine (Finset.sum_eq_zero fun l _ => ?_).trans (by simp [Quantum.out, ind])
    rw [test2, if_neg c]
    simp [ex_pure, ind]

theorem srv_rel (y : IQ (C.suite N) u) (a a') (h : RelH E La a a') :
    XRel Sum.getRight? (un T E K) Sum.getRight? (RelH E La)
      (haltT (M := M) T E K G g τ H i two (.srv y) a)
      (haltS T E K G g τ Hc H Hr ctx i two (.inr y) a') := by
  obtain ⟨n, V, Lb, L, rfl, rfl, h⟩ := h
  have hw : wT (M := M) T E two (.srv y) = wStop (M := M) T two (.inr y) := by
    cases two <;> cases y <;> rfl
  by_cases go : wT (M := M) T E two (.srv y) = 0 ∨ n ≠ 0
  · rw [haltT, haltS, halt_go go, halt_go (hw ▸ go), hw]
    refine ((krel_srv T E K G g τ Hc H Hr ctx i y V h).map ?_).xrel
    rintro ⟨a, V, Lb⟩ ⟨_, _, L, _⟩ ⟨rfl, rfl, h⟩
    exact ⟨rfl, _, V, Lb, L, rfl, rfl, h⟩
  obtain ⟨e, rfl⟩ : wT (M := M) T E two (.srv y) ≠ 0 ∧ n = 0 := by simpa [not_or] using go
  intro F F' hF hF' _ ψ
  rw [haltT, haltS, wp_halt_stop _ _ _ (keeps_idleT T E K) e _ hF,
    wp_halt_stop _ _ _ (keeps_idleS T E) (hw ▸ e) _ hF']
  cases two <;> rcases y with _ | _ | _ | _ | ⟨s, x, c⟩ | ⟨s, x⟩ | _ <;> try exact absurd rfl e
  · rw [wp_fin₁]
    exact (wsq_const (Ex ((testHit K (etaOf τ) i s (hcIn K x c)).eval g) ind) ψ).trans
      ((wp_out_testE T E K g τ Hc H Hr i s (hcIn K x c) (L, ()) _).trans
        (congrArg _ nsq_unn)).symm
  · exact fin_hide T E K g τ Hc H Hr i h s x V ψ

end Sylvanite.Final.QPrf
