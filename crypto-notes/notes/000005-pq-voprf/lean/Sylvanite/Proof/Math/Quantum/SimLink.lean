import Sylvanite.Proof.Math.Quantum.SimStr
/-! Game R4 behind the thin extractor is game R4 on strings. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {E : (C.suite N).cl.Thin} {M : Reg Bytes} {α : Type}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey}

section Steps
variable (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (Z : Outs (C.suite N) u)
  (Hc : ∀ q, (C.suite N).cl.R q) (H : ∀ q, R₂ C N q) (Hr : ∀ q, T.β.SideR q)

variable (T E M Pt) in
noncomputable abbrev kL := kGate (M := E.reg (R₂ C N) (regF T M)) K G Pt Z H
variable (T E M u) in
noncomputable abbrev un := unn (M := regF T M) (D₂ := (regF T M).D.toRight)
  (Rb := R1 (C.suite N) u) (Ra := E.TD) (splits T u E M)
variable (E) in
/-- A program of the simulator on fixed functions. -/
noncomputable def onR (m : SimM T u E M α) (L : Log (In E u) (InR E u)) :
    KProg (Bas (InR E u) ((regF T M).on (inD T u E M))) (α × Log (In E u) (InR E u)) :=
  (fun o => (o.1, o.2.1)) <$> m.sim (krausAt T E (strOf T Hc H Hr) Z) (L, ())

variable {K G Z Hc H Hr} {β : Type}

theorem onR_bind (m : SimM T u E M α) (k : α → SimM T u E M β) (L) : onR E Z Hc H Hr (m >>= k) L =
    onR E Z Hc H Hr m L >>= fun o => onR E Z Hc H Hr (k o.1) o.2 := by
  simp only [onR, sim_bind, _root_.map_bind, bind_map_left]

theorem onR_map (m : SimM T u E M α) (f : α → β) (L) : onR E Z Hc H Hr (f <$> m) L =
    (fun o => (f o.1, o.2)) <$> onR E Z Hc H Hr m L := by
  simp only [onR, sim_map, Functor.map_map]

theorem wp_onR_map (m : SimM T u E M α) (f : α → β) (L F ψ) : wp (onR E Z Hc H Hr (f <$> m) L) F ψ =
    wp (onR E Z Hc H Hr m L) (fun o => F (f o.1, o.2)) ψ := by rw [onR_map, wp_map]

theorem wp_onR_bind (m : SimM T u E M α) (k : α → SimM T u E M β) (L F ψ) :
    wp (onR E Z Hc H Hr (m >>= k) L) F ψ =
      wp (onR E Z Hc H Hr m L) (fun o => wp (onR E Z Hc H Hr (k o.1) o.2) F) ψ := by
  rw [onR_bind, wp_bind]

theorem wp_strs (c : Comp Bytes (RB Bytes Block) α) (L F ψ) :
    wp (onR (M := M) E Z Hc H Hr (strs T E c) L) F ψ =
      Ex (c.eval (strOf T Hc H Hr)) fun a => F (a, L) ψ := by
  induction c with
  | pure a => exact (ex_pure a fun a => F (a, L) ψ).symm
  | sample p k ih => exact (ex_congr _ fun b _ => ih b).trans (ex_bind ..).symm
  | query x k ih =>
    rw [strs, subst_query, eval_query]
    erw [wp_onR_bind]
    refine Eq.trans ?_ (ih _)
    simp only [onR, callM, MProg.call, sim_ask, krausM, wp_map, wp_coin, ex_pure]
    rfl

theorem wp_read (q L F ψ) : wp (onR (M := M) E Z Hc H Hr (strs T E (T.β.read q)) L) F ψ =
    F (zOf Hc H q, L) ψ := by rw [wp_strs, T.β.eval_read_toLocal, ex_pure]

theorem wp_buy (p L F ψ) : wp (onR (T := T) (M := M) E Z Hc H Hr (buy T E p) L) F ψ =
    F (some (Z p), L) ψ := by
  simp only [onR, buy, callM, MProg.call, sim_ask, krausM, wp_map, wp_coin, ex_pure]; rfl

theorem wp_readH1 (p L F ψ) : wp (onR (T := T) (M := M) E Z Hc H Hr (readH1 T E p) L) F ψ =
    wp (cread (.inr p) L) F ψ := by
  simp only [onR, readH1, opM, MProg.op, sim_ask, krausM, wp_map]; rfl

theorem wp_peekT (t L F ψ) : wp (onR (T := T) (M := M) E Z Hc H Hr (peekT T E t) L) F ψ =
    wp (cpeek (.inl t) L) F ψ := by
  simp only [onR, peekT, opM, MProg.op, sim_ask, krausM, wp_map]

theorem wp_meas (g L F ψ) : wp (onR (T := T) (M := M) E Z Hc H Hr (opM T E (.meas g)) L) F ψ =
    wp (cmeas g L) (fun o => F (o, L)) ψ := by
  simp only [onR, opM, MProg.op, sim_ask, krausM, wp_map]

theorem wp_queryM (m L F ψ) : wp (onR (T := T) (M := M) E Z Hc H Hr (opM T E (.query m)) L) F ψ =
    F ((), L) (cquery L (m.F (outAt (strOf T Hc H Hr) Z)) ψ) := by
  simp only [onR, opM, MProg.op, sim_ask, krausM, wp_map, wp_apply]

theorem wp_perform_kL {γ} [Fintype γ] (A : γ → Lin _) (h) (s F ψ) :
    wp ((perform A h).sim (kL T E M Pt K G Z H) s) F ψ = ∑ b, F (b, s) (inner (A b) ψ) := by
  rw [perform, wp_sim_query]
  exact Fintype.sum_equiv (Fintype.equivFin γ).symm _ _ fun j =>
    congrArg (F _) (onW_toMatrix (M := regF T M) (i := Classical.decEq _) _ ψ)

theorem wp_meas_kL (e : Part E.TD → E.Tab) (La s F ψ) :
    wp ((COp.meas (M := (regF T M).on (DA T E M)) e La).run.sim (kL T E M Pt K G Z H) s) F ψ =
      wp (liftK (M := regF T M) (cmeas e La)) (fun o => F (o, s)) ψ := by
  rw [COp.run, wp_sim_map, wp_perform_kL, cmeas, liftK_map, wp_map, wp_liftK_measure]

theorem wp_tree (c : Comp E.TQ E.TR α) (La s F ψ) :
    wp ((CProg.run (c.sim (E.tAt Hc) La)).sim (kL T E M Pt K G Z H) s) F ψ =
      wp (liftK (M := regF T M) (c.sim (E.tK Hc) La)) (fun o => F (o, s)) ψ := by
  induction c generalizing La ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b La ψ
  | query x k ih =>
    rw [sim_query, sim_query]
    erw [CProg.run_bind, wp_sim_bind, liftK, subst_bind, wp_bind]
    rcases x with q | t | e
    · exact ih _ La ψ
    · simp only [ProofSys.Thin.tAt, ProofSys.Thin.tK, peekC, cpeek, AP.compile]
      cases La.get t with
      | some r => exact ih _ La ψ
      | none =>
        dsimp only
        split
        · simp only [CProg.run_map, wp_sim_map, subst_map, wp_map]
          erw [CProg.run_cop, COp.run, wp_perform_kL, wp_liftK_measure]
          exact Finset.sum_congr rfl fun o _ => by cases o <;> exact ih ..
        · exact ex_congr _ fun b _ => ih ..
    · simp only [ProofSys.Thin.tAt, ProofSys.Thin.tK, CProg.run_map, wp_sim_map, subst_map, wp_map]
      erw [CProg.run_cop]
      exact (wp_meas_kL ..).trans (congrArg (wp _ · ψ) (funext₂ fun o φ => ih o La φ))

variable (T E) in
/-- The extractor's calls, on strings. -/
noncomputable def treeM : ∀ x : E.TQ, SimM T u E M (E.TR x)
  | .inl q => strs T E (T.β.read (.inl (.inr (.inl q))))
  | .inr (.inl t) => peekT T E t
  | .inr (.inr g) => (fun o : E.Tab ⊕ Option (Tr C N u) => o.getLeft?.getD (g fun _ => none)) <$>
      opM T E (.meas fun v => .inl (g fun t => v (.inl t)))

variable {La : Log E.T E.TD} {Lb : Log (Tr C N u) (R1 (C.suite N) u)} {L : Log (In E u) (InR E u)}

theorem krel_tree (c : Comp E.TQ E.TR α) (h : Quantum.Both La Lb L) :
    KRel (un T u E M) (fun o o' => o.1 = o'.1 ∧ Quantum.Both o.2 Lb o'.2)
      (liftK (M := regF T M) (c.sim (E.tK Hc) La)) (onR E Z Hc H Hr (c.subst (treeM T E)) L) := by
  induction c generalizing La L with
  | pure a => exact KRel.pure ⟨rfl, h⟩
  | sample p k ih => exact KRel.sample p fun b => ih b h
  | query x k ih =>
    rw [sim_query, subst_query]
    erw [liftK, subst_bind, onR_bind]
    refine KRel.bind (r := fun o o' => o.1 = o'.1 ∧ Quantum.Both o.2 Lb o'.2) ?_ ?_
    swap; · rintro ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, h⟩; exact ih a h
    rcases x with q | t | e
    · exact (KRel.pure (a' := (Hc q, L)) ⟨rfl, h⟩).congr (fun _ _ => rfl) fun _ _ => wp_read ..
    · exact (krel_peek h t).congr (fun _ _ => rfl) fun _ _ => wp_peekT ..
    · refine (KRel.map (f := (·, La)) (f' := fun o : E.Tab ⊕ Option (Tr C N u) =>
        (o.getLeft?.getD (e fun _ => none), L)) (krel_measA h Sum.inl_injective e) ?_).congr
        (fun _ _ => congrArg (wp · _ _) (liftK_map ..)) fun _ _ => ?_
      · rintro a _ rfl; exact ⟨rfl, h⟩
      · rw [treeM, wp_onR_map, wp_map]; exact wp_meas ..

theorem only_self (q) (r : (C.suite N).HR q) : only q r (.inl q) = r := update_self ..

theorem look_cons {p p' : Tr C N u} (e : p' ≠ p) (a op) : lookIn ((p, a) :: op) p' = lookIn op p' := by
  have : @BEq.beq _ instBEqOfDecidableEq p' p = false := decide_eq_false e
  unfold lookIn
  conv_lhs => unfold List.lookup
  rw [this]

theorem over_tri {z z' : Tr C N u → P.F → Option (C.suite N).H.Out} {q p v}
    (e : K.tri (QR := QR C N) (.inl q) = some (p, some v)) (h : z p v = z' p v) :
    K.over z (only q (H (.inl q))) (.inl q) = K.over z' H (.inl q) := by
  rw [(edits_over z).only]
  cases q <;> try rfl
  obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  simp only [Keys.over, hi, Option.bind_some, h]

variable {k : Kept (N := N) u} (g : k.Good Z)
include g

open Classical in
theorem krel_hash (h : Quantum.Both La Lb L) (q : (C.suite N).HQ) :
    KRel (un T u E M) (fun o o' => o.1 = o'.1 ∧ Quantum.Both La o.2 o'.2)
      (kHash K G Z H ((k.st, k.side), k.op, Lb) (.inl q))
      (onR E Z Hc H Hr (hashM T E K G k T.β.read q (H (.inl q))) L) := by
  have rd := fun p => (krel_read (sp := splits T u E M) (M := regF T M)
    (D₂ := (regF T M).D.toRight) h p).congr (fun _ _ => rfl) (wp_readH1 (Z := Z) (Hc := Hc) (H := H) (Hr := Hr) p L)
  unfold kHash hashM
  rcases e : K.tri (QR := QR C N) (.inl q) with _ | ⟨p, _ | v⟩
  · exact KRel.pure ⟨by simp only [Log.overlay, only, update_self], h⟩
  · dsimp only
    rw [onR_map]
    refine (rd p).map ?_
    rintro ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, h⟩
    exact ⟨join_congr K (η := fun _ => a) (H := H) (H' := only q _) (c := .inl q) (only_self q _).symm, h⟩
  · dsimp only
    rw [onR_bind]
    refine (rd p).bind ?_
    rintro ⟨a, _⟩ ⟨_, L'⟩ ⟨rfl, h⟩
    dsimp only
    split_ifs
    · refine (KRel.pure (a' := (K.over (fun _ _ => if Correct G p.1 (H (K.htIn (p.1, p.2.1))) a v then
        some (Z p) else none) (only q (H (.inl q))) (.inl q), L')) 
        ⟨by dsimp only; exact (Edits.only (H := H) (edits_over (K := K) _) q).symm, h⟩).congr (fun _ _ => rfl) fun _ _ => ?_
      rw [wp_onR_bind, wp_read, wp_onR_bind, wp_buy]; rfl
    · exact KRel.pure ⟨(over_tri e (by rw [g.gated]; rfl)).symm, h⟩

omit g in
theorem krel_server (h : Quantum.Both La Lb L) (c : IM (C.suite N) u α) {k : Kept (N := N) u} (g : k.Good Z) :
    KRel (un T u E M) (fun o o' => o.1 = o'.1.1 ∧ o.2 = (o'.1.2.side, o'.1.2.op) ∧ o'.1.2.Good Z ∧
      o'.2 = L) (c.sim (kWorld K G Pt Z H Lb) (k.side, k.op))
      (onR E Z Hc H Hr (c.sim (worldM T E K G T.β.read Pt) k) L) := by
  induction c generalizing k with
  | pure a => exact KRel.pure ⟨rfl, rfl, g, rfl⟩
  | sample p c ih => exact KRel.sample p fun b => ih b g
  | query x c ih =>
    rw [sim_query, sim_query]
    erw [onR_bind]
    refine KRel.bind (r := fun o o' => o.1 = o'.1.1 ∧ o.2 = (o'.1.2.side, o'.1.2.op) ∧
      o'.1.2.Good Z ∧ o'.2 = L) ?_ ?_
    swap; · rintro ⟨a, _⟩ ⟨⟨_, k⟩, _⟩ ⟨⟨⟩, ⟨⟩, g, ⟨⟩⟩; exact ih a g
    cases x with
    | ht =>
      refine (KRel.pure (a' := ((_, k), L)) ⟨rfl, rfl, g, rfl⟩).congr (fun _ _ => rfl) fun _ _ => ?_
      rw [worldM, wp_onR_map]; exact wp_read ..
    | sym => exact KRel.pure ⟨rfl, rfl, g, rfl⟩
    | out =>
      refine (KRel.pure (a' := ((_, k), L)) ⟨rfl, rfl, g, rfl⟩).congr (fun _ _ => rfl) fun _ _ => ?_
      rw [worldM, wp_onR_map, wp_buy]; rfl
    | hc =>
      refine (KRel.pure (a' := ((_, k), L)) ⟨rfl, rfl, g, rfl⟩).congr (fun _ _ => rfl) fun _ _ => ?_
      rw [worldM, wp_onR_map]; exact wp_read ..
    | hide _ x => exact KRel.sample _ fun d => KRel.pure ⟨rfl, rfl, ⟨g.paid, g.tab⟩, rfl⟩
    | unveil x c =>
      refine KRel.pure ⟨rfl, rfl, ⟨g.paid, fun q hq => ?_⟩, rfl⟩
      simp only [Side.unveil]
      split
      · exact (Log.get_cons_ne (by rintro rfl; cases hq) _ _).trans (g.tab q hq)
      · exact g.tab q hq
    | reveal gr a =>
      intro F F' hF ψ
      rw [worldM, wp_onR_bind, wp_meas, kWorld, wp_map]
      refine Eq.trans ?_ (krel_measB h Sum.inr_injective (Pt.find gr a) _ _
        (by rintro o _ φ rfl; rfl) ψ)
      rw [wp_cmeas, wp_cmeas]
      refine Finset.sum_congr rfl fun o ho => ?_
      rcases o with _ | p
      · exact hF _ ((_, k), L) _ ⟨rfl, rfl, g, rfl⟩
      obtain ⟨db, -, e⟩ := (@Finset.mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).1 ho
      have hg : Pt.grp p = gr := (Pt.pick_mem _ _ e).1
      simp only [Sum.getRight?_inr, Option.join_some, Option.filter_some, hg, decide_true, if_true]
      rw [wp_onR_bind, wp_buy]
      refine hF _ ((_, { k with op := (p, a) :: k.op, paid := (p, some (Z p)) :: k.paid }), L) _
        ⟨rfl, rfl, ⟨fun p' hp => ?_, g.tab⟩, rfl⟩
      by_cases e : p' = p
      · subst e; simp [Kept.z]
      · have e' : (p' == p) = false := by simpa using e
        simp only [Kept.z, List.lookup_cons, e']
        exact g.paid p' ((congrArg _ (look_cons e a k.op)).symm.trans hp)

omit g
variable {ctx : ClSt (C.suite N).H → (C.suite N).P.FullKey}

/-- Runs that go on give related results; the others count for nothing. -/
def Link (Z : Outs (C.suite N) u) {γ}
    (F : (γ × Log E.T E.TD × Bool) × GateSt (C.suite N) u (RR C N) →
      Vec (Bas (R1 (C.suite N) u) (reg0 u (E.reg (R₂ C N) (regF T M)))) → ℝ≥0∞)
    (F' : Option (γ × Kept (N := N) u) × Log (In E u) (InR E u) →
      Vec (Bas (InR E u) ((regF T M).on (inD T u E M))) → ℝ≥0∞) : Prop :=
  (∀ a La s φ, F ((a, La, false), s) φ = 0) ∧ (∀ L φ, F' (none, L) φ = 0) ∧
  ∀ a La Lb L (k : Kept (N := N) u) φ, Quantum.Both La Lb L → k.Good Z →
    F ((a, La, true), (k.st, k.side), k.op, Lb) φ = F' (some (a, k), L) (un T u E M φ)

include g

theorem link_typed (h : Quantum.Both La Lb L) (q) {F F'} (hF : Link (T := T) (M := M) Z F F') (ψ) :
    wp (((typedV T q).sim (E.stepAt Hc ctx) (La, true)).sim (kL T E M Pt K G Z H)
      ((k.st, k.side), k.op, Lb)) F ψ =
    wp (onR E Z Hc H Hr (readM T E K G k T.β.read (.inr q)) L)
      (fun o => F' (o.1.map (·, k), o.2)) (un T u E M ψ) := by
  have pl : ∀ c, Suite.QPrf.plain c → k.side.1.overlay H c = H c := fun c hc => by
    simp only [Log.overlay, g.tab c hc, Option.getD_none]
  rcases q with (q | q | q) | q
  · simp only [typedV, vcall, sim_ask, ProofSys.Thin.stepAt, wp_sim_map, kGate, wp_map, readM]
    erw [wp_onR_map, wp_onR_bind, wp_read]
    refine krel_hash g h q _ _ ?_ ψ
    rintro ⟨a, _⟩ ⟨_, _⟩ φ ⟨rfl, h⟩
    exact hF.2.2 _ _ _ _ _ _ h g
  · simp only [typedV, vcall, sim_ask, ProofSys.Thin.stepAt, wp_sim_map, readM]
    erw [wp_tree]
    simp only [ProofSys.Thin.tryOwn, ProofSys.Thin.tryRead]
    cases E.src q with
    | none =>
      simp only [Option.elim_none]
      erw [wp_onR_map, wp_read]
      exact hF.2.2 _ _ _ _ _ _ h g
    | some t =>
      simp only [Option.elim_some]
      erw [wp_onR_map, wp_peekT, sim_map, liftK_map, wp_map, ProofSys.Thin.tcall, sim_ask]
      refine krel_peek h t _ _ ?_ ψ
      rintro ⟨_ | a, _⟩ ⟨_, _⟩ φ ⟨⟨⟩, h⟩
      · exact (hF.1 ..).trans (hF.2.1 ..).symm
      · exact hF.2.2 _ _ _ _ _ _ h g
  all_goals
    simp only [typedV, vcall, sim_ask, ProofSys.Thin.stepAt, wp_sim_map, kGate, wp_map, readM]
    erw [wp_onR_map, wp_read]
    refine Eq.trans ?_ (hF.2.2 _ _ _ _ _ _ h g)
    exact congrArg (fun a => F ((a, La, true), _) ψ) (pl _ rfl)

theorem link_str (hs : Single T.β E) (h₁ : Singles T) (h : Quantum.Both La Lb L) (b) {F F'}
    (hF : Link (T := T) (M := M) Z F F') (ψ) :
    wp (((lowerAt T Hr (.inl (.inr (.inl b)))).sim (E.stepAt Hc ctx) (La, true)).sim
      (kL T E M Pt K G Z H) ((k.st, k.side), k.op, Lb)) F ψ =
    wp (onR E Z Hc H Hr (readM T E K G k T.β.read (.inl b)) L)
      (fun o => F' (o.1.map (·, k), o.2)) (un T u E M ψ) := by
  simp only [lowerAt, readM]
  erw [wp_onR_bind, wp_strs, eval_ask, ex_pure]
  simp only [strOf, toLocal, carve]
  cases T.β.dec b with
  | none => exact hF.2.2 _ _ _ _ _ _ h g
  | some x =>
    obtain ⟨q, i⟩ := x
    let f := fun r => (T.β.split q).symm (r, Hr (.inl q)) i
    simp only [Option.elim_some]
    erw [sim_map, wp_sim_map]
    refine (link_typed (Hr := Hr) g h q (F := fun o => F ((f o.1.1, o.1.2), o.2)) (F' := fun o => F' (o.1.map (Prod.map f id), o.2))
      ⟨fun _ _ _ _ => hF.1 .., fun _ _ => hF.2.1 .., fun _ _ _ _ _ _ h g => hF.2.2 _ _ _ _ _ _ h g⟩
      ψ).trans ?_
    rcases q with (q | q | q) | q
    · simp only [readM]
      erw [wp_onR_map, wp_onR_map, wp_onR_bind, wp_read]
      simp only [setIn, valIn]
      cases hq : Suite.QPrf.plain (QR := QR C N) (.inl q)
      · erw [single_eq h₁ hq, Equiv.apply_symm_apply]; rfl
      · have t : K.tri (QR := QR C N) (.inl q) = none := by cases q <;> first | rfl | cases hq
        simp only [hashM, t, Log.overlay, g.tab _ hq, Option.getD_none, only_self]
        exact congrArg (fun a => F' (some (a, k), L) _) (congrFun ((T.β.split (.inl (.inl q))).symm_apply_apply
          fun _ => f (H (.inl q))) i).symm
    · simp only [readM, ProofSys.Thin.tryRead]
      cases e : E.src q with
      | none => simp only [Option.elim_none]; erw [wp_onR_map, wp_read]; rfl
      | some t =>
        have := hs q t e
        have s : ∀ r, (fun _ => (T.β.split (.inl (.inr (.inl q)))).symm
            (r, Hr (.inl (.inl (.inr (.inl q))))) i) = (T.β.split _).symm (r, Hr (.inl _)) :=
          fun r => funext fun j => by rw [Subsingleton.elim i j]
        simp only [Option.elim_some, s, Equiv.apply_symm_apply]
        erw [wp_onR_map, wp_onR_map]
        refine congrArg (wp _ · (un T u E M ψ)) (funext₂ ?_)
        rintro ⟨_ | a, _⟩ φ <;> rfl
    all_goals simp only [readM]; erw [wp_onR_map, wp_read]; rfl

omit g in
theorem subst_chk (st c π) : (E.chk st c π).subst (treeM (u := u) (M := M) T E) =
    E.tryCheck (fun q => treeM T E (.inl q)) (fun t => treeM T E (.inr (.inl t)))
      (fun e => treeM T E (.inr (.inr e))) st c π := by
  simp only [ProofSys.Thin.tryCheck, subst_bind, Nizk.subst_simE]
  congr 1
  · congr 1; funext q _
    simp only [subst_map, ProofSys.Thin.tryRead]
    cases E.src q <;> simp only [Option.elim, subst_map, ProofSys.Thin.tcall, subst_ask]
  · funext o
    rcases o with _ | ⟨_ | _, _⟩ <;> try rfl
    simp only [subst_bind, subst_map, subst_subst, ProofSys.Thin.tcall, subst_ask]

theorem link_step (hs : Single T.β E) (h₁ : Singles T) (h : Quantum.Both La Lb L) (x) {F F'}
    (hF : Link (T := T) (M := M) Z F F') (ψ) :
    wp (((lowerAt T Hr x).sim (E.stepAt Hc ctx) (La, true)).sim
      (kL T E M Pt K G Z H) ((k.st, k.side), k.op, Lb)) F ψ =
    wp (onR E Z Hc H Hr (stepM T E K G T.β.read Pt hT ctx x k) L) F' (un T u E M ψ) := by
  rcases x with ((I | q) | b | q) | v | y
  · refine Finset.sum_congr rfl fun j _ => (hF.2.2 _ _ _ _ _ _ h g).trans (congrArg (F' _) ?_)
    refine Eq.trans (congrArg _ (funext fun b => ?_)) (onW_unn (M := regF T M) (I.K j)).symm
    have := congrFun (onDb_mulVec (R := E.TD) (M := (regF T M).on (DA T E M)) (A := I.K j)
      fun a => ψ (a, b.2)) b.1
    exact (congrArg (fun A => A.mulVec (fun a => ψ (a, b.2)) b.1)
      (E.onLeft_refl (M := regF T M) (I.K j))).trans this
  · simp only [lowerAt, vcall, sim_ask, ProofSys.Thin.stepAt, wp_sim_map, CProg.run_bind]
    erw [wp_sim_bind, CProg.run_cop, COp.run, wp_perform_kL, Fintype.sum_unique, wp_sim_bind,
      CProg.run_cop, COp.run, sim_ask]
    simp only [kGate, wp_map, wp_apply]
    erw [wp_perform_kL, Fintype.sum_unique]
    refine (hF.2.2 _ _ _ _ _ _ h g).trans ?_
    refine (congrArg (F' _) (query_unn (K := K) (G := G) (Hc := Hc) (H := H) (Hr := Hr)
      E h₁ hs hT g q h ψ)).trans ?_
    rw [stepM, wp_onR_bind, wp_queryM, wp_onR_bind, wp_queryM, wp_onR_bind, wp_queryM]
    beta_reduce
    exact congrArg₂ F' rfl (by with_reducible rfl)
  · rw [stepM, wp_onR_map]; exact link_str g hs h₁ h b hF ψ
  · rw [stepM, wp_onR_map]; exact link_typed g h q hF ψ
  · simp only [lowerAt, vcall, sim_ask, ProofSys.Thin.stepAt, wp_sim_map, stepM]
    erw [wp_tree, wp_onR_map]
    refine (krel_tree (Z := Z) (H := H) (Hr := Hr) _ h _ (fun o => F' (o.1.map (·, k), o.2)) ?_ ψ).trans
      (by rw [subst_chk]; rfl)
    rintro ⟨_ | a, _⟩ ⟨_, _⟩ φ ⟨⟨⟩, h⟩
    · exact (hF.1 ..).trans (hF.2.1 ..).symm
    · exact hF.2.2 _ _ _ _ _ _ h g
  · simp only [lowerAt, vcall, sim_ask, ProofSys.Thin.stepAt, wp_sim_map, stepM, kGate, wp_map]
    erw [wp_onR_map]
    refine krel_server h _ g _ _ ?_ ψ
    rintro ⟨⟨a, s⟩, _⟩ ⟨⟨_, k'⟩, _⟩ φ ⟨⟨⟩, ⟨⟩, g', ⟨⟩⟩
    exact hF.2.2 a _ _ _ { k' with st := s } _ h ⟨g'.paid, g'.tab⟩

omit g in
theorem link_run (hs : Single T.β E) (h₁ : Singles T) (c : FProg C N u M α) {F F'}
    (hF : Link (T := T) (M := M) Z F F') (h : Quantum.Both La Lb L) (g : k.Good Z) (ψ) :
    wp (((c.subst (lowerAt T Hr)).sim (E.stepAt Hc ctx) (La, true)).sim
      (kL T E M Pt K G Z H) ((k.st, k.side), k.op, Lb)) F ψ =
    wp (onR E Z Hc H Hr (c.simE (stepM T E K G T.β.read Pt hT ctx) k) L) F' (un T u E M ψ) := by
  induction c generalizing La Lb L k ψ with
  | pure a => exact hF.2.2 _ _ _ _ _ _ h g
  | sample p c ih => exact ex_congr _ fun b _ => ih b h g ψ
  | query x c ih =>
    erw [subst_query, sim_bind, wp_sim_bind, Comp.simE, wp_onR_bind]
    refine link_step g hs h₁ h x ⟨fun a La s φ => ?_, fun _ _ => hF.2.1 .., fun a _ _ _ _ φ h g =>
      ih a h g φ⟩ ψ
    refine Nizk.wp_ends (E.ends_dead ctx _ La) _ ?_ ..
    rintro ⟨⟨a, La, _⟩, s⟩ φ ⟨⟩
    exact hF.1 ..

end Steps

open Classical in
theorem link_eq (hs : Single T.β E) (h₁ : Singles T) (ks) (c : FProg C N u M α) (W : α → Prop)
    (Z Hc H Hr) : Pt.idealVal (gateProg (keysOf (sks u d ks)) (symsOf (sks u d ks)) Z H
      ((c.subst (lowerAt T Hr)).sim (E.stepAt Hc (ctxOf (pubs (u := u) d ks))) ([], true)))
      (fun r => if r.2.2 ∧ W r.1 then 1 else 0) =
    valM T E T.β.read Pt hT d ks c W Z (strOf T Hc H Hr) := by
  rw [idealVal_kGate]
  refine (link_run (hT := hT) (k := {}) (F' := Quantum.out fun o => o.1.elim 0 fun r => if W r.1 then 1 else 0)
    hs h₁ c ⟨fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ _ _ _ _ _ => ?_⟩ Quantum.Both.nil
    ⟨fun _ h => (nomatch h), fun _ _ => rfl⟩ _).trans ?_
  · simp [Quantum.out]
  · simp [Quantum.out]
  · simp [Quantum.out, nsq_unn]
  · rw [show un T u E M (start _ _) = start _ _ from unn_start, onR, wp_map]; rfl

end Sylvanite.Final.QPrf.TS
