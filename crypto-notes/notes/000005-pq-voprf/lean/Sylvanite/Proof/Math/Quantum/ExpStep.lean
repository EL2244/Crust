import Sylvanite.Proof.Math.Quantum.ExpRead
/-! One call of the adversary in the typed search and on strings. -/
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

theorem step_act (I : Instr M.W) (ok st n V) (h : Quantum.Both La Lb L) :
    XF (M := M) T E K ((vcall T (.inl (.act I))).sim (κV T E K G g τ Hc H ctx i two)
      ((La, ok), st, .inl (n, V, Lb)))
      (κS T E K G g τ Hc H Hr ctx i two (.inl (.inl (.act I))) (st, .inl (n, V, L, ()))) := by
  intro F F' _ _ e ψ
  have w : wStop (M := M) T two (.inl (st, .inl (.inl (.act I)))) = 0 := by cases two <;> rfl
  rw [wp_κS_own, wp_haltS_go (e := .inl w), w]
  refine (congrArg (wp · _ ψ) (sim_ask ..)).trans ((wp_map ..).trans ((wp_sim_map ..).trans ?_))
  refine (congrArg (wp · _ ψ) (sim_ask ..)).trans ((wp_κT_act ..).trans ?_)
  refine Eq.trans ?_ ((wp_sim_map ..).trans (wp_op ..)).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (e _ _ _ _ ⟨rfl, n, V, Lb, L, rfl, rfl, h⟩).trans (congrArg (F' _) ?_)
  refine Eq.trans (congrArg _ (funext fun b => ?_)) (onW_unn (I.K j)).symm
  exact (congrArg (fun A => (Matrix.mulVec A fun a => ψ (a, b.2)) b.1)
    (E.onLeft_refl (M := regF T M) (I.K j))).trans (congrFun (onDb_mulVec _) b.1)

variable (q : Query (RB Bytes Block) M)
noncomputable abbrev mixQ := E.mixedAt (M := regF T M) Hc (queryF T Hr q)
noncomputable abbrev midQ (La : Log E.T E.TD) : Query (R₂ C N) (regX T E M) := (mixQ T E Hc Hr q).mid La

theorem at_midQ (La b) : (midQ T E Hc Hr q La).at' b = (q.at' b.1).bind fun b => outside T (.inl b) := by
  show ((queryF T Hr q).at' b.1).bind _ = _
  rw [at_queryF]
  cases q.at' b.1 with
  | none => rfl
  | some c =>
    simp only [Option.bind_some, outside]
    cases T.β.dec c with
    | none => rfl
    | some x => simp only [Option.bind_some]; cases (toV C N).dec x.1 <;> rfl

theorem joint (hs : Single T.β E) (hb : Blockwise T) (st) :
    Joint (M := M) (Dm := (regE T E u M).D) (D₂ := (regF T M).D.toRight) (Db' := dChk T E K M) La
      (mixQ T E Hc Hr q).any ((laid K (fx K G τ st) (midQ T E Hc Hr q La)).left H)
      (((overE T E K G st).multi (overE_dom T E K G st) q).F (joinH (strOf T Hc H Hr) τ)) := by
  have a : ∀ w, (mixQ T E Hc Hr q).any.at' w = (q.at' w).bind (carve T.β E).src := fun w => by
    show ((queryF T Hr q).at' w).bind _ = _
    rw [at_queryF]
    cases q.at' w with
    | none => rfl
    | some c =>
      simp only [Option.bind_some, carve]
      rcases T.β.dec c with _ | ⟨(_ | _ | _) | _, _⟩ <;> rfl
  have b : ∀ w da, ((laid K (fx K G τ st) (midQ T E Hc Hr q La)).left H).at' (w, da) =
      (q.at' w).bind fun b => match T.β.dec b with
        | some ⟨.inl (.inl h), _⟩ => hcOf K h
        | _ => none := fun w da => by
    show ((((midQ T E Hc Hr q La).at' (w, da)).filter _).map _).bind _ = _
    erw [at_midQ]
    cases q.at' w with
    | none => rfl
    | some c =>
      simp only [Option.bind_some, outside]
      rcases T.β.dec c with _ | ⟨(h | _ | _) | _, _⟩ <;> try rfl
      show (((some (.inl h)).filter _).map (split K)).bind Sum.getLeft? = hcOf K h
      cases h
      case hc =>
        show (split K _).getLeft? = _
        simp only [Suite.QPrf.split, hcOf]; cases K.idx _ <;> rfl
      all_goals rw [Option.filter_some]; split_ifs <;> rfl
  refine ⟨fun w da x e => ?_, fun w da e => ?_, fun A w da => Prod.ext ?_ rfl⟩
  · rw [b]; rw [a] at e
    obtain ⟨c, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
    show (q.at' w).bind _ = _ ∧ _
    simp only [e₁, Option.bind_some, overE, e₂]
    simp only [carve] at e₂
    rcases d : T.β.dec c with _ | ⟨(_ | _ | _) | _, _⟩ <;> simp only [d] at e₂ <;>
      first | exact ⟨rfl, rfl⟩ | cases e₂
  · rw [b]; rw [a] at e
    show (q.at' w).bind _ = _
    cases e₁ : q.at' w with
    | none => rfl
    | some c =>
      rw [e₁, Option.bind_some] at e
      simp only [Option.bind_some, overE, e]
      rcases T.β.dec c with _ | ⟨(_ | _ | _) | _, _⟩ <;> rfl
  · have e : ∀ H', E.carve.join (view La da).total (joinH Hc H') =
        joinH (fun q => E.carve.join (view La da).total (joinH Hc H) (.inl q)) H' :=
      fun H' => funext fun x => by cases x <;> rfl
    show (queryF T Hr q).σ (E.carve.join (view La da).total (joinH Hc fun c =>
      (fx K G τ st c).getD (joinC K A H c))) w =
      q.given true (fun c => (overE T E K G st).val c (joinH (view La da).total A) _) w
    rw [e, queryF_σ]
    rw [funext (val_overE T K G Hc H Hr hs hb st (view La da).total A)]
    simp only [Query.given, Equiv.coe_fn_mk]
    rw [if_pos (by cases q.at' w <;> rfl)]; rfl

theorem wsq_un (t : M.W → ℝ≥0∞) (A : Query E.TD (M.on (dTree T E M))) (ψ : Vec (BT T E K M)) :
    wsq (fun b => t b.1.1) (inner (swapAt La A) ψ) = wsq (fun b => t b.1) (un T E K ψ) := by
  refine Eq.trans ?_ (Fintype.sum_equiv (((Equiv.refl M.W).prodCongr (dbE (splits T E K))).trans
    (Equiv.prodAssoc ..).symm) _ (fun b : BT T E K M => t b.1.1 * ‖ψ b‖ₑ ^ 2) fun _ => rfl).symm
  refine (Fintype.sum_prod_type_right _).trans (Eq.trans ?_ (Fintype.sum_prod_type_right _).symm)
  exact Finset.sum_congr rfl fun d _ =>
    wsq_swapAt (L := La) (q := A) (m := fun a => t a.1) (fun _ _ _ _ => rfl) fun a => ψ (a, d)

theorem step_query (hs : Single T.β E) (hb : Blockwise T) (ok st n V) (h : Quantum.Both La Lb L) :
    XF (M := M) T E K ((vcall T (.inl (.query (queryF T Hr q)))).sim (κV T E K G g τ Hc H ctx i two)
      ((La, ok), st, .inl (n, V, Lb)))
      (κS T E K G g τ Hc H Hr ctx i two (.inl (.inl (.query q))) (st, .inl (n, V, L, ()))) := by
  intro F F' hF hF' e ψ
  let S := (COp.swap (β := E.Tab) La (mixQ T E Hc Hr q)).run (RY := SumR (R₂ C N) (PR (C.suite N) u))
  let F₁ := fun (o : Unit × St (C.suite N) u × HT C N u) =>
    wp (S.sim (κT T E K G g τ H i two) o.2) fun o => F ((), (La, ok), o.2)
  have sw : ∀ n V Lb (F : Unit × _ → _ → ℝ≥0∞) φ, wp (S.sim (κT T E K G g τ H i two) (st, .inl (n, V, Lb))) F φ =
      F ((), st, .inl (n, V, Lb)) (inner (swapAt La (mixQ T E Hc Hr q).any) φ) :=
    fun n V Lb F φ => (wp_perform_κT T E K G g τ H i two _ _ st n V F φ).trans (Fintype.sum_unique _)
  have e₁ : wp ((vcall T (.inl (.query (queryF T Hr q)))).sim (κV T E K G g τ Hc H ctx i two)
      ((La, ok), st, .inl (n, V, Lb))) F ψ = wp (haltT T E K G g τ H i two
        (.qry st (midQ T E Hc Hr q La)) (.inl (n, V, Lb))) (fun o => F₁ ((), st, o.2))
        (inner (swapAt La (mixQ T E Hc Hr q).any) ψ) := by
    refine (congrArg (wp · _ ψ) (sim_ask ..)).trans ((wp_map ..).trans ((wp_sim_map ..).trans ?_))
    simp only [CProg.run_bind, CProg.run_cop]
    refine (congrArg (wp · _ ψ) (sim_bind ..)).trans ((wp_bind ..).trans ((sw ..).trans ?_))
    refine (congrArg (wp · _ _) (sim_bind ..)).trans ((wp_bind ..).trans ?_)
    refine (congrArg (wp · _ _) (sim_ask ..)).trans ?_
    refine (wp_κT (hx := fun _ h => by cases h) ..).trans ((wp_sim_map ..).trans ?_)
    exact congrArg (wp · _ _) (sim_ask ..)
  rw [e₁, wp_κS_own]
  have hw : wT T E two (.qry st (midQ T E Hc Hr q La)) =
      wStop T two (.inl (st, .inl (.inl (.query q)))) := by cases two <;> rfl
  by_cases go : wT T E two (.qry st (midQ T E Hc Hr q La)) = 0 ∨ n ≠ 0
  · rw [wp_haltS_go (e := hw ▸ go), haltT, halt_go go, hw]
    refine (wp_map ..).trans ((wp_map ..).trans ((wp_sim_map ..).trans ?_))
    refine (congrArg (wp · _ _) (sim_ask ..)).trans ((wp_co_query ..).trans ((sw ..).trans ?_))
    refine Eq.trans ?_ ((wp_sim_map ..).trans ((wp_op ..).trans ((wp_map ..).trans (wp_apply ..)))).symm
    exact (e _ _ _ _ ⟨rfl, _, V, Lb, L, rfl, rfl, h⟩).trans
      (congrArg (F' _) ((joint T E K G τ Hc H Hr q hs hb st).cquery h))
  obtain ⟨g₁, rfl⟩ : wT T E two (.qry st (midQ T E Hc Hr q La)) ≠ 0 ∧ n = 0 := by
    simpa [not_or] using go
  rw [haltT, haltS, wp_halt_stop _ _ _ (keeps_idleT T E K) g₁ _ fun a s b φ e =>
      (absorbs_κT T E K G g τ H i two).sim (fun a t b φ e => hF _ _ b φ e) S () (st, s) b φ e,
    wp_halt_stop _ _ _ (keeps_idleS T E) (hw ▸ g₁) _ fun a s b φ e => hF' _ _ b φ e]
  cases two
  swap; · exact absurd rfl g₁
  let t := fun w => ((q.at' w).bind fun b => outside T (.inl b)).elim 0 fun c =>
    Ex ((testHit K (etaOf τ) i st c).eval g) ind
  rw [wp_fin₁, finS, finalE, wp_map]
  refine Eq.trans ?_ ((congrArg (wp · _ _) (sim_bind ..)).trans ((wp_bind ..).trans (wp_op ..))).symm
  refine Eq.trans (congrArg (wsq · _) (funext fun b => ?_)) ((wsq_un T E K t _ ψ).trans
    ((sum_readOut (M := regE T E u M) t _).symm.trans ?_))
  · simp only [test1, WX.point, Option.bind_some, t]
    erw [at_midQ]
    cases (q.at' b.1.1).bind fun b => outside T (.inl b)
    exacts [(ex_pure ..).trans (if_neg Bool.false_ne_true), rfl]
  · refine Finset.sum_congr rfl fun j _ => ?_
    show _ = wp (Comp.sim _ (Option.elim ((q.at' ((Fintype.equivFin M.W).symm j)).bind _) _ _) _) _ _
    simp only [t]
    cases (q.at' ((Fintype.equivFin M.W).symm j)).bind fun b => outside T (.inl b)
    exacts [by simp [Quantum.out, ind], ((wp_testE ..).trans (ex_mul_const ..)).symm]

omit q
theorem step_srv (y ok st n V) (h : Quantum.Both La Lb L) :
    XF (M := M) T E K ((vcall T (.inr (.inr (.inr y)))).sim (κV T E K G g τ Hc H ctx i two)
      ((La, ok), st, .inl (n, V, Lb)))
      (κS T E K G g τ Hc H Hr ctx i two (.inr (.inr y)) (st, .inl (n, V, L, ()))) := by
  intro F F' hF hF' e ψ
  refine (congrArg (wp · _ ψ) (sim_ask ..)).trans ((wp_map ..).trans ((wp_sim_map ..).trans ?_))
  refine (congrArg (wp · _ ψ) (sim_ask ..)).trans ((wp_bind ..).trans (Eq.trans ?_ (wp_bind ..).symm))
  simp only [wireE, wireF]
  split_ifs with c
  · exact (wp_dead ..).trans (wp_dead ..).symm
  refine (wp_sim_map ..).trans (Eq.trans ?_ (wp_sim_map ..).symm)
  rw [wire, sim_subst, sim_subst]
  refine XRel.sim (I := RelH E La) (done := Sum.getRight?) (done' := Sum.getRight?)
    (fun x s => by rw [wcall, sim_ask]; exact absorbs_haltT T E K G g τ H i two _ s)
    (fun x s => by rw [sim_ask]; exact absorbs_haltS T E K G g τ Hc H Hr ctx i two (.inr x) s)
    (fun x s s' r => by rw [wcall, sim_ask, sim_ask]; exact srv_rel T E K G g τ Hc H Hr ctx i two x s s' r)
    _ ⟨n, V, Lb, L, rfl, rfl, h⟩ _ _ (fun a s b φ e => hF _ _ b φ e) (fun a s b φ e => hF' _ _ b φ e)
    (fun a s s' φ r => e _ _ _ φ ⟨rfl, r⟩) ψ

theorem wp_κS_read {q} (ho : outside T q = none) (st n V) (L : LE E u) (F ψ) :
    wp (κS (M := M) T E K G g τ Hc H Hr ctx i two (.inl (.inr q)) (st, .inl (n, V, L))) F ψ =
    wp ((readE T E K G T.β.read st q).sim (kS T E g τ Hc H Hr) L)
      (fun o => F (o.1, st, .inl (n, V, o.2))) ψ := by
  have w : wStop (M := M) T two (.inl (st, .inl (.inr q))) = 0 := by
    cases two; exacts [by simp [wStop, ho], rfl]
  rw [wp_κS_own, wp_haltS_go (e := .inl w), w]
  exact wp_sim_map ..

theorem wp_read (q) (L : LE E u) (F ψ) : wp ((strs (M := M) T E (T.β.read q)).sim (kS T E g τ Hc H Hr) L) F ψ =
    F (zOf Hc H q, L) ψ := (wp_strs ..).trans (by rw [eval_read_strOf, ex_pure])

theorem wp_readE_str (st b) (L : LE E u) (F ψ) :
    wp ((readE (M := M) T E K G T.β.read st (.inl b)).sim (kS T E g τ Hc H Hr) L) F ψ =
    wp ((match T.β.dec b with
      | some ⟨.inl (.inl h), i⟩ => (·.elim (strOf T Hc H Hr b) fun r =>
          putAt T (.inl (.inl h)) i r (strOf T Hc H Hr b)) <$> givenM T E K G st h
      | _ => ((carve T.β E).src b).elim (pure (strOf T Hc H Hr b)) fun t =>
        (fun o => (carve T.β E).put b (o.getD (Classical.arbitrary _)) (strOf T Hc H Hr b)) <$>
          peekT T E t : EM T E u M Block).sim (kS T E g τ Hc H Hr) L) F ψ := by
  rw [readE, sim_bind, wp_bind, wp_strs]; exact ex_pure ..

theorem step_typed (q ok st n V) (h : Quantum.Both La Lb L) :
    XF (M := M) T E K ((typedV T q).sim (κV T E K G g τ Hc H ctx i two) ((La, ok), st, .inl (n, V, Lb)))
      (κS T E K G g τ Hc H Hr ctx i two (.inl (.inr (.inr q))) (st, .inl (n, V, L, ()))) := by
  rw [← id_map (typedV T q)]
  rcases q with (q | q | q) | q
  · refine read_out T E K G g τ Hc H Hr ctx i two (q := .inr (.inl (.inl q))) (c := .inl q) rfl
      (fun a => a) ok st n V fun F F' e ψ => ?_
    rw [readE, sim_bind, wp_bind]
    refine krel_eask T E K G g τ Hc H Hr st q h _ _ ?_ ψ
    rintro ⟨a, Lb⟩ ⟨_ | r, L, _⟩ φ ⟨rfl, -, b⟩
    exacts [(e _ (_, L, ()) φ ⟨rfl, b⟩).trans
      (wp_read T E g τ Hc H Hr (.inl (.inl q)) (L, ()) F' _).symm, e _ (_, L, ()) φ ⟨rfl, b⟩]
  · refine own_rel T E K Hc (E.own q) Prod.fst (ok && ·.2) st n V
      (fun _ _ => (wp_sim_map ..).trans (wp_κV_own ..))
      (fun _ _ => wp_κS_read (ho := by rfl) ..) fun F F' e ψ => ?_
    rw [readE, ← own_subst, wp_sim_map]
    exact krel_own T E K g τ Hc H Hr _ h _ _ (fun a a' φ r => e _ _ φ ⟨congrArg _ r.1, r.2⟩) ψ
  · exact read_out T E K G g τ Hc H Hr ctx i two (q := .inr (.inl (.inr (.inr q))))
      (c := .inr (.inl q)) rfl (fun a => a) ok st n V fun F F' e ψ =>
      (e (_, Lb) (_, L, ()) ψ ⟨rfl, h⟩).trans
        (wp_read T E g τ Hc H Hr (.inl (.inr (.inr q))) (L, ()) F' _).symm
  · exact read_out T E K G g τ Hc H Hr ctx i two (q := .inr (.inr q)) (c := .inr (.inr q)) rfl
      (fun a => a) ok st n V fun F F' e ψ =>
      (e (_, Lb) (_, L, ()) ψ ⟨rfl, h⟩).trans (wp_read T E g τ Hc H Hr (.inr q) (L, ()) F' _).symm

theorem step_str (hs : Single T.β E) (hb : Blockwise T) (b ok st n V) (h : Quantum.Both La Lb L) :
    XF (M := M) T E K ((lowerAt T Hr (.inl (.inr (.inl b)))).sim (κV T E K G g τ Hc H ctx i two)
      ((La, ok), st, .inl (n, V, Lb)))
      (κS T E K G g τ Hc H Hr ctx i two (.inl (.inr (.inl b))) (st, .inl (n, V, L, ()))) := by
  rw [lowerAt]
  cases d : T.β.dec b with
  | none =>
    intro F F' _ _ e ψ
    rw [wp_κS_read (ho := by simp [outside, d]), wp_readE_str]
    simp only [d, carve, strOf, toLocal]
    exact e _ _ _ ψ ⟨rfl, n, V, Lb, L, rfl, rfl, h⟩
  | some x =>
    have s := enc_strOf T Hc H Hr d
    obtain ⟨(q | q | q) | q, j⟩ := x
    · refine read_out T E K G g τ Hc H Hr ctx i two (q := .inl b) (c := .inl q)
        (by simp only [outside, d]; rfl) (fun r => (T.β.split _).symm (r, Hr (.inl _)) j) ok st n V fun F F' e ψ => ?_
      rw [wp_readE_str]
      simp only [d]
      rw [wp_sim_map]
      refine krel_eask T E K G g τ Hc H Hr st q h _ _ ?_ ψ
      rintro ⟨a, Lb⟩ ⟨o, L, _⟩ φ ⟨rfl, r, b⟩
      exact e _ _ φ ⟨put_strOf T Hc H Hr hb d o r, b⟩
    · refine own_rel T E K Hc (E.own q) (fun o => (T.β.split _).symm (o.1, Hr (.inl _)) j) (ok && ·.2)
        st n V (fun _ _ => (wp_sim_map ..).trans (wp_κV_own ..))
        (fun _ _ => wp_κS_read (ho := by simp only [outside, d]; rfl) ..) fun F F' e ψ => ?_
      rw [wp_readE_str]
      refine (krel_own T E K g τ Hc H Hr _ h F (fun o => F' ((T.β.split _).symm (o.1.1, Hr (.inl _)) j, o.2))
        (fun a a' φ r => e _ _ φ ⟨by rw [r.1], r.2⟩) ψ).trans ?_
      rw [own_subst]
      simp only [d, carve, ProofSys.Thin.tryOwn]
      cases e' : E.src q with
      | none => exact (wp_sim_map ..).trans ((wp_read ..).trans (congrArg (F' · _) (Prod.ext s.symm rfl)))
      | some t =>
        have := hs q t e'
        have h : (fun _ => strOf T Hc H Hr b) = (T.β.split (.inl (.inr (.inl q)))).symm
            (Hc q, Hr (.inl (.inl (.inr (.inl q))))) := funext fun k => by
          rw [s, Subsingleton.elim j k]; rfl
        refine (wp_sim_map ..).trans (Eq.trans ?_ (wp_sim_map ..).symm)
        simp only [h, Equiv.apply_symm_apply]
    · refine read_out T E K G g τ Hc H Hr ctx i two (q := .inl b) (c := .inr (.inl q))
        (by simp only [outside, d]; rfl) (fun r => (T.β.split _).symm (r, Hr (.inl _)) j)
        ok st n V fun F F' e ψ => ?_
      rw [wp_readE_str]
      simp only [d, carve]
      exact e (_, Lb) (_, L, ()) ψ ⟨s.symm, h⟩
    · refine read_out T E K G g τ Hc H Hr ctx i two (q := .inl b) (c := .inr (.inr q))
        (by simp only [outside, d]; rfl) (fun r => (T.β.split _).symm (r, Hr (.inl _)) j)
        ok st n V fun F F' e ψ => ?_
      rw [wp_readE_str]
      simp only [d, carve]
      exact e (_, Lb) (_, L, ()) ψ ⟨s.symm, h⟩

theorem step_rel (hs : Single T.β E) (hb : Blockwise T) (x : FQ C N u M) (s s') (h : RelF E s s') :
    XRel (·.2.2.getRight?) (un T E K) (·.2.getRight?) (RelF E)
      ((lowerAt T Hr x).sim (κV T E K G g τ Hc H ctx i two) s)
      (κS T E K G g τ Hc H Hr ctx i two x s') := by
  obtain ⟨⟨La, ok⟩, st, _⟩ := s
  obtain ⟨_, _⟩ := s'
  obtain ⟨rfl, n, V, Lb, L, rfl, rfl, h⟩ := h
  rcases x with ((I | q) | b | q) | v | y
  · exact step_act T E K G g τ Hc H Hr ctx i two I ok st n V h
  · exact step_query T E K G g τ Hc H Hr ctx i two q hs hb ok st n V h
  · exact step_str T E K G g τ Hc H Hr ctx i two hs hb b ok st n V h
  · exact step_typed T E K G g τ Hc H Hr ctx i two q ok st n V h
  · have w : wStop (M := M) T two (.inl (st, .inr v)) = 0 := by cases two <;> rfl
    refine own_rel T E K Hc (E.chk v.1 (ctx v.1) v.2) Option.join (ok && ·.isSome) st n V
      (fun _ _ => wp_κV_ver ..) (p := (fun o => (o.1.join, o.2)) <$> ((E.chk v.1 (ctx v.1) v.2).subst
        (ownS T E)).sim (kS T E g τ Hc H Hr) (L, ())) (fun F ψ => ?_)
      (((krel_own T E K g τ Hc H Hr _ h).map (f := id) fun _ _ r => ⟨congrArg _ r.1, r.2⟩).congr
        (fun _ _ => (wp_map ..).symm) fun _ _ => rfl)
    rw [wp_κS_ver, wp_haltS_go (e := .inl w), w, chk_subst, wp_map]
    exact wp_sim_map ..
  · exact step_srv T E K G g τ Hc H Hr ctx i two y ok st n V h

end Sylvanite.Final.QPrf
