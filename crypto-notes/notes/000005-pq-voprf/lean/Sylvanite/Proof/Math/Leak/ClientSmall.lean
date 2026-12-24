import Sylvanite.Spec.Suite
import Sylvanite.Spec.Leak.Simulator
import Sylvanite.Proof.Math.Leak.Results
import Sylvanite.Proof.Math.Final.SimDev
import Sylvanite.Proof.Math.Final.KeyRom
import Sylvanite.Proof.Math.Quantum.ViaCores
import Sylvanite.Proof.Math.Quantum.DevSylv
/-! The deviation and key cores for the parties with leakage. -/
open ENNReal
namespace Sylvanite.Leak
open Suite Suites Seeding Final Final.Dev Scheme Quantum Privacy Bridge
open _root_.Sylvanite.Comp hiding pure bind

theorem ret_of_sure {Q R α} {p : α → Prop} {c : Comp Q R α} (h : c.Sure p) : Ret p c := by
  induction c with
  | pure a => exact h
  | query q k ih => exact fun r => ih r (h r)
  | sample d k ih => exact fun b hb => ih b (h b hb)

theorem sure_firstL {Q R T α} {c : T → Comp Q R (Words × Option α)} {p : α → Prop}
    (h : ∀ t, (c t).Sure fun o => ∀ a ∈ o.2, p a) (ts) :
    (firstL c ts).Sure fun o => ∀ a ∈ o.2, p a := by
  induction ts with
  | nil => exact fun _ h => by cases h
  | cons t ts ih =>
    refine (h t).bind fun ⟨l, o⟩ ho => ?_
    cases o with
    | none => exact Sure.map ih
    | some a => exact ho

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows)
  (W : (C.suite N).Codec) (Good : P.PkWit → Prop)

theorem sure_attempt (ck tag h xs t) :
    (attempt L ck tag h xs t).Sure fun o => ∀ a ∈ o.2, ∀ j, P.slots a.2.w j ≠ 0 := by
  unfold attempt
  split
  swap; · exact fun _ h => by cases h
  rename_i c hc
  have nz : ∀ j, P.slots c.w j ≠ 0 := fun j e => by
    unfold Consts.enc at hc
    dsimp only at hc
    split_ifs at hc with h0
    cases hc; exact h0 ⟨j, e⟩
  dsimp only
  split
  swap; · exact fun _ h => by cases h
  refine (Sure.triv _).bind fun o _ => ?_
  split
  swap; · exact fun _ h => by cases h
  intro a ha
  dsimp only at ha
  split_ifs at ha
  · cases ha; exact nz
  · cases ha

theorem sure_dummyBlind (ck tag) :
    (dummyBlind L ck tag).Sure fun o => ∀ r ∈ o.2, ∀ j, r.2 j ≠ 0 := by
  refine (Sure.triv _).bind fun r _ => ?_
  split
  swap; · exact fun _ h => by cases h
  refine (Sure.triv _).bind fun ts _ => Sure.bind (Sure.subst (sure_firstL
    (p := fun a : (C.suite N).Request × (P.Slot → P.F) => ∀ j, a.2 j ≠ 0) (fun t => ?_) _) _)
    fun _ h => h
  refine Sure.map ((sure_attempt L ..).mono ?_)
  rintro ⟨l, _ | a⟩ h _ ⟨⟩
  exact h a rfl

theorem dummyBlind_wHc (ck tag) : (dummyBlind L ck tag).Cost wHc 0 := by
  refine (cost_hash_wHc _).bind (m := 0) fun r => ?_
  split
  · exact (Cost.coin _ 0).bind0 fun _ => (wHc_cl _).bind0 fun _ => .pure _ _
  · exact .pure _ _

theorem start_cases {p : ∀ {α : Type}, Comp (TQ C N) (TR C N) α → Prop}
    (h0 : ∀ {α} (a : α), p (pure a)) (h1 : ∀ {α} (f : _ → α) ck t,
      p (f <$> liftR ((C.seeding N).lift (dummyBlind L ck t)))) (k t l) :
    p ((clientSim L W Good).start k t l) := by
  simp only [clientSim]
  split
  · split_ifs
    exacts [h0 _, h1 ..]
  · exact h0 _

theorem sure_start (k t l) :
    ((clientSim L W Good).start k t l).Sure fun o => ∀ r ∈ o.2, Dev.NonZero r.2 := by
  simp only [clientSim]
  split
  · split_ifs
    · exact fun _ h => by cases h
    · refine Sure.map ((((sure_dummyBlind L k _).subst _).subst _).mono fun o ho r hr => ?_)
      obtain ⟨n, _ | a⟩ := o
      · cases hr
      · cases hr; rintro _ ⟨⟩; exact ho a rfl
  · exact fun _ h => by cases h

/-! ### In the quantum random-oracle model -/

theorem checks {ε} (hS : (C.suite N).SelSound ε) (hn : P.nChk ≠ 0) :
    Checks checkDig (clientSim L W Good) (Fin P.nChk → Option (Fin P.nMain)) Dev.NonZero ε :=
  have h := Final.checks W Good hS hn (attempts W) (fun b => (wValidate_cost W (Final.cut b)).map _)
    fun b => (loadShort_cost b).map _
  { start := sure_start L W Good
    finish := fun st r hI => (h.finish st r hI).imp
      (fun ⟨t, post, e, a, b⟩ => ⟨t, _, (congrArg _ e).trans (Functor.map_map ..), a, b⟩)
      fun s => Sure.map s
    validate := fun pk _ => (cost_up ((wValidate_cost W (Final.cut pk)).map _)).map _
    stored := fun sh _ => (cost_up ((loadShort_cost sh).map _)).map _
    cstart := start_cases L W Good (p := fun c => c.Cost (wDig checkDig) 0) (fun _ => .pure _ _)
      fun _ _ _ => (cost_up (cost_lift (dummyBlind_wHc L ..))).map _
    cfinish := fun st r => (h.cfinish st r).map _
    fn := h.fn }

theorem q_devCore {ε} (hS : (C.suite N).SelSound ε) (hn : P.nChk ≠ 0) (M : Reg (TQ C N)) :
    (typed W (parties L W) Good).DevCore (clientSim L W Good) (qrom (TR C N) M)
      fun lim qH _ _ qF => devErr ε (2 ^ num(digestBits))⁻¹ lim (qH + qF) :=
  devCore_qrom checkDig checkDig_le (checks L W Good hS hn)

variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)

theorem free_start (k t l) : ((clientSim L W Good).start k t l).Cost wStr 0 :=
  start_cases L W Good (p := fun c => c.Cost wStr 0) (fun _ => .pure _ _)
    (fun _ _ _ => (free_liftR _).map _) k t l

theorem free_finish (st r) : ((clientSim L W Good).finish st r).Cost wStr 0 :=
  (Final.free_finish W Good st r).map _

/-- From typed quantum queries to strings. -/
theorem devCore_apart {M ε}
    (h : (typed W (parties L W) Good).DevCore (clientSim L W Good) (qromI β M) ε) :
    (typed W (parties L W) Good).DevCore (clientSim L W Good) (qromT β M) ε := by
  intro α A lim qH qL qS qF hA
  have f := (free_typed W Good (parties L W)).simulated (X := (clientSim L W Good).marked)
    (fun _ _ _ => (free_start ..).map _) (fun _ _ => (free_finish ..).map _)
    (fun _ _ _ _ => free_liftR _) true
  rw [devAdv, serve_apart β (f.clients lim)]
  exact h _ lim qH qL qS qF (bound_apart β hA)

/-! ### In the classical random-oracle model -/

theorem cost_marked {Q R Λ} {S : Scheme Q R Λ} {X : S.ClientSim} {w : Q → ℕ}
    (hv : ∀ pk r, (S.validate pk r).Cost w 0) (hl : ∀ sh r, (S.stored sh r).Cost w 0)
    (hs : ∀ k t l, (X.start k t l).Cost w 0) (hf : ∀ st r, (X.finish st r).Cost w 1)
    (hn : ∀ k d t x, (X.fn k d t x).Cost w 0) (exact lim q s) :
    ((S.simulated X.marked exact).clients lim q s).Cost w (Cli.wFinish q) := by
  rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, tag, xs⟩ | ⟨j, resp⟩
  · exact .bind0 (hv ..) fun _ => .pure _ _
  · rw [clients]
    split_ifs
    exacts [.bind0 (hl ..) fun _ => .pure _ _, .pure _ _]
  · rw [clients]
    split
    exacts [.bind0 (((hs ..).map _).map _) fun _ => .pure _ _, .pure _ _]
  · rw [clients]
    split
    swap; · exact .pure _ _
    split_ifs
    · exact .pure _ _
    rename_i a st _ _
    obtain ⟨b, st, fl⟩ := st
    refine .bind (m := 0) (.bind (m := 0) ((hf ..).map _) ?_) fun _ => .pure _ _
    rintro ⟨⟨l, _ | d⟩, st'⟩
    · exact .pure _ _
    exact .bind0 (cost_mapM (fun xd => (hn ..).map _) _) fun _ => .pure _ _

theorem finish_wT (st r) : ((Final.clientSim W Good).finish st r).Cost wT 1 := by
  rcases st with _ | ⟨kid, t, ct, z⟩
  · exact .pure _ _
  simp only [Final.clientSim]
  split
  · exact .pure _ _
  · exact Cost.map (Cost.liftR (cost_liftZ (cost_simAccept ..))) _

theorem keyFn_wZ (k δ t x) : (keyFn W Good k δ t x).Cost wZ 0 := by
  unfold keyFn
  split
  swap; · exact .pure _ _
  refine cost_liftZ (.bind0 (cost_hash_wHc _) fun _ => ?_)
  split
  swap; · exact .pure _ _
  refine .bind0 (cost_hash_wHc _) fun _ => ?_
  dsimp only
  split
  exacts [.pure _ _, (cost_hash_wHc _).map _]

theorem devHyp {ε} (hS : (C.suite N).SelSound ε) (hn : P.nChk ≠ 0) :
    DevHyp (clientSim L W Good) (romZ β) (fun t => (digs t.2.1).Nodup)
      Dev.NonZero (ε + (Fintype.card Digest : ℝ≥0∞)⁻¹) :=
  have h := Dev.hyp W Good β hS hn
  { back := h.back
    start := fun k tag l t => Ret.run (ret_of_sure (sure_start L W Good k tag l)) _ t
    keep := fun st r t o ho => by
      erw [run_map, PMF.mem_support_map_iff] at ho
      obtain ⟨a, ha, rfl⟩ := ho
      exact h.keep st r t a ha
    fin := fun st r t hz ok => (h.fin st r t hz ok).imp
      (fun g o ho => by
        erw [run_map, PMF.mem_support_map_iff] at ho
        obtain ⟨a, ha, rfl⟩ := ho
        exact g a ha)
      fun g => by erw [run_map, Pr_map]; exact g }

theorem devCore {ε} (hS : (C.suite N).SelSound ε) (hn : P.nChk ≠ 0) :
    (typed W (parties L W) Good).DevCore (clientSim L W Good) (romT β)
      fun lim qH _ _ qF => lim * ε + 2 * (lim + qH + qF : ℕ) ^ 2 / 2 ^ num(digestBits) := by
  intro α A lim qH qL qS qF h
  refine le_trans (?_ : _ ≤ (C.suite N).rejErr ε lim (qH + qF))
    (rejErr_le (S := C.suite N) Nizk.KeyCfg.card_digest (by omega) (by omega))
  refine le_of_eq_of_le (by unfold devAdv; rw [romT_eq_romZ, serve_romZ])
    ((devHyp L W Good β hS hn).le (exact := true) (lim := lim) A fun t ht => ?_)
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ht
  erw [step_romZ]
  refine coll_le β (Cost.subst (w := Sum.elim Empty.elim wT) ?_ (Cost.sim ?_ (h.hash.add h.finish) _))
  · rintro (e | q)
    exacts [e.elim, Cost.ask _]
  · rintro ((e | q) | q) s
    · exact e.elim
    · exact ((Cost.ask _).map _).mono (wT_le q)
    · exact (Cost.subst (w' := Sum.elim Empty.elim wT) (fun x => Cost.ask (Q := Empty ⊕ _)
        (R := SumR Empty.elim _) (.inr x)) (cost_marked (X := clientSim L W Good)
          (fun pk _ => (Cost.liftR ((wValidate_cost W (Final.cut pk)).map _)).map _)
          (fun sh _ => (Cost.liftR ((loadShort_cost sh).map _)).map _)
          (start_cases L W Good (p := fun c => c.Cost wT 0) (fun _ => .pure _ _)
            fun _ _ _ => (Cost.liftR (cost_liftZ (dummyBlind_wHc L ..))).map _)
          (fun st r => (finish_wT W Good st r).map _)
          (fun _ _ _ _ => Cost.liftR (keyFn_wZ W Good ..)) true lim q s)).mono (Nat.zero_add _).ge

/-! ### Keys -/

theorem loads {cv} (hv : ∀ st A π, (N.pk.verify st A π).QBound cv) :
    Loads W (parties L W) (cv + 4) where
  validate H b o ho := by
    simp only [parties, eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨_, h, rfl⟩ := ho; exact h
  load H b o ho := by
    simp only [parties, eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨_, h, rfl⟩ := ho; exact h
  qv b := Cost.map (.of_mapped ((loads_attempts (W := W) hv).qv b)) _
  ql b := Cost.map (.of_mapped ((loads_attempts (W := W) hv).ql b)) _

end Sylvanite.Leak

namespace Sylvanite.Suites
open Final Nizk Quantum

protected theorem _root_.Sylvanite.SuiteId.leak_devCore (s : SuiteId) (hv : s.verifiable) (L) (Good) : (typed s.codec (Leak.parties L s.codec) Good).DevCore
    (Leak.clientSim L s.codec Good) (romT s.bridge)
    fun lim qH _ _ qF => lim / 2 ^ s.e + 2 * (lim + qH + qF : ℕ) ^ 2 / 2 ^ num(digestBits) :=
  Leak.devCore _ _ _ _ (s.sel hv) (by cases s <;> first | exact absurd hv (by decide) | decide)

protected theorem _root_.Sylvanite.SuiteId.leak_q_devCore (s : SuiteId) (hv : s.verifiable) (L) (W : s.suite.Codec) (Good) (M : Reg _) :
    (typed W (Leak.parties L W) Good).DevCore (Leak.clientSim L W Good) (qrom _ M)
      fun lim qH _ _ qF => 513 / 512 * lim * (2 ^ s.e)⁻¹ + (qH + qF : ℕ) ^ 3 / 2 ^ num(digestBits - 14) :=
  Scheme.DevCore.weaken (Leak.q_devCore L W Good (s.sel hv) (by cases s <;> first | exact absurd hv (by decide) | decide) M) fun _ _ _ _ _ =>
    devErr_le (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by cases s <;> first | exact absurd hv (by decide) | norm_num))) _ _

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.leak_keyCore (s : SuiteId) (L) : (typed s.setting.W (Leak.parties L s.setting.W)
    s.priv.Good).KeyCore s.setting.model (goodKey s.setting.W s.priv.Good)
    fun qH qL => epsKey (qH + 2 ^ 10 * qL + 2 ^ 9) :=
  s.keyCore_of (Leak.loads L _ s.setting.costPk.verify)
    (show s.key.cv + 4 ≤ 512 by cases s <;> decide +kernel)

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.leak_bindCore (s : SuiteId) (L) : (typed s.setting.W (Leak.parties L s.setting.W)
    s.priv.Good).KeyCore s.setting.model (fun _ _ => pure true)
    fun qH qL => 2 * (qH + 2 ^ 10 * qL + 7 : ℕ) ^ 2 / 2 ^ num(digestBits) :=
  s.bindCore_of (Leak.loads L _ s.setting.costPk.verify)
    (show s.key.cv + 4 ≤ 512 by cases s <;> decide +kernel)

end Sylvanite.Suites
