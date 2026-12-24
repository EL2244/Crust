import Sylvanite.Proof.Math.Quantum.ClientMid
import Sylvanite.Proof.Math.Quantum.Pointwise
import Sylvanite.Proof.Math.Final.ClientSym
import Sylvanite.Proof.Math.Final.Early
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
/-! Real and simulated clients in the quantum random-oracle model. -/
open ENNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Privacy Quantum Suite Seeding Scheme
open Function (partialInv)
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) {α : Type} {c cL : ℕ} {ε εc : ℕ → ℝ≥0∞}

/-- The answers that the suite's programs get from `H`. -/
noncomputable def down (H : ∀ q, TR C N q) : ∀ q, (C.suite N).R q
  | .inl (.kid pk π) => H (.inr (.inr (.kid0 (H (.inr (.inr (.kid1 pk)))) (H (.inr (.inr (.kid2 π)))))))
  | q => H (.inr (.inl q))

variable {H : ∀ q, TR C N q}

theorem eval_upDown (p : (C.suite N).M α) : (up p).eval H = p.eval (down H) := by
  rw [up, liftR, Seeding.lift, subst_subst]
  refine eval_subst_of _ _ _ ?_ p
  rintro ((_ | _ | _ | _ | _ | _) | q) <;> rfl

theorem gives_forFin {Q : Type} {R : Q → Type} {H : ∀ q : Q, R q} {n} {c : Fin n → Comp Q R α} {v : Fin n → α}
    (h : ∀ i, Gives H (c i) (v i)) : Gives H (forFin c) v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
  | succ n ih =>
    have h0 : (c 0).eval H = _ := h 0
    have h1 : (forFin fun i => c i.succ).eval H = _ := ih fun i => h i.succ
    simp [Gives, forFin, h0, h1, Fin.cons_self_tail, show (fun i => v i.succ) = Fin.tail v from rfl]

section
variable {S : Suite} (G : ∀ q, S.R q)
/-- The points of the inputs. -/
noncomputable def pts (kid : S.H.Kid) (tag : S.H.Tag) (xs : S.Inputs) (i : Fin S.P.nMain) : S.P.F :=
  S.H.toX (G (.inl (.h1 kid tag (xs i))))

theorem eval_hash_bind (q : S.HQ) (k : S.HR q → S.M α) :
    (hash q >>= k).eval G = (k (G (.inl q))).eval G := rfl

theorem eval_points (kid tag) (xs : S.Inputs) :
    (forFin fun i => S.H.toX <$> hash (.h1 kid tag (xs i)) : S.M _).eval G =
      PMF.pure (pts G kid tag xs) :=
  gives_forFin fun _ => rfl

theorem eval_liftCl (p : Comp S.cl.Q S.cl.R α) :
    (liftCl p).eval G = p.eval fun q => G (.inr (.inl q)) :=
  eval_subst_of _ _ _ (fun _ => rfl) p

open Classical in
theorem eval_unfit (Good ck t xs) : (unfit (S := S) Good ck t xs).eval G = PMF.pure (decide
    ((¬ ∃ w : S.P.PkWit, w.Encrypts ck.K ∧ Good w) ∨ ∃ h, S.H.toH (G (.inl (.ht ck.kid t))) = some h ∧
      ¬ Fit Good ck h (pts G ck.kid t xs))) := by
  unfold unfit
  split_ifs with hw
  · rw [eval_hash_bind]
    cases S.H.toH (G (.inl (.ht ck.kid t))) with
    | none => simp [hw]
    | some h => simp [eval_points, Fit, hw, -not_and, not_and_or]
  · simp [hw]

theorem det_simAcceptWith (kid t ct z r sel) :
    ∃ v, (S.simAcceptWith kid t ct z r sel).eval G = PMF.pure v := by
  unfold simAcceptWith
  split_ifs
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]

theorem eval_simAccept (kid t ct z r) : (S.simAccept kid t ct z r).eval G =
    S.Dsel.bind fun sel => (S.simAcceptWith kid t ct z r sel).eval G := by
  unfold simAccept simAcceptWith
  split_ifs <;> simp
end

abbrev Sel (P : Params) := Fin P.nChk → Option (Fin P.nMain)

/-- The simulator with the selection drawn when the session starts. -/
noncomputable def earlySim : (typed W (attempts W) Good).ClientSim :=
  { clientSim W Good with
    St := Option (Dummy P × Sel P)
    start := fun ck t l => (clientSim W Good).start ck t l >>= fun o =>
      coin (C.suite N).Dsel >>= fun sel => .pure (o.1, o.2.map fun r => (r.1, Option.map (·, sel) r.2))
    finish := fun
      | none, _ => .pure ((0, none), none)
      | some ((kid, t, ct, z), sel), r => match partialInv W.resp r with
        | none => .pure ((0, none), none)
        | some r => (fun ok => ((0, if ok then some (List.ofFn ((C.suite N).delta z r)) else none),
            none)) <$> up ((C.suite N).simAcceptWith kid t ct z r sel) }

/-- The test on a start. -/
noncomputable def testStart (ck : (C.suite N).ClientKey) (t : Bytes) (xs : List Bytes) :
    Comp (TQ C N) (TR C N) Bool :=
  match partialInv W.tag t, partialInv W.inputs xs with
  | some t, some xs => up (unfit (S := C.suite N) Good ck t xs)
  | _, _ => .pure false

noncomputable def toClaim (r : Raw) : Option (Claim (C.suite N)) :=
  match partialInv W.pk (cut r.1), partialInv W.tag r.2.1, partialInv W.inputs r.2.2 with
  | some k, some t, some xs => some (k, t, xs)
  | _, _, _ => none

theorem early_late {M : Model (TQ C N) (TR C N)} {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ))
    (t₀ : τ) (A : Env M ℕ α) :
    (M.at H e t₀).run (Prod.fst <$> Model.serve ((typed W (attempts W) Good).simulated (clientSim W Good) false).fullOnly A {}) =
    (M.at H e t₀).run (Prod.fst <$> Model.serve ((typed W (attempts W) Good).simulated (earlySim W Good) false).fullOnly A {}) := by
  refine (typed W (attempts W) Good).late_coins (H := H) (fun s : _ × Option (Dummy P) => s.2.elim (PMF.pure (s.1, none))
    fun d => (C.suite N).Dsel.map fun sel => (s.1, some (d, sel))) ?_ ?_ e t₀ A
  · intro k t xs
    simp only [earlySim]
    rw [eval_map, eval_map, eval_bind, PMF.bind_map, PMF.map_bind]
    congr 1; funext o
    rcases o with ⟨l, _ | ⟨r, _ | d⟩⟩ <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
    simp only [PMF.map_bind, PMF.pure_map]; rfl
  · rintro ⟨a, _ | ⟨kid, t, ct, z⟩⟩ r
    · simp [clientSim, earlySim, PMF.pure_map]
    simp only [clientSim, earlySim, Option.elim, PMF.bind_map, Function.comp_def]
    rcases partialInv W.resp r with _ | r
    · simp [PMF.pure_map]
    simp only [eval_bind, eval_map, eval_upDown, eval_simAccept, PMF.bind_map, PMF.bind_bind,
      PMF.map_bind, Function.comp_def]
    congr 1; funext sel; congr 1; funext ok
    cases ok <;> simp [PMF.pure_map]

variable {W} (hW : ∀ x, W.input x = x.1)
include hW

theorem inputs_none {xs} (h : partialInv W.inputs xs = none) :
    (xs.map List.length).length ≠ P.nMain ∨ ∃ n ∈ xs.map List.length, 65535 ≤ n := by
  by_contra c
  push Not at c
  refine partialInv_none.1 h ⟨fun i => ⟨xs[i.1]'(i.2.trans_eq (by simpa using c.1.symm : P.nMain = _)),
    c.2 _ (List.mem_map_of_mem (List.getElem_mem _))⟩, ?_⟩
  refine List.ext_getElem ((List.length_ofFn).trans (by simpa using c.1.symm : P.nMain = _)) fun i _ _ => ?_
  simp [Suite.Codec.inputs, hW]

theorem inputs_ok (xs) : ¬ (((W.inputs xs).map List.length).length ≠ P.nMain ∨
    ∃ n ∈ (W.inputs xs).map List.length, 65535 ≤ n) := by
  simp only [Suite.Codec.inputs, hW, not_or, List.length_map, List.length_ofFn, List.mem_map,
    List.mem_ofFn]
  refine ⟨fun h => h rfl, ?_⟩
  rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, h⟩
  exact absurd (xs i).2 (not_lt.2 h)

variable (W H) in
/-- A real session state and the simulated one from which it is rebuilt. -/
def Rebuilt (a : Option (C.suite N).ClientState)
    (b : ((C.suite N).ClientKey × Bytes × List Bytes) × Option (Dummy P × Sel P)) : Prop :=
  (a = none ∧ b.2 = none) ∨ ∃ t xs h ct z sel, partialInv W.tag b.1.2.1 = some t ∧
    b.1.2.2 = W.inputs xs ∧ (C.suite N).H.toH (down H (.inl (.ht b.1.1.kid t))) = some h ∧
    Fit Good b.1.1 h (pts (down H) b.1.1.kid t xs) ∧ b.2 = some ((b.1.1.kid, t, ct, z), sel) ∧
    a = some ((C.suite N).rebuild b.1.1 t xs ((C.suite N).P.tagKey ((C.suite N).keyOf Good b.1.1.K) h)
      (pts (down H) b.1.1.kid t xs) ct z sel)

omit hW in
theorem det_test (k t xs) : ∃ v, Gives H (testStart W Good k t xs) v := by
  unfold testStart; split
  exacts [⟨_, (eval_upDown _).trans (eval_unfit ..)⟩, ⟨_, rfl⟩]

theorem start_rel (ck t xs) (ht : Gives H (testStart W Good ck t xs) false) :
    Lift (Both fun x y => x.1 = y.1 ∧ Rebuilt W Good H x.2 y.2) 0
      ((blindW W (midBody Good) ck t xs).eval H)
      ((((typed W (attempts W) Good).simulated (earlySim W Good) false).blind ck t xs).eval H) := by
  simp only [simulated, earlySim, clientSim, blindW, testStart, eval_bind, eval_coin,
    PMF.bind_const, eval_map] at ht ⊢
  rcases e : partialInv W.tag t with _ | t'
  · simpa [PMF.pure_map] using Lift.pure ⟨rfl, .none⟩
  rcases e' : partialInv W.inputs xs with _ | v
  · simp only [if_pos (inputs_none hW e')]
    simpa [PMF.pure_map] using Lift.pure ⟨rfl, .none⟩
  obtain rfl := partialInv_some e'
  simp only [e, e', Gives, eval_upDown, eval_unfit] at ht
  have ht := (PMF.mem_support_pure_iff _ _).1 (ht ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
  simp only [if_neg (inputs_ok hW v), eval_map, eval_upDown, blindBy, dummyBlind]
  rw [eval_hash_bind, eval_hash_bind]
  rcases eh : (C.suite N).H.toH (down H (.inl (.ht ck.kid t'))) with _ | h
  · simpa [PMF.pure_map] using Lift.pure ⟨rfl, .none⟩
  have fit : Fit Good ck h (pts (down H) ck.kid t' v) := by
    by_contra c; simp [eh, c] at ht
  simp only [Option.elim, eval_bind, eval_points, PMF.pure_bind, eval_liftCl, midBody, if_pos fit,
    dummyBody, eval_coin, eval_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
  refine Lift.bind_same _ fun o _ => Lift.bind_same _ fun sel _ => .pure ⟨rfl, ?_⟩
  rcases o with ⟨n, _ | r⟩
  · exact .none
  · exact .some ⟨rfl, .inr ⟨t', v, h, _, _, sel, e, rfl, eh, fit, rfl, rfl⟩⟩

theorem finish_rel (a b r) (h : Rebuilt W Good H a b) :
    Lift (fun o o' => o.1 = o'.1 ∧ Rebuilt W Good H o.2 o'.2) 0 (((typed W (attempts W) Good).finalize a r).eval H)
      ((((typed W (attempts W) Good).simulated (earlySim W Good) false).finalize b r).eval H) := by
  obtain ⟨⟨ck, tb, xb⟩, b⟩ := b
  dsimp only [Rebuilt] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨t, xs, h, ct, z, sel, e, rfl, eh, fit, rfl, rfl⟩
  · exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  simp only [simulated, earlySim, typed, attempts, wFinalize] at e eh fit ⊢
  rcases partialInv W.resp r with _ | r
  · exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  have up' : ∀ {β γ} (f : β → γ) (p : (C.suite N).M β),
      (liftR (f <$> (C.seeding N).lift p) : Comp (TQ C N) (TR C N) γ).eval H = (p.eval (down H)).map f :=
    fun f p => by rw [liftR, subst_map, eval_map]; exact congrArg _ (eval_upDown p)
  obtain ⟨ok, hok⟩ := det_simAcceptWith (down H) ck.kid t ct z r sel
  simp only [eval_map, eval_bind, up', eval_upDown, Suite.finalize,
    accept_rebuild fun i => (fit.2 i).2, hok, PMF.pure_bind, PMF.pure_map]
  cases ok
  · simp only [Bool.false_eq_true, if_false, pure_def, eval_pure, PMF.pure_map]
    exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  have inj : Function.Injective W.input := fun a b e => Subtype.ext (by rwa [hW, hW] at e)
  let y := fun i => down H (.inl (.h2 ck.kid t (xs i) ((C.suite N).delta z r i *
    (C.suite N).P.chi ((C.suite N).P.tagKey ((C.suite N).keyOf Good ck.K) h + pts (down H) ck.kid t xs i))))
  have h1 : (forFin fun i => Suite.hash (.h2 ck.kid t (xs i) ((C.suite N).unblind ((C.suite N).rebuild
      ck t xs ((C.suite N).P.tagKey ((C.suite N).keyOf Good ck.K) h) (pts (down H) ck.kid t xs) ct z sel) r.y i)) :
      (C.suite N).M _).eval (down H) = PMF.pure y :=
    gives_forFin fun i => by rw [unblind_rebuild]; rfl
  have h2 : (((W.inputs xs).zip (List.ofFn ((C.suite N).delta z r))).mapM fun xd =>
      (·.getD []) <$> (clientSim W Good).fn ck xd.2 tb xd.1).eval H =
      PMF.pure (List.ofFn fun i => encD (y i)) := by
    rw [Suite.Codec.inputs, List.ofFn_eq_map, List.ofFn_eq_map, List.ofFn_eq_map, List.zip_map',
      List.mapM_map]
    refine eval_mapM (fun i => ?_) _
    simp only [Gives, clientSim, keyFn, e, Function.partialInv_left inj, Function.comp, eval_map]
    erw [eval_upDown]
    rw [eval_hash_bind, eh]
    dsimp only
    rw [eval_hash_bind]
    erw [if_neg (not_or.2 (fit.2 i))]
    exact PMF.pure_map ..
  simp only [if_true, eval_map, eval_bind, eval_pure, pure_def]
  erw [h1, h2]
  simp only [PMF.pure_map, PMF.pure_bind]
  exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩

omit hW in
theorem claim_holds (det : ∀ pk π, ((C.suite N).checkKey pk π).Det) (pk ref l ck t xs)
    (hv : May H ((typed W (attempts W) Good).validate pk ref) (l, some ck)) (ht : Gives H (testStart W Good ck t xs) true) :
    Gives H (up (judge (S := C.suite N) Good (toClaim W (pk, t, xs)))) true := by
  simp only [May, typed, attempts, wValidate, eval_map, liftR, subst_map,
    PMF.mem_support_map_iff] at hv
  obtain ⟨_, ⟨o, ho, rfl⟩, e⟩ := hv
  have eo : o = some ck := (Option.filter_eq_some_iff.1 (congrArg Prod.snd e)).1
  subst eo
  unfold testStart at ht
  unfold toClaim
  dsimp only
  rcases ek : partialInv W.pk (cut pk) with _ | k
  · simp [ek] at ho
  rw [ek] at ho
  split at ht
  swap
  · have := (PMF.mem_support_pure_iff _ _).1 (ht ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
    cases this
  rename_i t xs et ex
  obtain ⟨o, hd⟩ := (det k.1 k.2).eval_pure (H := down H)
  erw [eval_upDown, hd] at ho
  obtain rfl : some ck = o := by simpa using ho
  rw [Gives, eval_upDown] at ht
  simp only [et, ex, Gives, eval_upDown, judge, eval_bind, hd, PMF.pure_bind, ht]

/-- Hash queries of all parties. -/
def qsimT (n c cL qH qL qS qF : ℕ) : ℕ :=
  qH + (cL * qL + (3 * (1 + n + c) + 3 * (1 + n)) * qS + 3 * (1 + n) * qF)

omit hW in
theorem qb_test (ck t xs) : (testStart W Good ck t xs).QBound (3 * (1 + P.nMain)) := by
  unfold testStart; split
  swap; · exact .pure _ _
  refine qb_upLift ?_
  unfold unfit; split_ifs
  swap; · exact .pure _ _
  refine .bind (Cost.ask _) fun r => ?_
  split
  exacts [(qb_points ..).bind (m := 0) fun _ => .pure _ _, .pure _ _]

/-- The step that holds in every `Pointwise` model. -/
theorem mid_sim (det : ∀ pk π, ((C.suite N).checkKey pk π).Det) {M : Model (TQ C N) (TR C N)} {ok}
    (pw : M.Pointwise ok) (A : Env M ℕ α) :
    Close (Pr (M.run ((bodied W Good (midBody Good)).claimant (testStart W Good) A >>= fun c =>
        Model.hon (up (judge (S := C.suite N) Good (c.bind (toClaim W)))))) (· = true))
      (M.run (Prod.fst <$> Model.serve (bodied W Good (midBody Good)).fullOnly A {}))
      (M.run (Prod.fst <$> Model.serve ((typed W (attempts W) Good).simulated (clientSim W Good) false).fullOnly A {})) := by
  rw [pw.run_eq
    (c := Prod.fst <$> Model.serve ((typed W (attempts W) Good).simulated (clientSim W Good) false).fullOnly A {})
    (c' := Prod.fst <$> Model.serve ((typed W (attempts W) Good).simulated (earlySim W Good) false).fullOnly A {})
    fun H _ _ e t => by simpa only [Model.at_serve] using early_late W Good (H := H) e t A]
  refine (pw.close_bad
    (c'' := Model.serve ((bodied W Good (midBody Good)).track (testStart W Good)) A ({}, [], none))
    (bad := fun o => o.2.2.2.isSome) fun H _ _ e t => ?_).mono
      ((pw.pr_le (ε := 0) fun H _ _ e t => le_add_right ?_).trans_eq (add_zero _))
  · have := (typed W (attempts W) Good).until_test (testStart W Good) (Rebuilt W Good H)
      (det_test Good) (start_rel Good hW) (finish_rel Good hW) e t A
    rw [Model.at_serve, Model.at_serve, Model.at_serve] at this
    exact this
  · have := (bodied W Good (midBody Good)).claimant_holds (H := H)
      (testStart W Good) (judge := fun c => up (judge (S := C.suite N) Good (c.bind (toClaim W))))
      (det_test Good) (claim_holds Good det) e t A
    rw [claimant, Model.at_serve] at this
    exact this

section
omit hW

/-- Counts the key proof's queries in a program of the suite. -/
def wPkS (S : Suite) : S.Q → ℕ | .inr (.inr _) => 1 | _ => 0

theorem key_lift {c : (C.suite N).M α} (h : c.Cost (wPkS _) 0) :
    ((C.seeding N).lift c).Cost (C.seeding N).wPk 0 := by
  refine Cost.subst (fun q => ?_) h
  rcases q with (_ | _ | _ | _ | _ | _) | _ | _
  any_goals exact Cost.ask _
  exact (Cost.ask _).bind (m := 0) fun _ => (Cost.ask _).bind (m := 0) fun _ => Cost.ask _

theorem key_hash {S : Suite} (q : S.HQ) : (Suite.hash q).Cost (wPkS S) 0 := Cost.ask _
theorem key_cl {S : Suite} (c : Comp S.cl.Q S.cl.R α) : (liftCl c).Cost (wPkS S) 0 :=
  Cost.subst (w := fun _ => 0) (fun q => Cost.ask (w := wPkS S) (.inr (.inl q))) (Cost.zero c)
theorem key_points {S : Suite} (kid t) (xs : S.Inputs) :
    (forFin fun i => S.H.toX <$> Suite.hash (.h1 kid t (xs i))).Cost (wPkS S) 0 :=
  (cost_forFin fun _ => (key_hash _).map _).mono (by simp)

theorem key_blindW (W : (C.suite N).Codec) (body k t xs) :
    (blindW W body k t xs).Cost (C.seeding N).wKey 0 := by
  refine .sample _ _ _ fun _ => ?_
  split
  swap; · exact .pure _ _
  refine (Cost.liftR (key_lift ((key_hash _).bind (m := 0) fun r => ?_))).map _
  cases (C.suite N).H.toH r
  exacts [.pure _ _, (key_points ..).bind (m := 0) fun _ => key_cl _]

theorem key_wFinalize (W : (C.suite N).Codec) (st r) :
    ((C.seeding N).wFinalize W st r).Cost (C.seeding N).wPk 0 := by
  unfold wFinalize; split
  swap; · exact .pure _ _
  rename_i r _
  refine key_lift (.bind (n := 0) (m := 0) ?_ fun o => ?_)
  · unfold accept; split_ifs
    exacts [.pure _ _, .pure _ _, (key_hash _).bind (m := 0) fun _ => .pure _ 0]
  · split_ifs
    exacts [((cost_forFin fun i => key_hash (S := C.suite N) (.h2 st.kid st.tag (st.inputs i)
      ((C.suite N).unblind st r.y i))).mono
      (by simp)).map _, .pure _ _]

theorem key_finalize (W : (C.suite N).Codec) (Good st r) :
    ((typed W (attempts W) Good).finalize st r).Cost (C.seeding N).wKey 0 := by
  cases st
  exacts [.pure _ _, (Cost.liftR ((key_wFinalize W ..).map _)).map _]

theorem key_test (ck t xs) : (testStart W Good ck t xs).Cost (C.seeding N).wKey 0 := by
  unfold testStart; split
  swap; · exact .pure _ _
  refine Cost.liftR (key_lift ?_)
  unfold unfit; split_ifs
  swap; · exact .pure _ _
  refine (key_hash _).bind (m := 0) fun r => ?_
  split
  exacts [(key_points ..).bind (m := 0) fun _ => .pure _ _, .pure _ _]

theorem key_fullOnly {Leak} {S : Scheme (TQ C N) (TR C N) Leak}
    (hv : ∀ pk r, (S.validate pk r).QBound cL)
    (hb : ∀ k t xs, (S.blind k t xs).Cost (C.seeding N).wKey 0)
    (hf : ∀ st r, (S.finalize st r).Cost (C.seeding N).wKey 0) (q s) :
    (S.fullOnly q s).Cost (C.seeding N).wKey (cL * q.wLoad) := by
  rcases q with (⟨pk, ref⟩ | _) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [Scheme.fullOnly, Scheme.clients]
  · exact ((hv ..).mono_weight (C.seeding N).wKey_le).bind' (fun _ => .pure _ 0) (by simp [Cli.wLoad])
  · exact .pure _ _
  · split
    exacts [(hb ..).bind' (fun _ => .pure _ 0) (by simp), .pure _ _]
  · split
    · split_ifs
      exacts [.pure _ _, (hf ..).bind' (fun _ => .pure _ 0) (by simp)]
    · exact .pure _ _

theorem cost_serve_key {M : Model (TQ C N) (TR C N)} {G σ : Type} {RG : G → Type} {w : G → ℕ}
    {h : ∀ q, σ → Comp (TQ C N) (TR C N) (RG q × σ)}
    (hk : ∀ q s, (h q s).Cost (C.seeding N).wKey (w q)) {A : M.Adv G RG α} {n m}
    (h₁ : Model.Hashes A n) (h₂ : Model.Calls A w m) (s : σ) :
    (Model.serve h A s).Cost (Sum.elim M.cost (C.seeding N).wKey) (n + m) := by
  refine Cost.sim ?_ (Cost.add h₁ h₂) s
  rintro ((e | q) | q) s
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.map ((Cost.ask (w := Sum.elim M.cost (C.seeding N).wKey) (.inr q)).mono
      ((C.seeding N).wKey_le q)) _
  · exact (Cost.liftR (w := Sum.elim M.cost (C.seeding N).wKey) (hk q s)).mono (Nat.le_add_left _ _)
end

variable (W) in
/-- The program that names an unfit start. -/
noncomputable abbrev midClaimant {M : Model (TQ C N) (TR C N)} (A : Env M ℕ α) :=
  (bodied W Good (midBody Good)).claimant (testStart W Good) A

section
variable (hs : QSession (S := C.suite N) Good c ε) (det : ∀ pk π, ((C.suite N).checkKey pk π).Det)
  (hv : ∀ b, ((C.seeding N).wValidate W b).QBound cL) {M : Reg (TQ C N)}
  {A : Env (qrom (TR C N) M) ℕ α} {qH qL qS qF T} (hA : EnvBound A qH qL qS qF)
  (h0 : Model.Calls A Cli.wShort 0) (hT : qsimT P.nMain c cL qH qL qS qF ≤ T)

include hs det hv hA h0 hT in
theorem q_simOf {x} (hx : Pr ((qrom (TR C N) M).run (midClaimant W Good A >>= fun c =>
      Model.hon (up (judge (S := C.suite N) Good (c.bind (toClaim W)))))) (· = true) ≤ x) :
    Close (qS * ε (T + 3 + 3 * P.nMain) + x) ((typed W (ideal W) Good).withClients ⊤ A)
      (((typed W (attempts W) Good).simulated (clientSim W Good) false).withClients ⊤ A) := by
  unfold qsimT at hT
  have h1 := (real_mid W hs hv hA (T := T) (by nlinarith)).map Prod.fst
  rw [← Model.run_map', ← Model.run_map'] at h1
  rw [ideal_eq, typed_withBody, withClients, withClients, serve_fullOnly _ h0, serve_fullOnly _ h0]
  exact h1.trans ((mid_sim Good hW det (Model.Pointwise.qrom _ M) A).mono hx)

omit hW in
include hs hv hA hT in
theorem cost_midClaimant :
    (midClaimant W Good A).Cost (Sum.elim (qrom (TR C N) M).cost fun _ => 1) T := by
  refine Cost.map ((Model.cost_serve ?_ hA.hash (EnvBound.calls hA cL
    (3 * (1 + P.nMain + c) + 3 * (1 + P.nMain)) (3 * (1 + P.nMain))) _).mono hT) _
  have q := qb_fullOnly (S := bodied W Good (midBody Good)) (qb_validate (Good := Good) W hv)
    (qb_blind W hs.qb_mid) (qb_fin (Good := Good) W)
  rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) s
  · exact (q _ _).map _
  · refine Cost.bind' (n := 3 * (1 + P.nMain)) ?_ (fun _ => (q _ _).map _)
      (by simp [wCli, Cli.wLoad, Cli.wStart, Cli.wFinish]; omega)
    cases s.1.keys[k]?.bind id
    exacts [.pure _ _, qb_test ..]
  · exact (q _ _).map _
end

/-- **Client simulation in the QROM**, with ideal coins, for environments that load no key in its short form.
Sessions do not count for key soundness. -/
theorem q_sim₂ {εc : ℕ → ℕ → ℝ≥0∞} (hs : QSession (S := C.suite N) Good c ε) (hc : ClaimCore₂ C N Good εc)
    (det : ∀ pk π, ((C.suite N).checkKey pk π).Det)
    (hv : ∀ b, ((C.seeding N).wValidate W b).QBound cL) {M : Reg (TQ C N)}
    {A : Env (qrom (TR C N) M) ℕ α} {qH qL qS qF T} (hA : EnvBound A qH qL qS qF)
    (h0 : Model.Calls A Cli.wShort 0) (hT : qsimT P.nMain c cL qH qL qS qF ≤ T) :
    Close (qS * ε (T + 3 + 3 * P.nMain) + εc (qH + cL * qL) T)
      ((typed W (ideal W) Good).withClients ⊤ A)
      (((typed W (attempts W) Good).simulated (clientSim W Good) false).withClients ⊤ A) := by
  refine q_simOf Good hW hs det hv hA h0 hT ?_
  have := hc M ((·.bind (toClaim W)) <$> midClaimant W Good A) (qH + cL * qL) T
    (Cost.map (Cost.map (cost_serve_key ?_ hA.hash (hA.load.smul cL) _) _) _)
    ((cost_midClaimant Good hs hv hA hT).map _)
  · rw [bind_map_left] at this
    exact this
  have q := key_fullOnly (S := bodied W Good (midBody Good)) (qb_validate (Good := Good) W hv)
    (key_blindW W _) (key_finalize W Good)
  rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) s
  · exact (q _ _).map _
  · refine Cost.bind' (n := 0) ?_ (fun _ => (q _ _).map _) (by simp)
    cases s.1.keys[k]?.bind id
    exacts [.pure _ _, key_test ..]
  · exact (q _ _).map _

end Sylvanite.Final
