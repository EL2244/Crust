import Sylvanite.Proof.Math.Final.SimMain
/-!
The real and the simulated byte clients as typed clients, and the simulation of the clients from a bound on typed real
against all-dummy clients.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy Function
namespace Final
open Suite Seeding Model
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) {M : Model (TQ C N) (TR C N)} {α : Type}

theorem speaks_real (H) : Speaks W (typed W (attempts W) Good).blind
    (typed W (attempts W) Good).finalize (C.seeding N).seededGen (fun st g => st = some g)
    (· = none) H where
  blind_ok ck t xs t' xs' ht hx := by
    simp only [typed, attempts, wBlind, ht, hx, eval_bind, eval_coin, eval_map, eval_liftZ,
      PMF.map_comp]
    refine Lift.bind_same _ fun rnd _ => Lift.map_left (Lift.refl _ ?_)
    rintro ⟨n, _ | o⟩ -
    exacts [⟨rfl, .none⟩, ⟨rfl, .some ⟨rfl, rfl⟩⟩]
  blind_no ck t xs h := by
    have : ∀ rnd, (C.seeding N).wBlind W ck t xs rnd = .pure (0, none) := fun rnd => by
      unfold wBlind
      split
      · simp_all
      · rfl
    simp only [typed, attempts, eval_bind, eval_coin, eval_map, eval_liftZ]
    refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _)
    rw [this a]; exact PMF.pure_map ..
  fin_dead := by rintro _ r rfl; exact ⟨_, rfl, rfl⟩
  fin_no := by
    rintro _ g r rfl h
    exact ⟨none, rfl, by simp [typed, attempts, wFinalize, h, eval_liftZ, PMF.pure_map]⟩
  fin_ok := by
    rintro _ g r r' rfl h
    simp only [typed, attempts, wFinalize, h, eval_map, eval_liftZ, PMF.map_comp]
    refine Lift.map_iff (Lift.refl _ ?_)
    rintro (_ | y) - <;> exact ⟨rfl, rfl⟩

theorem mapM_ofFn {Q R} {ι γ : Type} {n} (f : Fin n → ι) (c : ι → Comp Q R γ) :
    (List.ofFn f).mapM c = List.ofFn <$> forFin fun i => c (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => 
    simp only [List.ofFn_succ, List.mapM_cons, ih, forFin, _root_.map_bind, bind_map_left]
    congr 1; funext a; congr 1; funext r
    exact congrArg Comp.pure (by simp [List.ofFn_succ])

theorem forFin_map {Q R γ δ} {n} (f : γ → δ) (c : Fin n → Comp Q R γ) :
    (forFin fun i => f <$> c i) = (f ∘ ·) <$> forFin c := by
  induction n with
  | zero => exact congrArg Comp.pure (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [forFin, ih, bind_map_left, _root_.map_bind]
    congr 1; funext a; congr 1; funext r
    exact congrArg Comp.pure (funext fun i => by cases i using Fin.cases <;> rfl)

theorem keyFn_eq (ok : W.Ok) (ck δ) {tag t} (ht : partialInv W.tag tag = some t) (x) :
    keyFn W Good ck δ tag (W.input x) =
      Option.map encD <$> (C.seeding N).lift (devOut Good ck t x δ) := by
  simp only [keyFn, ht, partialInv_left ok.input, devOut, lift]
  refine Eq.trans (congrArg _ ?_) (subst_map ..)
  refine Eq.trans ?_ (_root_.map_bind ..).symm
  congr 1; funext r
  split
  · rename_i h e
    simp only [e]
    refine Eq.trans ?_ (_root_.map_bind ..).symm
    congr 1; funext r
    split_ifs with a b b
    exacts [rfl, (b a).elim, (a b).elim, (Functor.map_map ..).symm]
  · rename_i e
    split
    exacts [(e _ ‹_›).elim, rfl]

theorem outs_eq (ok : W.Ok) (ck) {tag t} (ht : partialInv W.tag tag = some t) (xs)
    (δ : Fin P.nMain → P.F) :
    ((W.inputs xs).zip (List.ofFn δ)).mapM (fun xd => (·.getD []) <$>
      (liftR (keyFn W Good ck xd.2 tag xd.1) : Comp (TQ C N) (TR C N) _)) =
    encOuts <$> liftR ((C.seeding N).lift (forFin fun i => devOut Good ck t (xs i) (δ i))) := by
  have z : (W.inputs xs).zip (List.ofFn δ) = List.ofFn fun i => (W.input (xs i), δ i) :=
    List.ext_getElem (by simp [Codec.inputs]; rfl) fun i a b => by simp [Codec.inputs]; rfl
  rw [z, mapM_ofFn]
  simp only [keyFn_eq W Good ok _ _ ht, liftR, subst_map, Functor.map_map]
  rw [forFin_map, Functor.map_map, lift, subst_forFin, subst_forFin]
  congr 1; funext y
  exact congrArg List.ofFn (funext fun i => by
    dsimp only [Function.comp]; rcases y i with _ | _ <;> rfl)

theorem inputs_valid (hW : ∀ x, W.input x = x.1) (xs : List Bytes) :
    partialInv W.inputs xs = none ↔ (xs.map List.length).length ≠ P.nMain ∨
      ∃ n ∈ xs.map List.length, 65535 ≤ n := by
  rw [partialInv_none, ← not_iff_not]
  push Not
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨by simp [Codec.inputs]; rfl, fun n hn => ?_⟩
    simp only [Codec.inputs, List.mem_map, List.mem_ofFn] at hn
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hn
    rw [hW]; exact (x i).2
  · rintro ⟨h1, h2⟩
    rw [List.length_map] at h1
    refine ⟨fun i => ⟨xs[i.val]'(lt_of_lt_of_eq i.2 h1.symm), h2 _ (List.mem_map_of_mem (List.getElem_mem _))⟩, ?_⟩
    refine List.ext_getElem (by simp [Codec.inputs, h1]; rfl) fun i a b => ?_
    simp only [Codec.inputs, List.getElem_ofFn]
    exact hW _

theorem speaks_sim (ok : W.Ok) (hW : ∀ x, W.input x = x.1) (H) :
    Speaks W ((typed W (attempts W) Good).simulated (clientSim W Good) false).blind
    ((typed W (attempts W) Good).simulated (clientSim W Good) false).finalize
    ((C.seeding N).ofGen (dummyGen Good))
    (fun st g => st.1.1 = g.1 ∧ partialInv W.tag st.1.2.1 = some g.2.1 ∧
      partialInv W.inputs st.1.2.2 = some g.2.2.1 ∧ st.2 = some (g.1.kid, g.2.1, g.2.2.2))
    (·.2 = none) H where
  blind_ok ck t xs t' xs' ht hx := by
    have v := mt (inputs_valid W hW xs).2 (by simp [hx])
    simp only [Scheme.simulated, clientSim, ht, if_neg v, dummyGen, lift, subst_map, eval_map,
      eval_liftZ, PMF.map_comp]
    refine Lift.map_iff (Lift.refl _ ?_)
    rintro ⟨n, _ | o⟩ -
    exacts [⟨rfl, .none⟩, ⟨rfl, .some ⟨rfl, rfl, ht, hx, rfl⟩⟩]
  blind_no ck t xs h := by
    simp only [Scheme.simulated, clientSim]
    split
    · rw [if_pos ((inputs_valid W hW xs).1 (by simp_all))]; rfl
    · rfl
  fin_dead := by rintro ⟨a, _⟩ r rfl; exact ⟨(a, none), rfl, rfl⟩
  fin_no := by
    rintro ⟨a, _⟩ g r ⟨-, -, -, rfl⟩ h
    exact ⟨(a, none), rfl, by simp only [Scheme.simulated, clientSim, h]; rfl⟩
  fin_ok := by
    rintro ⟨⟨k, tag, xs⟩, _⟩ ⟨ck, t, xs', ct, z⟩ r r' ⟨h1, ht, hx, h4⟩ h
    dsimp only at h1 ht hx h4
    subst h1 h4
    obtain rfl := partialInv_some hx
    simp only [Scheme.simulated, clientSim, h, dummyGen, lift, subst_bind, eval_bind, eval_map,
      eval_liftZ, PMF.bind_map]
    refine Lift.bind_same _ fun b _ => ?_
    cases b
    · exact Lift.pure ⟨rfl, rfl⟩
    · simp only [Function.comp, if_true, Bool.false_eq_true, if_false, subst_map, eval_bind,
        eval_map]
      have e := congrArg (Comp.eval H) (outs_eq W Good ok k ht xs' ((C.suite N).delta z r'))
      rw [eval_map, eval_liftZ] at e
      erw [e, PMF.bind_map]
      exact Lift.bind_same _ fun y _ => Lift.pure ⟨rfl, rfl⟩

/-- **Simulation of the clients**, from a bound `δ` on typed real against all-dummy clients. -/
theorem simCore (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) (ok : W.Ok)
    (hW : ∀ x, W.input x = x.1) {p} (avg : (romT β).Pointwise p)
    (det : ∀ pk π, ((C.seeding N).lift ((C.suite N).checkKey pk π)).Det)
    {Dcl Dpk ε} (hZ : (C.seeding N).Faithful Dcl Dpk ε) {c : ℕ}
    (hv : ∀ pk r, ((typed W (attempts W) Good).validate pk r).QBound c) {δ : ℕ → ℕ → ℕ → ℝ≥0∞}
    (h : ∀ G {α : Type} (e : Comp (C.suite N).CQ ((C.suite N).CRo (C.suite N).Outs) α) qH qS qF,
      e.Cost CQ.wH qH → e.Cost CQ.wS qS → e.Cost CQ.wF qF → Close (δ qH qS qF)
        ((C.suite N).realClients G (e.subst upC)) ((dummyGen Good).run G e)) :
    (typed W (attempts W) Good).SimCore (clientSim W Good) (romT β) fun qH qL qS qF =>
      δ (qH + c * qL) qS qF + 4 * (C.seeding N).kidErr (qH + c * qL + 5 * qS)
        + (C.seeding N).blindErr ε (qH + c * qL) qS := by
  intro α A qH qL qS qF hA hs
  have d : ∀ (H : ∀ q, (C.seeding N).R q) pk π,
      ∃ o, ((C.seeding N).lift ((C.suite N).checkKey pk π)).eval H = PMF.pure o := fun H pk π => by
    have := det pk π
    generalize (C.seeding N).lift ((C.suite N).checkKey pk π) = x at this
    induction this with
    | pure a => exact ⟨a, rfl⟩
    | query q k _ ih => exact ih _
  have e1 := withClients_eq W Good avg (fun H _ => ⟨_, _, speaks_real W Good H⟩) d hs
  have e2 := withClients_eq W Good avg (fun H _ => ⟨_, _, speaks_sim W Good ok hW H⟩) d hs
  rw [romT_zh] at e1 e2
  obtain ⟨a, b, c⟩ := cost_zEnv W Good β hv hA
  have k := seeded_close hZ (dummyGen Good) a b c fun G e => h G e _ _ _
  rw [← e1, ← e2] at k
  exact k

end Final
end Sylvanite
