import Sylvanite.Proof.Math.Quantum.Thin
import Sylvanite.Proof.Math.Cost.Lower
/-! The key is published over a table of strings as in Proof/Math/Cost/Mid, and a quantum experiment
follows. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Cost
open Sylvanite.Comp hiding pure

namespace Cost
variable {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R) (Y : Parts S)

/-- Programs on strings and symbols. -/
abbrev SymStr (S : Suite) := Comp (Bytes ⊕ S.SymQ) (SumR (RB Bytes Block) fun _ => S.P.F)

/-- Such a program over the public table. -/
def onBoth {α} (c : SymStr S α) : U S α :=
  c.subst fun
    | .inl b => op (.hash b)
    | .inr q => ask (Q := TOp ⊕ S.SymQ) (R := SumR TOp.Ans fun _ => S.P.F) (.inr q)

/-- The first part of `after`. -/
noncomputable def publishAll (M : S.P.MatA) (mat : S.P.PubMat) : U S (Option S.Pub) := do
  let ws ← draws Y.sizes
  let some (pk, π, E) ← lower β (OwnM.hon (Y.publish M mat ws)) | pure none
  E.reverse.forM (setQ β)
  let kid ← lower β (OwnM.hon (hash (.kid pk π)))
  pure (some ⟨pk, π, kid, M⟩)

/-- Publication by `pub`, then `D`. -/
def thenPlay (pub : U S (Option S.Pub)) (D : S.Pub → SymStr S Bool) : U S Bool :=
  pub >>= fun o => o.elim (pure false) fun k => onBoth (D k)

/-- A typed quantum experiment after the key id, as a classical program. -/
noncomputable def serveQ {N : Reg S.Q} (B : S.After N) (G : S.SymQ → S.P.F) (M : S.P.MatA)
    (pk : PubKey S.H) (π : S.pk.Proof) : S.M Bool :=
  hash (.kid pk π) >>= fun kid => den ask (B.withSym G ⟨pk, π, kid, M⟩)

variable {β Y} (G : S.SymQ → S.P.F) {α : Type}

theorem runF_onBoth (c : SymStr S α) (H : Fun2) :
    (onBoth c).run (semF G) H = ((c.subst (fixCalls G)).eval H.1).map (·, H) := by
  induction c with
  | pure a => exact (PMF.pure_map (fun x => (x, H)) a).symm
  | sample p k ih => simp only [onBoth] at ih; simp [onBoth, ih, PMF.map_bind]
  | query x k ih =>
    simp only [onBoth] at ih
    rcases x with b | q <;> exact (PMF.pure_bind ..).trans (ih _)

theorem plain_onBoth (c : SymStr S α) : (onBoth c).Plain :=
  Cost.subst (w := fun _ => 0) (by rintro (q | q) <;> exact Cost.ask _) (Cost.zero c)

theorem plain_publishAll (M mat) : (publishAll β Y M mat).Plain := by
  refine .bind0 ?_ fun ws => .bind0 (plain_lower _ _) fun o => ?_
  · induction Y.sizes with
    | nil => exact .pure _ _
    | cons n ns ih => exact .bind0 (plain_draw n) fun _ => ih.map _
  split
  · exact .bind0 (plain_forM _ fun e => .bind0 (plain_onPub _) fun _ =>
      plain_forM _ fun _ => Cost.ask _) fun _ => .bind0 (plain_lower _ _) fun kid => .pure _ _
  · exact .pure _ _

theorem plain_thenPlay {pub : U S (Option S.Pub)} (h : pub.Plain) (D) : (thenPlay pub D).Plain :=
  .bind0 h (by rintro (_ | k); exacts [.pure _ _, plain_onBoth _])

variable (β Y) in
/-- The same game over strings and typed queries. -/
noncomputable def afterC (D : S.Pub → Comp Bytes (RB Bytes Block) Bool) (M : S.P.MatA)
    (mat : S.P.PubMat) : CB Z Bool :=
  coin (wordsLaw Y.sizes) >>= fun ws => liftR (Z.lift (Y.publish M mat ws)) >>= fun
    | none => .pure false
    | some (pk, π, E) => (liftR (Z.lift (hash (.kid pk π))) >>= fun kid =>
        liftL (D ⟨pk, π, kid, M⟩)).subst (β.patchC (inZ Z E))

theorem liftL_lower (c : Comp Bytes (RB Bytes Block) α) : (liftL c).subst β.lower = c := by
  rw [liftL, subst_subst]; exact subst_ask_id c

theorem outF_thenPlay (D M mat) (H : Fun2) : Upper.outF G (thenPlay (publishAll β Y M mat) D) H =
    ((afterC β Y (fun k => (D k).subst (fixCalls G)) M mat).subst β.lower).eval H.1 := by
  simp only [Upper.outF, thenPlay, publishAll, afterC, run_bind, runF_draws, runF_lower, msAt_hon,
    PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def, subst_bind, subst_coin, eval_bind,
    eval_coin, eval_liftR]
  congr 1; funext ws; congr 1; funext o
  rcases o with _ | ⟨pk, π, E⟩
  · simp [PMF.pure_map]
  · obtain ⟨O, P⟩ := H
    dsimp only
    rw [← subst_bind, eval_patchC]
    simp only [run_bind, runF_setAll, PMF.pure_bind, runF_lower, msAt_hon, PMF.bind_map,
      PMF.bind_bind, Function.comp_def, subst_bind, eval_bind, eval_liftR, liftL_lower, run_pure,
      pure_def, Option.elim_some, runF_onBoth, PMF.map_comp]
    exact congrArg _ (funext fun _ => PMF.map_id _)

theorem eval_raise (c : Comp Bytes (RB Bytes Block) α) (t : β.Tab) (H) :
    (Prod.fst <$> (liftL c).sim β.raise t).eval H =
      (β.toLocal.inner c (Log.join t.1 t.2)).eval H := by
  have sp := congrArg (PMF.map Prod.fst) (run_ro_split (unif β.SideR)
    ((c.subst β.toLocal.link).subst (fixL' H)) (Log.join t.1 t.2))
  rw [PMF.map_comp, Log.left_join, Log.right_join] at sp
  rw [Local.inner, eval_map, eval_map, eval_keepL]
  refine Eq.trans ?_ sp.symm
  rw [liftL, sim_subst, eval_sim, subst_subst, run_subst]
  congr 2
  funext b t
  have u₁ : (fun q => unif β.SideR (.inl q)) = unif β.Rest := rfl
  have u₂ : (fun q => unif β.SideR (.inr q)) = unif (RB Bytes Block) := rfl
  rw [u₁, u₂, sim_ask]
  simp only [Bridge.raise, toLocal]
  cases β.dec b with
  | none => simp [fixL', prodH, PMF.map, Function.comp_def]
  | some x => simp [fixL', prodH, PMF.map, Function.comp_def, ask]

variable (β) in
/-- `D` with the symbols `G`, over typed queries, with its own table from `L`. -/
noncomputable def ownTab (D : S.Pub → SymStr S Bool) (L : Log _ β.SideR) (k : S.Pub) : Z.M Bool :=
  β.toLocal.inner ((D k).subst (fixCalls G)) L

/-- No key id and nothing of the client proof. -/
def Clean (L : S.Logs) : Prop := NoKid L ∧ L.2.1 = []

theorem Clean.run {p : S.M α} (hp : KeyOnly p) {L : S.Logs} (h : Clean L) :
    ∀ o ∈ (p.run S.rom L).support, Clean o.2 := fun o ho => ⟨h.1.run hp o ho, by
  replace h := h.2
  induction p generalizing L with
  | pure a => rw [run_pure, PMF.support_pure] at ho; exact ho ▸ h
  | query q k ih =>
    rw [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    refine ih _ (hp.of_query.2 _) ho ?_
    rcases q with q | q | q
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx; exact h
    · exact hp.of_query.1.elim
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy; exact h
  | sample p k ih =>
    rw [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, -, ho⟩ := ho
    exact ih _ (Cost.of_sample hp _) ho h⟩

theorem Clean.foldr {L : S.Logs} (h : Clean L) {E : Log S.Q S.R} (hE : ∀ e ∈ E, IsKey e.1) :
    Clean (E.foldr Logs.add L) := by
  induction E with
  | nil => exact h
  | cons e E ih =>
    have := ih fun e he => hE e (by simp [he])
    have he := hE e (by simp)
    refine ⟨this.1.add he, ?_⟩
    rcases e with ⟨q | q | q, r⟩
    exacts [this.2, he.elim, this.2]

theorem get_setTab {T : Log Z.Q Z.R} (h : Clean (splitZ T).1) (hx : (splitZ T).2 = []) (k : S.Pub)
    (d) (q) : (Z.setTab k (⟨.kid k.pk k.π, k.kid⟩ :: (splitZ T).1.1, (splitZ T).1.2) d).get q =
      Log.get (⟨.inr (.kid0 d.1 d.2), k.kid⟩ :: ⟨.inr (.kid2 k.π), d.2⟩ ::
        ⟨.inr (.kid1 k.pk), d.1⟩ :: T) q := by
  classical
  have j := joined_joinTab (Z := Z) (Bq := Unit) (A := Unit)
    (G9.join (⟨.kid k.pk k.π, k.kid⟩ :: (splitZ T).1.1, [], (splitZ T).1.2.2)) k.pk k.π k.kid d (.inr q)
  rw [← Z.right_joinTab (Bq := Unit) (A := Unit), Log.get_right, j]
  have a := G9.join_split (⟨.kid k.pk k.π, k.kid⟩ :: (splitZ T).1.1, [], (splitZ T).1.2.2)
  rcases q with q | x
  · rw [Log.get_cons_ne (by simp), Log.get_cons_ne (by simp), Log.get_cons_ne (by simp),
      ← Log.get_left]
    rcases q with q | q | q
    · rw [← Log.get_left]
      by_cases hq : wKid (.inl q) = 0
      · rw [keyEmb_dec hq]
        refine Option.map_id'.trans ?_
        rw [← Log.get_left, show Log.left _ = _ from congrArg (·.1) a]
        exact Log.get_cons_ne (by rintro rfl; cases hq) _ _
      · cases q <;> first | exact absurd rfl hq | skip
        exact Eq.trans (by simp [keyEmb, kidTab, Log.get_cons_ne]) (h.1 _ _).symm
    · refine Option.map_id'.trans ?_
      rw [← Log.get_right, ← Log.get_left, show Log.left _ = _ from congrArg (·.2.1) a,
        ← Log.get_right, ← Log.get_left, show T.left.right.left = [] from h.2]
    · refine Option.map_id'.trans ?_
      rw [← Log.get_right, ← Log.get_right, show Log.right _ = _ from congrArg (·.2.2) a,
        ← Log.get_right, ← Log.get_right]; rfl
  · change Log.get (kidTab k.pk k.π k.kid d) (.inr (.inr x)) = _
    rw [← Log.get_right, ← Log.get_right, ← Log.get_right]
    exact congrArg (fun l => Log.get (_ :: _ :: _ :: l) x) hx.symm

variable {N : Reg S.Q} {B : S.After N}

/-- The typed experiment is `c` from the table that holds the key id's chain. -/
def Matches (B : S.After N) (c : S.Pub → Z.M Bool) : Prop :=
  ∀ (k : S.Pub) (L : S.Logs), L.1.get (.kid k.pk k.π) = some k.kid →
    outS (den ask (B.withSym G k)) L = Z.twoSd.bind fun d => out (unif _) (c k) (Z.setTab k L d)

theorem kid_exact {c : S.Pub → Z.M Bool} (hc : Matches G B c) {T : Log Z.Q Z.R}
    (h : Clean (splitZ T).1) (hx : (splitZ T).2 = []) (M pk π) :
    out (unif _) (Z.lift (hash (.kid pk π)) >>= fun kid => c ⟨pk, π, kid, M⟩) T =
      outS (serveQ B G M pk π) (splitZ T).1 := by
  have n : ∀ x, T.get (.inr x) = none := fun x => by
    rw [← Log.get_right, show T.right = [] from hx]; rfl
  have u : ∀ x, unif Z.R (.inr x) = unif Z.XR x := fun _ => rfl
  have e₁ : outS (serveQ B G M pk π) (splitZ T).1 = (PMF.uniformOfFintype S.H.Kid).bind fun kid =>
      outS (den ask (B.withSym G ⟨pk, π, kid, M⟩))
        (⟨.kid pk π, kid⟩ :: (splitZ T).1.1, (splitZ T).1.2) := by
    simp only [outS, serveQ, run_bind, Suite.hash, run_ask, rom_h, ro_of_none _ (h.1 pk π), PMF.bind_map,
      PMF.map_bind]
    rfl
  rw [e₁, funext fun kid => hc ⟨pk, π, kid, M⟩ _ (Log.get_cons_self ..), PMF.bind_comm]
  refine (out_query (unif Z.R) (.inr (.kid1 pk)) _ T).trans ?_
  rw [ro_of_none _ (n _), u, PMF.bind_map, PMF.bind_bind]
  congr 1; funext d
  refine (out_query (unif Z.R) (.inr (.kid2 π)) _ _).trans ?_
  rw [ro_of_none _ ((Log.get_cons_ne (by simp) _ _).trans (n _)), u, PMF.bind_map, PMF.bind_map]
  congr 1; funext d'
  refine (out_query (unif Z.R) (.inr (.kid0 d d')) _ _).trans ?_
  rw [ro_of_none _ ((Log.get_cons_ne (by simp) _ _).trans
    ((Log.get_cons_ne (by simp) _ _).trans (n _))), u, PMF.bind_map]
  congr 1; funext kid
  refine Sylvanite.out_congr_eval fun H => congrArg (eval · _) (funext fun q => ?_)
  exact congrArg (·.getD (H q)) (get_setTab h hx ⟨pk, π, kid, M⟩ (d, d') q).symm

theorem afterC_raise (hP : PubShape Y) {D : S.Pub → Comp Bytes (RB Bytes Block) Bool} (t : β.Tab)
    (hc : Matches G B fun k => β.toLocal.inner (D k) (Log.join t.1 t.2)) (M mat) {T : Log Z.Q Z.R}
    (h : Clean (splitZ T).1) (hx : (splitZ T).2 = []) :
    out (unif _) (Prod.fst <$> (afterC β Y D M mat).sim β.raise t) T =
      published Y M mat (serveQ B G M) (splitZ T).1 := by
  simp only [afterC, published, coin_bind, sim_sample, sim_bind, raise_liftR, map_def,
    sample_bind, bind_assoc', out_sample, out_bind, pure_bind']
  congr 1; funext ws
  let f : Option (PubKey S.H × S.pk.Proof × Log S.Q S.R) × Z.Logs → PMF Bool := fun
    | (none, _) => PMF.pure false
    | (some (pk, π, E), s) => outS (serveQ B G M pk π) (E.foldr Logs.add s.1)
  refine Eq.trans ?_ ((run_lift_bind (hP.only M mat ws) T f).trans (congrArg _ (funext ?_)))
  swap; · rintro ⟨_ | ⟨pk, π, E⟩, L⟩ <;> rfl
  refine bind_congr_support _ ?_
  rintro ⟨_ | ⟨pk, π, E⟩, T'⟩ ho
  · simp [f]
  have hs : ((some (pk, π, E), splitZ T') : _ × Z.Logs) ∈ (((Y.publish M mat ws).run S.rom
      (splitZ T).1).map fun o => (o.1, o.2, (splitZ T).2)).support := by
    rw [← (hP.only M mat ws).run_lift, ← run_splitZ]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, ho, rfl⟩
  obtain ⟨⟨o, L'⟩, hs, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  have sp : splitZ (inZ Z E ++ T') = (E.foldr Logs.add L', []) := by
    rw [splitZ_inZ, ← e, hx]
  have k := kid_exact G hc (T := inZ Z E ++ T')
    (sp ▸ (h.run (hP.only M mat ws) _ hs).foldr (hP.keys _ _ _ _ _ _ _ _ hs)) (by rw [sp]) M pk π
  simp only [f]
  rw [splitZ_inZ] at k
  rw [← k, ← out_patch]
  refine (out_bind _ _ (fun o : Bool × β.Tab => Comp.pure o.1) _).symm.trans
    (Cost.out_congr_eval _ (fun H => ?_) _)
  rw [← map_def, eval_map, raise_patchC, ← eval_map, ← subst_map,
    eval_subst_of _ _ _ (eval_patch _ H), eval_subst_of _ _ _ (eval_patch _ H)]
  simp only [sim_bind, raise_liftR, map_bind, bind_map_left, eval_bind, eval_raise]

theorem lowerReal_of (hP : PubShape Y) {D : S.Pub → SymStr S Bool}
    (hc : Matches G B (ownTab β G D []))
    {p : S.M Bool} (hp : KeyOnly p) (M mat) :
    ((p.run S.rom S.noLogs).bind fun o =>
      if o.1 then published Y M mat (serveQ B G M) o.2 else PMF.pure false) =
    outU (onPub (strs β p) >>= fun b =>
      if b then thenPlay (publishAll β Y M mat) D else pure false) G {} := by
  let c := afterC β Y (fun k => (D k).subst (fixCalls G)) M mat
  have e1 : outU (onPub (strs β p) >>= fun b => if b then thenPlay (publishAll β Y M mat) D
      else Pure.pure false) G {} = out (unif _) ((liftR (Z.lift p) >>= fun b =>
        if b then c else .pure false : CB Z Bool).subst β.lower) [] := by
    rw [outU, Upper.out_bind_congr G _ (k' := fun b => onPub
      ((if b then c else .pure false : CB Z Bool).subst β.lower)) _ (fun _ => plain_onPub _)]
    · rw [subst_bind, liftR_lower, ← out_onPub G _ {}, onPub, onPub, subst_bind]; rfl
    · intro b H
      rw [Upper.outF, Upper.outF, runF_onPub, PMF.map_comp]
      cases b
      · simp [PMF.pure_map]
      · exact (outF_thenPlay G D M mat H).trans (PMF.map_id _).symm
    · intro b; cases b
      exacts [.pure _ _, plain_thenPlay (plain_publishAll M mat) D]
  rw [e1, out, β.law]
  refine Eq.trans (run_lift_bind (Z := Z) hp [] fun o =>
    if o.1 then published Y M mat (serveQ B G M) o.2.1 else PMF.pure false).symm ?_
  simp only [sim_bind, raise_liftR, bind_map_left, run_bind, PMF.map_bind]
  refine bind_congr_support _ ?_
  rintro ⟨_ | _, T⟩ ho
  · simp [PMF.pure_map]
  have hs : ((true, splitZ T) : _ × Z.Logs) ∈ ((p.run S.rom S.noLogs).map
      fun o => (o.1, o.2, ([] : Log Z.XQ Z.XR))).support := by
    rw [← hp.run_lift (Z := Z) (S.noLogs, [])]
    erw [← run_splitZ (Z := Z) (L := [])]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, ho, rfl⟩
  obtain ⟨⟨o, L'⟩, hs, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  rw [if_pos rfl, ← afterC_raise G hP ([], []) hc M mat
    (e ▸ Clean.run hp ⟨fun _ _ => rfl, rfl⟩ _ hs) (by rw [← e])]
  simp only [if_true, out, run_map, PMF.map_comp]; rfl

theorem lowerIdeal_of (hP : PubShape Y) (hF : Fits β Y) {D : S.Pub → SymStr S Bool}
    {B : Log _ β.SideR → S.After N}
    (hc : ∀ G L, Matches G (B L) (ownTab β G D L))
    {L} (hL : Shared Y L) : ∃ μ : PMF (S.Logs × Log _ β.SideR),
    (∀ x ∈ μ.support, S.Leftover L.length x.1) ∧ ∀ M mat G sv pr,
      outU (thenPlay (publishAll β Y M mat) D) G ⟨L, sv, pr⟩ = μ.bind fun x =>
        published Y M mat (serveQ (B x.2) G M) x.1 := by
  refine ⟨(β.lift L).map fun x => ((splitZ x.1).1, Log.join x.2.1 x.2.2), fun T hT => ?_,
    fun M mat G sv pr => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
    exact (lift_shared hF hL hx).2
  rw [outU, Upper.out_congr G (plain_thenPlay (plain_publishAll M mat) D) (plain_onPub _) (fun H =>
    (outF_thenPlay G D M mat H).trans (by
      rw [Upper.outF, runF_onPub, PMF.map_comp]; exact (PMF.map_id _).symm))]
  rw [← outU, out_onPub, β.law_from, PMF.bind_map]
  refine bind_congr_support _ fun x hx => ?_
  have h := lift_shared hF hL hx
  exact afterC_raise G hP x.2 (hc G _) M mat ⟨noKid_of_leftover h.2, h.2.2.2.1⟩ h.1

end Cost

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
  (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {E : (C.suite N).cl.Thin}
  {M : Reg Bytes} {DT : Finset E.T}

/-- `TypedForger.apart` with its own table starting at `L`. -/
noncomputable def TypedForger.apartFrom (B : TypedForger (qromT β M)) (L : Log _ β.SideR) :
    TypedForger (qromI β M) := fun pk π => Prod.fst <$> Comp.sim (viaStep (Final.apart β)) (B pk π) L

theorem TypedForger.apartFrom_bounded {B : TypedForger (qromT β M)} {qH qE qV}
    (h : B.Bounded qH qE qV) (L) : (B.apartFrom β L).Bounded qH qE qV := fun pk π => by
  refine ⟨(Cost.sim ?_ (h pk π).1 _).map _, (Cost.sim ?_ (h pk π).2.1 _).map _,
    (Cost.sim ?_ (h pk π).2.2 _).map _⟩ <;> rintro ((o | q | q) | g) L
  · refine Cost.liftL (((Final.apart β).step_cost (.inl o) L).mono_weight ?_ |>.mono ?_)
    · rintro ((_ | _) | _) <;> exact le_rfl
    · cases o <;> exact le_rfl
  · refine Cost.liftL (((Final.apart β).step_cost (M := M) (.inr q) L).mono_weight ?_)
    rintro ((_ | _) | _) <;> exact le_rfl
  all_goals first | exact (Cost.ask _).map _ | exact Cost.liftL (Cost.zero _)

variable {β} (hD : (carve β E).Dom M DT) (B : TypedForger (qromT β M))

/-- The experiment on strings, with its registers, as a classical program. -/
noncomputable def bodyS (k : (C.suite N).Pub) : SymStr (C.suite N) Bool :=
  den (fun q => ask (R := SumR (RB Bytes Block) fun _ => (C.suite N).P.F) (.inl q))
    ((carve β E).ops hD (playS β E k (B k.pk k.π))).run

variable {Y : Parts (C.suite N)} {X : (C.suite N).QExtractor}

theorem mean_side_from (hs : Single β E) (k : (C.suite N).Pub) (G Lr H Hc Hk) :
    Mean (R := β.SideR) (fun Hr => Ex ((flatS hD k G B).eval (strFn H Hc Hk (Log.overlay Lr Hr)))
      fun b => if b then 1 else 0)
      (valT H Hc hD k G (Comp.subst (((C.seeding N).keyEmb Bytes Block).keep.advAt Hk)
        (Comp.subst fromOQ (B.apartFrom β Lr k.pk k.π)))) := by
  rw [valT]
  erw [sim_kOwn]
  exact (mean_via_from (apart β) β.lower (κ := kOwn H Hc Hk hD k G)
    (fun _ _ => Sub.sim (sub_kTyped _ _ _ _ _ _) _ _) (out_finalAt_le H k G) (B k.pk k.π) Lr _ _).congr
    fun Hr => ex_flatS H Hc Hk _ hD k G hs B

theorem mean_overlay {Q : Type} {R : Q → Type} {i j : DecidableEq Q} {a b : ∀ q, Fintype (R q)}
    [n : ∀ q, Nonempty (R q)] (f : (∀ q, R q) → ℝ≥0∞) {v} {L : Log Q R}
    (h : @Mean Q R i a n (fun H => f (@Log.overlay Q R i L H)) v) :
    @Mean Q R j b n (fun H => f (@Log.overlay Q R j L H)) v := by
  cases Subsingleton.elim i j; cases Subsingleton.elim a b; exact h

theorem matches_from (hs : Single β E) (hE : E.Implements X) (G Lr) :
    Matches (Z := C.seeding N) G ((B.apartFrom β Lr).typed.extract X).play
      (ownTab β G (bodyS hD B) Lr) := fun k L hL => by
  have hg : ∀ b : Bool, (if b then 1 else 0 : ℝ≥0∞) ≤ 1 := fun b => by split_ifs <;> simp
  refine ext_of_ex ?_
  rw [outS, G9.run_rom, ex_bind]
  refine (C.seeding N).mean_tables_from β Lr (flatS hD k G B) hg k L (mean_out _ hg (G9.join L))
    (v₃ := fun H Hc d => valT ((G9.join L).overlay H) Hc hD k G
      (((C.seeding N).keyEmb Bytes Block).keep.adv ((B.apartFrom β Lr).kadv ⟨k.pk, k.π, k.kid, 0⟩)
        (kidTab k.pk k.π k.kid d)))
    (v₄ := fun H Hc d Hk => valT ((G9.join L).overlay H) Hc hD k G
      (Comp.subst (((C.seeding N).keyEmb Bytes Block).keep.advAt
        ((kidTab k.pk k.π k.kid d).overlay Hk)) ((B.apartFrom β Lr).kadv ⟨k.pk, k.π, k.kid, 0⟩)))
    (fun H => ?_) (fun H Hc d => ?_) fun H Hc d Hk => ?_
  rotate_left
  · exact mean_own _ Hc hD k G _ _
  · have m := mean_side_from hD B hs k G Lr ((G9.join L).overlay H) Hc
      ((kidTab k.pk k.π k.kid d).overlay Hk)
    exact mean_overlay (fun Hr => Ex ((flatS hD k G B).eval (strFn ((G9.join L).overlay H) Hc
      ((kidTab k.pk k.π k.kid d).overlay Hk) Hr)) fun b => if b then 1 else 0) m
  have m := mean_typed k ((G9.join L).overlay H) G E (dom_typed hD) hE (B.apartFrom β Lr).typed
  refine Mean.congr m fun Hc => ?_
  refine valT_typed _ Hc hD k G (B.apartFrom β Lr) ?_
  have := congrArg (fun x => x.1.get (.kid k.pk k.π)) (G9.join_split L)
  simp only [Log.overlay, ← Log.get_left, this, hL, Option.getD_some]

theorem lowerRealQ (hs : Single β E) (hE : E.Implements X) (hP : PubShape Y)
    {p : (C.suite N).M Bool} (hp : KeyOnly p) (A mat G) :
    ((p.run (C.suite N).rom (C.suite N).noLogs).bind fun o => if o.1 then published Y A mat
      (serveQ ((B.apart β).typed.extract X).play G A) o.2 else PMF.pure false) =
    outU (onPub (strs β p) >>= fun b =>
      if b then thenPlay (publishAll β Y A mat) (bodyS hD B) else pure false) G {} :=
  lowerReal_of G hP (matches_from hD B hs hE G []) hp A mat

theorem lowerIdealQ (hs : Single β E) (hE : E.Implements X) (hP : PubShape Y) (hF : Fits β Y)
    {L} (hL : Shared Y L) : ∃ μ : PMF ((C.suite N).Logs × Log _ β.SideR),
    (∀ x ∈ μ.support, (C.suite N).Leftover L.length x.1) ∧ ∀ A mat G sv pr,
      outU (thenPlay (publishAll β Y A mat) (bodyS hD B)) G ⟨L, sv, pr⟩ = μ.bind fun x =>
        published Y A mat (serveQ ((B.apartFrom β x.2).typed.extract X).play G A) x.1 :=
  lowerIdeal_of hP hF (matches_from hD B hs hE) hL

end Final
end Sylvanite
