import Sylvanite.Proof.Math.Uc.QMixSwapGen
import Sylvanite.Proof.Math.Uc.QMixUnfit
import Sylvanite.Proof.Math.Uc.QMixAvoid
import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Privacy.Final
import Sylvanite.Proof.Math.Final.LazyNear
/-! Sessions under keys of the adversary become all-dummy, whatever answers their proofs' hashes. -/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open ENNReal Matrix
namespace Sylvanite.Final.Uc.Swap
open Function (partialInv)
open Quantum Privacy Suite Seeding Bridge Model
open Sylvanite.Comp hiding pure

section Typed
variable {S : Suite} {X : S.cl.Sim} (code : X.Code) {Good : S.P.PkWit → Prop} {ε : ℝ≥0∞}
  (hV : S.ViewHides X Good ε) {ck : S.ClientKey} (tag : S.H.Tag) (xs : S.Inputs) {r h x}
  (hh : S.H.toH r = some h) (fit : Fit Good ck h x) {τ : Type}
  (k : ∀ q : AP S.cl.R, τ → PMF (APR q × τ))

/-- The client state for a simulated request. -/
noncomputable def reb (Good : S.P.PkWit → Prop) (ck : S.ClientKey) (tag : S.H.Tag) (xs : S.Inputs)
    (h : Fin S.P.e → S.P.F) (x : Fin S.P.nMain → S.P.F) (sel : Fin S.P.nChk → Option (Fin S.P.nMain))
    (o : S.Request × (S.P.Slot → S.P.F)) : S.Request × S.ClientState :=
  (o.1, S.rebuild ck tag xs (S.P.tagKey (S.keyOf Good ck.K) h) x o.1.ct o.2 sel)

include hV hh fit
theorem attempt_close (s : τ) : Close ε ((oneAttempt code ck tag h xs x).run k s)
    (((simAttempt code ck tag h (S.dummyView X ck tag h)).run k s).bind fun o =>
      S.Dsel.map fun sel => (o.1.map (reb Good ck tag xs h x sel), o.2)) := by
  have hk : S.keyOf Good ck.K = fit.1.choose.key := dif_pos fit.1
  obtain ⟨hw, hg⟩ := fit.1.choose_spec
  generalize fit.1.choose = w at hk hw hg
  simp only [oneAttempt, run_bind, run_coin, run_map, Function.comp_def, PMF.map]
  rw [PMF.bind_comm]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine Close.bind_left fun sel _ => ?_
  have hxs := slotX_ne (k := S.P.tagKey w.key h) (hk ▸ fit.2) sel
  simp only [simAttempt, run_bind, run_coin, PMF.bind_map, Function.comp_def, PMF.bind_bind]
  refine (Close.of_eq (ε := 0) ?_).trans
    ((hV ck tag h w _ hw hg (S.H.toH_short _ _ hh) hxs).bind_same _) |>.mono (by simp)
  simp only [Suite.view, PMF.bind_bind]
  refine bind_congr_support _ fun oc hoc => ?_
  cases oc with
  | none => simp
  | some c =>
    have : S.blindOf (S.slotX x sel) (S.P.slots c.w) = S.blindFrom (S.P.tagKey w.key h)
        (S.slotX x sel) (S.P.slots fun γ => c.w γ + w.K *ᵥ c.β γ) := by
      rw [blindOf_eq hxs]; congr 1; funext j; exact (slots_view hoc w j).symm
    simp only [PMF.bind_map, Function.comp_def, run_map, Option.map_map, reb, rebuild, hk, this]

theorem retry_close (n : ℕ) (s : τ) : Close (n * ε) ((retryN (oneAttempt code ck tag h xs x) n).run k s)
    (((retryN (simAttempt code ck tag h (S.dummyView X ck tag h)) n).run k s).bind fun o =>
      S.Dsel.map fun sel => ((o.1.1, o.1.2.map (reb Good ck tag xs h x sel)), o.2)) := by
  induction n generalizing s with
  | zero =>
    simp only [retryN, pure_def, run_pure, PMF.pure_bind, Option.map_none]
    exact Close.of_eq (PMF.map_const ..).symm
  | succ n ih =>
    simp only [retryN, run_bind, PMF.bind_bind]
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    refine ((attempt_close code hV tag xs hh fit k s).bind_same _).trans ?_
    rw [PMF.bind_bind]
    refine Close.bind_left fun ⟨o, s⟩ _ => ?_
    cases o with
    | some a =>
      simp only [PMF.bind_map, Function.comp_def, Option.map_some, pure_def, run_pure, PMF.pure_bind]
      exact Close.of_eq rfl
    | none =>
      simp only [PMF.bind_map, Function.comp_def, Option.map_none, PMF.bind_const, run_map]
      refine ((ih s).map _).trans (Close.of_eq (ε := 0) ?_) |>.mono (by simp)
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
end Typed

theorem run_avoid {Q α τ : Type} {R : Q → Type} {fr : Q → Bool} {F : ∀ q, R q}
    {g : ∀ q, τ → PMF (R q × τ)} (hg : Reads fr F g) {c : Comp Q R α}
    (hc : c.Cost (fun q => if fr q then 0 else 1) 0) (s) : c.run g s = (c.eval F).map (·, s) := by
  induction c with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp only [run_sample, eval_sample, PMF.map_bind, fun b => ih b (hc.of_sample b)]
  | query q k ih =>
    obtain ⟨h0, hk⟩ := hc.of_query
    have : fr q := by by_contra e; simp [e] at h0
    rw [run_query, hg q s this, PMF.pure_bind, eval_query]
    exact ih _ ((hk _).mono (by omega))

theorem run_mapM {Q ι β τ : Type} {R : Q → Type} {g : ∀ q, τ → PMF (R q × τ)} {s : τ}
    {c : ι → Comp Q R β} {v : ι → β} (h : ∀ i, (c i).run g s = PMF.pure (v i, s)) (l : List ι) :
    (l.mapM c).run g s = PMF.pure (l.map v, s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h, ih]

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec}
  {Good : P.PkWit → Prop} {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R}
  {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)} {rd : (Bytes → Block) → ∀ q, TR C N q}
  {X : (C.suite N).cl.Sim} {code : X.Code} {ε : ℝ≥0∞} {α τ : Type}

variable (C N) in
open Classical in
/-- Weight zero on the hashes that name the key `kid`. -/
noncomputable def wOff (kid : Digest) (q : (C.suite N).Q) : ℕ :=
  if kidOf (Sum.inl q : (C.seeding N).Q) = some kid then 0 else 1

theorem off_hash {kid} {q : (C.suite N).HQ} (e : kidOf (.inl (.inl q) : (C.seeding N).Q) = some kid) :
    (Suite.hash q : (C.suite N).M _).Cost (wOff C N kid) 0 := (Cost.ask _).mono (if_pos e).le

variable (W β ι rd) in
structure Hyp : Prop where
  follows : Follows β ι
  reads : ∀ F q, (ι q).eval F = PMF.pure (rd F q)
  input : ∀ x, W.input x = x.1
  encF : Function.Injective (Params.encF (P := P))

variable (hy : Hyp W β ι rd) {l : List Bytes} {F : Bytes → Block}
  {g : Bytes → τ → PMF (Block × τ)} (hg : Reads (R := RB Bytes Block) (fgn β l) F g)

include hy hg in
theorem run_up {kid} (hk : kref C kid ∉ l) {c : (C.suite N).M α} (hc : c.Cost (wOff C N kid) 0) (s) :
    ((up c).subst ι).run (R := RB Bytes Block) g s = (c.eval (down (rd F))).map (·, s) := by
  rw [← eval_upDown, ← eval_subst_of _ F _ (hy.reads F)]
  refine run_avoid hg ?_ s
  rw [up, liftR, Seeding.lift, subst_subst, subst_subst]
  refine cost_subst_zero (fun q e => ?_) hc
  have e : kidOf (Sum.inl q : (C.seeding N).Q) = some kid := by by_contra c; simp [wOff, c] at e
  have : ∀ q : (C.suite N).HQ, kidOf (.inl (.inl q) : (C.seeding N).Q) = some kid →
      ((ι (.inr (.inl (.inl q))) >>= Comp.pure) >>= Comp.pure).Cost (fun b => if fgn β l b then 0 else 1) 0 := fun q e =>
    bind0 (bind0 (hy.follows.hash q _ fun i => if_pos (by simp [fgn, dec_enc, e, hk])) fun _ => .pure ..)
      fun _ => .pure ..
  rcases q with (_ | _ | _ | _ | _ | _) | q <;> first | exact this _ e | cases e

theorem off_points (kid tag) (xs : (C.suite N).Inputs) : (forFin fun i => (C.suite N).H.toX <$>
    Suite.hash (.h1 kid tag (xs i)) : (C.suite N).M _).Cost (wOff C N kid) 0 :=
  forFin0 fun _ => (off_hash rfl).map _

variable (W Good rd) in
def Fits (F : Bytes → Block) (a : (C.suite N).ClientKey × Bytes × List Bytes) : Prop :=
  Gives (rd F) (testStart W Good a.1 a.2.1 a.2.2) false

theorem fit_of {ck t t' xs h} (e : partialInv W.tag t = some t') (e' : partialInv W.inputs (W.inputs xs) = some xs)
    (eh : (C.suite N).H.toH (down (rd F) (.inl (.ht ck.kid t'))) = some h)
    (ht : Fits W Good rd F (ck, t, W.inputs xs)) : Fit Good ck h (pts (down (rd F)) ck.kid t' xs) := by
  simp only [Fits, testStart, e, e', Gives, eval_upDown, eval_unfit] at ht
  have ht := (PMF.mem_support_pure_iff _ _).1 (ht ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
  by_contra c; simp [eh, c] at ht

include hy hg in
theorem unfitJ_true (as : List ((C.suite N).ClientKey × Bytes × List Bytes))
    (h₁ : ∀ a ∈ as, kref C a.1.kid ∉ l) (h₂ : ∃ a ∈ as, ¬ Fits W Good rd F a) (s) :
    ∀ o ∈ ((unfitJ W Good ι as).run (R := RB Bytes Block) g s).support, o.1 = true := by
  induction as generalizing s with
  | nil => simp at h₂
  | cons a as ih =>
    obtain ⟨v, hv⟩ := det_test (H := rd F) (W := W) Good a.1 a.2.1 a.2.2
    have : ((testStart W Good a.1 a.2.1 a.2.2).subst ι).run (R := RB Bytes Block) g s = PMF.pure (v, s) := by
      unfold Gives testStart at hv
      unfold testStart
      split
      · rename_i e e'
        simp only [e, e', eval_upDown] at hv
        rw [run_up hy hg (h₁ a List.mem_cons_self), hv, PMF.pure_map]
        unfold unfit
        split_ifs
        · refine bind0 (off_hash rfl) fun r => ?_
          split
          exacts [bind0 (off_points ..) fun _ => .pure .., .pure ..]
        · exact .pure ..
      · rename_i e
        split at hv
        · exact (e _ _ ‹_› ‹_›).elim
        · have : false ∈ (PMF.pure v).support := hv ▸ (PMF.mem_support_pure_iff _ _).2 rfl
          cases (PMF.mem_support_pure_iff _ _).1 this; rfl
    intro o ho
    simp only [unfitJ, run_bind, this, PMF.pure_bind, run_map, PMF.mem_support_map_iff] at ho
    obtain ⟨b, hb, rfl⟩ := ho
    cases v
    · obtain ⟨a', ha, hn⟩ := h₂
      rcases List.mem_cons.1 ha with rfl | ha
      · exact absurd hv hn
      · exact ih (fun a h => h₁ a (.tail _ h)) ⟨a', ha, hn⟩ s b hb
    · rfl

theorem clear_lower (E : (C.suite N).cl.L) : (lowerLog β (clLog E)).Ends (Clear (R := RB Bytes Block) (fgn β l)) := by
  induction E with
  | nil => exact .pure _ fun _ _ => rfl
  | cons e E ih =>
    refine .bind' _ fun t => ends_map (ih.mono fun L hL => clear_append _ (fun b hb => ?_) hL)
    by_contra c
    obtain ⟨x, hx, rfl⟩ := Log.get_ne_none.1 c
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    simp [fgn, dec_enc, kidOf] at hb

abbrev DSt (C : Consts P) (N : Proofs P C.hashes) :=
  ((C.suite N).ClientKey × Bytes × List Bytes) × Option (Final.Dummy P)

variable (W Good rd l F) in
/-- A fit session under a key that is not listed. -/
def Ok (s : DSt C N) : Prop :=
  kref C s.1.1.kid ∉ l ∧ ∀ d, s.2 = some d → ∃ t xs h, partialInv W.tag s.1.2.1 = some t ∧
    s.1.2.2 = W.inputs xs ∧ (C.suite N).H.toH (down (rd F) (.inl (.ht s.1.1.kid t))) = some h ∧
    Fit Good s.1.1 h (pts (down (rd F)) s.1.1.kid t xs) ∧ d.1 = s.1.1.kid ∧ d.2.1 = t

variable (W Good rd F) in
/-- The real state, for a selection drawn now. -/
noncomputable def draw (s : DSt C N) : PMF (Option (C.suite N).ClientState) :=
  match s.2, partialInv W.tag s.1.2.1, partialInv W.inputs s.1.2.2 with
  | some d, some t, some xs => (C.suite N).Dsel.map fun sel => some ((C.suite N).rebuild s.1.1 t xs
      ((C.suite N).P.tagKey ((C.suite N).keyOf Good s.1.1.K)
        (((C.suite N).H.toH (down (rd F) (.inl (.ht s.1.1.kid t)))).getD 0))
      (pts (down (rd F)) s.1.1.kid t xs) d.2.2.1 d.2.2.2 sel)
  | _, _, _ => PMF.pure none

include hy in
theorem inv_inputs (xs) : partialInv W.inputs (W.inputs xs) = some xs :=
  Function.partialInv_left (fun a b e => funext fun i => Subtype.ext (by
    have := congrFun (List.ofFn_injective e) i
    simpa [hy.input] using this)) xs

theorem devOf_labelOf (h : Function.Injective (Params.encF (P := P))) (δ : P.F) :
    devOf (labelOf δ) = some δ := by
  unfold labelOf; split_ifs with e
  · rw [e]; rfl
  · simp [devOf, Function.partialInv_left h δ, e]

include hy hg in
theorem finish_eq (st : DSt C N) (ok : Ok W Good rd l F st) (r s) :
    (((((dummy W Good β ι code).inside (fgn β)).finish st r).run (R := RB Bytes Block) g s).bind fun o =>
      (draw W Good rd F o.1.2).map fun y => ((o.1.1, y), o.2)) =
      (draw W Good rd F st).bind fun y =>
        ((one W Good β ι code (fgn β)).finish y r).run (R := RB Bytes Block) g s := by
  obtain ⟨⟨ck, tb, xb⟩, d⟩ := st
  have dn : ∀ a, draw W Good rd F (a, none) = PMF.pure none := fun _ => rfl
  rcases d with _ | ⟨kid, t, ct, z⟩
  · simp only [dn, PMF.pure_bind]
    exact (PMF.pure_bind _ _).trans (PMF.pure_map ..)
  obtain ⟨hk, ok⟩ := ok
  obtain ⟨t, xs, h, e, ex, eh, fit, e₁, e₂⟩ := ok _ rfl
  clear ok
  dsimp only at hk e ex eh fit e₁ e₂
  subst ex e₁ e₂
  simp only [draw, e, inv_inputs hy, eh, Option.getD_some, PMF.bind_map, Function.comp_def, one,
    Dummy.inside, dummy, clientSim, Scheme.ClientSim.lower, typed, attempts, wFinalize]
  rcases partialInv W.resp r with _ | r
  · refine Eq.trans ((PMF.pure_bind _ _).trans (PMF.pure_map ..)) (PMF.bind_const ..).symm
  have o₁ : ((C.suite N).simAccept ck.kid t ct z r).Cost (wOff C N ck.kid) 0 := by
    unfold simAccept; split_ifs
    exacts [.pure .., .pure .., bind0 (.coin _ 0) fun _ => bind0 (off_hash rfl) fun _ => .pure ..]
  have o₂ : ∀ st : (C.suite N).ClientState, st.kid = ck.kid →
      ((C.suite N).finalize st r).Cost (wOff C N ck.kid) 0 := fun st e => by
    refine bind0 ?_ fun b => ?_
    · unfold accept; split_ifs
      exacts [.pure .., .pure .., bind0 (off_hash (e ▸ rfl)) fun _ => .pure ..]
    · split_ifs
      · refine Cost.map (forFin0 fun i => ?_) _
        exact off_hash (q := .h2 ..) (congrArg some e)
      · exact .pure ..
  have up' : ∀ {β γ} (f : β → γ) (p : (C.suite N).M β),
      (liftR (f <$> (C.seeding N).lift p) : Comp (TQ C N) (TR C N) γ) = f <$> up p :=
    fun f p => by rw [liftR, subst_map]; rfl
  simp only [up', subst_map, run_bind, run_map, run_up hy hg hk o₁, eval_simAccept, PMF.map_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext sel
  rw [run_up hy hg hk (o₂ _ rfl)]
  obtain ⟨b, hb⟩ := det_simAcceptWith (down (rd F)) ck.kid t ct z r sel
  simp only [Suite.finalize, eval_bind, accept_rebuild fun i => (fit.2 i).2, hb, PMF.pure_bind]
  cases b
  · simp [PMF.pure_map]
  have inj : Function.Injective W.input := fun a b e => Subtype.ext (by rwa [hy.input, hy.input] at e)
  let y := fun i => down (rd F) (.inl (.h2 ck.kid t (xs i) ((C.suite N).delta z r i *
    (C.suite N).P.chi ((C.suite N).P.tagKey ((C.suite N).keyOf Good ck.K) h + pts (down (rd F)) ck.kid t xs i))))
  have h1 : (forFin fun i => Suite.hash (.h2 ck.kid t (xs i) ((C.suite N).unblind ((C.suite N).rebuild
      ck t xs ((C.suite N).P.tagKey ((C.suite N).keyOf Good ck.K) h) (pts (down (rd F)) ck.kid t xs) ct z sel) r.y i)) :
      (C.suite N).M _).eval (down (rd F)) = PMF.pure y :=
    gives_forFin fun i => by rw [unblind_rebuild]; rfl
  have h2 : (((W.inputs xs).zip ((List.ofFn ((C.suite N).delta z r)).map labelOf)).mapM fun p =>
      (·.getD []) <$> (devOf p.2).elim (pure none) fun δ =>
        (liftR (keyFn W Good ck δ tb p.1) : Comp (TQ C N) (TR C N) _).subst ι).run (R := RB Bytes Block) g s =
      PMF.pure (List.ofFn fun i => encD (y i), s) := by
    rw [Suite.Codec.inputs, List.ofFn_eq_map, List.ofFn_eq_map, List.ofFn_eq_map, List.map_map,
      List.zip_map', List.mapM_map]
    refine run_mapM (fun i => ?_) _
    simp only [Function.comp, devOf_labelOf hy.encF, Option.elim, keyFn, e,
      Function.partialInv_left inj, run_map]
    erw [run_up hy hg hk]
    · rw [eval_hash_bind, eh]
      dsimp only
      rw [eval_hash_bind]
      erw [if_neg (not_or.2 (fit.2 i))]
      simp only [eval_map, PMF.map_comp]
      exact PMF.pure_map ..
    · refine bind0 (off_hash rfl) fun r => ?_
      split
      · refine bind0 (off_hash rfl) fun r => ?_
        split_ifs
        exacts [.pure .., (off_hash rfl).map _]
      · exact .pure ..
  simp only [if_true, eval_map, Prod.map, id, Option.map_some, run_bind]
  erw [h1, h2]
  simp [PMF.pure_map]

variable (ι g) in
/-- The handler that the suite's programs see. -/
noncomputable def gS (q : (C.suite N).Q) (s : τ) : PMF ((C.suite N).R q × τ) :=
  ((up (ask q)).subst ι).run (R := RB Bytes Block) g s

theorem run_gS (c : (C.suite N).M α) (s) :
    ((up c).subst ι).run (R := RB Bytes Block) g s = c.run (gS ι g) s := by
  rw [up, liftR, Seeding.lift, subst_subst, subst_subst, run_subst]
  congr 1; funext q s
  simp only [gS, up, liftR, Seeding.lift, subst_subst, subst_ask]

theorem run_attempts {γ} (c : Comp (AP (C.suite N).cl.R) APR (Option γ)) (s) :
    (attemptsOf c).run (gS ι g) s = ((retryN c P.blindTries).run
      (compose (@patch _ _ (C.suite N).cl.decQ) fun q => gS ι g (.inr (.inl q))) ([], s)).map
      fun o => ((o.1, o.2.1), o.2.2) := by
  rw [attemptsOf, liftCl, run_subst, ← run_sim]
  simp only [run_ask]; rfl

include hy hg in
theorem start_both (hV : (C.suite N).ViewHides X Good ε) (ck t xs) (hk : kref C ck.kid ∉ l)
    (hF : Fits W Good rd F (ck, t, xs)) (s) :
    (∀ o ∈ ((((dummy W Good β ι code).inside (fgn β)).start ck t xs).run (R := RB Bytes Block) g s).support,
      ∀ r ∈ o.1.1.2, Ok W Good rd l F r.2) ∧
    Close (P.blindTries * ε) (((one W Good β ι code (fgn β)).start ck t xs).run (R := RB Bytes Block) g s)
      (((((dummy W Good β ι code).inside (fgn β)).start ck t xs).run (R := RB Bytes Block) g s).bind fun o =>
        (attach (draw W Good rd F) o.1).map (·, o.2)) := by
  simp only [one, Dummy.inside, dummy, dummyStart]
  rcases e : partialInv W.tag t with _ | t'
  · simp [attach, PMF.pure_map, Close.refl]
  rcases e' : partialInv W.inputs xs with _ | v
  · simp only [if_pos (inputs_none hy.input e')]
    simp [attach, PMF.pure_map, Close.refl]
  obtain rfl := Sylvanite.partialInv_some e'
  have r₁ := (run_gS _ s).symm.trans (run_up hy hg hk (off_hash (q := .ht ck.kid t') rfl) s)
  have r₂ := (run_gS _ s).symm.trans (run_up hy hg hk (off_points ck.kid t' v) s)
  rw [eval_points, PMF.pure_map] at r₂
  rw [show (Suite.hash (.ht ck.kid t') : (C.suite N).M _).eval (down (rd F)) = PMF.pure _ from rfl,
    PMF.pure_map] at r₁
  simp only [if_neg (inputs_ok hy.input v), onStrings, run_map, run_bind, run_gS, oneBlind, blankBlind,
    r₁, PMF.pure_bind]
  rcases eh : (C.suite N).H.toH (down (rd F) (.inl (.ht ck.kid t'))) with _ | h
  · simp [attach, PMF.pure_map, Close.refl, clLog, lowerLog]
  have fit := fit_of e e' eh hF
  simp only [run_bind, r₂, PMF.pure_bind, if_neg (show ¬ ∃ i, _ by simpa using fun i => (fit.2 i).1),
    run_attempts, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_bind]
  refine ⟨fun o ho r hr => ?_, ?_⟩
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
    obtain ⟨⟨⟨n, a⟩, _⟩, -, _, -, rfl⟩ := ho
    cases a with
    | none => cases hr
    | some a =>
      cases hr
      exact ⟨hk, fun d e₀ => ⟨t', v, h, e, rfl, eh, fit, by cases e₀; rfl, by cases e₀; rfl⟩⟩
  refine ((retry_close code hV t' v eh fit _ _ _).bind_same _).trans (Close.of_eq (ε := 0) ?_) |>.mono
    (by simp)
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext ⟨⟨n, a⟩, L, s⟩
  cases a with
  | none => simp [attach, PMF.pure_map]; rfl
  | some a =>
    simp only [attach, draw, e, e', eh, reb, Prod.map, id, Option.map_some, Option.elim, Option.getD_some,
      PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm ..

variable (l F) in
noncomputable def alike (hV : (C.suite N).ViewHides X Good ε) :
    Alike (one W Good β ι code (fgn β)) ((dummy W Good β ι code).inside (fgn β)) (fgn β l) F
      (fun a => kref C a.1.kid ∉ l ∧ Fits W Good rd F a) (P.blindTries * ε) where
  κ := draw W Good rd F
  ok := Ok W Good rd l F
  clear ck t xs := by
    have nil : Clear (R := RB Bytes Block) (fgn β l) [] := fun _ _ => rfl
    refine ends_map ?_
    simp only [dummy, dummyStart]
    split
    · split_ifs
      exacts [.pure _ nil, ends_map (.bind' _ fun o => ends_map (clear_lower o.2))]
    · exact .pure _ nil
  good ck t xs f _ _ hg s := (start_both hy hg hV ck t xs f.1 f.2 s).1
  keep st r ok := by
    have : ((dummy W Good β ι code).finish st.2 r).Ends fun o => o.2 = none := by
      refine ends_map (ends_subst ?_ ι)
      simp only [clientSim]
      split
      · exact .pure _ rfl
      · split
        exacts [.pure _ rfl, ends_map ((Ends.triv _).mono fun _ _ => rfl)]
    refine this.bind fun ⟨⟨a, ls⟩, d⟩ e => ?_
    cases e
    cases ls
    exacts [.pure _ ⟨ok.1, nofun⟩, .bind' _ fun _ => .pure _ ⟨ok.1, nofun⟩]
  start ck t xs f _ _ hg s := (start_both hy hg hV ck t xs f.1 f.2 s).2
  finish st ok r _ _ hg s := finish_eq hy hg st ok r s

include hy in
/-- In any ideal world, for any simulator. -/
theorem one_le_dummy (hV : (C.suite N).ViewHides X Good ε) {M : Reg Bytes} {free : Bytes → Prop} {O : Type}
    {Wd : World Bytes (RB Bytes Block) O} (Y : Simulator (qrom (RB Bytes Block) M) Wd ℕ) (v : Bool)
    (lim lim' : ℕ∞) {Z : Env (qrom (RB Bytes Block) M) free ℕ α} {qH u' qU qE qV qL qS qF}
    (hZ : Bound Z qH u' qU qE qV qL qS qF) (u : ℕ) (E : α × Bool → Prop) :
    Pr (ideal (lowered W Good ι) Y v lim' ((one W Good β ι code (fgn β)).env u lim Z))
        (fun o => E (o.1, o.2.early)) ≤
      Pr (ideal (lowered W Good ι) Y v lim'
        (judged lim ((dummy W Good β ι code).inside (fgn β)) u Z (unfitJ W Good ι)))
        (fun o => E o.1 ∨ o.2 = true) + qS * (P.blindTries * ε) :=
  swap_ideal (S := lowered W Good ι) lim (fun sh r => ends_subst (ends_expect r _) ι) Y v lim'
    (I₁ := one W Good β ι code (fgn β)) (I₂ := (dummy W Good β ι code).inside (fgn β)) rfl
    (Fit := Fits W Good rd) (j := unfitJ W Good ι)
    (fun l F => alike hy l F hV) (fun _ _ as h₁ h₂ _ _ hg s => unfitJ_true hy hg as h₁ h₂ s)
    (hZ.start.mono_weight fun q => by cases q <;> exact le_rfl) u E

theorem hyp_lazy {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K}
    {k : Nizk.KeyCfg P} (T : Final.Setting C (proofs C.hashes c k)) :
    Hyp T.W T.β (lazyRead T.β) fun O => lazyFn O T.β :=
  ⟨follows_lazy T.fits _, fun O => eval_lazyRead O _, fun _ => rfl, Params.encF_injective T.fits.p⟩

theorem _root_.Sylvanite.Suite.ViewHides.mono {S : Suite} {X : S.cl.Sim} {Good} {ε ε' : ℝ≥0∞}
    (h : S.ViewHides X Good ε) (e : ε ≤ ε') : S.ViewHides X Good ε' :=
  fun ck t h' w xs a b c d => (h ck t h' w xs a b c d).mono e

end Sylvanite.Final.Uc.Swap
