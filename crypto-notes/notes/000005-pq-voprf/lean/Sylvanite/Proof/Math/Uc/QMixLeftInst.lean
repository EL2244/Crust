import Sylvanite.Proof.Math.Uc.QMixValid
import Sylvanite.Proof.Math.Uc.QMixTwin
import Sylvanite.Proof.Math.Uc.QMixLeftGen
import Sylvanite.Proof.Math.Uc.QMixLayerDefs
import Sylvanite.Proof.Math.Uc.QMixBase
import Sylvanite.Proof.Math.Uc.QMixLowers
import Sylvanite.Proof.Math.Uc.QMixSwap
import Sylvanite.Proof.Math.Uc.QMixRightInst
/-!
The step from the wrapper with dummy sessions to world 1 on the two oracles (`left_low`), with what world 1 does on
those oracles and the backend of the engine.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Left
open Quantum Model Inside Swap Mix Wrap Bridge Nizk QF Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (T : Final.Setting C (Nz C c k)) {α τ : Type}

/-- The entry of a key. -/
noncomputable def entry (ck : CK C c k) : Digest × Option (Key P) := (ck.kid, some ((C.suite _).keyOf T.Good ck.K))

/-- The keys fixed are those of the keys noted. -/
def Noted (ks : List (CK C c k)) (s : Fix P) : Prop := s = ks.reverse.map (entry T)

theorem Noted.cons {ks s} (h : Noted T ks s) (ck) : Noted T (ck :: ks) (s ++ (some ck).toList.map (entry T)) := by
  simp only [Noted] at h ⊢; simp [h]

theorem Noted.lookup {ks s ck} (h : Noted T ks s) (hc : ck ∈ ks)
    (hu : ∀ ck' ∈ ks, kref C ck'.kid = kref C ck.kid → ck' = ck) :
    (s.lookup (entry T ck).1).join = (entry T ck).2 := by
  subst h
  simp only [← List.mem_reverse (as := ks)] at hc hu
  generalize ks.reverse = l at hc hu
  induction l with
  | nil => cases hc
  | cons a l ih =>
    by_cases e : (entry T ck).1 = (entry T a).1
    · cases hu a (.head _) (congrArg (kref C) e.symm)
      rw [List.map_cons, show entry T ck = ((entry T ck).1, (entry T ck).2) from rfl, List.lookup_cons_self]; rfl
    · rw [List.map_cons, show entry T a = ((entry T a).1, (entry T a).2) from rfl, List.lookup_cons,
        beq_false_of_ne e]
      exact ih ((List.mem_cons.1 hc).resolve_left (by rintro rfl; exact e rfl)) fun x hx => hu x (.tail _ hx)

/-- The typed function that the two oracles show. -/
noncomputable def typedOf (F : Bytes → Block) (H : ∀ q, R₂' C c k q) : ∀ z, RZZ C c k z
  | .inl (.inl q) => if QPrf.keyed q then T.β.typedFn F (.inl (.inl q)) else H (.inl q)
  | .inl (.inr q) => H (.inr q)
  | .inr q => Classical.arbitrary (KR C c k q)

theorem eval_lowZ (F H z) : (lowZ T.β z).eval (joinH F H) = PMF.pure (typedOf T F H z) := by
  rcases z with (q | q) | q
  · simp only [lowZ, typedOf]; split
    · exact (eval_subst_of (H := F) _ _ (fun _ => rfl) _).trans (Bridge.eval_read ..)
    · rfl
  all_goals rfl

variable {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)} {X₀ : (C.suite (Nz C c k)).cl.Sim}
  {code : X₀.Code} (hι : Mix.Lowers T ι) (hW : T.W.Inj)

open Classical in
include hι in
theorem run_keyed (H) {l F} {g : Bytes → τ → PMF (Block × τ)} (hg : Swap.Reads (R := RB Bytes Block) (fgn T.β l) F g)
    {kid} (hk : kref C kid ∉ l) {p : (C.seeding (Nz C c k)).M α}
    (hp : p.Cost (fun q => if kidOf q = some kid then 0 else 1) 0) (t) :
    ((liftR p : Comp (TQ C _) (TR C _) α).subst ι).run g t =
      (p.eval (QPrf.reading C _ fun q => typedOf T F H (.inl q))).map (·, t) := by
  induction p with
  | pure a => exact (PMF.pure_map (·, t) a).symm
  | sample d f ih =>
    exact (congrArg d.bind (funext fun b => ih b (hp.of_sample b))).trans (PMF.map_bind ..).symm
  | query q f ih =>
    obtain ⟨h0, hf⟩ := hp.of_query
    have e : kidOf q = some kid := by by_contra n; simp [n] at h0
    have rd : (ι (.inr q)).run g t = PMF.pure (T.β.typedFn F q, t) := by
      rw [Swap.run_avoid hg (hι.keyed l _ _ e hk).1, (hι.keyed l _ _ e hk).2, Bridge.eval_read, PMF.pure_map]; rfl
    refine (Comp.run_bind g (ι (.inr q)) _ t).trans ?_
    rw [rd, PMF.pure_bind, eval_query]
    obtain ⟨x, rfl⟩ : ∃ x, q = .inl (.inl x) := by
      rcases q with (q | q) | q
      exacts [⟨q, rfl⟩, (by cases e), (by cases e)]
    have : QPrf.keyed x := by cases x <;> first | rfl | cases e
    refine (ih _ ((hf _).mono (by omega))).trans ?_
    simp only [QPrf.reading, typedOf, this, if_true]

include hι hW in
theorem run_fn (H) {l F} {g : Bytes → τ → PMF (Block × τ)} (hg : Swap.Reads (R := RB Bytes Block) (fgn T.β l) F g)
    {ck : CK C c k} (hk : kref C ck.kid ∉ l) (lb tag x t) :
    ((Dum T ι code).fn ck lb tag x).run g t = (((nameAt T.W (kref C ck.kid, lb, tag, x)).elim (PMF.pure none)
      fun n => (value (C := C) (c := c) (k := k) ((C.suite _).keyOf T.Good ck.K) n).eval (typedOf T F H)).map fun o => (o.map encD, t)) := by
  have hp := T.fits.p
  have no : ∀ {s}, (∀ n, siteOf T.W n ≠ s) → nameAt T.W s = none := fun h => by
    simp only [nameAt, partialInv]; rw [dif_neg]; simpa using h
  change ((devOf lb).elim (pure none) fun δ =>
    (liftR (keyFn T.W T.Good ck δ tag x) : Comp (TQ C _) (TR C _) _).subst ι).run g t = _
  cases e : devOf (P := P) lb with
  | none =>
    rw [no]; · exact (PMF.pure_map (fun o : Option Digest => (o.map encD, t)) none).symm
    rintro n h
    rw [← show labelOf n.2.1 = lb from congrArg (·.2.1) h, devOf_labelOf (Params.encF_injective hp)] at e
    cases e
  | some δ =>
    have hl : labelOf δ = lb := by
      cases lb with
      | none => cases e; simp [labelOf]
      | some b =>
        obtain ⟨e₁, e₂⟩ := Option.filter_eq_some_iff.1 e
        rw [labelOf, if_neg (by simpa using e₂), ((Params.encF_injective hp).isPartialInv _ _).1 e₁]
    by_cases h : ∃ t' x', T.W.tag t' = tag ∧ T.W.input x' = x
    swap
    · rw [no fun n e => h ⟨_, _, congrArg (·.2.2.1) e, congrArg (·.2.2.2) e⟩]
      have : keyFn T.W T.Good ck δ tag x = pure none := by
        unfold keyFn; split
        · rename_i a b ea eb
          exact absurd ⟨a, b, (hW.tag.isPartialInv _ _).1 ea, (hW.input.isPartialInv _ _).1 eb⟩ h
        · rfl
      simp only [Option.elim, this]; exact (PMF.pure_map (fun o : Option Digest => (o.map encD, t)) none).symm
    obtain ⟨t', x', rfl, rfl⟩ := h
    subst hl
    rw [show nameAt T.W (kref C ck.kid, labelOf δ, T.W.tag t', T.W.input x') = some (ck.kid, δ, t', x') from
      partialInv_left (siteOf_inj hW hp) (ck.kid, δ, t', x')]
    have ev := congrArg (Comp.eval (typedOf T F H))
      (QF.keyFn_eq (RR := KR C c k) T.W T.Good hW.tag hW.input ck δ t' x')
    rw [onZ, liftL, eval_subst_of (H := fun q => typedOf T F H (.inl q)) _ _ (fun _ => rfl), QPrf.eval_ask₂,
      eval_map] at ev
    simp only [Option.elim]
    rw [run_keyed T hι H hg hk, ev, PMF.map_comp]; · rfl
    have z : ∀ q : KH C c k, kidOf (.inl (.inl q) : (C.seeding (Nz C c k)).Q) = some ck.kid →
        (Suite.hash q : (C.suite (Nz C c k)).M _).Cost (wOff C _ ck.kid) 0 := fun q => off_hash
    simp only [keyFn, partialInv_left hW.tag, partialInv_left hW.input]
    refine cost_subst_zero (w := wOff C _ ck.kid) (fun q e => ?_) (bind0 (z _ rfl) fun r => ?_)
    · rcases q with (_ | _ | _ | _ | _ | _) | q
      case inl.kid => simp [wOff, kidOf] at e
      all_goals exact (Cost.ask _).mono e.le
    · split
      · refine bind0 (z _ rfl) fun r => ?_
        split_ifs
        exacts [.pure .., (z _ rfl).map _]
      · exact .pure ..

/-- Under the outer function, the public key is accepted as `ck`. -/
def ValidAt (H : ∀ q, R₂' C c k q) (pk : Bytes) (ck : CK C c k) : Prop :=
  ((C.seeding _).wValidate T.W (cut pk)).eval (QPrf.reading C _ H) = PMF.pure (some ck)

theorem eval_passed {G G' : ∀ q, (C.seeding (Nz C c k)).R q} (h : ∀ q, QPrf.passed C _ q → G q = G' q)
    {p : (C.seeding (Nz C c k)).M α} (hp : p.Cost wPass 0) : p.eval G = p.eval G' := by
  classical
  exact deaf_of_cost (p := fun q => ¬ QPrf.passed C _ q)
    (hp.mono_weight fun q => by unfold wPass; split_ifs <;> simp) G G' fun q e => h q (not_not.1 e)

theorem passed_kid {q : (C.seeding (Nz C c k)).Q} (h : QPrf.passed C _ q) : kidOf q = none := by
  rcases q with ((_ | _ | _ | _ | _ | _) | q | q) | q <;> first | rfl | cases h

variable {M : Reg Bytes} (K : Kit (Sch T ι) Digest) {X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ} {a cs}
  (hX : X.Passes T.β (QPrf.passed C _) (QPrf.reading C _) a cs) (v : Bool)

include hι hX in
theorem valid_at (F H ω l P pk r t) (hP : ClOnly T P) :
    ∀ o ∈ (((Sch T ι).validate pk r).run
      (lookF (outside K v (simAt K X H) ω) (fgn T.β l) F P) t).support, ∀ ck, o.1.2 = some ck → ValidAt T H pk ck := by
  classical
  intro o ho ck e
  have r := hι.validate l pk r
  have := (look_prog K v H ω hX (fgn T.β l) F (P := P) (r.only.mono_weight fun b => by
      unfold wKept; split_ifs with h₁ h₂ h₂ <;> try simp
      refine h₁ ⟨hP.get h₂, ?_⟩
      by_cases f : fgn T.β l b
      exacts [.inl f, .inr fun x hx => (h₂ x hx).resolve_right fun ⟨kid, e, n⟩ => f (by simp [fgn, hx, e, n])])
    t o ho ((hX.side o.2.1.2.1.1.1).overlay fun _ => Classical.arbitrary _)
    fun q r e => by simp [Log.overlay, e]).2
  erw [r.eval, eval_subst_of _ _ _ (Bridge.eval_read T.β _), eval_map, eval_map,
    eval_passed (G' := QPrf.reading C _ H) _ (pass_validate T _)] at this
  · obtain ⟨a, ea⟩ := (T.det_wValidate (cut pk)).eval_pure (H := QPrf.reading C _ H)
    erw [ea, PMF.pure_map, PMF.pure_map, PMF.mem_support_pure_iff] at this
    rw [this] at e
    exact ea.trans (congrArg _ (Option.filter_eq_some_iff.1 e).1)
  · intro q hq
    simp only [fgn, T.β.dec_enc, passed_kid hq, Bridge.toLocal, Option.bind_some, Option.any_none,
      Bool.false_eq_true, if_false, Option.elim]
    exact congrArg Prod.fst ((T.β.split q).apply_symm_apply _)

variable (one : ∀ x : ((Bytes ⊕ Q₂' C c k) ⊕ CC C c k) ⊕ Name C, Fix P →
  Comp (Bytes ⊕ Q₂' C c k) (Wrap.RT (RB Bytes Block) (R₂' C c k))
    (ROut (Wrap.RE (RB Bytes Block) (R₂' C c k) (RCC C c k)) (Name C) Digest x × Fix P))

/-- What world 1 does on the two oracles of the engine. -/
structure LowOne : Prop where
  ask : ∀ q s H, (one (.inl (.inl q)) s).eval H = PMF.pure (H q, s)
  load : ∀ b s F H, (one (.inl (.inr (.inr (.load b)))) s).eval (joinH F H) =
    (((C.seeding _).wValidate T.W b).eval (QPrf.reading C _ H)).map fun o => (o, s ++ o.toList.map (entry T))
  out : ∀ n s F H, (one (.inr n) s).eval (joinH F H) = ((s.lookup n.1).join.elim (PMF.pure none)
    fun key => (value (C := C) (c := c) (k := k) key n).eval (typedOf T F H)).map (·, s)

theorem lowOne : LowOne T (oneLow T.W T.Good T.β) where
  ask q s H := by simp [oneLow, PMF.pure_map]
  load b s F H := by
    simp only [oneLow, one₀]
    erw [eval_subst_of _ _ _ (eval_lowZ T F H), eval_map, onZ, liftL,
      eval_subst_of (H := fun q => typedOf T F H (.inl q)) _ _ (fun _ => rfl), QPrf.eval_ask₂,
      eval_passed (G' := QPrf.reading C _ H) _ (pass_validate T _)]
    · rfl
    · rintro ((q | q | q) | q) h
      · simp only [QPrf.reading, typedOf, show QPrf.keyed q = false from h]; rfl
      all_goals rfl
  out n s F H := by
    simp only [oneLow, one₀]
    erw [eval_subst_of _ _ _ (eval_lowZ T F H)]
    cases (s.lookup n.1).join
    exacts [(PMF.pure_map (·, s) none).symm, eval_map ..]

noncomputable abbrev ldOf (pk : Bytes) : CC C c k := .inr (.load (cut pk))
noncomputable abbrev Y₀ := engineOf (RC := RCC C c k) (N := Name C) K X (fgn T.β) ldOf

theorem run_accept (F H ω pk t u) :
    (tell (Y₀ (X := X) T K) (.accepted pk) t).run (worldAt K one (openReg X) F H ω) u =
      ((one (.inl (.inr (ldOf pk))) u.2).eval (joinH F H)).map fun r => (t, u.1, r.2) := by
  refine Eq.trans ?_ (PMF.bind_pure_comp ..)
  refine (PMF.bind_map ..).trans ?_
  rfl

variable {one} (h1 : LowOne T one) {I : X.σ → ℕ → List ℕ → Prop} (hT : Tame X I) (hw : Calm X)
  (hb : K.bytes = encD)

include hι hW hX h1 hT hw hb in
theorem backend (F H ω) : Backend (Dum T ι code) (fgn T.β) (Y₀ (X := X) T K) v
    (fun _ => outWide _ K.bytes _ (nameAt T.W)) (outside K v (simAt K X H) ω) F (worldAt K one (openReg X) F H ω)
    (Rel K X (fgn T.β) ldOf I (Noted T) H) (ClOnly T) (ValidAt T H) where
  call _ _ _ _ _ _ e := by apply twin_call <;> first | assumption | exact h1.ask
  names _ _ _ _ e := by apply twin_names; exact e
  act _ _ _ _ _ _ e := by apply twin_act <;> first | assumption | exact h1.ask
  query _ _ _ _ _ _ _ e := by apply twin_query <;> first | assumption | exact h1.ask
  hash _ _ _ _ _ _ e := by apply twin_hash <;> first | assumption | exact h1.ask
  nil := nofun
  append P P' a b e he := (List.mem_append.1 he).elim (a e) (b e)
  start ck t lens := by
    have nil : ClOnly T [] := nofun
    have lo : ∀ E, (lowerLog T.β (clLog E)).Ends (ClOnly T) := fun E => by
      induction E with
      | nil => exact .pure _ nil
      | cons e E ih =>
        refine .bind' _ fun t => ends_map (ih.mono fun L hL x hx => (List.mem_append.1 hx).elim (fun hx => ?_) (hL x))
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact ⟨e.1, i, T.β.dec_enc ⟨.inl (.inr (.inl e.1)), i⟩⟩
    change (dummyStart T.W T.β ι code ck t lens).Ends _
    unfold dummyStart
    split
    · split_ifs
      exacts [.pure _ nil, ends_map (.bind' _ fun o => ends_map (lo o.2))]
    · exact .pure _ nil
  valid := valid_at T hι K hX v F H ω
  pinned sh r := ends_subst (ends_expect r _) ι
  accept l ks pk ck t t' u e hv o ho := by
    rw [run_accept, h1.load, hv, PMF.pure_map, PMF.pure_map, PMF.mem_support_pure_iff] at ho
    subst ho
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
    exact ⟨e₁, e₂, e₃, e₄, e₅, e₆, Noted.cons T e₇ ck⟩
  out l ks L ck lb tag x t t' u e hL hc hr hu := by
    rw [run_fn T hι hW H (reads_lookF _ _ _ fun b f => hL.get (refs := l) fun y hy => .inr (by
      simpa [fgn, hy, Option.any_eq_true] using f)) hr]
    change Lift _ 0 _ ((outWide _ K.bytes _ (nameAt T.W) (kref C ck.kid, lb, tag, x)).run _ u)
    unfold outWide
    cases en : nameAt T.W (kref C ck.kid, lb, tag, x) with
    | none => simp only [Option.elim, PMF.pure_map]; exact .pure ⟨rfl, e⟩
    | some n =>
      have : n.1 = ck.kid := kref_inj (congrArg Prod.fst (((siteOf_inj hW T.fits.p).isPartialInv _ _).1 en))
      have hl : (u.2.lookup n.1).join = some ((C.suite _).keyOf T.Good ck.K) :=
        (congrArg (fun d : Digest => (u.2.lookup d).join) this).trans (Noted.lookup T e.2.2.2.2.2.2 hc hu)
      simp only [Option.elim_some, run_ask, worldAt, h1.out, PMF.map_comp, hl]
      refine Lift.of_map _ _ _ fun o _ => ⟨?_, e⟩
      cases o
      exacts [rfl, congrFun hb.symm _]

attribute [local instance] sumFin sumNe in
include hι hW hX hT hw hb in
/-- From the wrapper with dummy sessions to world 1 on the two oracles. -/
theorem left_low {β} (u lim) (Z : Env (qrom (RB Bytes Block) M) (No Bytes) ℕ α)
    (j : List (Ask (Sch T ι)) → Comp Bytes (RB Bytes Block) β) (Ev : α → Prop) (B : β → Prop) :
    Pr (ideal (Sch T ι) (lifted (W := W₁ K) K X.peel.simulator) v ⊤
        (judged lim ((Dum T ι code).inside (fgn T.β)) u Z j)) (fun o => (Ev o.1.1 ∧ o.1.2 = false) ∨ B o.2) ≤
      Pr (wOneP (oneLow T.W T.Good T.β) [] (toProg (midJ (Dum T ι code) (Y₀ (X := X) T K) v
        (fun _ => outWide _ K.bytes _ (nameAt T.W)) u lim Z j)))
        fun o => (Ev o.1.1 ∧ ¬ o.1.2.flags.early) ∨ B o.2 ∨ o.1.2.flags.bind :=
  left_of K v _ (bakes_lifted K v X.peel.simulator) [] (fun F H ω =>
    ⟨_, _, _, backend T hι hW K hX v (lowOne T) hT hw hb F H ω, rfl, rfl, rfl, rfl, hT.init, nofun, rfl⟩) u lim Z j Ev B

end Sylvanite.Final.Uc.Left
