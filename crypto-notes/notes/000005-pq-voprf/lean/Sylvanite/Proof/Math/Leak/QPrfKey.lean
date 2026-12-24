import Sylvanite.Proof.Math.Leak.QPrfMake
import Sylvanite.Proof.Math.Leak.QPrfGoals
import Sylvanite.Proof.Math.Final.AverageRom
import Sylvanite.Proof.Math.Final.Fresh
import Sylvanite.Spec.Leak.Kept
/-! From the keys phase with leakage to true coins for one key. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Seeding
open Sylvanite.Comp hiding pure
open Privacy Suite Quantum Final Seeds
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [DecidableEq (Bq ⊕ Z.Q)]
  [∀ q, Fintype (Z.BR Bq A q)] [∀ q, Nonempty (Z.BR Bq A q)] {M : Reg (Bq ⊕ Z.Q)} {Dcl Dpk} {ε : ℝ≥0∞}

theorem cost_unseeded {γ} {c : Z.M γ} (h : c.Cost Z.wSeed 0) :
    (liftR c : Comp (Bq ⊕ Z.Q) (Z.BR Bq A) γ).Cost (wIn Z.seeded) 0 :=
  Cost.subst (fun q => (Cost.ask _).mono (by
    rcases q with q | x
    · simp [wIn, seedQ]
    · cases e : Z.seedOf x <;> simp [wIn, seedQ, wS, e])) h

/-- The second half of `after_amp`: from fresh tapes to true coins. -/
theorem tapes_after (hZ : Z.Faithful Dcl Dpk ε) (B : Z.TAfter A M) (X Y r DL) :
    Pr (qrun (coin (piPMF fun _ : Fin S.P.keyTries => PMF.uniformOfFintype Z.KT) >>= fun ts =>
        (liftR (liftR (Z.lift (firstSome Z.keyAttempt (List.ofFn ts)))) : Z.TProg A M _) >>= fun o =>
          o.elim (pure false) fun k => B.withSym (symK k.coins.k) k.pub)) (· = true) ≤
      Ex (S.keyGen.run S.rom S.noLogs) (pwon (B.restrict.toPlay X Y r DL)) + S.P.keyTries * ε := by
  have i := ideal_le_typed (h := fun sk => symH (symK sk.coins.k)) () (fun _ _ _ => .pure _ _) B.adv
    fun r => r.1 = true
  have r := ((((RC.firstSome (keyAttempt_RC hZ) S.P.keyTries).subst Z.base).subst
    (fun q => ask (Q := Bq ⊕ Z.Q) (R := Z.BR Bq A) (.inr q))).subst
    (fun q => ask (Q := Op (Z.BR Bq A) M ⊕ (Bq ⊕ Z.Q)) (R := SumR OpR (Z.BR Bq A)) (.inr q))).bind
    (δ := 0) fun o => RC.refl (afterKey (fun sk => symH (symK sk.coins.k)) () B.adv o)
  rw [add_zero] at r
  simp only [subst_bind, bind_assoc'] at r
  have := (RC.model (M := qrom _ M) r (fun o => ∃ r, o = some r ∧ r.1 = true)).1.trans
    (add_le_add i le_rfl)
  have m : ∀ c : Z.TProg A M (Option (Bool × Unit)), Pr ((qrom _ M).run c) (fun o => ∃ r, o = some r ∧ r.1 = true)
      = Pr (qrun ((fun o => o.elim false Prod.fst) <$> c)) (· = true) := fun c => by
    rw [qrun]; erw [Model.run_map']; rw [Pr_map]
    congr 1; funext o; cases o <;> simp
  erw [m] at this
  refine le_of_eq_of_le (congrArg (fun c => Pr (qrun c) _) ?_) (this.trans_eq
    (congrArg (fun f => Ex _ f + _) ?_))
  · refine congrArg (Comp.sample _) (funext fun ts => ?_)
    refine Eq.trans (congrArg ((liftR (liftR (Z.lift (firstSome Z.keyAttempt (List.ofFn ts)))) :
      Z.TProg A M _) >>= ·) (funext fun o => ?_)) (_root_.map_bind ..).symm
    rcases o with _ | sk
    · rfl
    · exact ((Functor.map_map _ _ _).trans ((congrArg _ (adv_symH B _ _)).trans
        ((Functor.map_map _ _ _).trans (id_map _)))).symm
  · funext ⟨o, L⟩
    cases o with
    | none => rfl
    | some sk =>
      simp only [pwon, typedWin, Option.elim, After.toPlay, After.eval_sym, restrict_symH,
        Local.den_map, run_map, Pr_map]

end Sylvanite.Seeding

namespace Sylvanite.Final.QPrfL
open Quantum Suite Suite.QPrf QPrf Seeding Leak Function Privacy
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {kept : Kept C N} {n u : ℕ} {M : Reg (Q₂ C N)} {d : (C.suite N).ServerKey}

theorem ends_eval {Q α} {R : Q → Type} {c : Comp Q R α} {p} (h : c.Ends p) (H) :
    ∀ a ∈ (c.eval H).support, p a := by
  induction h with
  | pure a ha => intro b hb; obtain rfl : b = a := by simpa using hb
                 exact ha
  | query q k _ ih => exact ih _
  | sample d k _ ih =>
    intro a ha
    obtain ⟨b, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    exact ih b a ha

/-- A program that does not ask the client's proof system is not changed by `ask₂`. -/
theorem eval_ask₂ {α} {c : (C.seeding N).M α} (hc : c.Cost QPrf.wCl 0) (O : ∀ q, TR C N q) :
    ((liftR c : Comp (TQ C N) (TR C N) α).subst (ask₂ C N)).eval ((into C N).pull O) =
      c.eval fun q => O (.inr q) := by
  let O' : ∀ q, TR C N q
    | .inr (.inl (.inr (.inl q))) => Classical.arbitrary ((C.suite N).cl.R q)
    | .inl _ => Classical.arbitrary Block
    | q => O q
  refine (eval_subst_of (H := O') _ _ (by rintro (_ | (_ | _ | _) | _) <;> rfl) _).trans ?_
  rw [eval_right]
  exact Comp.eval_congr_cost hc (by rintro ((_ | _ | _) | _) h <;> first | rfl | cases h)

variable (T) in
noncomputable def madeK (O : ∀ q, TR C N q) (s : Digest)
    (o : ℕ × Option (Fin P.keyTries × (C.suite N).ServerKey)) : Made C N := (o.1, (QPrf.made T O s o.2).2)

theorem eval_mkK (hL : L.Ok) (O : ∀ q, TR C N q) : (mkK L T).eval ((into C N).pull O) =
    (PMF.uniformOfFintype Digest).bind fun s =>
      ((keyGenK L s).eval fun q => O (.inr q)).map (madeK T O s) := by
  refine (PMF.bind_map (PMF.uniformOfFintype Digest) encD fun b =>
    (((typK L T).keyGen b).subst (ask₂ C N)).eval _).trans (congrArg _ (funext fun s => ?_))
  simp only [typK, typed, Function.comp, partialInv_left encD_injective _, partiesK]
  refine (eval_ask₂ ((cost_keyGenK hL (a := 0) (n := 0) (fun _ => le_rfl) (keyGen_noCl s)).bind
    (m := 0) ?_) O).trans ?_
  · rintro ⟨l, _ | ⟨a, k⟩⟩
    exacts [.pure _ _, (Cost.ask _).bind (m := 0) fun _ => .pure _ _]
  erw [eval_bind]
  refine congrArg _ (funext ?_)
  rintro ⟨l, _ | ⟨a, k⟩⟩
  · rfl
  · simp [madeK, QPrf.made, extra]

variable (L T d) in
/-- The experiment on the key `k` with the leakage `l` and the symbols `g`. -/
noncomputable def onKeyK (F : Family C N (u + 1) M) (l : ℕ) (k : (C.suite N).Pub)
    (g : (C.suite N).SymQ → P.F) :
    (C.seeding N).TProg Block ((into C N).reg M) Bool :=
  ((into C N).exp (among (mkK L T) F (l, (blank T d k).2))).with g

variable {F : Family C N (u + 1) M}

theorem total_eqK (hL : L.Ok) (hb : ∀ n ks ks', Like n ks ks' → F ks n = F ks' n) :
    Ex (phaseK L T (u + 1)) F.total = (u + 1 : ℕ) *
      Pr (qrun (coin (PMF.uniformOfFintype (C.seeding N).Sd) >>= fun seed =>
        (liftR (liftR (keyGenK L seed)) : (C.seeding N).TProg Block _ _) >>= fun o =>
          o.2.elim (pure false) fun k => onKeyK L T d F o.1 k.2.pub (symK k.2.coins.k)))
        (· = true) := by
  let bl : Made C N → Made C N := fun k => k.2.elim k fun a => (k.1, (blank T d a.1.1.pub).2)
  refine (sum_eq_among (mkK L T) F symsK bl fun ks n k H _ hk hs => ?_).trans ?_
  · obtain ⟨l, _ | ⟨⟨sk, s⟩, pk⟩⟩ := k
    · cases hs
    obtain rfl : pk = T.W.pk (sk.pk, sk.π) :=
      (ends_eval (mkK_ends hL T) H _ hk _ rfl).2
    refine hb n _ _ ⟨?_, fun j => ?_, fun j hj => ?_⟩
    · simp only [shown, List.map_insertIdx]; rfl
    · simp only [key?, List.getElem?_insertIdx]; split_ifs <;> rfl
    · simp only [key?, List.getElem?_insertIdx]; split_ifs <;> rfl
  congr 2
  rw [← (into C N).out_up, qrun]
  erw [qrom_run]
  refine out_congr_eval fun O => ?_
  have e : ∀ (p : PMF (C.seeding N).Sd) f, den (R := TR C N) (M := (into C N).reg M) (α := Bool) ask
    (coin p >>= f) = coin p >>= fun s => den ask (f s) := fun _ _ => rfl
  erw [e]
  simp only [Log.overlay_nil, Into.eval_up, eval_bind, eval_mkK hL, eval_coin, PMF.bind_bind]
  refine congrArg _ (funext fun s => ?_)
  erw [den_liftR_bind]
  refine (PMF.bind_map _ _ _).trans (Eq.trans ?_ (eval_bind _ _ _).symm)
  refine Eq.trans ?_ (congrArg (PMF.bind · _)
    (eval_subst_of (H := fun q => O (.inr q)) O _ (fun _ => rfl) _).symm)
  refine congrArg _ (funext fun o => ?_)
  rcases o with ⟨l, _ | x⟩
  · rfl
  · simp only [Function.comp, Option.elim, onKeyK]
    erw [eval_den, eval_den, Into.evalAt_exp]
    rfl

theorem onKeyK_cost (hL : L.Ok) {q} (h : ∀ ks i, (F ks i).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) q)
    (l k g) : (onKeyK L T d F l k g).Cost (weight 1 fun _ => 1)
      (u * (P.keyTries * (3 * T.cpk + 8) + 2) + q) :=
  cost_underS (w := Sum.elim (fun _ => 1) fun _ => 0) (by rintro (_ | _); exacts [Cost.ask _, .pure _ _])
    (Into.exp_cost _ (among_cost (mkK_cost hL T) h _))

variable (h : KeyShows L kept n) (hk : ∀ pk π p, (kept pk π p).Cost wElse 0)
include h hk

theorem eval_ownK (k) (O : ∀ q, TR C N q) : (ownK L kept k).eval ((into C N).pull O) =
    ((own L kept k.pk k.π).eval (ind O)).bind fun g =>
      ((loadShown k.pk).eval (ind O)).map (code g) := by
  let v : (C.suite N).Q → ℕ := fun q => QPrf.wCl (.inl q)
  have one : ∀ t, ((C.seeding N).keyAttempt t).Cost v 0 := fun t => by
    rw [keyAttempt_made]
    refine .bind (m := 0) (made_cost (b := 0) (n := 0) (fun _ => le_rfl) (fun _ _ _ _ _ =>
      Cost.subst (fun q => Cost.ask (w := v) (.inr (.inr q))) (Cost.zero _)) t) ?_
    rintro (_ | x)
    exacts [.pure _ _, (Cost.ask _).bind (m := 0) fun _ => .pure _ _]
  refine (eval_ask₂ (Cost.subst (w := v) ?_ ?_) O).trans ?_
  · rintro ((_ | _ | _ | _ | _ | _) | q)
    case inl.kid =>
      exact .bind (m := 0) (Cost.ask _) fun _ => .bind (m := 0) (Cost.ask _) fun _ => Cost.ask _
    all_goals exact Cost.ask _
  · refine Cost.bind (m := 0) ((cost_own (c := 0) (n := 0) h.ok one (fun pk π p =>
      (hk pk π p).mono_weight ?_) ..).mono (by simp)) fun _ => ((Cost.ask _).map _).map _
    rintro ((_ | _ | _ | _ | _ | _) | _ | _) <;> simp [v, QPrf.wCl, wElse]
  · exact (eval_zlift ..).trans ((eval_bind ..).trans (congrArg _ (funext fun _ => eval_map ..)))

theorem eval_single (k g) (O : ∀ q, TR C N q) :
    evalAt (((single L T kept d F).after T d).withSym g k) O =
      ((ownK L kept k).eval ((into C N).pull O)).bind fun l => evalAt (onKeyK L T d F l k g) O := by
  rw [after_with]
  erw [Into.evalAt_exp, evalAt_among]
  have e : ∀ i : Fin 1, evalAt ((single L T kept d F ([].insertIdx i (blank T d k)) i).with g)
      ((into C N).pull O) = ((ownK L kept k).eval ((into C N).pull O)).bind fun l =>
        evalAt (onKeyK L T d F l k g) O := fun i => by
    obtain rfl := Subsingleton.elim i 0
    have a : ∀ {α} (c : Comp (Q₂ C N) (R₂ C N) α), (liftR (liftL c) : Prog (R₂ C N) M
        (Q₂ C N ⊕ (C.suite N).SymQ) (SumR (R₂ C N) fun _ => P.F) α).subst (underS (ansY g)) = liftR c :=
      fun c => (congrArg _ (subst_subst ..)).trans (subst_subst ..)
    refine (congrArg (evalAt · _) ((subst_bind ..).trans (congrArg (· >>= _) (a _)))).trans ?_
    rw [← eval_den, den_liftR_bind, eval_bind]
    refine congrArg _ (funext fun l => ?_)
    rw [eval_den]
    exact (Into.evalAt_exp (into C N) _ g O).symm
  refine (congrArg _ (funext fun i => (PMF.pure_bind [] _).trans (e i))).trans (PMF.bind_const ..)

/-- Whether all attempts on fresh tapes fail. -/
noncomputable def failing (C : Consts P) (N : Proofs P C.hashes) : (C.suite N).M Bool :=
  Option.isNone <$> (coin (piPMF fun _ : Fin P.keyTries => PMF.uniformOfFintype (C.seeding N).KT) >>=
    fun ts => firstSome (C.seeding N).keyAttempt (List.ofFn ts))

omit hk in
theorem failing_at (H) : Pr ((failing C N).eval H) (· = true) = failP (heldLaw L H) ^ P.keyTries := by
  rw [failing, ← funext (snd_keyAttempt h.ok), eval_map, eval_bind, eval_coin, ← failP_firstP]
  simp only [← snd_firstL, eval_map, ← PMF.map_bind]
  rw [law_firstL h, Pr_map, Pr_map, Pr_map, pr_eq_ex]
  exact ex_congr _ fun ⟨s, o⟩ _ => by cases o <;> simp [more]

omit hk in
theorem mixK (H) (w : Shown → (C.suite N).ServerKey → ℝ≥0∞) (hw : ∀ g k, w g k ≤ 1) :
    (Ex (piPMF fun _ : Fin P.keyTries => PMF.uniformOfFintype (C.seeding N).KT) fun ts =>
      onOk ((firstL (keyAttempt L) (List.ofFn ts)).eval H) w) ≤
    (Ex (piPMF fun _ : Fin P.keyTries => PMF.uniformOfFintype (C.seeding N).KT) fun ts =>
      onOk ((firstL (keyAttempt L) (List.ofFn ts)).eval H) fun _ k =>
        Ex ((own L kept k.pk k.π).eval H) (w · k)) + Pr ((failing C N).eval H) (· = true) := by
  rw [failing_at h]
  refine le_of_mix' (ex_le_of_le _ fun _ _ => ex_le_of_le _ fun ⟨_, o⟩ _ => by
    cases o; exacts [zero_le, hw ..]) ?_
  rw [ex_tapes h, ex_tapes h, ← (h.apart _).mix _ fun s k p => w (s.1, s.2 ++ keptVal kept H k p) k]
  refine ex_mono _ fun ⟨s, o⟩ _ => ?_
  cases o with
  | none => exact le_rfl
  | some a => exact ex_own h _ a.1 (w · a.1)

theorem tapes_mix :
    Pr (qrun (coin (piPMF fun _ => PMF.uniformOfFintype (C.seeding N).KT) >>= fun ts =>
      (liftR (liftR (keyGenOn L ts >>= fun g => g.2.elim (pure (code g.1 [], none)) fun k =>
        (fun ld => (code g.1 ld, some k)) <$> (C.seeding N).lift (loadSk k.2))) :
          (C.seeding N).TProg Block _ _) >>= fun o =>
        o.2.elim (pure false) fun k => onKeyK L T d F o.1 k.2.pub (symK k.2.coins.k))) (· = true) ≤
    Pr (qrun (coin (piPMF fun _ : Fin P.keyTries => PMF.uniformOfFintype (C.seeding N).KT) >>= fun ts =>
      (liftR (liftR ((C.seeding N).lift (firstSome (C.seeding N).keyAttempt (List.ofFn ts)))) :
          (C.seeding N).TProg Block _ _) >>= fun o => o.elim (pure false) fun k =>
        ((single L T kept d F).after T d).withSym (symK k.coins.k) k.pub)) (· = true) +
      Pr (Sylvanite.out (unif (TR C N)) (upC (failing C N)) []) (· = true) := by
  rw [qrun_out, qrun_out]
  refine (out_le_add _ (ε := 0) fun O _ => ?_).trans_eq (add_zero _)
  have e : ∀ {β} (p : PMF β) f, den (R := TR C N) (M := (into C N).reg M) (α := Bool) ask
    (coin p >>= f) = coin p >>= fun s => den ask (f s) := fun _ _ => rfl
  have z : Pr (evalAt (R := TR C N) (M := (into C N).reg M) (pure false) O) (· = true) = 0 := by
    rw [← eval_den]; exact pr_eq_zero (by simp [den])
  erw [e, e]
  simp only [Log.overlay_nil, eval_bind, eval_coin, pr_bind_ex, add_zero, eval_upC]
  let w : Shown → (C.suite N).ServerKey → ℝ≥0∞ := fun g k =>
    Ex ((loadShown k.pk).eval (ind O)) fun ld =>
      Pr (evalAt (onKeyK L T d F (code g ld) k.pub (symK k.coins.k)) O) (· = true)
  refine le_of_eq_of_le (ex_congr _ fun ts _ => ?_) ((mixK h (ind O) w fun _ _ =>
    ex_le_of_le _ fun _ _ => Pr_le_one ..).trans_eq (congrArg (· + _) (ex_congr _ fun ts _ => ?_)))
  · erw [den_liftR_bind, eval_bind, eval_right, eval_bind, PMF.bind_bind, pr_bind_ex]
    rw [← eval_keyGenOn, onOk, ex_map, eval_right]
    refine ex_congr _ fun ⟨g, o⟩ _ => ?_
    cases o with
    | none => exact (congrArg (Pr · _) ((PMF.pure_bind (code g [], none) _).trans (eval_den ..))).trans z
    | some k =>
      simp only [Option.elim, Prod.map, Option.map, id, w]
      erw [eval_map, eval_zlift, PMF.bind_map, pr_bind_ex]
      exact ex_congr _ fun ld _ => congrArg (Pr · _) (eval_den ..)
  · erw [den_liftR_bind, eval_bind, eval_upC, pr_bind_ex]
    rw [← funext (snd_keyAttempt h.ok), ← snd_firstL, eval_map, ex_map]
    refine ex_congr _ fun ⟨g, o⟩ _ => ?_
    cases o with
    | none => exact ((congrArg (Pr · _) (eval_den ..)).trans z).symm
    | some k =>
      simp only [Option.elim, w]
      erw [eval_den, eval_single h hk, eval_ownK h hk]
      simp only [PMF.bind_bind, PMF.bind_map, pr_bind_ex]
      rfl

omit h hk in
theorem out_failing {a T₀} (ha : (C.suite N).KeyRate T₀ a) (hm : P.keyTries * (T.cpk + 1) ≤ T₀) :
    Pr (Sylvanite.out (unif (TR C N)) (upC (failing C N)) []) (· = true) ≤ (1 - a + T.ε) ^ P.keyTries := by
  let J : Into (C.seeding N).R (TR C N) := ⟨fun q => ⟨.inr q, .refl _⟩, fun _ _ => Sum.inr.inj⟩
  have e : upC (failing C N) = ((C.seeding N).lift (failing C N)).subst J.up :=
    congrArg (Comp.subst · _) (funext fun _ => (id_map _).symm)
  rw [e, J.out_up, Sylvanite.out]
  erw [Seeding.run_rom, Pr_map, failing, Seeding.lift, subst_map, run_map, Pr_map]
  simpa only [Option.isNone_iff_eq_none, Seeding.lift] using Seeding.pr_allFail T.faithful T.costPk ha hm

/-- **The key step with leakage.** -/
theorem keyStep (hn : n ≤ P.keyTries) {φ}
    (hf : Pr (Sylvanite.out (unif (TR C N)) (upC (failing C N)) []) (· = true) ≤ φ) :
    KeyStep L T kept (P.keyTries * (3 * T.cpk + 8) + 2) φ := by
  refine ⟨mkK_cost h.ok T, fun k => (ownK_cost T h k).mono (by nlinarith), ?_⟩
  intro u M F d q hb hq X Y r DL v hv
  rw [total_eqK (d := d) h.ok hb, rt_mul]
  gcongr
  have e : ∀ s, (liftR (liftR (keyGenK L s)) : (C.seeding N).TProg Block ((into C N).reg M) _) =
      liftR (liftR ((C.seeding N).keyTapes s)) >>= fun ts => liftR (liftR (keyGenOn L ts >>= fun g =>
        g.2.elim (pure (code g.1 [], none)) fun k =>
          (fun ld => (code g.1 ld, some k)) <$> (C.seeding N).lift (loadSk k.2))) := fun s => by
    refine (congrArg (fun c => liftR (liftR c)) (bind_assoc' ..)).trans ?_
    exact (congrArg liftR (subst_bind ..)).trans (subst_bind ..)
  refine le_of_eq_of_le (congrArg (fun f => rt (Pr (qrun (coin _ >>= f)) _)) (funext fun s =>
    (congrArg (· >>= _) (e s)).trans (bind_assoc' ..))) ?_
  refine (keyTapes_amp (T := (u + 1) * (P.keyTries * (3 * T.cpk + 8) + 2) + q) (fun ts => ?_) _).trans
    (add_le_add (rt_mono ((tapes_mix h hk).trans ?_)) le_rfl)
  · refine Cost.bind' (n := 0) (Cost.liftR (cost_unseeded ((keyGenOn_seed ts).bind (m := 0) ?_)))
      (fun o => ?_) (le_of_eq (zero_add _))
    · rintro ⟨g, _ | k⟩
      exacts [.pure _ _, (cost_lift_seed _).map _]
    · obtain ⟨l, _ | k⟩ := o
      · exact .pure _ _
      refine ((onKeyK_cost h.ok hq ..).mono_weight ?_).mono (by gcongr; omega)
      rintro ((_ | _) | x) <;> simp [weight, wIn]
      split_ifs <;> simp
  · exact add_le_add ((tapes_after T.faithful _ X Y r DL).trans (add_le_add hv le_rfl)) hf

theorem keyHyp (ht : P.keyTries = 256) (hn : n ≤ 256) (hc : 256 * (3 * T.cpk + 8) + 2 ≤ 2 ^ 43) {a T₀}
    (ha : (C.suite N).KeyRate T₀ a) (hm : P.keyTries * (T.cpk + 1) ≤ T₀)
    (hf : (1 - a + T.ε) ^ P.keyTries ≤ (1 / 2) ^ 256) : KeyHyp L T kept where
  makes := ⟨cost_keyGenTK h.ok T, fun s => (ends_typK h.ok T s).mono fun _ e k a => (e k a).1⟩
  step := ⟨_, ht ▸ hc, keyStep h hk (ht ▸ hn) (((out_failing ha hm).trans hf).trans_eq (by
    rw [one_div, one_div, ENNReal.inv_pow]))⟩
  bare := ownK_bare h hk
  fresh := T.freshCore_closed ht _ fun s H => by
    refine Eq.trans ?_ ((eval_map ..).symm.trans (congrArg _ (snd_keyGen h.ok s)))
    refine (congrArg _ (eval_bind ..)).trans ((PMF.map_bind ..).trans (congrArg _ (funext ?_)))
    rintro ⟨g, _ | k⟩
    · exact PMF.pure_map ..
    · exact (congrArg _ (eval_map ..)).trans ((PMF.map_comp ..).trans (PMF.map_const ..))

end Sylvanite.Final.QPrfL
