import Sylvanite.Spec.Final.Correct
import Sylvanite.Proof.Math.Live.EndNum
import Sylvanite.Proof.Math.Final.LawsKey
import Sylvanite.Proof.Math.Final.Lengths
import Sylvanite.Proof.Math.Final.TransferRefine
import Sylvanite.Proof.Math.Final.TransferLeak
import Sylvanite.Proof.Math.Final.TransferVia
/-! The honest run of Spec/Final/Correct.lean is the one of Proof/Defs/WireHonest.lean. -/
open ENNReal Function
namespace Sylvanite.Final
open Suite Seeding Bridge Consts _root_.Sylvanite.Comp

section generic
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' : Type} {H : ∀ q, R q}

theorem eval_mapM_congr {ι α : Type} {c c' : ι → Comp Q R α} (h : ∀ i, (c i).eval H = (c' i).eval H)
    (l : List ι) : (l.mapM c).eval H = (l.mapM c').eval H := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, eval_bind, h, ih]

theorem gives_mapM {ι α : Type} {c : ι → Comp Q R α} {v : ι → α} (h : ∀ i, Gives H (c i) (v i))
    (l : List ι) : Gives H (l.mapM c) (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Gives, List.mapM_cons, eval_bind, h a, PMF.pure_bind, ih]; rfl

theorem Scheme.Refines.honest {S S' : Scheme Q R Leak} (ρ : S.Refines S' H) (ok A) :
    (S.honest ok A).eval H = (S'.honest ok A).eval H := by
  simp only [Scheme.honest, eval_bind, eval_coin, ← ρ.consts.2.2.1]
  refine bind_congr_support _ fun s hs => ?_
  suffices Lift Eq 0 _ _ from
    close_zero (by simpa [PMF.map_id] using this.close (u := _root_.id) (v := _root_.id) fun _ _ e => e)
  refine Lift.bind0 (ρ.keyGen s hs).lift ?_
  rintro ⟨l, o⟩ - ⟨_, o'⟩ ⟨⟨⟩, @⟨⟨a, pk⟩, ⟨b, _⟩, h, ⟨⟩⟩ | _⟩
  · refine Lift.of_eq ?_
    simp only [eval_bind]
    congr 1; funext ⟨t, xs⟩
    dsimp only
    split_ifs
    · simp only [Scheme.checked, eval_bind, ρ.session h]
      congr 1; funext r
      split
      · simp only [eval_bind]
        rw [eval_mapM_congr (c' := fun x => Prod.snd <$> S'.evaluate b t x) fun x => by
          rw [eval_map, eval_map, ρ.evaluate a b t x h]]
      · rfl
    · rfl
  · exact Lift.of_eq rfl

theorem Scheme.Refines.blinds {S S' : Scheme Q R Leak} (ρ : S.Refines S' H) (ok A) :
    (S.blinds ok A).eval H = (S'.blinds ok A).eval H := by
  simp only [Scheme.blinds, eval_bind]
  congr 1; funext ⟨l, t, xs⟩
  suffices Lift Eq 0 _ _ from
    close_zero (by simpa [PMF.map_id] using this.close (u := _root_.id) (v := _root_.id) fun _ _ e => e)
  cases l <;> simp only [eval_bind] <;>
    first | refine Lift.bind0 (ρ.validate ..).lift ?_ | refine Lift.bind0 (ρ.stored ..).lift ?_
  all_goals
    rintro ⟨l, o⟩ - ⟨_, o'⟩ ⟨⟨⟩, h | _⟩
    swap; · exact Lift.of_eq rfl
    dsimp only
    split_ifs
    swap; · exact Lift.of_eq rfl
    simp only [eval_map]
    refine Lift.map_iff ((ρ.blind _ _ t xs h).lift.mono ?_ le_rfl)
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨-, _ | _⟩ <;> rfl

theorem Scheme.mapLeak_blinds (S : Scheme Q R Leak) (f : Leak → Leak') (ok A) :
    (S.mapLeak f).blinds ok A = S.blinds ok A := by
  simp only [Scheme.blinds]
  congr 1; funext ⟨l, t, xs⟩
  cases l <;> simp only [bind_map_left, Functor.map_map] <;> congr 1 <;> funext ⟨_, o⟩ <;>
    cases o <;> rfl

theorem Scheme.mapLeak_honest (S : Scheme Q R Leak) (f : Leak → Leak') (ok A) :
    (S.mapLeak f).honest ok A = S.honest ok A := by
  simp only [Scheme.honest, bind_map_left]
  congr 1; funext s; congr 1; funext ⟨l, o⟩
  rcases o with _ | ⟨sk, pk⟩
  · rfl
  simp only [Prod.map, id_eq]
  congr 1; funext ⟨t, xs⟩
  simp only [Scheme.checked, Scheme.mapLeak_session, bind_map_left, Functor.map_map]
  rfl

theorem subst_mapM {ι α : Type} (g : ∀ q, Comp Q R (R' q)) (c : ι → Comp Q' R' α) (l : List ι) :
    (l.mapM c).subst g = l.mapM fun i => (c i).subst g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, subst_bind, ih]; rfl

theorem Scheme.lower_checked (S : Scheme Q' R' Leak) (ι : ∀ q, Comp Q R (R' q)) (sk pk t xs) :
    (S.checked sk pk t xs).subst ι = (S.lower ι).checked sk pk t xs := by
  simp only [Scheme.checked, subst_bind, Scheme.lower_session]
  congr 1; funext r
  split
  · simp only [subst_bind, subst_mapM, subst_map]; rfl
  · rfl

theorem rom_hon [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {α} (c : Comp Q R α) :
    (rom Q R).run (Model.hon c) = out (unif R) c [] :=
  (PMF.pure_bind ..).trans (congrArg _ (Model.run_hon ..))
end generic

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

/-- Honest keys and requests are not cut. -/
structure Setting.Uncut : Prop where
  pk : ∀ H seed a sk, ((C.seeding N).keyGen seed).val H = some (some (a, sk)) →
    cut (T.W.pk (sk.pk, sk.π)) = T.W.pk (sk.pk, sk.π)
  req : ∀ H ck t xs rnd n r st, May H ((C.seeding N).blindN ck t xs rnd) (n, some (r, st)) →
    cut (T.W.req r) = T.W.req r

variable {T}

theorem checked_eq (u : T.Uncut) {H : ∀ q, TR C N q} {seed a k}
    (hk : ((C.seeding N).keyGen seed).val (zf H) = some (some (a, k))) (b t) {xs : List Bytes}
    (hx : xs.length = P.nMain) :
    ((typed T.W (attempts T.W) T.Good).checked (k, b) (T.W.pk (k.pk, k.π)) t xs).eval H =
      ((C.seeding N).wRun T.W k t xs).eval (zf H) := by
  have hv : ((C.seeding N).wValidate T.W (T.W.pk (k.pk, k.π))).eval (zf H) =
      PMF.pure (some ⟨k.kid, k.full⟩) := by
    rw [wValidate, partialInv_left T.pk_inj]
    exact eval_of_val (checkKey_keyGen T.supported T.completePk T.costPk.det hk)
  simp only [Scheme.checked, Scheme.session, Scheme.request, typed, attempts, wRun, eval_bind,
    eval_map, eval_zf, u.pk _ _ _ _ hk, hv, PMF.pure_map, PMF.pure_bind, expect, Option.all_some,
    decide_true, Option.filter_some, if_true, eval_coin, PMF.bind_bind,
    PMF.bind_map, PMF.map_bind, Function.comp_def]
  congr 1; funext rnd
  refine bind_congr_support _ ?_
  rintro ⟨n, _ | ⟨req, st⟩⟩ hb
  · simp
  have hc : cut req = req := by
    unfold wBlind at hb
    split at hb
    · obtain ⟨⟨_, _ | ⟨r, _⟩⟩, h, e⟩ := may_map hb <;> cases e
      exact u.req _ _ _ _ _ _ _ _ h
    · cases may_pure hb
  simp only [Prod.map, id_eq, Option.map_some, eval_bind, eval_map, eval_zf, hc, PMF.bind_bind,
    PMF.bind_map, Function.comp_def]
  congr 1; funext o
  rcases o with _ | resp
  · simp
  simp only [eval_bind, eval_map, eval_zf, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext o
  rcases o with _ | out
  · simp
  choose f hf using fun x => (T.det_wPrf k.kid k.coins.k t x).eval_pure (zf H)
  have h1 := gives_mapM (H := H) (c := fun x => Prod.snd <$> Prod.map _root_.id (Option.map encD) <$>
    liftR (((0 : ℕ), ·) <$> (C.seeding N).wPrf T.W k.kid k.coins.k t x)) (v := fun x => (f x).map encD)
    (fun x => by
      rw [Gives, eval_map, eval_map, eval_zf]
      erw [eval_map, hf, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl) xs
  have h2 := eval_forFin_det (zf H) fun i : Fin (C.suite N).P.nMain => hf (xs.getD i [])
  simp only [eval_pure, pure_def, PMF.pure_bind, Option.map_some, eval_bind, h2]
  erw [h1, PMF.pure_bind]
  refine congrArg PMF.pure (decide_eq_decide.2 ⟨fun e i => ?_, fun e => ?_⟩)
  · have l : i.val < xs.length := i.2.trans_eq hx.symm
    have := congrArg (·[i.val]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem l, List.getElem?_ofFn, i.2, dif_pos,
      Option.map_some, Option.some.injEq] at this
    rw [List.getD_eq_getElem _ _ l]
    exact Option.map_injective encD_injective this
  · refine List.ext_getElem (by simp [hx]; rfl) fun i a b => ?_
    have l : i < xs.length := by simpa using a
    have := e ⟨i, l.trans_eq hx⟩
    rw [List.getD_eq_getElem _ _ l] at this
    simp only [List.getElem_map, List.getElem_ofFn]
    exact congrArg (Option.map encD) this

theorem honest_eq (u : T.Uncut) (A : Bytes → Bytes → Comp Bytes (RB Bytes Block) _) :
    out (unif _) ((scheme T.W (attempts T.W) T.Good T.β).honest (Allowed P.nMain (P.e != 0)) A) [] =
      out (unif _) (wireHonestGame T.W T.β fun s k => A (encD s) (T.W.pk (k.pk, k.π))) [] := by
  refine ro_eq_of_eval _ fun O _ => ?_
  have rd : ∀ {α} (c : (C.seeding N).M α),
      (c.subst T.β.read).eval (R := RB Bytes Block) O = c.eval (zf (T.ext O)) :=
    fun c => eval_subst_of _ _ _ (fun q => T.eval_lower O (.inr q)) c
  simp only [Scheme.honest, wireHonestGame, eval_bind, eval_coin, rd]
  erw [PMF.bind_map]
  congr 1; funext s
  obtain ⟨o, ho⟩ := (T.det_keyGen s).eval_pure (zf (T.ext O))
  have hv := (T.det_keyGen s).val_of_eval ho
  have hg : ∃ b : _ → Bytes, ((scheme T.W (attempts T.W) T.Good T.β).keyGen (encD s)).eval
      (R := RB Bytes Block) O =
      PMF.pure (0, o.map fun x => ((x.2, b x), T.W.pk (x.2.pk, x.2.π))) := by
    refine ⟨fun x => C.encSk s x.1 (zf (T.ext O) (.inr (.kid2 x.2.π))) x.2.kid,
      (T.eval_subst_lower ..).trans ?_⟩
    simp only [typed, partialInv_left encD_injective _, attempts]
    erw [eval_zf, eval_bind, eval_map, ho, PMF.pure_map, PMF.pure_bind]
    rcases o with _ | ⟨a, k⟩ <;> rfl
  obtain ⟨b, hg⟩ := hg
  simp only [Function.comp, hg, ho, PMF.pure_bind]
  erw [PMF.pure_bind]
  rcases o with _ | ⟨a, k⟩
  · rfl
  simp only [Option.map_some, eval_bind]
  congr 1; funext ⟨t, xs⟩
  have e : Allowed P.nMain (P.e != 0) t xs ↔ Admissible T.W t xs := by
    rw [Setting.W, admissible_iff, Allowed]; simp
  by_cases h : Admissible T.W t xs
  · simp only [e, h, if_true, rd]
    rw [← checked_eq u hv (b (a, k)) t (e.2 h).2.2.1, ← T.eval_subst_lower]
    exact congrArg _ (Scheme.lower_checked (typed T.W (attempts T.W) T.Good) ..).symm
  · simp only [e, h, if_false]

theorem pr_false_eq (p : PMF Bool) : Pr p (· = false) = p false := by
  rw [Privacy.Pr_eq_tsum, tsum_eq_single false] <;> simp

theorem honest_fails (u : T.Uncut) (A : Bytes → Bytes → Comp Bytes (RB Bytes Block) _) :
    (rom Bytes (RB Bytes Block)).run (Model.hon ((scheme T.W (attempts T.W) T.Good T.β).honest
      (Allowed P.nMain (P.e != 0)) A)) false =
    failProb (wireHonestGame T.W T.β fun s k => A (encD s) (T.W.pk (k.pk, k.π))) := by
  rw [failProb, ← Privacy.Pr_map _ Prod.fst (· = false), pr_false_eq, ← out, ← honest_eq u]
  rw [rom_hon]

theorem blinds_le {A : Comp Bytes (RB Bytes Block) _} {q n : ℕ} (hq : A.QBound q)
    (hn : 3 * (T.cvk + 2) ≤ n) {ε : ℝ≥0∞}
    (h : ∀ B : Comp (TQ C N) (TR C N) _, B.QBound (q + n) →
      failProb (wireBlindGame T.W T.β (B.subst T.β.lower)) ≤ ε) :
    (rom Bytes (RB Bytes Block)).run (Model.hon ((scheme T.W (attempts T.W) T.Good T.β).blinds
      (Allowed P.nMain (P.e != 0)) A)) false ≤ ε := by
  let ld : Load → Comp (TQ C N) (TR C N) (ℕ × Option (C.suite N).ClientKey) := fun
    | .full pk ref => (typed T.W (attempts T.W) T.Good).validate pk ref
    | .short sh ref => (typed T.W (attempts T.W) T.Good).stored sh ref
  refine le_trans (le_of_eq ?_) (h (liftL A >>= fun c => ld c.1 >>= fun k => .pure (k.2.elim
    (⟨(default : Digest), ⟨⟨0, 0, 0⟩, 0⟩⟩, [], []) (·, c.2))) ((Cost.liftL hq).bind fun c =>
      Cost.bind (m := 0) ?_ fun _ => .pure _ _))
  · rw [failProb, ← Privacy.Pr_map _ Prod.fst (· = false), pr_false_eq, ← out, rom_hon]
    congr 3
    simp only [Scheme.blinds, wireBlindGame, subst_bind, liftL_lower, bind_assoc]
    congr 1; funext ⟨l, t, xs⟩
    have e : ∀ t xs, Allowed P.nMain (P.e != 0) t xs ↔ Admissible T.W t xs := fun t xs => by
      rw [Setting.W, admissible_iff, Allowed]; simp
    have z : ¬ Admissible T.W [] [] := fun ⟨_, x, hx⟩ =>
      T.W_ok.main.ne' (List.length_ofFn.symm.trans (congrArg List.length hx))
    cases l <;> (refine congrArg (Comp.bind _) ?_; funext ⟨_, o⟩; rcases o with _ | ck)
    any_goals exact (if_neg z).symm
    all_goals
      simp only [subst_pure, pure_bind']
      refine @if_congr _ _ _ (_) (_) _ _ _ _ (e t xs) ?_ rfl
      simp only [scheme, typed, attempts, subst_bind, subst_coin, _root_.map_bind, subst_map,
        Functor.map_map, Prod.map, Option.isSome_map]
      congr 1; funext rnd
      erw [liftR_lower]
      rfl
  · rcases c.1 with ⟨pk, r⟩ | ⟨sh, r⟩
    · exact ((Cost.liftR ((qb_wValidate T.costPk _).map _)).map _).mono hn
    · refine ((Cost.liftR (Cost.map ?_ _)).map _).mono (le_trans (by omega : 3 ≤ _) hn)
      unfold loadShort; split
      · exact .pure _ _
      refine .bind' (m := 2) (Cost.ask _) (fun r => ?_) le_rfl
      split
      · exact .bind' (m := 0) (.query' (n := 1) (fun _ => Cost.ask _) le_rfl) (fun _ => .pure _ _) le_rfl
      · exact .pure _ _

theorem Setting.uncut_of {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : Nizk.ClientCfg P K} {k : Nizk.KeyCfg P} {h f hc lam a hk ε hf hN w b hB Good hG}
    (s : C.Small c k) :
    (Setting.of (C := C) (c := c) (k := k) h f hc (lam := lam) (a := a) hk (ε := ε) hf hN
      (w := w) (b := b) hB (Good := Good) hG).Uncut where
  pk _ _ _ _ e := cut_of_lt (cut_pk h f s e).1
  req _ _ _ _ _ _ r _ e := by
    obtain ⟨_, _, _, _, -, -, -, -, -, hπ, -⟩ :=
      facts_blindN (.of_faithful hf (full_supported ..) (mem_coinsCl _ _ _)) e
    have h1 := (cl_prove_short h f s hπ).2
    have := s.ct
    exact cut_of_lt ((len_wire_req r).trans_lt (by omega))

end Sylvanite.Final
