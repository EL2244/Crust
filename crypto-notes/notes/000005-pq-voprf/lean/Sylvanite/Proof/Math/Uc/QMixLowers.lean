import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Uc.QMixFaith
import Sylvanite.Proof.Math.Uc.QMixAvoid
import Sylvanite.Proof.Math.Final.LazySuites
/-! Both ways of reading typed queries from strings meet `Lowers`. -/
namespace Sylvanite.Final.Uc.Mix
open Bridge Hash Nizk QF Suite Seeding Consts
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (T : Final.Setting C (Nz C c k)) {α : Type}

open Classical in
/-- Weight one on the queries that are not passed on. -/
noncomputable def wPass (q : (C.seeding (Nz C c k)).Q) : ℕ := if QPrf.passed C _ q then 0 else 1

theorem pass_lift {p : (C.suite (Nz C c k)).M α} (h : p.Cost (fun q => wPass (c := c) (k := k) (.inl q)) 0) :
    ((C.seeding (Nz C c k)).lift p).Cost wPass 0 := by
  have x : ∀ q : (C.seeding (Nz C c k)).XQ, (extra q).Cost wPass 0 := fun q =>
    (Cost.ask _).mono (by simp [wPass, QPrf.passed])
  refine cost_subst_zero (fun q e => ?_) h
  rcases q with (_ | _ | _ | _ | _ | _) | _
  case inl.kid => exact bind0 (x _) fun _ => bind0 (x _) fun _ => x _
  all_goals exact (Cost.ask _).mono e.le

theorem pass_validate (b) : ((C.seeding (Nz C c k)).wValidate T.W b).Cost wPass 0 := by
  unfold wValidate; split
  swap; · exact .pure ..
  refine pass_lift (bind0 ((Cost.ask _).mono (by simp [wPass, QPrf.passed, QPrf.keyed])) fun r => ?_)
  split
  swap; · exact .pure ..
  refine bind0 (Cost.subst (w := fun _ => 0) (fun q => (Cost.ask _).mono (by simp [wPass, QPrf.passed]))
    (Cost.zero _)) fun b => ?_
  split
  · exact bind0 ((Cost.ask _).mono (by simp [wPass, QPrf.passed, QPrf.keyed])) fun _ => .pure ..
  · exact .pure ..

theorem pass_short (b) : (loadShort C (Nz C c k) b).Cost wPass 0 := by
  have x : ∀ q : (C.seeding (Nz C c k)).XQ, (extra q).Cost wPass 0 := fun q =>
    (Cost.ask _).mono (by simp [wPass, QPrf.passed])
  unfold loadShort; split
  · exact .pure ..
  refine bind0 (pass_lift ((Cost.ask _).mono (by simp [wPass, QPrf.passed, QPrf.keyed]))) fun _ => ?_
  split
  · exact bind0 (bind0 (x _) fun _ => x _) fun _ => .pure ..
  · exact .pure ..

theorem passed_of_kind {b refs} (h : kindOf b = 0x86) : Passed T.β (Seen refs) b := by
  rintro ⟨(q | q | q) | q, i⟩ e <;> have e' := T.β.dec_eq_some e
  · have := kindOf_hEnc (w := T.E.w) _ T.fits ⟨q, i⟩
    rw [show C.hEnc _ T.E.w ⟨q, i⟩ = b from e', h] at this; simp at this
  · have := T.E.kcl ⟨q, i⟩
    rw [show T.E.cl.enc ⟨q, i⟩ = b from e', h] at this; omega
  all_goals exact .inl trivial

variable {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)}

theorem lowers_of {okCl okPk} {Fn : (Bytes → Block) → ∀ q, TR C (Nz C c k) q}
    (hF : ∀ O q, (ι q).eval (R := RB Bytes Block) O = PMF.pure (Fn O q))
    (hA : ∀ O, Alike T.W okCl okPk (Fn O) (fullFn T.β O))
    (hC : ∀ q (v : Bytes → ℕ), (∀ x, q ≠ .inl (.inr (.inl x))) → (∀ i, v (T.β.enc ⟨q, i⟩) = 0) →
      ((∃ x, q = .inl (.inl x)) ∨ ∀ b, kindOf b = 0x86 → v b = 0) → (ι (.inr q)).Cost v 0) :
    Lowers T ι := by
  have only : ∀ refs {β} {p : (C.seeding (Nz C c k)).M β}, p.Cost wPass 0 →
      ((liftR p : Comp (TQ C _) (TR C _) β).subst ι).Cost (wKept T.β (Seen refs)) 0 := fun refs β p h => by
    rw [liftR, subst_subst]
    refine cost_subst_zero (fun q e => ?_) h
    have hq : QPrf.passed C _ q := by by_contra n; simp [wPass, n] at e
    refine (show (ι (.inr q) >>= pure).Cost _ 0 from ?_)
    rw [bind_pure]
    refine hC q _ (by rintro x rfl; exact hq) (fun i => if_pos ?_) (.inr fun b h => if_pos (passed_of_kind T h))
    intro x e; rw [T.β.dec_enc] at e; cases e; exact .inl hq
  have ev : ∀ O {β} {p : (C.seeding (Nz C c k)).M β},
      SameLaw (fun q => Fn O (.inr q)) (fun q => fullFn T.β O (.inr q)) p →
      ((liftR p : Comp (TQ C _) (TR C _) β).subst ι).eval O = (p.subst T.β.read).eval O := fun O β p h => by
    rw [liftR, subst_subst]
    exact (eval_subst_of _ _ _ (fun q => by simpa using hF O (.inr q)) p).trans
      (h.trans (eval_subst_of _ _ _ (fun q => Final.eval_lower T.β O (.inr q)) p).symm)
  refine ⟨fun refs pk r => ⟨?_, fun O => ?_⟩, fun refs sh r => ⟨?_, fun O => ?_⟩,
    fun refs q kid e hk => ⟨?_, fun O => ?_⟩⟩
  · change ((_ <$> liftR _ : Comp (TQ C _) _ _).subst ι).Cost _ 0
    erw [subst_map]; exact (only refs ((pass_validate T _).map _)).map _
  · change ((_ <$> liftR _ : Comp (TQ C _) _ _).subst ι).eval O = _
    erw [subst_map, subst_map, eval_map, eval_map]
    exact congrArg _ (ev O ((hA O).attempts.validate pk))
  · change ((_ <$> liftR _ : Comp (TQ C _) _ _).subst ι).Cost _ 0
    erw [subst_map]; exact (only refs ((pass_short _).map _)).map _
  · change ((_ <$> liftR _ : Comp (TQ C _) _ _).subst ι).eval O = _
    erw [subst_map, subst_map, eval_map, eval_map]
    exact congrArg _ (ev O ((hA O).attempts.load sh))
  · obtain ⟨x, rfl⟩ : ∃ x, q = .inl (.inl x) := by
      rcases q with (q | q) | q
      exacts [⟨q, rfl⟩, (by cases e), (by cases e)]
    exact hC _ _ nofun (fun i => by simp [fgn, T.β.dec_enc, e, hk]) (.inl ⟨x, rfl⟩)
  · obtain ⟨x, rfl⟩ : ∃ x, q = .inl (.inl x) := by
      rcases q with (q | q) | q
      exacts [⟨q, rfl⟩, (by cases e), (by cases e)]
    refine (hF O _).trans (Eq.trans (congrArg _ ((hA O).near.hash x ?_)) (Final.eval_lower T.β O (.inr _)).symm)
    rintro pk π rfl; cases e

theorem lowers_lazy {okCl okPk} (hA : ∀ O, Alike T.W okCl okPk (lazyFn O T.β) (fullFn T.β O)) :
    Lowers T (lazyRead T.β) := by
  refine lowers_of T (fun O => eval_lazyRead O _) hA fun q v hq e hk => ?_
  have r := read_used T.β (v := v) (a := 0) q fun i _ => (e i).le
  rcases q with (q | q | q | q | ⟨h, n⟩) | q
  case inl.inr.inl => exact absurd rfl (hq q)
  case inl.inr.inr.inr.query =>
    refine askNonce_cost (a := 0) fun _ _ => ((hk.resolve_left nofun) _ ?_).le
    exact kindOf_eq (i := 0) T.fits.id (by omega) (by decide) ((wordAt_zero ..).trans (C.tag_dom 0x80 6 0))
  all_goals exact r

end Sylvanite.Final.Uc.Mix

namespace Sylvanite.Suites
open Final Final.Uc.Mix
set_option maxRecDepth 8000
protected theorem _root_.Sylvanite.SuiteId.lowers (s : SuiteId) : Lowers s.setting (lazyRead s.setting.β) :=
  lowers_lazy _ (lazy_agree s.fits s.proofFits s.small s.lazyFits)
end Sylvanite.Suites
