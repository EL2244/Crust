import Sylvanite.Spec.Suite
import Sylvanite.Witness.CountOncePaid
import Sylvanite.Witness.PaidAttackers
import Sylvanite.Witness.StuckLiveSuites
import Sylvanite.Witness.ServerSuites
/-! The careful client wins in every suite when all requests under a tag count once. -/
open ENNReal
namespace Sylvanite.Witness.Twice
open Params Suite Seeding Final Final.Model Final.Scheme Bridge Privacy Function Suites
open _root_.Sylvanite.Comp hiding pure bind
set_option maxRecDepth 8000

open Classical in
/-- Blind on `r'` returns on `x₁`, and not the ciphertext that Blind on `r` makes on `x₀`. -/
noncomputable def ctApart {S : Suite} {Z : Seeding S} (r r' : Z.Sd) (t : S.H.Tag) (x₀ x₁ : S.Inputs)
    (ck : S.ClientKey) : Z.M Bool := do
  let a ← Z.blind ck t x₀ r
  let b ← Z.blind ck t x₁ r'
  pure (decide (b.isSome ∧ a.map (·.1.ct) ≠ b.map (·.1.ct)))

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem ctApart_fails {W : (C.suite N).Codec} {Good} (F : Facts W Good) {β} {e α δ : ℝ≥0∞}
    (hs : Small W β) (A : Alive (C.seeding N) W e α δ) (t) {x₀ x₁} (hx : x₀ ≠ x₁) (r r') :
    fails (keyed fun sk => ctApart (Z := C.seeding N) r r' t x₀ x₁ ⟨sk.kid, sk.full⟩) ≤ δ + e := by
  classical
  obtain ⟨_, _, hB⟩ := F.bounded
  let i : Fin (C.suite N).P.nMain := ⟨0, C.hmain⟩
  refine le_trans (fails_add fun T => ?_) (add_le_add (A.fixed (fullKey _ >>= fun o => o.elim (pure none)
    (target r t x₀ x₁ i)) t x₁ r' i (hs.full.bind' (m := 2 ^ 40 + 6) (fun o => ?_) (by norm_num))
    ((hedge_fullKey _).bind0 fun o => ?_)) (A.honest t x₁))
  rotate_left
  · cases o
    · exact .pure _ _
    refine .bind ?_ fun _ => .bind' (BW.qb_lift (n := 1) (Cost.ask _)) (fun _ => .bind'
      (BW.qb_lift (n := 1) ((Cost.ask _).map _)) (fun _ => .pure _ 0) (Nat.le_refl 3)) (Nat.le_refl 6)
    exact cost_of_map (hs.blind ..)
  · cases o
    exacts [.pure _ _, .bind0 ((hedge_blindN hx ..).map _) fun _ => .bind0 (hedge_lift ..) fun _ =>
      .bind0 (hedge_lift ..) fun _ => .pure _ _]
  simp only [failsAt, keyed, bind_assoc, eval_bind, pr_bind_ex, ← ex_add]
  refine ex_mono _ ?_
  rintro (_ | sk) hk
  · exact le_add_left (by simp)
  have m := made_fullKey F sk hk
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (isSome_blind F T ⟨sk.kid, sk.full⟩ t x₀ r)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (isSome_blind F T ⟨sk.kid, sk.full⟩ t x₁ r')
  simp only [Option.elim_some, ctApart, target, misses, eval_bind, eval_map, eval_of_val ha, eval_of_val hb,
    PMF.pure_bind, Witness.eval_lift, eval_hash, eval_point, pure_def, eval_pure, ex_pure, PMF.pure_map]
  by_cases c : b.isSome ∧ a.map (·.1.ct) ≠ b.map (·.1.ct)
  · exact (pr_eq_zero (by simp [c])).le.trans zero_le
  refine (Pr_le_one ..).trans ?_
  rcases b with _ | ⟨rq, st⟩
  · exact le_add_right (by simp)
  rw [m.full] at hb
  obtain ⟨h, x, sel, γ, hh, hx', -, hd, rfl⟩ := request_facts F.sup F.noWrap hB m.K2 hb
  by_cases z : (C.suite N).P.tagKey sk.coins.k h + x i = 0
  · exact le_add_left (dead (j := i) (by simp [Suite.direct, prf, hh, ← (hx' i).1, z])).ge
  obtain ⟨a, rfl, ea⟩ := Option.map_eq_some_iff.1 (not_not.1 fun n => c ⟨rfl, n⟩)
  refine le_add_right ?_
  simp [hh, ← (hx' i).1, ea, hd, slotVals_main i (hx' i).2, blindOf, slotX, mul_div_cancel_right₀ _ z]

theorem keyed_coin {S : Suite} {Z : Seeding S} {α} (p : PMF α) (g : S.ServerKey → α → Z.M Bool) (H) :
    (keyed fun sk => coin p >>= g sk).eval H = (coin p >>= fun r => keyed (g · r)).eval H := by
  simp only [keyed, eval_bind, eval_coin]
  rw [PMF.bind_comm]
  congr 1; funext o; cases o <;> simp

theorem ex_swap {α β} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    Ex p (fun a => Ex q (f a)) = Ex q fun b => Ex p (f · b) := by
  simp only [Ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; simp only [mul_left_comm]

theorem fails_coin {S : Suite} {Z : Seeding S} {α} (p : PMF α) {f : α → Z.M Bool} {ε}
    (h : ∀ a, fails (f a) ≤ ε) : fails (coin p >>= f) ≤ ε := by
  simp only [fails_eq, run_bind, run_coin, pr_bind_ex, ex_map] at h ⊢
  exact ex_le_of_le _ fun a _ => h a

variable (T : Setting C N)

theorem idsDiffer_le (hL : T.Lens) (t x₀ x₁) {ε}
    (h : ∀ r r', fails (keyed fun sk => ctApart (Z := C.seeding N) r r' t x₀ x₁ ⟨sk.kid, sk.full⟩) ≤ ε) :
    Pr (out (unif _) (idsDiffer (Live.spec T) (Live.spec T).reqId (T.W.tag t)
      (T.W.inputs x₀) (T.W.inputs x₁)) []) (· = false) ≤ ε := by
  let U := PMF.uniformOfFintype (C.seeding N).Sd
  let c : (C.seeding N).M Bool := keyed fun sk => coin U >>= fun r => coin U >>= fun r' =>
    ctApart r r' t x₀ x₁ ⟨sk.kid, sk.full⟩
  have hc : fails c ≤ ε := le_trans (fails_mono fun H => by rw [failsAt, keyed_coin]) <|
    fails_coin _ fun r => le_trans (fails_mono fun H => by rw [failsAt, keyed_coin]) (fails_coin _ (h r))
  rw [← Final.rom_hon]
  refine (le_sum (β := T.β) (l := [c]) fun O => ?_).trans ((add_zero _).trans_le hc)
  refine le_trans ?_ (add_zero (failsAt (zf (T.ext O)) c)).ge
  simp only [c, failsAt, idsDiffer, Live.keyed, keyed, fullKey, eval_bind, eval_coin, pr_bind_ex,
    eval_map, ex_map, PMF.bind_bind]
  erw [ex_map]
  refine ex_mono _ fun s _ => ?_
  obtain ⟨o, ho⟩ := (T.det_keyGen s).eval_pure (zf (T.ext O))
  have hk := (T.det_keyGen s).val_of_eval ho
  have hg : ∃ b : _ → Bytes, ((Live.spec T).keyGen (encD s)).eval (R := RB Bytes Block) O =
      PMF.pure (0, o.map fun x => ((x.2, b x), T.W.pk (x.2.pk, x.2.π))) := by
    refine ⟨fun x => C.encSk s x.1 (zf (T.ext O) (.inr (.kid2 x.2.π))) x.2.kid,
      (T.eval_subst_lower ..).trans ?_⟩
    simp only [Final.typed, partialInv_left encD_injective _, attempts]
    erw [eval_zf, eval_bind, eval_map, ho, PMF.pure_map, PMF.pure_bind]
    rcases o with _ | ⟨a, k⟩ <;> rfl
  obtain ⟨b, hg⟩ := hg
  rw [hg, ho, ex_pure]
  erw [ex_pure]
  rcases o with _ | ⟨a, k⟩
  · exact le_rfl
  have hv : ((C.seeding N).wValidate T.W (T.W.pk (k.pk, k.π))).eval (zf (T.ext O)) =
      PMF.pure (some ⟨k.kid, k.full⟩) := by
    rw [wValidate, partialInv_left T.pk_inj]
    exact eval_of_val (checkKey_keyGen T.supported T.completePk T.costPk.det hk)
  have hi : Injective T.W.inputs := fun _ _ e => funext fun i =>
    T.W_ok.input (congrFun (List.ofFn_injective e) i)
  have hr : ∀ xs, (Pop1.reqOf (Live.spec T) (T.W.pk (k.pk, k.π))
      (kref C k.kid) (T.W.tag t) (T.W.inputs xs)).eval (R := RB Bytes Block) O = U.bind fun r =>
      (((C.seeding N).blind ⟨k.kid, k.full⟩ t xs r).eval (zf (T.ext O))).map
        (Option.map fun o => T.W.req o.1) := fun xs => by
    have e1 : ((Live.spec T).validate (T.W.pk (k.pk, k.π))
        (some (kref C k.kid))).eval (R := RB Bytes Block) O = PMF.pure (0, some ⟨k.kid, k.full⟩) := by
      refine (T.eval_subst_lower ..).trans ?_
      simp only [Final.typed, attempts, hL.pk _ _ _ _ hk]
      erw [eval_map, eval_zf, eval_map, hv, PMF.pure_map, PMF.pure_map]
      simp [expect, Option.filter]; rfl
    simp only [Pop1.reqOf, eval_bind]
    erw [e1, PMF.pure_bind]
    dsimp only
    erw [eval_map, T.eval_subst_lower, eval_bind, eval_coin, PMF.map_bind]
    congr 1; funext r
    erw [eval_map, eval_zf]
    simp only [attempts, wBlind, partialInv_left T.W_ok.tag _, partialInv_left hi _, Seeding.blind]
    erw [eval_map, eval_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1; funext ⟨_, o⟩; cases o <;> rfl
  simp only [Option.map_some, Option.elim_some, eval_bind, eval_map, eval_coin, ctApart]
  erw [hr, hr]
  simp only [PMF.bind_bind, PMF.bind_map, pr_bind_ex, PMF.map_bind]
  refine ex_mono _ fun r _ => ?_
  simp only [Function.comp, pr_bind_ex, Pr_map]
  rw [ex_swap]
  refine ex_mono _ fun r' _ => ex_mono _ fun a _ => ?_
  rw [pr_eq_ex]
  refine ex_mono _ fun b _ => ?_
  split_ifs with e
  swap; · exact zero_le
  have l : ∀ r, (Live.spec T).reqId (T.W.req r) = Ct.enc r.ct := fun r => List.take_left' (Ct.length_enc r.ct)
  have : a.map (·.1.ct) = b.map (·.1.ct) := by
    cases a <;> cases b <;> simp [l, Ct.enc_injective.eq_iff] at e ⊢
    exact e
  simp [this]

variable {T}

/-- The careful client, with the identifiers of the unchanged scheme. -/
noncomputable abbrev attacker (T : Setting C N) (t : Bytes) (xs xs' : List Bytes) :=
  careful (Live.spec T) (Final.rom _ _) (Live.spec T).reqId t xs xs' (P.nMain + 1)

theorem paid_countOnce (T : Setting C N) (setup t xs xs') : Paid (T.data setup).spec (parse₀ T setup)
    ((Omu.countOnce (Live.spec T)).omu (attacker T t xs xs')) :=
  (paid_careful (S := (T.data setup).spec) (tidy T setup t) ..).omu _

theorem countOnce_careful (hL : T.Lens) {ε δ : ℝ≥0∞} {t xs xs'}
    (he : ∀ xs, Final.Allowed P.nMain (P.e != 0) t xs →
      Pr (out (unif _) (Live.once (Live.spec T) t xs) []) (· = false) ≤ ε)
    (hd : ∀ r r' t x₀ x₁, x₀ ≠ x₁ →
      fails (keyed fun sk => ctApart (Z := C.seeding N) r r' t x₀ x₁ ⟨sk.kid, sk.full⟩) ≤ δ)
    (h : Final.Allowed P.nMain (P.e != 0) t xs) (h' : Final.Allowed P.nMain (P.e != 0) t xs') (hn : (xs ++ xs').Nodup) :
    1 - (ε + (ε + δ)) ≤ (Omu.countOnce (Live.spec T)).omuAdv (attacker T t xs xs') := by
  have l' : 0 < xs'.length := h'.2.2.1 ▸ C.hmain
  refine careful_ge (S := Live.spec T) (Live.laws T hL) hn h.2.2.1 l' (he _ h) (he _ h') ?_
  have ne : xs ≠ xs' := by
    rintro rfl
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos l'
    exact (List.nodup_append.1 hn).2.2 x hx x hx rfl
  have e : ∀ xs, Final.Allowed P.nMain (P.e != 0) t xs → Admissible T.W t xs := fun xs => by
    rw [Setting.W, Consts.admissible_iff, Final.Allowed]; simp
  obtain ⟨⟨t, rfl⟩, x₀, rfl⟩ := e _ h
  obtain ⟨-, x₁, rfl⟩ := e _ h'
  exact idsDiffer_le T hL t x₀ x₁ fun r r' => hd r r' t x₀ x₁ fun c => ne (c ▸ rfl)

theorem careful_num {ε : ℝ≥0∞} (h : ε ≤ 1 / 2 ^ 75) :
    ε + (ε + ((2 ^ 65 + 16) * unit76 + 8 * unit76)) ≤ 1 / 2 ^ 9 := by
  refine le_trans (add_le_add h (add_le_add h Pop1.apart_num)) ?_
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  repeat rw [toReal_add (by finiteness) (by finiteness)]
  simp; norm_num

protected theorem _root_.Sylvanite.SuiteId.countOnce_careful (s : SuiteId) {t xs xs'} (h : Final.Allowed s.P.nMain s.tagged t xs) (h' : Final.Allowed s.P.nMain s.tagged t xs')
    (hn : (xs ++ xs').Nodup) : 1 - 1 / 2 ^ 9 ≤
      (Omu.countOnce (Live.spec s.setting)).omuAdv (attacker s.setting t xs xs') :=
  (tsub_le_tsub_left (careful_num s.err_le) _).trans
    (countOnce_careful s.lens (fun _ h => s.once (s.tagged_eq ▸ h)) (fun r r' t _ _ ne =>
      ctApart_fails s.facts s.small_clientsuites s.alive t ne r r') (s.tagged_eq ▸ h) (s.tagged_eq ▸ h') hn)

end Sylvanite.Witness.Twice
