import Meta.Num
import Sylvanite.Witness.Live
import Sylvanite.Witness.OmuNoProof
import Sylvanite.Witness.PrfSylvanite
/-! The OMU and POPRF witnesses with their reference experiments bounded below. -/
open ENNReal
namespace Sylvanite.Witness.Live
open Final Final.Model Final.Scheme Privacy Suite Seeding Bridge Function
open Sylvanite.Comp hiding pure

section
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {H : ∀ q, R q}

theorem usable_keyed (t xs) :
    Prober.usable S t xs = keyed S fun sk pk => Prober.defined S t xs (some (sk, pk)) := by
  simp only [Prober.usable, Prober.fresh, keyed, bind_assoc, bind_map_left]
  congr 1; funext s; congr 1; funext ⟨_, o⟩; cases o <;> rfl

/-- Evaluate is defined on a list of inputs unless a session on one of them fails. -/
theorem usable_each (h : Laws S H) (t) {xs} (hx : xs ≠ []) {n} (hn : 0 < n) :
    Pr ((Prober.usable S t xs).eval H) (· = false) ≤
      (xs.map fun x => Pr ((once S t (List.replicate n x)).eval H) (· = false)).sum := by
  simp only [usable_keyed, once_keyed]
  refine keyed_le hx fun sk pk _ => ?_
  by_cases e : ∀ x ∈ xs, (h.val sk t x).isSome
  · have := eval_every (H := H) (l := xs) (c := fun x => (·.2.isSome) <$> S.evaluate sk t x)
      (v := fun _ => true) fun x hx => by
        rw [Gives, eval_map, (h.evaluate sk t x).choose_spec, PMF.pure_map]
        exact congrArg _ (e x hx)
    refine le_of_eq_of_le (pr_eq_zero fun b hb => ?_) zero_le
    rw [show (Prober.defined S t xs (some (sk, pk))).eval H = _ from this] at hb
    simp [(PMF.mem_support_pure_iff ..).1 hb]
  · simp only [not_forall] at e
    obtain ⟨x, hx, e⟩ := e
    refine le_trans ?_ (List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem hx))
    refine (Pr_le_one ..).trans (le_trans ?_ (pr_le_checked h (c := pure false) fun c =>
      absurd (c x (by simp [hn.ne'])) e))
    simp

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (hl : ∀ H, Laws S H) {ε : ℝ≥0∞}
  {t : Bytes}
include hl

theorem usable_each_ge {xs} (hx : xs ≠ []) {n} (hn : 0 < n)
    (he : ∀ x ∈ xs, Pr (out (unif R) (once S t (List.replicate n x)) []) (· = false) ≤ ε) :
    1 - xs.length * ε ≤ (rom Q R).run (hon (Prober.usable S t xs)) true := by
  refine true_ge ((Pointwise.rom.pr_le_sum (Finset.univ : Finset (Fin xs.length)) (a := fun _ => 1)
    (ε := 0) (d := fun i => hon (once S t (List.replicate n xs[i.val]))) (F := fun _ => (· = false))
    fun H _ τ e u => ?_).trans ?_)
  · simp only [at_run_hon, one_mul, add_zero]
    exact (usable_each (hl H) t hx hn).trans_eq (Fin.sum_univ_fun_getElem xs
      fun x => Pr ((once S t (List.replicate n x)).eval H) (· = false)).symm
  · simp only [rom_hon, one_mul, add_zero]
    exact (Finset.sum_le_card_nsmul _ _ ε fun i _ => he _ (by simp)).trans (by simp)

omit hl in
theorem onKey_usable (x) : onKey S (fun sk _ => (·.2.isSome) <$> S.evaluate sk t x) =
    (rom Q R).run (hon (Prober.usable S t [x])) true := by
  rw [rom_hon, usable_keyed]
  simp only [onKey, keyed, bind_assoc]
  congr 3; funext s; congr 1; funext ⟨_, o⟩; rcases o with _ | k
  · rfl
  · simp [Prober.defined, every, map_def]
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- One call of H2 with 1 in place of the symbol. -/
noncomputable def h2One (W : (C.suite N).Codec) (kid : Digest) (t x : Bytes) :
    (C.seeding N).M (Option Digest) :=
  match partialInv W.tag t, partialInv W.input x with
  | some t, some x => some <$> (C.seeding N).lift (hash (S := C.suite N) (.h2 kid t x (1 : P.F)))
  | _, _ => pure none

/-- The parties of the specification, except that outputs hash 1 in place of the symbol. -/
noncomputable def noSymbol (W : (C.suite N).Codec) : Parties C N ℕ :=
  let ev := fun (sk : (C.suite N).ServerKey) t x => do
    let some _ ← (C.seeding N).wPrf W sk.kid sk.coins.k t x | pure none
    h2One W sk.kid t x
  { attempts W with
    evaluate := fun sk t x => (0, ·) <$> ev sk t x
    verify := fun sk t x y => (fun o => (0, decide (o.map encD = some y))) <$> ev sk t x
    finalize := fun st r => (0, ·) <$> do
      let some _ ← (C.seeding N).wFinalize W st r | pure none
      some <$> (C.seeding N).lift (forFin fun i =>
        hash (S := C.suite N) (.h2 st.kid st.tag (st.inputs i) (1 : P.F))) }

/-- The attacker's one hash call. -/
noncomputable def askOne (T : Setting C N) (t x _pk ref : Bytes) :
    Comp Bytes (RB Bytes Block) (Option Bytes) :=
  (partialInv (kref C) ref).elim (pure none) fun kid =>
    Option.map encD <$> (liftR (h2One T.W kid t x)).subst T.β.lower

variable (T : Setting C N)
noncomputable abbrev withParties (Y : Parties C N ℕ) := scheme T.W Y T.Good T.β
noncomputable abbrev spec := withParties T (attempts T.W)

theorem det_h2One (kid t x) : (h2One T.W kid t x).Det := by
  unfold h2One; split
  exacts [(det_lift _ (.ask _)).map _, .pure _]

theorem noSymbol_eval (O) (sk : (C.suite N).ServerKey × Bytes) (t x) : ∃ o o', Gives O ((spec T).evaluate sk t x) (0, o) ∧
    Gives O ((liftR (h2One T.W sk.1.kid t x)).subst T.β.lower) o' ∧ (o.isSome → o'.isSome) ∧
    Gives O ((withParties T (noSymbol T.W)).evaluate sk t x) (0, if o.isSome then o'.map encD else none) := by
  obtain ⟨o, h⟩ := (det_lower T.β (T.det_wPrf sk.1.kid sk.1.coins.k t x)).eval_pure O
  obtain ⟨o', h'⟩ := (det_lower T.β (det_h2One T sk.1.kid t x)).eval_pure O
  refine ⟨o.map encD, o', ?_, h', fun e => ?_, ?_⟩
  · simp only [Gives, withParties, spec, scheme, Scheme.lower, Final.typed, attempts, liftR, subst_map, eval_map] at h ⊢
    erw [subst_map, subst_map, eval_map, h, PMF.pure_map, PMF.pure_map]; rfl
  · unfold wPrf at h; unfold h2One at h'
    rcases ht : partialInv T.W.tag t with _ | t' <;> rcases hx : partialInv T.W.input x with _ | x' <;>
      simp only [ht, hx] at h h'
    iterate 3
      have : o ∈ (PMF.pure none).support := by erw [show PMF.pure none = _ from h]; simp
      cases (PMF.mem_support_pure_iff ..).1 this
      cases e
    have : o' ∈ _ := h' ▸ (PMF.mem_support_pure_iff o' o').2 rfl
    simp only [liftR, subst_map, eval_map, PMF.support_map] at this
    obtain ⟨_, -, rfl⟩ := this; rfl
  · simp only [Gives, withParties, scheme, Scheme.lower, Final.typed, noSymbol, liftR, subst_map,
      subst_bind, eval_map, eval_bind] at h h' ⊢
    rw [h, PMF.pure_bind]
    cases o
    · exact (PMF.pure_map ..).trans (congrArg _ rfl) ▸ (by simp only [pure_def, subst_pure, eval_pure, PMF.pure_map]; rfl)
    · simp only [h', PMF.pure_map]; rfl

variable (hL : T.Lens) {tg : Bool} {ε : ℝ≥0∞}
  (he : ∀ t xs, Allowed P.nMain tg t xs → Pr (out (unif _) (once (spec T) t xs) []) (· = false) ≤ ε)
  {t x : Bytes} {xs xs' : List Bytes}
include hL he

theorem lessOne_ge (h : Allowed P.nMain tg t xs) (hn : xs.Nodup) :
    1 - ε ≤ (Omu.lessOne (spec T)).omuAdv (Omu.client (Omu.lessOne (spec T)) (Final.rom _ _) t t [xs] P.nMain) :=
  le_trans (by simpa using correct_ge (laws T hL) (xss := [xs]) (by simp) (by simpa using he _ _ h))
    (Omu.lessOne_broken (S := spec T) hn h.2.2.1 C.hmain)

theorem countOnce_ge (h : Allowed P.nMain tg t xs) (h' : Allowed P.nMain tg t xs')
    (hn : (xs ++ xs').Nodup) : 1 - 2 * ε ≤ (Omu.countOnce (spec T)).omuAdv
      (Omu.client (Omu.countOnce (spec T)) (Final.rom _ _) t t [xs, xs'] (P.nMain + 1)) :=
  le_trans (by
    simpa using correct_ge (laws T hL) (xss := [xs, xs']) (by simp) (List.forall_mem_cons.2 ⟨he _ _ h, List.forall_mem_singleton.2 (he _ _ h')⟩))
    (Omu.countOnce_broken (S := spec T) hn h.2.2.1 (h'.2.2.1 ▸ C.hmain))

theorem noTag_ge {t'} (h : Allowed P.nMain tg t xs) (hn : xs.Nodup) (ht : t' ≠ t) :
    1 - ε ≤ (Omu.noTag (spec T) t).omuAdv (Omu.client (Omu.noTag (spec T) t) (Final.rom _ _) t t' [xs] 1) :=
  le_trans (by simpa using correct_ge (laws T hL) (xss := [xs]) (by simp) (by simpa using he _ _ h))
    (Omu.noTag_broken (S := spec T) ht hn (h.2.2.1 ▸ C.hmain))

omit hL he in
theorem allowed_replicate (h : Allowed 1 tg t [x]) : Allowed P.nMain tg t (List.replicate P.nMain x) :=
  ⟨h.1, h.2.1, by simp, fun y hy => List.eq_of_mem_replicate hy ▸ h.2.2.2 x (by simp)⟩

theorem solver_ge (h : Allowed 1 tg t [x]) : 1 - ε ≤ (spec T).omuAdv (Omu.solver (spec T) (Final.rom _ _) t x) :=
  (defined_ge (laws T hL) (by simp [C.hmain.ne']) (he _ _ (allowed_replicate h))).trans_eq
    (Omu.solver_wins t x)

theorem usable_many (hx : xs ≠ []) (h : ∀ x ∈ xs, Allowed 1 tg t [x]) :
    1 - xs.length * ε ≤ (Final.rom _ _).run (hon (Prober.usable (spec T) t xs)) true :=
  usable_each_ge (laws T hL) hx C.hmain fun x m => he _ _ (allowed_replicate (h x m))

theorem defined_one (h : Allowed 1 tg t [x]) :
    1 - ε ≤ onKey (spec T) fun sk _ => (·.2.isSome) <$> (spec T).evaluate sk t x := by
  simpa [onKey_usable] using usable_many T hL he (xs := [x]) (by simp) (by simpa using h)

variable {Q' : Type} {R' : Q' → Type} {M' : Model Q' R'} (X : Simulator (rom Bytes (RB Bytes Block)) M' ℕ)

theorem fn_ge (h : Allowed 1 tg t [x]) : 1 - ε ≤ (spec T).poprfAdv X
    (predict (offline fun pk ref => (spec T).fn pk ref t x) (0, t, x)) + 1 / 2 ^ num(digestBits) :=
  (defined_one T hL he h).trans (fn_wins _ X (fun O => (laws T hL O).consistent)
    (fun O pk ref =>
      let ⟨o, h⟩ := (Setting.keyLaws T.plain_attempts (T.ok_ext O)).fn pk ref t x
      ⟨o, (T.eval_subst_lower ..).trans h⟩) (out_le _ _ _))

theorem oneTag_ge {t'} (h : Allowed P.nMain tg t (x :: xs)) (ht : t ≠ t') :
    1 - ε ≤ (oneTag (spec T) t).poprfAdv X (predict
      (viaTag t (clientStart (spec T) t (x :: xs)) (clientFin (spec T))) (0, t', x)) + 1 / 2 ^ num(digestBits) :=
  (works_ge (laws T hL) (he _ _ h)).trans (oneTag_broken _ X ht xs (out_le _ _ _))

theorem noTicket_ge (h : Allowed P.nMain tg t (x :: xs)) :
    1 - ε ≤ Scheme.poprfAdv { spec T with nOut := 0 } X (predict
      (viaTag t (clientStart (spec T) t (x :: xs)) (clientFin (spec T))) (0, t, x)) + 1 / 2 ^ num(digestBits) :=
  (works_ge (laws T hL) (he _ _ h)).trans (noTicket_broken _ X xs (out_le _ _ _))

theorem noSymbol_ge (h : Allowed 1 tg t [x]) : 1 - ε ≤ (withParties T (noSymbol T.W)).poprfAdv X
    (predict (offline (askOne T t x)) (0, t, x)) + 1 / 2 ^ num(digestBits) := by
  refine (defined_one T hL he h).trans (le_trans (le_of_eq ?_) (offline_wins _ X ?_ (out_le T.W T.Good T.β)))
  · unfold onKey
    refine congrArg (fun p : PMF Bool => p true) (ro_eq_of_eval _ fun O _ => ?_)
    simp only [eval_bind]
    refine congrArg _ (funext fun ⟨_, k⟩ => ?_)
    rcases k with _ | k
    · rfl
    obtain ⟨o, o', h1, -, h2, h3⟩ := noSymbol_eval T O k.1 t x
    simp only [Option.elim, eval_map]
    erw [h1, h3]
    cases o <;> simp_all [PMF.pure_map]
  · intro O (sk : (C.suite N).ServerKey × Bytes) pk _ l y hy o ho
    obtain ⟨a, o', -, h1, -, h3⟩ := noSymbol_eval T O sk t x
    have inj : Injective (kref C) := fun a b e => encD_injective (List.cons.inj e).2
    rw [askOne, show partialInv (kref C) ((withParties T (noSymbol T.W)).ref sk) = some sk.1.kid from
      partialInv_left inj _] at ho
    erw [Option.elim_some, eval_map, h1, PMF.pure_map, PMF.mem_support_pure_iff] at ho
    rw [h3, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
    split_ifs at hy
    exacts [ho.trans hy.2.symm, nomatch hy.2]

omit hL he in
theorem usable_noProof :
    Prober.usable (withParties T (noProof T.W)) t xs = Prober.usable (spec T) t xs :=
  congrArg₂ (fun (a : Comp Bytes (RB Bytes Block) (Option (((C.suite N).ServerKey × Bytes) × Bytes))) b => a >>= b)
    rfl (funext fun o => by cases o <;> rfl)

theorem noProof_ge (A : Probe P) (hs : ((P.slotPos (slot₀ C)).2 : ℕ) = 0) (hn : xs.Nodup)
    (hl : P.n * P.N * (2 * A.M) * P.nMain + 1 ≤ xs.length) (h : ∀ x ∈ xs, Allowed 1 tg t [x]) :
    let S := withParties T (noProof T.W)
    1 - xs.length * ε ≤
      S.omuAdv (Prober.prober S (Final.rom _ _) t (probeReqs A) (forge T.W A T.β t) xs) := by
  have a := usable_many T hL he (List.ne_nil_of_length_pos (by omega)) h
  rw [← usable_noProof] at a
  exact a.trans (noProof_broken (wcl := T.wcl) (wpk := T.E.w) A T.β T.Good T.pk_inj T.fits.p hs t hn hl)

omit hL he in
theorem bits_le {a δ : ℝ≥0∞} (h : 1 - ε ≤ a + 1 / 2 ^ num(digestBits)) (hε : ε + 1 / 2 ^ num(digestBits) ≤ δ) : 1 - δ ≤ a := by
  rw [tsub_le_iff_right] at h ⊢
  exact h.trans ((add_assoc ..).trans_le (add_le_add le_rfl ((add_comm ..).trans_le hε)))

omit hL he in
/-- `n` inputs of three bytes. -/
def manyInputs (n : ℕ) : List Bytes :=
  (List.range n).map fun i => [BitVec.ofNat 8 (i / 65536), BitVec.ofNat 8 (i / 256), BitVec.ofNat 8 i]

omit hL he in
theorem manyInputs_nodup {n} (h : n ≤ 2 ^ 24) : (manyInputs n).Nodup := by
  refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
  simp only [List.mem_range, List.cons.injEq, BitVec.toNat_eq, BitVec.toNat_ofNat, and_true] at hi hj e
  omega

omit hL he in
/-- Up to 2^24 distinct short inputs exist, as `noProof_ge` needs them. -/
theorem exists_inputs {n} (h : n ≤ 2 ^ 24) :
    ∃ xs : List Bytes, xs.Nodup ∧ xs.length = n ∧ ∀ x ∈ xs, x.length < 65535 :=
  ⟨manyInputs n, manyInputs_nodup h, by simp [manyInputs], by simp [manyInputs]⟩

end Sylvanite.Witness.Live
