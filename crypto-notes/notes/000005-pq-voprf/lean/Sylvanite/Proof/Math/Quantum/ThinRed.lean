import Sylvanite.Proof.Math.Quantum.ThinMain
import Sylvanite.Proof.Math.Quantum.OneFine
import Sylvanite.Proof.Math.Cost.Pub
import Sylvanite.Proof.Math.Cost.LowerPlain
/-! One-more unforgeability of the typed game from reductions of the form `Final.Thin`. -/
open ENNReal Matrix
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Cost
open Sylvanite.Comp hiding pure

theorem ends_run {Q σ α : Type} {R : Q → Type} {p : α → Prop} {c : Comp Q R α} (h : c.Ends p)
    {g : ∀ q, σ → PMF (R q × σ)} {s o} (ho : o ∈ (c.run g s).support) : p o.1 := by
  induction h generalizing s with
  | pure a ha => cases (PMF.mem_support_pure_iff _ _).1 ho; exact ha
  | query q k _ ih => obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho; exact ih _ hx
  | sample p k _ ih => obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho; exact ih _ hx

namespace Cost
variable {S : Suite} {Y : Parts S} {c : List Word → Comp Bytes (RB Bytes Block) Bool}

theorem tries_bind {X RX} (k : Upper X RX Bool) (n) : tries Y c k n =
    tries Y c (pure true) n >>= fun b => if b then k else pure false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tries, bind_assoc']
    congr 1; funext _; congr 1; funext ws; congr 1; funext b
    cases b
    · exact ih
    · simp only [if_true, bind_assoc']; rfl

theorem out_onBoth {α} (D : SymStr S α) (G t) :
    outU (onBoth D) G t = Sylvanite.out (unif _) (D.subst (fixCalls G)) t.pub := by
  induction D generalizing t with
  | pure a => simp [onBoth, Upper.out, Sylvanite.out, PMF.pure_map]
  | sample p k ih =>
    simp only [onBoth, op, Upper.out, Sylvanite.out] at ih ⊢
    simp only [subst, run_sample, PMF.map_bind, ih]
  | query x k ih =>
    simp only [onBoth, op, Upper.out, Sylvanite.out] at ih ⊢
    rcases x with b | q
    · simp only [subst_query, fixCalls, run_bind, run_ask, semG, sem, PMF.map_bind, PMF.bind_map,
        Function.comp_def, ih]
    · simp only [subst_query, fixCalls, run_bind, run_ask, semG, PMF.pure_bind, ih]
      simp

theorem public_onBoth {α} (D : SymStr S α) : Public (onBoth D) :=
  Cost.subst (by rintro (_ | _) <;> exact Cost.ask _) (Cost.zero D)

theorem hardSum_congr {P : Params} {p p' : Play P}
    (h : ∀ k A mat H, (p k A mat).eval H = (p' k A mat).eval H) : hardSum P p = hardSum P p' := by
  have e₁ : redB p = redB p' := by funext i A b; simp only [redB, Play.key, h]
  have e₂ : redUV p = redUV p' := by funext i A b; simp only [redUV, Play.key, h]
  simp only [hardSum, e₁, e₂, prfAdv, redPrf, eval_bind, h]

theorem cost_tries {X RX} {w : TOp ⊕ X → ℕ} {a c₀ : ℕ} (hc : ∀ ws, (c ws).QBound c₀)
    (h₀ : w (.inl .mark) = 0) (h₁ : w (.inl .undo) = 0) (h₂ : w (.inl .word) = 0)
    (h₃ : ∀ b, w (.inl (.hash b)) = a) (h₄ : ∀ b, w (.inl (.priv b)) = a) (n) :
    (tries Y c (pure true : Upper X RX Bool) n).Cost w (n * (a * c₀)) := by
  have d : ∀ m, (draw m : Upper X RX _).Cost w 0 := fun m => by
    induction m with
    | zero => exact .pure _ _
    | succ m ih => exact ((Cost.ask _).mono h₂.le).bind (m := 0) fun _ => ih.map _
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    refine ((Cost.ask _).mono h₀.le).bind' (fun _ => (d num(digestWords)).bind fun ws => Cost.bind (m := n * (a * c₀))
      (Cost.subst (fun b => ?_) ((hc ws).smul a)) fun b => ?_) (by rw [Nat.succ_mul]; omega)
    · split
      exacts [(Cost.ask _).mono (by simp [h₃]), (Cost.ask _).mono (by simp [h₄])]
    · split
      exacts [(((Cost.ask _).mono h₁.le).bind (m := 0) fun _ => .pure _ _).mono (Nat.zero_le _), ih]

end Cost

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {U : Thin C N} {M : Reg Bytes}
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)

variable (U) in
/-- What the proof needs of the program that publishes the key. -/
structure Thin.Pub (n : ℕ) : Prop where
  same : ∀ A mat G H, (U.pub A mat).run (semF G) H = (publishAll U.β U.Y A mat).run (semF G) H
  shown : ∀ A mat, Public (U.pub A mat)
  quiet : ∀ A mat, (U.pub A mat).Cost (Sum.elim (fun _ => 0) fun _ => 1) 0
  size : ∀ A mat, (U.pub A mat).Cost wEntry n

theorem Thin.start_quiet {n c₀} (hp : U.Pub n) (hc : ∀ ws, (U.attempt ws).QBound c₀) (A mat) :
    (U.start A mat).Cost (Sum.elim (fun _ => 0) fun _ => 1) 0 :=
  (cost_tries (a := 0) hc rfl rfl rfl (fun _ => rfl) (fun _ => rfl) _).bind' (m := 0) (fun b => by
    split
    exacts [hp.quiet .., .pure _ _]) (by simp)

theorem Thin.start_size {n c₀} (hp : U.Pub n) (hc : ∀ ws, (U.attempt ws).QBound c₀) (A mat) :
    (U.start A mat).Cost wEntry (P.keyTries * c₀ + n) :=
  (cost_tries (a := 1) hc rfl rfl rfl (fun _ => rfl) (fun _ => rfl) _).bind' (m := n) (fun b => by
    split
    exacts [hp.size .., .pure _ _]) (by simp)

variable (U) in
/-- For the keys that are published, `U.read` gives `B` the value of reading in full. -/
def Thin.Reads (B : U.Forger M) : Prop := ∃ ok : (C.suite N).Pub → Prop,
  (∀ A mat, (U.pub A mat).Ends fun o => ∀ k, o = some k → ok k) ∧ ∀ k, ok k → ∀ O G,
    (carve U.β U.E).val ((carve U.β U.E).dom_dom M) O G (U.body B k) =
      (carve U.β U.E).val ((carve U.β U.E).dom_dom M) O G (playS U.β U.E k (B k.pk k.π))

theorem Thin.eval_play {n c₀ T} (hp : U.Pub n) (hc : ∀ ws, (U.attempt ws).QBound c₀)
    {B : U.Forger M} (hT : ∀ k, (U.body B k).Cost wQuery T)
    (hT' : ∀ k, (playS U.β U.E k (B k.pk k.π)).Cost wQuery T) (hr : U.Reads B) (k₁ A mat H) :
    (U.play κ₁ κ₂ T B k₁ A mat).eval H = (playQ U.Y U.attempt (fun A mat =>
      thenPlay (publishAll U.β U.Y A mat) (bodyS ((carve U.β U.E).dom_dom M) B)) k₁ A mat).eval H := by
  set G : (C.suite N).SymQ → (C.suite N).P.F := fun q => H (q.2 + q.1 ⬝ᵥ k₁)
  have ev : ∀ c : (C.suite N).Sym Bool, (c.subst fun q => ask (R := fun _ => P.F)
      (q.2 + q.1 ⬝ᵥ k₁)).eval H = c.eval G := fun c => eval_subst_of G H _ (fun _ => rfl) _
  refine Eq.trans ?_ (ev _).symm
  rw [Upper.ideal_eval, tries_bind, Upper.out_bind_congr G _ (k' := fun b : Bool => if b then
    thenPlay (U.pub A mat) (bodyS ((carve U.β U.E).dom_dom M) B) else pure false)]
  rotate_left
  · intro b; split; exacts [plain_thenPlay (plain_publishAll ..) _, .pure _ _]
  · intro b; split; exacts [plain_thenPlay (hp.shown A mat).plain _, .pure _ _]
  · intro b F; split
    · simp only [thenPlay, outF_bind, hp.same]
    · rfl
  have e : (tries U.Y U.attempt (pure true) P.keyTries >>= fun b => if b then
      thenPlay (U.pub A mat) (bodyS ((carve U.β U.E).dom_dom M) B) else pure false) =
      thenPlay (U.start A mat) (bodyS ((carve U.β U.E).dom_dom M) B) := by
    simp only [thenPlay, Thin.start, bind_assoc']
    congr 1; funext b; cases b <;> rfl
  erw [e]
  rw [thenPlay, Upper.out_bind, run_plain_eq (h' := semG fun _ => 0)
    (by rintro (_ | _) _ h; exacts [rfl, by cases h]) (Thin.start_quiet hp hc A mat)]
  simp only [Thin.play, eval_bind, eval_coin]
  obtain ⟨ok, h₁, h₂⟩ := hr
  have en : (U.start A mat).Ends fun o => ∀ k, o = some k → ok k := Ends.bind' _ fun b => by
    split; exacts [h₁ A mat, .pure _ nofun]
  refine bind_congr_support _ ?_
  rintro ⟨_ | k, t⟩ ho
  · simp [Upper.out, PMF.pure_map]
  · exact (ev _).trans ((Carve.algo_congr _ _ _ _ (hT k) (hT' k) G
      (fun O => h₂ k (ends_run en ho k rfl) O G) _).trans
      ((Carve.eval_algo _ _ _ _ (hT' k) _ G).trans (out_onBoth ..).symm))

theorem public_thenPlay (A mat) (D) : Public (thenPlay (publishAll U.β U.Y A mat) D) := by
  refine Public.bind ((public_draws _).bind fun ws => (public_lower U.β _).bind fun o => ?_) ?_
  · rcases o with _ | ⟨pk, π, E⟩
    · exact .pure _ _
    · exact (public_forM _ (public_setQ U.β)).bind fun _ => (public_lower U.β _).bind fun _ =>
        .pure _ _
  · rintro (_ | k); exacts [.pure _ _, public_onBoth _]

variable {X : (C.suite N).QExtractor} {Xs : (C.suite N).pk.Sim} {Zl : PMF Xs.Z}
  {res : P.MatA → PMF (C.suite N).H.RA} {δp : ℕ → ℝ≥0∞} {dl cm : ℕ → ℕ → ℝ≥0∞} {cp' cv' : ℕ}
  {r cR : ℚ} {K cv iH rv ra n c₀ qH qE qV T L : ℕ} {a : ℝ≥0∞}

theorem TypedForger.apartFrom_hot {w e H} (hw : ∀ q, w q ≤ 4) {B : U.Forger M} (h : B.Hot w e H) (L) :
    (B.apartFrom U.β L).Hot w e H := fun pk π => by
  refine (Cost.sim ?_ (h pk π) _).map _
  rintro ((o | q | q) | g) L
  · refine Cost.liftL (((((Final.apart U.β).step_cost (.inl o) L).smul 4).mono_weight ?_).mono ?_)
    · rintro ((_ | _) | q); exacts [le_rfl, le_rfl, heatT_le hw q]
    · cases o <;> exact le_rfl
  · refine Cost.liftL ((((Final.apart U.β).step_cost (M := M) (.inr q) L).smul 4).mono_weight ?_)
    rintro ((_ | _) | q); exacts [le_rfl, le_rfl, heatT_le hw q]
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _

/-- **One-more unforgeability in the QROM from reductions on two lists.** -/
theorem Thin.omu_le (h : QOmuHyp X Xs Zl res cp' cv' dl cm deltaPk (execLoss cR)
      (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords))
      (G9.bound (C.suite N) (Consts.wideMax P) (64 * Consts.wideMax P)))
    {w cc df} (hX : X.Fine w cc df cm) (hw : ∀ q, w q ≤ 4)
    (hS : (C.suite N).H.Spread (Consts.wideMax P) (64 * Consts.wideMax P)) (hl : G9.Folds (C.suite N))
    (hη : (C.suite N).η = Consts.cbdElt P) (hDk : (C.suite N).Dk = wideLaw P)
    (hP : PubHyp U.Y Xs Zl res δp) (hF : Fits U.β U.Y) {Dcl Dpk}
    (hZ : (C.seeding N).Faithful Dcl Dpk Suites.epsCoins)
    (hn : (C.suite N).OmuNums r (cR * (1 + 1 / 2 ^ 20)) K cv) (hcR : 0 ≤ cR)
    (hcp : 256 * (cp' + 1) ≤ 2 ^ 41) (hδp : δp (2 ^ 41) ≤ 2 ^ num(digestBits - 234) * (2 ^ num(digestBits))⁻¹)
    (hh : hardErr P ≤ 1 / 2 ^ 244) (ha : (C.suite N).KeyRate (2 ^ 41) a)
    (har : 1 ≤ ENNReal.ofReal r * a) {sd a₀} (hc : CodeLaw U.β U.attempt sd a₀ c₀) (hc₀ : c₀ ≤ 2 ^ 33)
    (hp : U.Pub n) (hs : Single U.β U.E) (hE : U.E.Implements X) (z : Sizes U.β U.E iH rv ra)
    {sz iH' rv' ra'} (z' : SizesR U.E U.read sz iH' rv' ra')
    {B : U.Forger M} (hr : U.Reads B)
    (hB : B.Bounded qH qE qV) (hL : qH ≤ L) {e s : ℕ} (hH : B.Hot w e (4 * s))
    (he : cc ≤ e) (hs' : qE ≤ s) (hT : qH + 1 + qE + 2 ^ 9 * qE + 2 * qV + 2 ≤ T) :
    (C.suite N).omuAdv (B.apart U.β).typed.den ≤
      (rt (K * hardSum P (U.play κ₁ κ₂ L B)
        + K * ((C.suite N).guessFactor * s ^ 2 + 1) / 2 ^ num(level) + T ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24)
        + T / 2 ^ num(digestBits - 18) + 1 / 2 ^ 200 + df (4 * s) (qH + 1) qE ^ 2) + cm (qH + 1) qE) ^ 2 := by
  have hk : (C.suite N).P.keyTries = 256 := hn.1
  have h₀ : (C.suite N).P.keyTries * c₀ ≤ 2 ^ 41 := by rw [hk]; omega
  have bd := fun t => QOmuAdv.extract_bounded h.extracts
    (TypedForger.typed_bounded (TypedForger.apartFrom_bounded U.β hB t))
  have bA := TypedForger.typed_bounded (TypedForger.apart_bounded U.β hB)
  have won := won_le_real (c := U.attempt) (fun DL => After.zkStep (T₀ := 2 ^ 41) (WAdv.play_bounded
    (QOmuAdv.extract_bounded h.extracts bA)) h.key.zk Zl res DL) h.key.mono h.key.hides h.key.expands
    hP (execLoss_le cR) (rateTyped h.key.pkCosts (by rw [hk]; exact hcp) ha) keyOnly_fails
    (fun A mat => public_thenPlay A mat (bodyS ((carve U.β U.E).dom_dom M) B))
    (fun p hp' A mat G => lowerRealQ _ B hs hE hP.shape hp' A mat G)
    (rateReal hc hF hZ (lowerPlain hF) h₀ ha) (PMF.pure (C.suite N).noLogs)
  have real := real_leQ (c := U.attempt) hη hDk (ideal_leQ (fun t => WAdv.play_bounded (bd t))
    (fun t => G9.ideal_le hS hl (bd t) (a := s) fun k => (QOmuAdv.extract_last h.extracts
      (TypedForger.typed_hot (TypedForger.apartFrom_hot hw hH t)) k).mono (by omega)) hP
    (fun L hL => lowerIdealQ ((carve U.β U.E).dom_dom M) B hs hE hP.shape hF hL)
    (rateIdeal hc.bound h₀))
  erw [← hardSum_congr (Thin.eval_play κ₁ κ₂ hp hc.bound (fun k => (queries_playR hB z' k).mono hL)
    (fun k => (queries_playS z hB k).mono hL) hr)] at real
  refine le_sq_of_rt_le ((rt_omuAdv_fine (X := Xs) (Z := Zl) (r := res) h.noWrap h.extracts hX bA
    (TypedForger.typed_hot (TypedForger.apart_hot U.β hw hH)) he
    (PMF.pure (C.suite N).noLogs)).trans (add_le_add (rt_mono (add_le_add ?_ le_rfl)) le_rfl))
  refine ((le_mul_of_one_le_left' har).trans_eq (mul_assoc ..)).trans
    ((mul_le_mul' le_rfl (won.trans (add_le_add le_rfl (mul_le_mul' le_rfl
      (add_le_add real le_rfl))))).trans (mid_closed hn hcR Nizk.KeyCfg.card_digest Nizk.KeyCfg.card_digest
      hs' hT hδp (hh.trans (le_of_eq ?_)) ?_))
  · rw [one_div]; exact inv_two_pow 244 num(digestBits - 244) rfl
  · rw [hk, Suites.epsCoins, inv_two_pow 256 num(digestBits - 256) rfl, ← mul_assoc, ← mul_assoc]
    gcongr; norm_num

theorem Thin.uses {sd a₀ m} (hc : CodeLaw U.β U.attempt sd a₀ c₀) (hp : U.Pub n)
    {sz} (z : SizesR U.E U.read sz iH rv ra) (hm : ∀ q, sz q ≤ m) (h2 : 2 ≤ m)
    {B : U.Forger M} (hB : B.Bounded qH qE qV) :
    U.Uses B (P.keyTries * c₀ + n) qH
      (m * qH + (3 * iH + (rv + ra) + 1) * qE + 3 * iH * (qV + qE * P.nMain + 1)) qE
      ((C.suite N).symQueries qE qV) where
  start := Thin.start_size hp hc.bound
  quiet := Thin.start_quiet hp hc.bound
  queries k := (queries_playR hB z k).mono_weight fun x => by
    rcases x with (((_ | _) | _) | _) | _ <;> exact le_rfl
  ops k := by
    have h := hB k.pk k.π
    refine (cost_playS (a := 1) (b := 1) (s := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) z k
      (Cost.mono_weight (fun x => ?_) (Cost.add (Cost.add (Cost.smul m h.1)
        (Cost.smul (3 * iH + (rv + ra) + 1) h.2.1)) (Cost.smul (3 * iH) h.2.2))) h.2.1).mono
      (le_of_eq ?_)
    · rcases x with ((_ | _) | _ | q) | q | _ | _
      · exact Nat.zero_le _
      · show 1 ≤ m * 1 + _ + _; omega
      · show 1 * 2 ≤ m * 1 + _ + _; omega
      · have := hm q; show 1 * sz q ≤ m * 1 + _ + _; omega
      · have := hm (.inl q); show 1 * sz (.inl q) ≤ m * 1 + _ + _; omega
      · show 1 * _ + 1 + 0 * _ ≤ m * 0 + _ * 1 + _ * 0; omega
      · show 3 * (1 * iH) + 0 ≤ m * 0 + _ * 0 + _ * 1; omega
    · show _ + (3 * (1 * iH) + 0) * (qE * P.nMain + 1) = _; ring
  meas k := (cost_playS (a := 0) (b := 1) (s := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) z k
    (Cost.mono_weight (fun x => by
      rcases x with ((_ | _) | _ | _) | _ | _ | _ <;> simp only [wCall, Sum.elim, OQ.wE] <;> omega) (hB k.pk k.π).2.1)
    (hB k.pk k.π).2.1).mono (by simp)
  syms k := by
    have h := (hB k.pk k.π).2
    refine (cost_playS (a := 0) (b := 0) (s := 1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) z k
      (Cost.mono_weight (fun x => ?_) (Cost.add (Cost.smul (P.nMain + P.nChk) h.1) h.2)) h.1).mono
      (le_of_eq ?_)
    · rcases x with ((_ | _) | _ | _) | _ | _ | _ <;> simp only [wCall, Sum.elim, OQ.wE, OQ.wV] <;>
        first | exact Nat.le_refl _ | (simp; done) | (simp; exact Nat.le_refl _)
    · show _ + (3 * (0 * iH) + 1) * (qE * P.nMain + 1) =
        qE * (P.nMain + P.nChk) + qV + (qE * P.nMain + 1)
      ring

end Final
end Sylvanite
