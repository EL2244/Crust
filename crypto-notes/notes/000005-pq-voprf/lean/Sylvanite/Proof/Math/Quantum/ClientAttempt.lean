import Sylvanite.Proof.Math.Quantum.ClientMid
import Sylvanite.Proof.Math.Quantum.ZkDefs
import Sylvanite.Proof.Math.Protocol.Client.Session
import Sylvanite.Proof.Math.Protocol.Dummy
/-! Against quantum continuations, Blind under a key with a witness is close to the all-dummy Blind. -/
open Matrix ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy

namespace Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α β γ : Type} {ε δ : ℝ≥0∞} {M : Reg Q} {rel : Q → Prop} {TL TK : ℕ}

theorem cval_coin (p : PMF γ) (k : γ → Game R M α) (g L ψ) :
    cval (coin p >>= k) g L ψ = Ex p fun b => cval (k b) g L ψ := rfl

theorem QLe.coin_bad (p : PMF γ) {k k' : γ → Game R M α} {bad : γ → Prop}
    (hb : Pr p bad ≤ ε) (h : ∀ b ∈ p.support, ¬ bad b → QLe rel δ TL TK (k b) (k' b)) :
    QLe rel (δ + ε) TL TK (coin p >>= k) (coin p >>= k') := fun γ D hD g hg L ψ hs => by
  classical
  simp only [bind_assoc', cval_coin]
  have : Ex p (fun x => cval (k x >>= D) g L ψ) ≤ Ex p (fun x => cval (k' x >>= D) g L ψ +
      (if bad x then 1 else 0) * nsq ψ) + δ * nsq ψ := ex_le_add _ fun x hx => by
    split_ifs with hx'
    · exact (cval_le _ hg ..).trans (by rw [one_mul]; exact le_add_right le_add_self)
    · simpa using h x hx hx' γ D hD g hg L ψ hs
  refine this.trans ?_
  rw [ex_add, ex_mul_const, ← pr_eq_ex, add_mul, add_assoc, add_comm (δ * _)]
  gcongr

theorem QCC.coin_bad (p : PMF γ) {k k' : γ → Game R M α} {bad : γ → Prop}
    (hb : Pr p bad ≤ ε) (h : ∀ b ∈ p.support, ¬ bad b → QCC rel δ TL TK (k b) (k' b)) :
    QCC rel (δ + ε) TL TK (coin p >>= k) (coin p >>= k') :=
  ⟨.coin_bad p hb fun b a c => (h b a c).1, .coin_bad p hb fun b a c => (h b a c).2⟩

theorem QCC.coin_supp (p : PMF γ) {k k' : γ → Game R M α}
    (h : ∀ b ∈ p.support, QCC rel δ TL TK (k b) (k' b)) :
    QCC rel δ TL TK (coin p >>= k) (coin p >>= k') :=
  (QCC.coin_bad (bad := fun _ => False) (ε := 0) p (by simp [Pr_false]) fun b a _ => h b a).mono
    (by simp)

theorem ex_le_scaled {p p' : PMF γ} (h : Close ε p p') {f : γ → ℝ≥0∞} {N : ℝ≥0∞} (hN : N ≠ ∞)
    (hf : ∀ a, f a ≤ N) : Ex p f ≤ Ex p' f + ε * N := by
  by_cases h0 : N = 0
  · exact (ex_le_of_le _ fun a _ => (hf a).trans h0.le).trans zero_le
  have e : ∀ p : PMF γ, Ex p f = Ex p (fun a => f a / N) * N := fun p => by
    rw [← ex_mul_const]; simp only [ENNReal.div_mul_cancel h0 hN]
  rw [e, e p', ← add_mul]
  gcongr
  exact h.ex_le _ fun a => ENNReal.div_le_of_le_mul (by simpa using hf a)

theorem nsq_ne_top' {B : Type} [Fintype B] (ψ : Vec B) : nsq ψ ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun _ _ => by simp

theorem QCC.coin_close {p p' : PMF γ} (h : Close ε p p') (k : γ → Game R M α) :
    QCC rel ε TL TK (coin p >>= k) (coin p' >>= k) := by
  constructor <;> intro _ D _ g hg L ψ _ <;> simp only [bind_assoc', cval_coin]
  exacts [ex_le_scaled h (nsq_ne_top' ψ) fun _ => cval_le _ hg ..,
    ex_le_scaled h.symm (nsq_ne_top' ψ) fun _ => cval_le _ hg ..]

theorem QCC.symm {a b : Game R M α} (e : QCC rel ε TL TK a b) : QCC rel ε TL TK b a := ⟨e.2, e.1⟩

theorem QCC.budget {a b : Game R M α} {TL' TK'} (e : QCC rel ε TL TK a b) (h : TL' ≤ TL)
    (h' : TK' ≤ TK) : QCC rel ε TL' TK' a b :=
  ⟨fun γ K hK g hg L ψ hs => e.1 γ K (fun a => (hK a).mono h') g hg L ψ (hs.mono h),
    fun γ K hK g hg L ψ hs => e.2 γ K (fun a => (hK a).mono h') g hg L ψ (hs.mono h)⟩

theorem QCC.map {a b : Game R M α} (e : QCC rel ε TL TK a b) (f : α → β) :
    QCC rel ε TL TK (f <$> a) (f <$> b) :=
  QCC.left (m := 0) (by simpa using e) fun _ => .pure _ _

theorem QCC.of_eq {a b : Game R M α} (e : a = b) : QCC rel ε TL TK a b := e ▸ (WE.refl a).qcc

theorem QCC.wl {a b c : Game R M α} (e : WE a b) (e' : QCC rel ε TL TK b c) : QCC rel ε TL TK a c :=
  ((e.qcc (ε := 0)).trans e').mono (by rw [zero_add])
theorem QCC.wr {a b c : Game R M α} (e' : QCC rel ε TL TK a b) (e : WE b c) : QCC rel ε TL TK a c :=
  (QCC.wl e.symm e'.symm).symm
theorem WE.of_eq {a b : Game R M α} (e : a = b) : WE a b := e ▸ WE.refl a

theorem hon_pure (a : α) : hon (M := M) (R := R) (.pure a) = .pure a := rfl
theorem hon_map (f : α → β) (c : Comp Q R α) : hon (M := M) (f <$> c) = f <$> hon c := by
  simp only [hon, inGame, reads, subst_map]
theorem hon_cost {c : Comp Q R α} {n} (h : c.QBound n) : (hon (M := M) c).Cost (wq rel) n :=
  cost_hon_le rel h

theorem _root_.Sylvanite.ProofSys.Sim.QZK.qcc {St Ctx Wit} {P : ProofSys St Ctx Wit} {X : P.Sim}
    {code Hon cp} {δ : ℕ → ℝ≥0∞} (h : X.QZK code Hon cp δ) {st ctx w} (m) (hw : Hon st ctx w)
    (M : Reg P.Q) (T : ℕ) :
    QCC (M := M) all (δ T) T T (hon (P.prove st ctx w m)) (inGame (X.play code st ctx w m)) :=
  ⟨fun γ K hK g hg L ψ hs => (h.close st ctx w m hw M T L ψ hs γ K hK g hg).1,
    fun γ K hK g hg L ψ hs => (h.close st ctx w m hw M T L ψ hs γ K hK g hg).2⟩

end Quantum

namespace Suite
open Quantum
variable {S : Suite} {X : S.cl.Sim} {code : X.Code} {cp cv : ℕ} {δ : ℕ → ℝ≥0∞}
  {Good : S.P.PkWit → Prop} {ε₁ ε₂ : ℝ≥0∞} {M : Reg S.cl.Q} {T : ℕ}
  (ck : S.ClientKey) (tag : S.H.Tag) (h : Fin S.P.e → S.P.F)

open Classical in
/-- An attempt for the slot points `xs` that keeps `z` of its secrets. -/
noncomputable def attemptZ (xs : S.P.Slot → Option S.P.F) (z : S.Enc → S.P.Slot → S.P.F) :
    Comp S.cl.Q S.cl.R (Option (S.Request × (S.P.Slot → S.P.F))) :=
  coin (S.encCoins h xs) >>= fun
  | none => .pure none
  | some c => S.cl.prove ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask >>= fun o =>
    .pure (o.bind fun π => if c.wit.Short ck.K h (c.ct ck.K) then some (⟨c.ct ck.K, π⟩, z c) else none)

variable (code) in
/-- A simulated proof for a view drawn from `p`. -/
noncomputable def attemptV (p : PMF (Option (S.View X))) :
    Game S.cl.R M (Option (S.Request × (S.P.Slot → S.P.F))) :=
  coin p >>= fun
  | none => .pure none
  | some v => Option.map (fun π => (⟨v.1, π⟩, v.2.2.2)) <$>
    inGame (code ⟨ck.kid, tag, h, v.1⟩ ck.K v.2.1 v.2.2.1)

variable {h}
theorem attemptZ_qcc (hZ : X.QZK code (fun _ _ _ => True) cp δ) (hS : S.ShortWhp ε₂)
    (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) (xs z) :
    QCC (M := M) all (δ T + ε₂) T T (hon (attemptZ ck tag h xs z))
      (attemptV code ck tag h (S.view X ck tag h xs z)) := by
  classical
  rw [attemptZ, hon_bind, hon_coin, attemptV, view]
  refine QCC.wr ?_ (WE.coin_bind' _ _ _).symm
  refine QCC.coin_bad _ (hS ck.K h xs hh) fun oc _ hoc => ?_
  cases oc with
  | none => exact WE.qcc (.symm (.coin_pure _ _))
  | some c =>
    have hs : c.wit.Short ck.K h (c.ct ck.K) := by by_contra hn; exact hoc ⟨c, rfl, hn⟩
    have := (hZ.qcc (st := ⟨ck.kid, tag, h, c.ct ck.K⟩) (ctx := ck.K) (w := c.wit) c.mask trivial M T).map
      (Option.map fun π => ((⟨c.ct ck.K, π⟩ : S.Request), z c))
    refine QCC.wl (.of_eq ?_) (this.wr ?_)
    · simp only [hon_bind, hon_pure, map_def, hs, if_true]
      congr 1; funext o; cases o <;> rfl
    · refine WE.trans ?_ (WE.coin_bind' _ _ _).symm
      simp only [ProofSys.Sim.play, inGame, subst_bind, subst_coin, map_def, bind_assoc']
      refine .bind (.refl _) fun ρ => WE.symm ?_
      exact WE.trans (WE.coin_pure _ _) (.refl _)

theorem dummy_eq : S.dummyAttempt ck tag h = attemptZ ck tag h (fun _ => none) fun c => S.P.slots c.w := by
  unfold dummyAttempt attemptZ
  congr 1; funext o
  cases o with
  | none => rfl
  | some c => dsimp only; congr 1; funext o; cases o
              · rfl
              · simp only [Option.bind]; split_ifs <;> rfl

variable {ck} (inputs : S.Inputs) {x : Fin S.P.nMain → S.P.F} {w : S.P.PkWit}
  (hZ : X.QZK code (fun _ _ _ => True) cp δ) (hV : S.ViewHides X Good ε₁) (hS : S.ShortWhp ε₂)
  (hw : w.Encrypts ck.K) (hg : Good w) (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2)
  (hx : ∀ i, x i ≠ 0 ∧ S.P.tagKey w.key h + x i ≠ 0)
include hZ hV hS hw hg hh hx

theorem attempt_qcc :
    QCC (M := M) all (2 * (δ T + ε₂) + ε₁) T T (hon (S.blindAttempt ck tag inputs h x))
      (hon (S.dummyAttempt ck tag h) >>= fun o => coin S.Dsel >>= fun sel => .pure
        (o.map fun r => (r.1, S.rebuild ck tag inputs (S.P.tagKey w.key h) x r.1.ct r.2 sel))) := by
  classical
  refine QCC.wr ?_ (WE.coin_comm _ _ _)
  unfold blindAttempt
  rw [hon_bind, hon_coin]
  refine QCC.coin_supp _ fun sel _ => ?_
  have hxs := slotX_ne hx sel
  let f : Option (S.Request × (S.P.Slot → S.P.F)) → Option (S.Request × S.ClientState) :=
    Option.map fun r => (r.1, S.rebuild ck tag inputs (S.P.tagKey w.key h) x r.1.ct r.2 sel)
  have h1 := attemptZ_qcc (M := M) (T := T) ck tag hZ hS hh (S.slotX x sel)
    fun c => S.P.slots fun γ => c.w γ + w.K *ᵥ c.β γ
  have h2 : QCC (M := M) all ε₁ T T (attemptV code ck tag h _) (attemptV code ck tag h _) :=
    QCC.coin_close (hV ck tag h w _ hw hg hh hxs) _
  have h3 := attemptZ_qcc (M := M) (T := T) ck tag hZ hS hh (fun _ => none) fun c => S.P.slots c.w
  rw [← dummy_eq] at h3
  refine QCC.mono (QCC.trans (ε := 0) ?_ (((h1.trans h2).trans h3.symm).map f)) (le_of_eq (by ring))
  rw [attemptZ, hon_bind, hon_bind, hon_coin, map_def, bind_assoc']
  refine QCC.coin_supp _ fun oc hoc => .of_eq ?_
  cases oc with
  | none => rfl
  | some c =>
    have : S.blindOf (S.slotX x sel) (S.P.slots c.w) = S.blindFrom (S.P.tagKey w.key h)
        (S.slotX x sel) (S.P.slots fun γ => c.w γ + w.K *ᵥ c.β γ) := by
      rw [blindOf_eq hxs]; congr 1; funext j; exact (slots_view hoc w j).symm
    simp only [hon_bind, bind_assoc']
    congr 1; funext o
    cases o with
    | none => rfl
    | some π => simp only [Option.bind]; split_ifs <;> simp [f, rebuild, this, hon_pure]

/-- **One session.** -/
theorem retry_qcc (hC : S.cl.Costs cp cv) (n : ℕ) {TL TK : ℕ} (hT : TL + n * cp + TK ≤ T) :
    QCC (M := M) all (n * (2 * (δ T + ε₂) + ε₁)) TL TK
      (hon (retryN (S.blindAttempt ck tag inputs h x) n))
      (hon (retryN (S.dummyAttempt ck tag h) n) >>= fun o => coin S.Dsel >>= fun sel => .pure
        (o.1, o.2.map fun r =>
          (r.1, S.rebuild ck tag inputs (S.P.tagKey w.key h) x r.1.ct r.2 sel))) := by
  induction n generalizing TL with
  | zero => exact (WE.coin_drop _ _).symm.qcc
  | succ n ih =>
    rw [add_mul, one_mul] at hT
    have a := (attempt_qcc (M := M) (T := T) tag inputs hZ hV hS hw hg hh hx).budget
      (TL' := TL) (TK' := n * cp + TK) (by omega) (by omega)
    simp only [retryN, hon_bind, bind_assoc']
    refine QCC.mono ((a.left fun o => hon_cost ?_).trans (δ := n * (2 * (δ T + ε₂) + ε₁)) ?_)
      (le_of_eq (by push_cast; ring))
    · cases o
      · exact (retryN_qbound (blindAttempt_qbound hC ..) n).map _
      · exact .pure _ _
    simp only [bind_assoc']
    refine QCC.right (hon_cost (Dummy.qb_attempt hC ..)) fun o => ?_
    cases o with
    | some r => exact .of_eq rfl
    | none =>
      simp only [Option.map_none, pure_bind']
      refine QCC.wl (WE.coin_drop _ _) ?_
      refine QCC.wl (.of_eq ?_) (((ih (TL := TL + cp) (by omega)).map fun r => (r.1 + 1, r.2)).wr
        (.of_eq ?_))
      · exact hon_map ..
      · simp only [map_def, bind_assoc', hon_bind, hon_pure, pure_bind']

omit hw hg hh hx in
/-- The session bound from zero knowledge, privacy of one attempt and the norm test. -/
theorem qSession (hC : S.cl.Costs cp cv) : QSession Good (S.P.blindTries * cp) fun B =>
    S.P.blindTries * (2 * (δ (2 * B + S.P.blindTries * cp) + ε₂) + ε₁) where
  real _ _ _ _ _ := retryN_qbound (blindAttempt_qbound hC ..) _
  dummy _ _ _ := retryN_qbound (Dummy.qb_attempt hC ..) _
  close M B ck tag xs r h x e f := by
    have hk : S.keyOf Good ck.K = f.1.choose.key := dif_pos f.1
    have := retry_qcc (M := M) (T := 2 * B + S.P.blindTries * cp) tag xs hZ hV hS f.1.choose_spec.1
      f.1.choose_spec.2 (S.H.toH_short _ _ e) (hk ▸ f.2) hC S.P.blindTries (TL := B) (TK := B) (by omega)
    rw [← hk] at this
    rw [dummyBody, hon_bind]
    exact this

end Suite
end Sylvanite
