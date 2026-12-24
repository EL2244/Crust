import Sylvanite.Proof.Math.Quantum.ClientAttempt
import Sylvanite.Proof.Math.Quantum.ZkSys
import Sylvanite.Proof.Math.Protocol.Client.Tries
/-! The session bound with the expected number of attempts in place of the cap. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy Quantum

open Classical in
/-- The indicator of failure. -/
noncomputable def isFail {α : Type} (o : Option α) : ℝ≥0∞ := if o = none then 1 else 0

theorem isFail_le {α : Type} (o : Option α) : isFail o ≤ 1 := by unfold isFail; split_ifs <;> simp

/-- From any log and quantum state the simulator fails at most as often as from the empty table. -/
def ProofSys.Sim.Steady {St Ctx Wit} {P : ProofSys St Ctx Wit} (X : P.Sim) (code : X.Code) : Prop :=
  ∀ st ctx ρ z (M : Reg P.Q) L (ψ : Vec (Bas P.R M)), cval (inGame (code st ctx ρ z)) isFail L ψ ≤
    Pr (X.sim st ctx ρ z []) (·.1 = none) * nsq ψ

namespace Nizk
variable {St Ctx Wit Tab Mask Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X]
  [Inhabited Msg] [Inhabited Leaf] [Fintype D] [Fintype X] [Fintype Coins] [Nonempty Coins]
  {Z : Type} {l : ℕ} {δ p p₀ : ℝ≥0∞}

theorem trace_bind_fst {Q : Type} {R : Q → Type} {α β} (H : ∀ q, R q) (c : Comp Q R α)
    (k : α → Comp Q R β) : ((c >>= k).trace H).1 = ((k (c.trace H).1).trace H).1 := by
  induction c with
  | pure a => rfl
  | query q f ih => exact ih _
  | sample p f ih => exact ih _

theorem Iop.assemble_fst (P : Iop St Wit Coins Msg Part Leaf X) (st : St) (h h' : D) (t v) :
    (P.assemble st h t v).1 = (P.assemble st h' t v).1 := by
  simp only [Iop.assemble, Iop.afterLeaves, trace_bind_fst]
  rfl

theorem Hvzk.code_steady [DecidableEq (Q St Msg Leaf D)] {P : Iop St Wit Coins Msg Part Leaf X} {Rel}
    {leak : St → Wit → X → Z} (hv : Hvzk P Rel leak l δ p p₀) (st x z)
    (M : Reg (Q St Msg Leaf D)) (L) (ψ : Vec (Bas (Ans St Msg Leaf D X) M)) :
    cval (inGame (hv.code st x z)) isFail L ψ ≤ Pr (hv.simulate (D := D) st x z []) (·.1 = none) * nsq ψ := by
  classical
  let φ := Ex (U (P.Tape D)) fun t => Ex (hv.sim st z (P.tapeXs (P.setX t x)) (P.tapePos (P.setX t x)))
    fun v => isFail (P.assemble st (default : D) (P.setX t x) v).1
  have e : Pr (hv.simulate (D := D) st x z []) (·.1 = none) = φ := by
    simp only [Hvzk.simulate, Hvzk.program, pr_eq_ex, ex_bind, ex_map]
    refine (ex_congr _ fun o _ => ?_).trans (ex_const _ φ)
    simp only [φ, isFail, P.assemble_fst st o.1 default]
  rw [e, Hvzk.code, Hvzk.codeG, inGame, subst_bind, cval_bind]
  refine (wp_mono _ (g := fun _ ψ => φ * nsq ψ) (fun o ψ => le_of_eq ?_) ψ).trans
    (wp_mul_nsq_le (Sub.sim co_sub ..) ..)
  simp only [φ, ← ex_mul_const]
  refine tsum_congr fun t => congrArg _ (tsum_congr fun v => congrArg _ ?_)
  refine (congrArg (wp · _ ψ) (sim_progAll_map _ _ o.2)).trans ?_
  rw [P.assemble_fst st _ default]; rfl

theorem Hvzk.sysSim_steady [DecidableEq D] {P : Iop (St × Ctx) Tab Coins Msg Part Leaf X} {Rel}
    {leak : St × Ctx → Tab → X → Z} (h : Hvzk P Rel leak l δ p p₀) (tab : St → Ctx → Wit → Mask → Tab) :
    (h.sysSim D tab).Steady (h.sysCode D tab) := fun st ctx x z M L ψ =>
  letI : DecidableEq (Q St Msg Leaf D) := (P.toSys D tab).decQ
  (h.comap (·, ctx)).code_steady st x z M L ψ

end Nizk

namespace Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α β : Type} {ε f : ℝ≥0∞} {M : Reg Q} {rel : Q → Prop} {TL TK m : ℕ}

/-- What follows differs only after a failure. -/
theorem QLe.after_fail {c : Game R M (Option α)} {k k' : Option α → Game R M β}
    (hc : c.Cost (wq rel) m) (hf : ∀ L ψ, Supp rel TL L ψ → cval c isFail L ψ ≤ f * nsq ψ)
    (hs : ∀ a, k (some a) = k' (some a)) (e : QLe rel ε (TL + m) TK (k none) (k' none)) :
    QLe rel (min f 1 * ε) TL TK (c >>= k) (c >>= k') := fun γ K hK g hg L ψ h => by
  rw [bind_assoc', bind_assoc', cval_bind, cval_bind]
  refine (wp_mono_always (g := fun o φ => cval (k' o.1 >>= K) g o.2 φ + ε * out isFail o.1 φ)
    ((supp_run rel hc h).mono fun o φ ho => ?_)).trans ?_
  · rcases o with ⟨_ | a, L'⟩
    · simpa [out, isFail] using e γ K hK g hg L' φ ho
    · rw [hs]; exact le_self_add
  rw [wp_add, wp_const_mul, mul_comm (min f 1), mul_assoc, min_mul]
  gcongr
  exact le_min (hf L ψ h) ((cval_le c isFail_le L ψ).trans_eq (one_mul _).symm)

end Quantum

namespace Suite
variable {S : Suite} {X : S.cl.Sim} {code : X.Code} {cp cv : ℕ} {δ δc : ℕ → ℝ≥0∞}
  {Good : S.P.PkWit → Prop} {ε₁ ε₂ : ℝ≥0∞} {M : Reg S.cl.Q} {T : ℕ}
  (hZ : X.QZK code (fun _ _ _ => True) cp δ) (hc : X.ZK (fun _ _ _ => True) cp δc)
  (hst : X.Steady code) (hV : S.ViewHides X Good ε₁) (hS : S.ShortWhp ε₂)
include hZ hc hst hS

theorem dummy_fails {ck tag h} (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) (L ψ)
    (hψ : Supp all T L ψ) : cval (M := M) (hon (S.dummyAttempt ck tag h)) isFail L ψ ≤
      (S.failMax 0 + (δc 0 + ε₂) + (δ T + ε₂)) * nsq ψ := by
  classical
  have a := (attemptZ_qcc (M := M) (T := T) ck tag hZ hS hh (fun _ => none)
    fun c => S.P.slots c.w).1 _ .pure (fun _ => .pure _ _) isFail isFail_le L ψ hψ
  rw [bind_pure', bind_pure', ← dummy_eq] at a
  rw [add_mul]
  refine a.trans (add_le_add ?_ le_rfl)
  grw [← simAttempt_fails (T := 0) hc hS hh tag (ck := ck) [] le_rfl]
  rw [attemptV, cval_coin, simAttempt, pr_bind_ex, ← ex_mul_const]
  refine ex_mono _ fun v _ => ?_
  cases v with
  | none => simp [cval, wp, Quantum.out, isFail]
  | some v =>
    have := hst ⟨ck.kid, tag, h, v.1⟩ ck.K v.2.1 v.2.2.1 M L ψ
    simp only [Pr_map, Option.map_eq_none_iff]
    refine le_of_eq_of_le ?_ this
    simp only [cval, sim_map, wp_map]
    congr 1; funext o φ
    rcases o with ⟨_ | _, _⟩ <;> simp [Quantum.out, isFail]

include hV
theorem retry_geo (hC : S.cl.Costs cp cv) {ck : S.ClientKey} (tag inputs) {h x} {w : S.P.PkWit}
    (hw : w.Encrypts ck.K) (hg : Good w) (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2)
    (hx : ∀ i, x i ≠ 0 ∧ S.P.tagKey w.key h + x i ≠ 0) (n : ℕ) {TL TK : ℕ}
    (hT : TL + n * cp + TK ≤ T) :
    QCC (M := M) all (geo (S.failMax 0 + (δc 0 + ε₂) + (δ T + ε₂)) n * (2 * (δ T + ε₂) + ε₁)) TL TK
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
    rw [geo_succ, add_mul, one_mul, mul_assoc]
    refine (a.left fun o => hon_cost ?_).trans ?_
    · cases o
      · exact (retryN_qbound (blindAttempt_qbound hC ..) n).map _
      · exact .pure _ _
    simp only [bind_assoc']
    have f := fun L ψ (hψ : Supp all TL L ψ) =>
      dummy_fails (M := M) (T := T) (ck := ck) (tag := tag) hZ hc hst hS hh L ψ (hψ.mono (by omega))
    have c := hon_cost (M := M) (rel := all) (Dummy.qb_attempt hC ck tag h)
    refine And.imp (QLe.after_fail c f fun _ => rfl) (QLe.after_fail c f fun _ => rfl) ?_
    simp only [Option.map_none, pure_bind']
    refine QCC.wl (WE.coin_drop _ _) ?_
    refine QCC.wl (.of_eq ?_) (((ih (TL := TL + cp) (by omega)).map fun r => (r.1 + 1, r.2)).wr
      (.of_eq ?_))
    · exact hon_map ..
    · simp only [map_def, bind_assoc', hon_bind, hon_pure, pure_bind']

theorem qSession_geo (hC : S.cl.Costs cp cv) : QSession Good (S.P.blindTries * cp) fun B =>
    geo (S.failMax 0 + (δc 0 + ε₂) + (δ (2 * B + S.P.blindTries * cp) + ε₂)) S.P.blindTries *
      (2 * (δ (2 * B + S.P.blindTries * cp) + ε₂) + ε₁) :=
  { qSession hZ hV hS hC with
    close := fun M B ck tag xs r h x e f => by
      have hk : S.keyOf Good ck.K = f.1.choose.key := dif_pos f.1
      have := retry_geo (M := M) (T := 2 * B + S.P.blindTries * cp) hZ hc hst hV hS hC tag xs
        f.1.choose_spec.1 f.1.choose_spec.2 (S.H.toH_short _ _ e) (hk ▸ f.2) S.P.blindTries
        (TL := B) (TK := B) (by omega)
      rw [← hk] at this
      rw [dummyBody, hon_bind]
      exact this }

end Suite
end Sylvanite
