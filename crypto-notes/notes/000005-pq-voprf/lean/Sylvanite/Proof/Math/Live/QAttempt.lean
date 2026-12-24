import Sylvanite.Proof.Math.Quantum.ClientGeo
import Sylvanite.Proof.Math.Live.RateDefs
/-! How often the attempts of Blind fail from a quantum state. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy Quantum

theorem min_pow_le {a x : ℝ≥0∞} (ha : a ≤ 1) (n : ℕ) : min (a + x) 1 ^ n ≤ a ^ n + n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc _ = min (a + x) 1 * min (a + x) 1 ^ n := by ring
      _ ≤ min (a + x) 1 * (a ^ n + n * x) := by gcongr
      _ ≤ (a + x) * a ^ n + 1 * (n * x) := by
        rw [mul_add]; gcongr; exacts [min_le_left .., min_le_right ..]
      _ ≤ a * a ^ n + x * 1 + 1 * (n * x) := by
        rw [add_mul]; gcongr; exact pow_le_one₀ zero_le ha
      _ = _ := by push_cast; ring

namespace Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α : Type} {f : ℝ≥0∞} {M : Reg Q} {m T : ℕ}

theorem QCC.one {rel TL TK} (a b : Game R M α) : QCC rel 1 TL TK a b :=
  ⟨fun _ _ _ _ hg _ _ _ => le_add_left (by rw [one_mul]; exact cval_le _ hg ..),
    fun _ _ _ _ hg _ _ _ => le_add_left (by rw [one_mul]; exact cval_le _ hg ..)⟩

/-- `n` attempts all fail with probability at most `f ^ n`. -/
theorem retry_live {c : Comp Q R (Option α)} (hc : c.QBound m)
    (hf : ∀ L (ψ : Vec (Bas R M)), Supp all T L ψ → cval (hon c) isFail L ψ ≤ f * nsq ψ) (n : ℕ)
    {TL TK : ℕ} (hT : TL + n * m ≤ T) :
    QCC (M := M) all (min f 1 ^ n) TL TK (hon ((·.2.isSome) <$> Suite.retryN c n))
      (hon ((fun _ => true) <$> Suite.retryN c n)) := by
  induction n generalizing TL with
  | zero => rw [pow_zero]; exact QCC.one ..
  | succ n ih =>
    rw [add_mul, one_mul] at hT
    simp only [Suite.retryN, _root_.map_bind, hon_bind]
    rw [pow_succ']
    have g := fun L ψ (h : Supp all TL L ψ) => hf L ψ (h.mono (by omega))
    refine And.imp (QLe.after_fail (hon_cost hc) g fun _ => rfl)
      (QLe.after_fail (hon_cost hc) g fun _ => rfl) ?_
    simp only [Functor.map_map]
    exact ih (TL := TL + m) (by omega)

end Quantum

namespace Suite
variable {S : Suite} {X : S.cl.Sim} {code : X.Code} {cp : ℕ} {δ δc : ℕ → ℝ≥0∞} {ε₂ f : ℝ≥0∞}
  {M : Reg S.cl.Q} {T : ℕ} {ck : S.ClientKey} {tag : S.H.Tag} {h : Fin S.P.e → S.P.F}

theorem blindAttempt_isNone (inputs x) : Option.isNone <$> S.blindAttempt ck tag inputs h x =
    coin S.Dsel >>= fun sel => Option.isNone <$> attemptZ ck tag h (S.slotX x sel) fun _ _ => 0 := by
  unfold blindAttempt attemptZ
  simp only [_root_.map_bind]
  congr 1; funext sel; congr 1; funext o
  cases o with
  | none => rfl
  | some c =>
    simp only [_root_.map_bind]
    congr 1; funext o
    cases o with
    | none => rfl
    | some π => simp only [Option.bind]; split_ifs <;> rfl

/-- On the empty table, the simulated attempt fails with probability at most `δc 0 + ε₂` above that of the real
one. -/
theorem sim_fails (hc : X.ZK (fun _ _ _ => True) cp δc) (hS : S.ShortWhp ε₂)
    (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) (xs z) :
    (Ex (S.view X ck tag h xs z) fun v => v.elim 1 fun v =>
      Pr (X.sim ⟨ck.kid, tag, h, v.1⟩ ck.K v.2.1 v.2.2.1 []) (·.1 = none)) ≤
      Pr ((Option.isNone <$> attemptZ ck tag h xs z).run S.cl.ro []) (·.1 = true) + (δc 0 + ε₂) := by
  classical
  have : Close (δc 0 + ε₂) (((Option.isNone <$> attemptZ ck tag h xs z).run S.cl.ro []).map Prod.fst)
      ((S.view X ck tag h xs z).bind fun v => v.elim (PMF.pure true) fun v =>
        (X.sim ⟨ck.kid, tag, h, v.1⟩ ck.K v.2.1 v.2.2.1 []).map (·.1.isNone)) := by
    unfold attemptZ view
    rw [_root_.map_bind]
    simp only [coin_bind, run_sample, PMF.map_bind, PMF.bind_bind]
    refine Close.bind_of_bad (ε := δc 0) _ (hS ck.K h _ hh) fun oc hoc => ?_
    cases oc with
    | none => simp [PMF.pure_map]; exact Close.refl _ _
    | some c =>
      have hs : c.wit.Short ck.K h (c.ct ck.K) := by
        by_contra hn; exact hoc ⟨c, rfl, hn⟩
      have := hc.close ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask trivial 0 [] le_rfl
        (fun oπ => .pure oπ.isNone) fun _ => .pure _ _
      simp only [PMF.bind_map, Function.comp_def, Option.elim]
      convert this using 3
      · simp only [_root_.map_bind]
        congr 1; funext oπ
        cases oπ <;> simp [hs] <;> rfl
      · simp only [run_pure, PMF.pure_map]; rfl
  have := (this (· = true)).2
  rw [Pr_map, pr_bind_ex] at this
  refine le_trans (ex_mono _ fun v _ => ?_) this
  cases v with
  | none => simp
  | some v => simp only [Option.elim, Pr_map, Option.isNone_iff_eq_none, le_refl]

theorem blind_fails (hZ : X.QZK code (fun _ _ _ => True) cp δ) (hc : X.ZK (fun _ _ _ => True) cp δc)
    (hst : X.Steady code) (hS : S.ShortWhp ε₂) {T₀} (hf : S.BlindFails T₀ f)
    (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) (inputs) {x} (hx : ∀ i, x i ≠ 0) (L ψ)
    (hψ : Supp all T L ψ) : cval (M := M) (hon (S.blindAttempt ck tag inputs h x)) isFail L ψ ≤
      (f + ((δc 0 + ε₂) + (δ T + ε₂))) * nsq ψ := by
  classical
  let g : Bool → ℝ≥0∞ := fun b => if b then 1 else 0
  have cv : ∀ {α} (c : Comp S.cl.Q S.cl.R (Option α)),
      cval (M := M) (hon c) isFail L ψ = cval (hon (Option.isNone <$> c)) g L ψ := fun c => by
    simp only [hon_map, cval, sim_map, wp_map]
    congr 1; funext o φ
    rcases o with ⟨_ | _, _⟩ <;> simp [Quantum.out, isFail, g]
  have h0 := hf ck tag inputs h x hh hx [] (Nat.zero_le _)
  have e : Pr ((S.blindAttempt ck tag inputs h x).run S.cl.ro []) (·.1 = none) =
      Ex S.Dsel fun sel => Pr ((Option.isNone <$> attemptZ ck tag h (S.slotX x sel)
        fun _ _ => 0).run S.cl.ro []) (·.1 = true) := by
    have := congrArg (fun c => Pr (c.run S.cl.ro []) (·.1 = true))
      (blindAttempt_isNone (ck := ck) (tag := tag) (h := h) inputs x)
    simp only [run_map, Pr_map, coin_bind, run_sample, pr_bind_ex, Option.isNone_iff_eq_none] at this ⊢
    exact this
  rw [cv, blindAttempt_isNone, hon_bind, hon_coin, cval_coin]
  grw [← h0]
  rw [e, ← ex_const S.Dsel (_ + _ + _), ← ex_add, ← ex_mul_const]
  refine ex_mono _ fun sel _ => ?_
  rw [← cv]
  have a := (attemptZ_qcc (M := M) (T := T) ck tag hZ hS hh (S.slotX x sel)
    fun _ _ => 0).1 _ .pure (fun _ => .pure _ _) isFail isFail_le L ψ hψ
  rw [bind_pure', bind_pure'] at a
  rw [← add_assoc, add_mul]
  refine a.trans (add_le_add ?_ le_rfl)
  grw [← sim_fails hc hS hh]
  rw [attemptV, cval_coin, ← ex_mul_const]
  refine ex_mono _ fun v _ => ?_
  cases v with
  | none => simp [cval, Quantum.out, isFail]
  | some v =>
    refine le_of_eq_of_le ?_ (hst ⟨ck.kid, tag, h, v.1⟩ ck.K v.2.1 v.2.2.1 M L ψ)
    simp only [cval, sim_map, wp_map]
    congr 1; funext o φ
    rcases o with ⟨_ | _, _⟩ <;> simp [Quantum.out, isFail]

end Suite
end Sylvanite
