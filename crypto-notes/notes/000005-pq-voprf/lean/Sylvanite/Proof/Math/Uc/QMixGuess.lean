import Sylvanite.Proof.Math.Quantum.Dev
import Sylvanite.Proof.Math.Quantum.Pointwise
import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Uc.QMixPass
/-! Guessing, for games in which a step equals a test only under each fixed function. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Privacy

namespace Comp
variable {X σ α β : Type} {RX : X → Type} {w : X → ℕ}

/-- The program, stopped before it spends more than `n`. -/
def cap (w : X → ℕ) : Comp X RX α → ℕ → Comp X RX Unit
  | .pure _, _ => .pure ()
  | .sample p k, n => .sample p fun b => cap w (k b) n
  | .query x k, n => if w x ≤ n then .query x fun r => cap w (k r) (n - w x) else .pure ()

theorem cost_cap (c : Comp X RX α) (n) : (cap w c n).Cost w n := by
  induction c generalizing n with
  | pure a => exact .pure _ _
  | sample p k ih => exact .sample _ _ _ fun b => ih b n
  | query x k ih =>
    unfold cap; split_ifs with h
    · exact (Cost.query x _ (n - w x) fun r => ih r _).mono (by omega)
    · exact .pure _ _

theorem Budget.cap {u : ∀ x, RX x → ℕ} {c : Comp X RX α} {m} (h : c.Budget u m) (n) :
    (cap w c n).Budget u m := by
  induction c generalizing n m with
  | pure a => trivial
  | sample p k ih => exact fun b => ih b (h b) n
  | query x k ih =>
    unfold Comp.cap; split_ifs
    · exact fun r => ⟨(h r).1, ih r (h r).2 _⟩
    · trivial

variable {h : ∀ x, σ → PMF (RX x × σ)} {m : Comp X RX α} {f : α → Comp X RX β}

theorem Cost.after {n} (hc : (m >>= f).Cost w n) {s o} (ho : o ∈ (m.run h s).support) : (f o.1).Cost w n := by
  induction m generalizing s n with
  | pure a => obtain rfl : o = (a, s) := by simpa using ho
              exact hc
  | sample p k ih =>
    obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih b (Cost.of_sample hc b) ho
  | query x k ih =>
    obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact (ih r.1 ((Cost.of_query hc).2 r.1) ho).mono (by omega)

theorem EndsOn.after {ok P} (hc : (m >>= f).EndsOn ok P) (hh : ∀ x s, ∀ o ∈ (h x s).support, ok x o.1)
    {s o} (ho : o ∈ (m.run h s).support) : (f o.1).EndsOn ok P := by
  induction m generalizing s with
  | pure a => obtain rfl : o = (a, s) := by simpa using ho
              exact hc
  | sample p k ih =>
    obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    cases hc with | sample _ _ hk => exact ih b (hk b hb) ho
  | query x k ih =>
    obtain ⟨r, hr, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    cases hc with | query _ _ hk => exact ih r.1 (hk r.1 (hh _ _ _ hr)) ho

theorem EndsOn.weaken {ok ok' : ∀ x, RX x → Prop} {P} (hc : m.EndsOn ok P) (e : ∀ x r, ok' x r → ok x r) :
    m.EndsOn ok' P := by
  induction hc with
  | pure a ha => exact .pure _ ha
  | query x k _ ih => exact .query _ _ fun r hr => ih r (e _ _ hr)
  | sample p k _ ih => exact .sample _ _ ih

theorem Ends.on {P} (hc : m.Ends P) (ok : ∀ x, RX x → Prop) : m.EndsOn ok P := by
  induction hc with
  | pure a ha => exact .pure _ ha
  | query x k _ ih => exact .query _ _ fun r _ => ih r
  | sample p k _ ih => exact .sample _ _ fun b _ => ih b
end Comp

namespace Final
open Model Quantum
open _root_.Sylvanite.Comp hiding pure bind
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {X σ α β γ Dg B : Type} {RX : X → Type} (dg : ∀ q, R q → Option Dg) {p κ : ℝ≥0∞}

/-- Classical calls are answered by `H`. -/
def okAt (H : ∀ q, R q) : ∀ x : Op R M ⊕ Q, SumR OpR R x → Prop
  | .inr q, r => r = H q
  | _, _ => True

abbrev TAdv (R : Q → Type) (M : Reg Q) (Dg B : Type) (p : ℝ≥0∞) :=
  Comp ((Op R M ⊕ Q) ⊕ Test Q Dg B p) (SumR (SumR OpR R) fun _ => Bool)

def aloneT (c : Prog R M Q R α) : TAdv R M Dg B p α :=
  c.subst fun x => ask (Q := (Op R M ⊕ Q) ⊕ Test Q Dg B p) (R := SumR (SumR OpR R) fun _ => Bool) (.inl x)

noncomputable def serveT : ∀ x : (Op R M ⊕ Q) ⊕ Test Q Dg B p, Bool →
    Prog R M Q R (SumR (SumR OpR R) (fun _ => Bool) x × Bool)
  | .inl x, b => (·, b) <$> ask x
  | .inr t, b => liftR (testing dg t b)

/-- The hash function is `H`, and `e` carries out the operations. -/
noncomputable def underH (H : ∀ q, R q) {υ : Type} (e : ∀ x : Op R M, υ → PMF (OpR x × υ)) :
    ∀ x : Op R M ⊕ Q, υ → PMF (SumR OpR R x × υ)
  | .inl x, s => e x s
  | .inr q, s => PMF.pure (H q, s)

theorem underH_liftR (H : ∀ q, R q) {υ : Type} (e : ∀ x : Op R M, υ → PMF (OpR x × υ)) (c : Comp Q R α) (u) :
    (liftR c : Prog R M Q R α).run (underH H e) u = (c.eval H).map (·, u) := by
  induction c with
  | pure a => exact (PMF.pure_map (·, u) a).symm
  | sample p k ih => rw [eval_sample, PMF.map_bind]; exact congrArg p.bind (funext ih)
  | query q k ih => exact (PMF.pure_bind ..).trans (ih _)

/-- A game `k` whose steps raise `dev` only by passing a test. -/
structure Tests (B : Type) (p : ℝ≥0∞) (k : ∀ x, σ → Prog R M Q R (RX x × σ)) (wF : X → ℕ)
    (I : (∀ q, R q) → σ → Prop) (dev : σ → Prop) (rej : σ → ℕ) (lim : ℕ∞) where
  T : ∀ x, σ → Option (Test Q Dg B p × (Bool → Prog R M Q R (RX x × σ)))
  inv : ∀ H x s, I H s → (k x s).EndsOn (okAt H) fun o => I H o.2
  plain : ∀ H x s, T x s = none → I H s → (k x s).EndsOn (okAt H) fun o => dev o.2 → dev s
  mono : ∀ x s, (k x s).Ends fun o => rej s ≤ rej o.2
  ends : ∀ x s t K, T x s = some (t, K) → wF x = 1 ∧ ¬ lim ≤ rej s ∧ ∀ v, (K v).Ends fun o =>
    rej s + (if v then 0 else 1) ≤ rej o.2 ∧ (dev o.2 → dev s ∨ v = true)
  same : ∀ H x s t K, T x s = some (t, K) → I H s → ∃ (δ : Type) (m : Prog R M Q R δ) (f : δ → _)
    (g : Bool → δ), k x s = m >>= f ∧ (∀ v, K v = f (g v)) ∧
    ∀ (υ : Type) (e : ∀ x : Op R M, υ → PMF (OpR x × υ)) u,
      m.run (underH H e) u = ((runTest dg t).eval H).map fun v => (g v, u)

/-- The step at `x` is the test `t` followed by `K`. -/
def Tested (k : ∀ x, σ → Prog R M Q R (RX x × σ)) (wF : X → ℕ) (I : (∀ q, R q) → σ → Prop) (dev : σ → Prop)
    (rej : σ → ℕ) (lim : ℕ∞) (x : X) (s : σ) (t : Test Q Dg B p) (K : Bool → Prog R M Q R (RX x × σ)) : Prop :=
  (wF x = 1 ∧ ¬ lim ≤ rej s ∧ ∀ v, (K v).Ends fun o =>
    rej s + (if v then 0 else 1) ≤ rej o.2 ∧ (dev o.2 → dev s ∨ v = true)) ∧
  ∀ H, I H s → ∃ (δ : Type) (m : Prog R M Q R δ) (f : δ → _)
    (g : Bool → δ), k x s = m >>= f ∧ (∀ v, K v = f (g v)) ∧
    ∀ (υ : Type) (e : ∀ x : Op R M, υ → PMF (OpR x × υ)) u,
      m.run (underH H e) u = ((runTest dg t).eval H).map fun v => (g v, u)

open Classical in
noncomputable def Tests.of {k : ∀ x, σ → Prog R M Q R (RX x × σ)} {wF I dev rej lim}
    (inv : ∀ H x s, I H s → (k x s).EndsOn (okAt H) fun o => I H o.2)
    (mono : ∀ x s, (k x s).Ends fun o => rej s ≤ rej o.2)
    (h : ∀ x s, (∃ (t : Test Q Dg B p), ∃ K, Tested dg k wF I dev rej lim x s t K) ∨
      ∀ H, I H s → (k x s).EndsOn (okAt H) fun o => dev o.2 → dev s) : Tests dg B p k wF I dev rej lim where
  T x s := if e : ∃ a : Test Q Dg B p × _, Tested dg k wF I dev rej lim x s a.1 a.2 then some e.choose else none
  inv := inv
  mono := mono
  plain H x s e := (h x s).resolve_left (fun ⟨t, K, c⟩ => by rw [dif_pos ⟨(t, K), c⟩] at e; cases e) H
  ends x s t K e := by
    split_ifs at e with c
    exact (Option.some.inj e ▸ c.choose_spec : Tested dg k wF I dev rej lim x s (t, K).1 (t, K).2).1
  same H x s t K e := by
    split_ifs at e with c
    exact (Option.some.inj e ▸ c.choose_spec : Tested dg k wF I dev rej lim x s (t, K).1 (t, K).2).2 H

variable {dg} {k : ∀ x, σ → Prog R M Q R (RX x × σ)} {wF I dev rej lim}
  (G : Tests dg B p k wF I dev rej lim)

namespace Tests
noncomputable def via (x : X) (s : σ) : TAdv R M Dg B p (RX x × σ) :=
  match G.T x s with
  | none => aloneT (k x s)
  | some (t, K) => Comp.query (.inr t) fun v => aloneT (K v)

theorem via_none {x s} (e : G.T x s = none) : G.via x s = aloneT (k x s) := by simp only [via, e]
theorem via_some {x s t K} (e : G.T x s = some (t, K)) :
    G.via x s = Comp.query (.inr t) fun v => aloneT (K v) := by simp only [via, e]

theorem budget_alone {c : Prog R M Q R β} {P} (h : c.Ends P) {n} {K : β → TAdv R M Dg B p γ}
    (hK : ∀ a, P a → (K a).Budget (onR fun _ v => if v then 0 else 1) n) :
    ((aloneT c : TAdv R M Dg B p β) >>= K).Budget (onR fun _ v => if v then 0 else 1) n := by
  induction h with
  | pure a h => exact hK a h
  | query q k _ ih => exact fun r => ⟨Nat.zero_le _, ih r⟩
  | sample p k _ ih => exact ih

theorem budget_lim {n : ℕ} (hl : lim ≤ n) (A : Comp X RX α) (s : σ) :
    (A.sim G.via s).Budget (onR fun _ v => if v then 0 else 1) (n - rej s) := by
  induction A generalizing s with
  | pure a => trivial
  | sample P f ih => exact fun b => ih b s
  | query x f ih =>
    show Budget _ (G.via x s >>= fun o => (f o.1).sim G.via o.2) _
    rcases e : G.T x s with _ | ⟨t, K⟩
    · rw [G.via_none e]
      exact budget_alone (G.mono x s) fun o ho => (ih _ _).mono (by omega)
    · obtain ⟨-, h1, h2⟩ := G.ends x s t K e
      have : rej s < n := by
        by_contra c; exact h1 (hl.trans (by exact_mod_cast not_lt.1 c))
      rw [G.via_some e]
      refine fun v => ⟨?_, budget_alone (h2 v) fun o ho => (ih _ _).mono ?_⟩
      · simp only [onR]; split_ifs <;> omega
      · have := ho.1; simp only [onR]; omega

theorem calls_via (x s) : (G.via x s).Cost (Sum.elim (fun _ => 0) fun _ => 1) (wF x) := by
  have z : ∀ {β} (c : Prog R M Q R β), (aloneT c : TAdv R M Dg B p β).Cost (Sum.elim (fun _ => 0) fun _ => 1) 0 :=
    fun c => Cost.subst (w := fun _ => 0) (fun x => Cost.ask (w := Sum.elim (fun _ => 0) fun _ => 1) (.inl x)) (Cost.zero c)
  rcases e : G.T x s with _ | ⟨t, K⟩
  · rw [G.via_none e]; exact (z _).mono (Nat.zero_le _)
  · rw [G.via_some e, (G.ends x s t K e).1]
    exact Cost.query _ _ 0 fun v => z _

variable (dg) in
noncomputable abbrev wAll : (Op R M ⊕ Q) ⊕ Test Q Dg B p → ℕ := Sum.elim (weight 1 (wDig dg)) fun _ => 1

section
variable (H : ∀ q, R q) {υ : Type} (e : ∀ x : Op R M, υ → PMF (OpR x × υ))

variable (dg) in
/-- The probability that a test passes before the budget is spent. -/
noncomputable def passes (c : TAdv R M Dg B p α) (n : ℕ) (b : Bool) (u : υ) : ℝ≥0∞ :=
  Pr (((cap (wAll dg) c n).sim (serveT dg) b).run (underH H e) u) fun o => o.1.2 = true

theorem ok_step (x u) : ∀ o ∈ ((underH H e) x u).support, okAt H x o.1 := by
  rcases x with x | q
  · exact fun _ _ => trivial
  · intro o ho; obtain rfl : o = (H q, u) := by simpa [underH] using ho
    rfl

theorem passes_true (c : TAdv R M Dg B p α) (n u) : passes dg H e c n true u = 1 := by
  have : ((cap (wAll dg) c n).sim (serveT dg) true).Sure fun o => o.2 = true :=
    Sure.sim (I := (· = true)) (fun x s hs => by
      rcases x with x | t
      · exact Sure.map (Sure.mono (Sure.triv _) fun _ _ => hs)
      · exact Sure.subst (Sure.map ((Sure.triv _).mono fun _ _ => by simp [hs])) _) _ rfl
  refine le_antisymm (Pr_le_one _ _) ?_
  rw [← (PMF.toOuterMeasure_apply_eq_one_iff _ Set.univ).2 (Set.subset_univ _)]
  exact Pr_mono (E := fun _ => True) _ fun o ho _ => this.run _ _ o ho

theorem step_le {m : Prog R M Q R β} {P} (hm : m.EndsOn (okAt H) P) {f : β → Prog R M Q R γ}
    {g : β → TAdv R M Dg B p α} {E : γ → Prop} {a b}
    (h : ∀ x, P x → ∀ n u, (f x).Cost (weight 1 (wDig dg)) n →
      Pr ((f x).run (underH H e) u) (fun o => E o.1) ≤ passes dg H e (g x) (n + a) b u)
    {n} (hc : (m >>= f).Cost (weight 1 (wDig dg)) n) (u) :
    Pr ((m >>= f).run (underH H e) u) (fun o => E o.1) ≤
      passes dg H e ((aloneT m : TAdv R M Dg B p β) >>= g) (n + a) b u := by
  induction hm generalizing n u with
  | pure x hx => exact h x hx n u hc
  | sample q c _ ih =>
    refine (Pr_bind ..).trans_le (le_trans ?_ (Pr_bind ..).ge)
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ q.support
    · exact mul_le_mul_right (ih y hy (Cost.of_sample hc y) u) _
    · simp [(PMF.apply_eq_zero_iff _ _).2 hy]
  | query x c _ ih =>
    obtain ⟨h0, hk⟩ := Cost.of_query hc
    have e1 : cap (wAll dg) ((aloneT (.query x c) : TAdv R M Dg B p β) >>= g) (n + a) =
        .query (.inl x) fun r => cap (wAll dg) ((aloneT (c r) : TAdv R M Dg B p β) >>= g)
          (n - weight (R := R) (M := M) 1 (wDig dg) x + a) := by
      refine (if_pos (show weight 1 (wDig dg) x ≤ n + a by omega)).trans ?_
      congr 1; funext r; congr 1; show n + a - weight 1 (wDig dg) x = _; omega
    rw [passes, e1]
    refine (Pr_bind ..).trans_le (le_trans ?_ (Pr_bind ..).ge)
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ ((underH H e) x u).support
    · exact mul_le_mul_right (ih y.1 (ok_step H e x u y hy) (hk y.1) y.2) _
    · simp [(PMF.apply_eq_zero_iff _ _).2 hy]

theorem sim_le (fin : α × σ → Prog R M Q R γ) {E : γ → Prop}
    (hE : ∀ o, (fin o).Ends fun y => E y → dev o.2) (A : Comp X RX α) {a} (hA : A.Cost wF a)
    (s : σ) (hs : I H s) (b : Bool) (hb : dev s → b = true) {n}
    (hc : (A.sim k s >>= fin).Cost (weight 1 (wDig dg)) n) (u) :
    Pr ((A.sim k s >>= fin).run (underH H e) u) (fun o => E o.1) ≤
      passes dg H e (A.sim G.via s) (n + a) b u := by
  induction A generalizing a s b n u with
  | pure x =>
    by_cases hd : dev s
    · rw [hb hd, passes_true]; exact Pr_le_one _ _
    · exact (pr_eq_zero fun o ho h => hd (((hE (x, s)).on fun _ _ => True).run (fun _ _ _ _ => trivial) _ o ho h)).le.trans zero_le
  | sample q c ih =>
    refine (Pr_bind ..).trans_le (le_trans ?_ (Pr_bind ..).ge)
    exact ENNReal.tsum_le_tsum fun y => mul_le_mul_right
      (ih y (hA.of_sample y) s hs b hb (Cost.of_sample hc y) u) _
  | query x c ih =>
    obtain ⟨h0, hk⟩ := hA.of_query
    have e0 : (Comp.query x c).sim k s >>= fin = k x s >>= fun o => (c o.1).sim k o.2 >>= fin := by
      exact bind_assoc (k x s) (fun o => (c o.1).sim k o.2) fin
    rw [e0] at hc ⊢
    show _ ≤ passes dg H e (G.via x s >>= fun o => (c o.1).sim G.via o.2) _ _ _
    rcases eT : G.T x s with _ | ⟨t, K⟩
    · rw [G.via_none eT]
      refine step_le H e ((G.inv H x s hs).and (G.plain H x s eT hs)) (fun o ho n u hn => ?_) hc u
      exact ih o.1 ((hk o.1).mono (Nat.sub_le ..)) o.2 ho.1 b (fun d => hb (ho.2 d)) hn u
    obtain ⟨w1, -, hK⟩ := G.ends x s t K eT
    obtain ⟨δ, m, f, g, e1, e2, e3⟩ := G.same H x s t K eT hs
    have hI := G.inv H x s hs
    rw [e1, bind_assoc] at hc
    rw [e1] at hI
    have e4 : passes dg H e ((Comp.query (.inr t) fun v => (aloneT (K v) : TAdv R M Dg B p _)) >>=
        fun o => (c o.1).sim G.via o.2) (n + a) b u = Ex ((runTest dg t).eval H) fun v =>
        passes dg H e ((aloneT (K v) : TAdv R M Dg B p _) >>= fun o => (c o.1).sim G.via o.2)
          (n + (a - wF x)) (b || v) u := by
      have : cap (wAll dg) ((Comp.query (.inr t) fun v => (aloneT (K v) : TAdv R M Dg B p _)) >>=
          fun o => (c o.1).sim G.via o.2) (n + a) = .query (.inr t) fun v => cap (wAll dg)
          ((aloneT (K v) : TAdv R M Dg B p _) >>= fun o => (c o.1).sim G.via o.2) (n + (a - wF x)) := by
        refine (if_pos (show 1 ≤ n + a by omega)).trans ?_
        congr 1; funext r; congr 1; show n + a - 1 = _; omega
      rw [passes, this, sim_query, run_bind, serveT, underH_liftR, testing, eval_map, PMF.map_comp, pr_bind_ex, ex_map]; rfl
    rw [G.via_some eT, e4, e1, bind_assoc, run_bind, e3, pr_bind_ex, ex_map]
    refine ex_mono _ fun v hv => ?_
    have mem : (g v, u) ∈ (m.run (underH H e) u).support := by
      rw [e3, PMF.mem_support_map_iff]; exact ⟨v, hv, rfl⟩
    have c1 := Cost.after hc mem
    have i1 := hI.after (ok_step H e) mem
    dsimp only at c1 i1 ⊢
    rw [← e2] at c1 i1 ⊢
    refine step_le H e (i1.and ((hK v).on _)) (fun o ho n u hn => ?_) c1 u
    exact ih o.1 (hk o.1) o.2 ho.1 _ (fun d => by
      rcases ho.2.2 d with d | d <;> simp [hb, d]) hn u
end

/-- **Guessing.** After a prefix, the game and an ending, an event that needs `dev` has probability at most
`devErr`. -/
theorem guess (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ) {ρ : Type} {k : ρ → _} {I : ρ → _}
    (G : ∀ r, Tests dg B p (k r) wF (I r) dev rej lim) {pre : Prog R M Q R (ρ × σ)}
    (hpre : ∀ H, pre.EndsOn (okAt H) fun o => I o.1 H o.2 ∧ ¬ dev o.2) (A : Comp X RX α) {a n Tq : ℕ}
    (hA : A.Cost wF a) (hl : lim ≤ n ∨ a ≤ n) (fin : α × σ → Prog R M Q R γ) {E : γ → Prop}
    (hE : ∀ o, (fin o).Ends fun y => E y → dev o.2)
    (hc : (pre >>= fun o => A.sim (k o.1) o.2 >>= fin).Cost (weight 1 (wDig dg)) Tq) :
    Pr ((qrom R M).run (pre >>= fun o => A.sim (k o.1) o.2 >>= fin)) E ≤ Scheme.devErr p κ n (Tq + a) := by
  let c : TAdv R M Dg B p (α × σ) := aloneT pre >>= fun o => A.sim (G o.1).via o.2
  refine le_trans ?_ (guess_qrom dg hκ (c := cap (wAll dg) c (Tq + a)) (n := n)
    ((cost_cap _ _).mono_weight ?_) (Budget.cap (budget_alone (Ends.triv _) fun o _ => ?_) _))
  · refine ((Pointwise.qrom R M).pr_le (ε := 0) fun H _ υ e u => ?_).trans_eq (add_zero _)
    rw [add_zero, at_run, at_run, Pr_map, Pr_map]
    have e1 : ((qrom R M).at H e u).step = underH H e := by funext x; cases x <;> rfl
    have e2 : ∀ d : TAdv R M Dg B p Unit, serve (M := qrom R M) (testing dg) d false = d.sim (serveT dg) false :=
      fun d => congrArg (Comp.sim · d false) (by funext x; cases x <;> rfl)
    erw [e1, e2]
    exact step_le H e (hpre H) (fun o ho n u' hn =>
      (G o.1).sim_le H e fin hE A hA o.2 ho.1 false (fun d => (ho.2 d).elim) hn u') hc u
  · rintro ((o | q) | t)
    · cases o <;> exact le_rfl
    · exact le_rfl
    · exact le_rfl
  · rcases hl with hl | hl
    · exact ((G o.1).budget_lim hl A _).mono (Nat.sub_le ..)
    · refine (Budget.of_cost (fun x r => ?_) (Cost.sim (G o.1).calls_via hA _)).mono hl
      rcases x with x | t
      · exact le_rfl
      · simp only [onR, Sum.elim_inr]; split_ifs <;> simp

end Tests
end Final
end Sylvanite
