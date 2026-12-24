import Sylvanite.Proof.Math.Quantum.Q1
import Sylvanite.Proof.Math.Quantum.Equiv
import Sylvanite.Proof.Math.Oracle.Budget
/-!
Guessing a digest at a point that the challenger draws afresh. Unless the database holds a
collision, at most one point has the digest, so each test succeeds with about the largest
probability of a point.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open _root_.Sylvanite.Comp hiding pure bind
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α Dg β : Type} (dg : ∀ q, R q → Option Dg) {p κ : ℝ≥0∞}

/-- Coins, the point that they select, which takes no value with probability above `p`, and a
digest. -/
abbrev Test (Q Dg β : Type) (p : ℝ≥0∞) :=
  {t : PMF β × (β → Q) × Dg // ∀ q, t.1.map t.2.1 q ≤ p}

/-- Games that may also run tests. -/
abbrev GameT (R : Q → Type) (M : Reg Q) (Dg β : Type) (p : ℝ≥0∞) :=
  Comp ((Op R M ⊕ AP R) ⊕ Test Q Dg β p) (SumR (SumR OpR APR) fun _ => Bool)

open Classical in
/-- Draws the point and compares its digest. -/
noncomputable def runTest (t : Test Q Dg β p) : Comp Q R Bool :=
  Comp.coin t.1.1 >>= fun b =>
    (fun r => decide (dg (t.1.2.1 b) r = some t.1.2.2)) <$> Comp.ask (t.1.2.1 b)

/-- The flag records whether a test has passed. -/
noncomputable def tester : ∀ x : (Op R M ⊕ AP R) ⊕ Test Q Dg β p, Bool →
    Game R M (SumR (SumR OpR APR) (fun _ => Bool) x × Bool)
  | .inl x, b => (·, b) <$> Comp.ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) x
  | .inr t, b => (fun v => (v, b || v)) <$> inGame (reads (runTest dg t))

/-- The inputs that have digests. -/
def Digested (q : Q) : Prop := ∃ r, dg q r ≠ none

/-- A failed test counts one. -/
def failed : ∀ x : (Op R M ⊕ AP R) ⊕ Test Q Dg β p, SumR (SumR OpR APR) (fun _ => Bool) x → ℕ :=
  onR fun _ v => if v then 0 else 1

open Classical in
/-- Counts the writes at inputs in `rel`. -/
noncomputable def wWrite (rel : Q → Prop) : Op R M ⊕ AP R → ℕ
  | .inr (.prog q _) => if rel q then 1 else 0
  | _ => 0

/-- No two known inputs share a digest. -/
def DigInj (v : Part R) : Prop :=
  ∀ q q' r r' d, v q = some r → v q' = some r' → dg q r = some d → dg q' r' = some d → q = q'

/-- The compressed oracle, projected on `Good` after each call. -/
noncomputable def coN (Good : Part R → Prop) (x : Op R M ⊕ AP R) (L : Log Q R) :
    KProg (Bas R M) (SumR OpR APR x × Log Q R) :=
  co x L >>= fun o => (fun _ => o) <$> apply (proj fun b => Good (view o.2 b.2))

theorem coN_sub (Good : Part R → Prop) (x : Op R M ⊕ AP R) (L) : Sub (coN Good x L) :=
  (co_sub x L).bind fun _ => (Sub.apply (nsq_proj_le _)).map _

theorem wp_coN (Good : Part R → Prop) (x : Op R M ⊕ AP R) (L f ψ) :
    wp (coN Good x L) f ψ = wp (co x L) (fun o φ => f o (proj (fun b => Good (view o.2 b.2)) φ)) ψ := by
  simp only [coN, wp_bind, wp_map, wp_apply]

theorem onGood_proj (Good : Part R → Prop) (L : Log Q R) (φ : Vec (Bas R M)) :
    OnGood Good L (proj (fun b => Good (view L b.2)) φ) := fun b hb => by
  by_contra h; simp [proj, h] at hb

theorem dev_coN (Good : Part R → Prop) (x : Op R M ⊕ AP R) (L ψ) :
    Dev (co x L) (coN Good x L) ψ (rt (wp (co x L) (fun o => badW Good o.2) ψ)) := fun f hf => by
  rw [wp_coN]
  refine rt_wp_le (.of_forall _ (fun o φ => ?_) _)
  refine ((hf o).lip_sub φ _).trans (add_le_add le_rfl (le_of_eq ?_))
  congr 2; funext b; by_cases h : Good (view o.2 b.2) <;> simp [proj, h]

theorem dep_digInj : Dep (DigInj dg) (Digested dg) := fun c hc v o => by
  have key : ∀ (v : Part R) o, DigInj dg v → DigInj dg (Function.update v c o) :=
    fun v o h q q' r r' d a a' e e' => by
      have n : ∀ {q r}, dg q r = some d → q ≠ c := fun {q r} e h => hc (h ▸ ⟨r, by simp [e]⟩)
      rw [Function.update_of_ne (n e)] at a
      rw [Function.update_of_ne (n e')] at a'
      exact h _ _ _ _ _ a a' e e'
  exact ⟨fun h => by simpa using key _ (v c) h, key v o⟩

theorem cap_digests (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ) (s : ℕ) (c : Q) :
    Cap (DigInj dg) (Digested dg) s c (s * κ) := by
  classical
  rintro v ⟨F, hF, hv⟩ hc
  have ne : ∀ {q r}, v q = some r → q ≠ c := fun e h => by subst h; simp [hc] at e
  calc _ ≤ Pr (unif R c) fun u => ∃ q ∈ F, ∃ d, (v q).bind (dg q) = some d ∧ dg c u = some d :=
        Privacy.Pr_mono _ fun u _ h => by
          by_contra n
          refine h ⟨fun h q q' r r' d a a' => h q q' r r' d (by rwa [Function.update_of_ne (ne a)])
            (by rwa [Function.update_of_ne (ne a')]), fun h q q' r r' d a a' e e' => ?_⟩
          have one : ∀ {q r r'}, q ≠ c → Function.update v c (some u) q = some r →
              Function.update v c (some u) c = some r' → dg q r = some d → dg c r' = some d → False :=
            fun {q r r'} hq a a' e e' => by
              rw [Function.update_of_ne hq] at a
              obtain rfl : u = r' := by simpa using a'
              exact n ⟨q, hv q ⟨r, by simp [e]⟩ (by simp [a]), d, by simp [a, e], e'⟩
          by_cases h₁ : q = c <;> by_cases h₂ : q' = c
          · rw [h₁, h₂]
          · subst h₁; exact (one h₂ a' a e' e).elim
          · subst h₂; exact (one h₁ a a' e e').elim
          · rw [Function.update_of_ne h₁] at a
            rw [Function.update_of_ne h₂] at a'
            exact h _ _ _ _ _ a a' e e'
    _ ≤ F.card * κ := by
        clear hF hv
        induction F using Finset.induction_on with
        | empty => simp
        | insert q F hq ih =>
          simp only [Finset.mem_insert, exists_eq_or_imp]
          rw [Finset.card_insert_of_notMem hq, Nat.cast_succ, add_mul, one_mul, add_comm]
          refine (Privacy.Pr_or _ _ _).trans (add_le_add ?_ ih)
          cases (v q).bind (dg q) with
          | none => simp
          | some d => simpa using hκ c d
    _ ≤ _ := by gcongr

/-- Projecting on collision-free views costs `T √(8 T κ)` in amplitude. -/
theorem co_le_coN (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ)
    {c : Game R M α} {T : ℕ} (hc : c.Cost (wq (Digested dg)) T) (hp : c.Cost (wWrite (Digested dg)) 0)
    {f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞} (hf : ∀ a, Eff (f a)) :
    rt (wp (c.sim co []) f (start R M))
      ≤ rt (wp (c.sim (coN (DigInj dg)) []) f (start R M)) + T * rt (8 * (T * κ)) := by
  classical
  have zero : ∀ {L} {φ : Vec (Bas R M)}, OnGood (DigInj dg) L φ → badW (DigInj dg) L φ = 0 :=
    fun {L φ} h => Finset.sum_eq_zero fun b _ => by
      by_cases e : φ b = 0
      · simp [proj, e]
      · simp [proj, h b e]
  have emp : ∀ b, start R M b ≠ 0 → b.2 = fun _ => none := fun b hb => by
    by_contra h; simp [start, h] at hb
  have := (hybrid_budget co_sub (coN_sub (DigInj dg))
    (fun t L ψ => Supp (Digested dg) t L ψ ∧ OnGood (DigInj dg) L ψ) _ _ _ (rt (8 * (T * κ))) 1 T
    (fun t x L ψ _ h => ?_) hc hc hp hf (t := 0) (s := []) (ψ := start R M) (by simp)
    ⟨fun b hb => by simp [size, emp b hb], fun b hb q q' r _ _ e => by simp [view, emp b hb] at e⟩).1
    fun t x L ψ ht ⟨hs, hg⟩ f hf => (dev_coN _ x L ψ f hf).trans (add_le_add le_rfl ?_)
  · simpa [nsq_start, rt] using this
  · rw [coN, always_bind]
    refine (co_supp _ x h.1).mono fun o φ hφ => ?_
    rw [always_map, always_apply]
    exact ⟨fun b hb => hφ b fun e => hb (by simp [proj, e]), onGood_proj _ _ _⟩
  have cap := fun c => (cap_digests dg hκ t c).mono
    (show (t : ℝ≥0∞) * κ ≤ T * κ by gcongr; omega)
  rcases x with (I | q) | (q | ⟨q, r⟩)
  · refine le_of_eq_of_le (congrArg rt (Finset.sum_eq_zero fun j _ => zero fun b hb => ?_))
      (by simp [rt])
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact hg (w, b.2) (right_ne_zero_of_mul hw)
  · rw [co, wp_map, wp_apply]
    refine (rt_mono (q1_query L q (fun _ c _ => cap c) hs hg)).trans ?_
    simp [rt_mul, wq, weight, wWrite]
  · by_cases e : Digested dg q
    · refine (rt_mono (q1_read L q (cap q) hs hg)).trans ?_
      simp only [wq, weight, wWrite, e, if_true, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
        add_zero, ← rt_mul]
      exact rt_mono (by gcongr; norm_num)
    · exact (rt_mono (q1_read L q ((dep_digInj dg).cap e t) hs hg)).trans (by simp [rt])
  · by_cases e : Digested dg q
    · refine (rt_mono (nsq_proj_le _ ψ)).trans ?_
      simp only [wWrite, e, if_true, Nat.cast_one, mul_one, add_mul, one_mul]
      exact le_add_self
    · refine le_of_eq_of_le (congrArg rt (zero fun b hb => ?_)) (by simp [rt])
      rw [view_cons, dep_digInj dg q e]; exact hg b hb

theorem swap_leak (x : M.D) (U : R x → Prop) {me : ℝ≥0∞} (h : Pr (unif R x) U ≤ me)
    (ψ : Vec (Bas R M)) :
    nsq (proj (fun b => ∃ r, b.2 x = some r ∧ U r)
      (swap x (proj (fun b => ¬ ∃ r, b.2 x = some r ∧ U r) ψ))) ≤ 2 * me * nsq ψ := by
  classical
  have := nsq_proj_swap (m := me) x (fun b => ¬ ∃ r, b.2 x = some r ∧ U r)
    (φ := proj (fun b => ¬ ∃ r, b.2 x = some r ∧ U r) ψ) fun b hb =>
      ⟨fun c => hb (by rw [proj_apply, if_neg (not_not.2 c)]), by simpa [put] using h⟩
  simp only [not_not] at this
  exact this.trans (by gcongr; exact nsq_proj_le ..)

/-- The view has the digest `d` at `q`. -/
def Shows (L : Log Q R) (q : Q) (d : Dg) (b : Bas R M) : Prop :=
  ∃ r, view L b.2 q = some r ∧ dg q r = some d

open Classical in
/-- The weight with which a read at `q` returns the digest `d`. -/
noncomputable def passW (L : Log Q R) (d : Dg) (ψ : Vec (Bas R M)) (q : Q) : ℝ≥0∞ :=
  wp (cread q L) (fun o φ => if dg q o.1 = some d then nsq φ else 0) ψ

theorem passW_le (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ) (L : Log Q R) (d : Dg)
    (ψ : Vec (Bas R M)) (q : Q) :
    rt (passW dg L d ψ q) ≤ rt (nsq (proj (Shows dg L q d) ψ)) + rt (2 * κ * nsq ψ) := by
  classical
  unfold passW cread
  split
  · next r e =>
    refine le_add_right (rt_mono ?_)
    simp only [wp]
    split_ifs with h
    · refine le_of_eq (congrArg _ (funext fun b => ?_))
      rw [proj_apply, if_pos ⟨r, by simp [view, e], h⟩]
    · exact zero_le
  next e =>
  rw [wp_map]
  split_ifs with hq
  · set x : M.D := ⟨q, hq⟩
    let U : Bas R M → Prop := fun b => ∃ r, b.2 x = some r ∧ dg q r = some d
    have hU : Shows dg L q d = U := funext fun b => by simp [Shows, U, view, e, hq, x]
    have h1 : ∑ r, (if dg q r = some d then nsq (take x r (swap x ψ)) else 0)
        ≤ nsq (proj U (swap x ψ)) := by
      have := wsq_take x (m := fun _ => 1) (fun _ _ => rfl) (proj U (swap x ψ))
      simp only [wsq_one] at this
      refine le_trans (Finset.sum_le_sum fun r _ => ?_) (le_self_add.trans this.le)
      split_ifs with h
      · refine le_of_eq (congrArg _ (funext fun b => ?_))
        rw [take_apply, take_apply, proj_apply, if_pos (c := U _) ⟨r, by simp, h⟩]
      · exact zero_le
    have h2 : proj U (swap x ψ) =
        proj U (swap x (proj U ψ)) + proj U (swap x (proj (fun b => ¬ U b) ψ)) := by
      rw [← map_add, ← map_add]
      congr 2; funext b; by_cases h : U b <;> simp [proj_apply, h]
    rw [wp_measure, hU]
    refine (rt_mono h1).trans ?_
    rw [h2]
    exact (rt_nsq_add _ _).trans (add_le_add (rt_mono ((nsq_proj_le _ _).trans (nsq_swap _ _).le))
      (rt_mono (swap_leak x (fun r => dg q r = some d) (hκ q d) ψ)))
  · refine le_add_left (rt_mono ?_)
    rw [wp_coin]
    calc _ = Pr (unif R q) (fun r => dg q r = some d) * nsq ψ := by
          rw [pr_eq_ex, ← ex_mul_const]; simp
      _ ≤ _ := by gcongr; exact (hκ q d).trans (by rw [two_mul]; exact le_self_add)

theorem ex_hit_le (t : Test Q Dg β p) {L : Log Q R} {ψ : Vec (Bas R M)}
    (h : OnGood (DigInj dg) L ψ) :
    Ex (t.1.1.map t.1.2.1) (fun q => nsq (proj (Shows dg L q t.1.2.2) ψ)) ≤ p * nsq ψ := by
  classical
  simp only [Ex, nsq, Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : ψ b = 0
  · simp [proj_apply, hb]
  by_cases hx : ∃ q, Shows dg L q t.1.2.2 b
  · obtain ⟨q, r, a, a'⟩ := hx
    rw [tsum_eq_single q fun q' hq' => ?_, proj_apply, if_pos ⟨r, a, a'⟩]
    · gcongr; exact t.2 q
    · rw [proj_apply, if_neg fun ⟨r', c, c'⟩ => hq' (h b hb _ _ _ _ _ c a c' a')]; simp
  · simp only [not_exists] at hx
    simp [proj_apply, hx]

theorem ex_passW_le (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ) (t : Test Q Dg β p)
    {L : Log Q R} {ψ : Vec (Bas R M)} (h : OnGood (DigInj dg) L ψ) :
    Ex (t.1.1.map t.1.2.1) (passW dg L t.1.2.2 ψ) ≤ (rt p + rt (2 * κ)) ^ 2 * nsq ψ := by
  have := rt_Ex_le (t.1.1.map t.1.2.1) fun q _ => passW_le dg hκ L t.1.2.2 ψ q
  rw [ex_const] at this
  refine (le_sq_of_rt_le (this.trans (add_le_add (rt_mono (ex_hit_le dg t h)) le_rfl))).trans ?_
  rw [rt_mul, rt_mul (2 * κ), ← add_mul, mul_pow, rt_sq]

theorem test_step (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ) (t : Test Q Dg β p)
    {L ψ} (h : OnGood (DigInj dg) L ψ) {K : Bool × Log Q R → Vec (Bas R M) → ℝ≥0∞} {e : ℝ≥0∞}
    (h₁ : ∀ L φ, K (true, L) φ ≤ nsq φ)
    (h₀ : ∀ L φ, OnGood (DigInj dg) L φ → K (false, L) φ ≤ e * nsq φ) :
    wp ((inGame (reads (runTest dg t))).sim (coN (DigInj dg)) L) K ψ
      ≤ ((rt p + rt (2 * κ)) ^ 2 + e) * nsq ψ := by
  classical
  have e₁ : (inGame (reads (runTest dg t)) : Game R M Bool) = .sample t.1.1 fun b =>
      .query (.inr (.ask (t.1.2.1 b))) fun r => .pure (decide (dg _ r = some t.1.2.2)) := rfl
  rw [e₁, wp_sim_sample, add_mul]
  refine (ex_le_add _ fun b _ => ?_).trans
    (add_le_add ((ex_map ..).ge.trans (ex_passW_le dg hκ t h)) le_rfl)
  generalize t.1.2.1 b = q
  rw [wp_sim_query, wp_coN]
  refine (wp_mono (cread q L) (g := fun o φ => (if dg q o.1 = some t.1.2.2 then nsq φ else 0)
    + e * nsq φ) (fun o φ => ?_) ψ).trans ?_
  · show K (decide (dg q o.1 = some t.1.2.2), o.2) _ ≤ _
    by_cases c : dg q o.1 = some t.1.2.2
    · rw [if_pos c, decide_eq_true c]
      exact le_add_right ((h₁ _ _).trans (nsq_proj_le ..))
    · rw [if_neg c, zero_add, decide_eq_false c]
      exact (h₀ _ _ (onGood_proj _ _ _)).trans (by gcongr; exact nsq_proj_le ..)
  · rw [wp_add]
    exact add_le_add le_rfl (wp_mul_nsq_le (co_sub (.inr (.ask q)) L) _ _)

/-- In the projected run the weights of the tests add up. -/
theorem guess_aux (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ)
    (c : GameT R M Dg β p α) {n : ℕ} (hn : c.Budget failed n) {L ψ} (h : OnGood (DigInj dg) L ψ) :
    wp ((c.sim (tester dg) false).sim (coN (DigInj dg)) L) (out fun o => if o.1.2 then 1 else 0) ψ
      ≤ n * (rt p + rt (2 * κ)) ^ 2 * nsq ψ := by
  classical
  induction c generalizing n L ψ with
  | pure x => simp [out]
  | sample P k ih =>
    rw [sim_sample, wp_sim_sample]
    exact ex_le_of_le P fun b _ => ih b (hn b) h
  | query x k ih =>
    rw [sim_query, wp_sim_bind]
    rcases x with x | t
    · rw [tester, wp_sim_map, sim_ask, wp_coN]
      refine le_trans (wp_mono _ (fun o φ => ?_) _) (wp_mul_nsq_le (co_sub x L) _ _)
      exact (ih o.1 ((hn o.1).2.mono (Nat.sub_le _ _)) (onGood_proj _ _ _)).trans (by gcongr; exact nsq_proj_le ..)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
        ⟨n - 1, by have := (hn false).1; simp [failed, onR] at this; omega⟩
      rw [tester, wp_sim_map]
      refine (test_step dg hκ t h (fun L φ => (Eff.wp (Sub.sim (coN_sub _) _ _)
        (Eff.out fun _ => by split_ifs <;> simp)).le _)
        fun L φ hφ => ih false (hn false).2 hφ).trans (le_of_eq ?_)
      simp only [failed, onR, Bool.false_eq_true, if_false, Nat.add_sub_cancel]
      push_cast; ring

theorem tester_cost {w : Op R M ⊕ AP R → ℕ} {k : ℕ} (hw : ∀ q, w (.inr (.ask q)) ≤ k)
    (x : (Op R M ⊕ AP R) ⊕ Test Q Dg β p) (b) :
    (tester dg x b).Cost w (Sum.elim w (fun _ => k) x) := by
  rcases x with x | t
  · exact (Cost.ask _).map _
  · simp only [tester, runTest, inGame, reads, askP, subst_bind, subst_coin, subst_map, subst_ask]
    exact ((Cost.coin _ 0).bind' (m := k) (fun q => ((Cost.ask _).mono (hw _)).map _) (by simp)).map _

/-- **Guessing.** A game with `T` counted calls that stops testing after `n` failures passes a test
with at most this probability. -/
theorem guess_le (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ)
    {c : GameT R M Dg β p α} {T n : ℕ} (hT : c.Cost (Sum.elim (wq (Digested dg)) fun _ => 1) T)
    (hp : c.Cost (Sum.elim (wWrite (Digested dg)) fun _ => 0) 0) (hn : c.Budget failed n) :
    law (Prod.snd <$> c.sim (tester dg) false) [] true
      ≤ (rt n * (rt p + rt (2 * κ)) + T * rt (8 * (T * κ))) ^ 2 := by
  classical
  have h₁ := co_le_coN dg hκ (c := c.sim (tester dg) false)
    (Cost.sim (tester_cost dg fun q => by simp only [wq, weight]; split_ifs <;> simp) hT _)
    (Cost.sim (tester_cost dg fun _ => le_rfl) hp _)
    (f := out fun o => if o.1.2 then 1 else 0) (Eff.out fun _ => by split_ifs <;> simp)
  have h₂ := guess_aux dg hκ c hn (L := []) (ψ := start R M) fun b hb q q' r _ _ e => by
    have : b.2 = fun _ => none := by by_contra h; simp [start, h] at hb
    simp [view, this] at e
  rw [nsq_start, mul_one] at h₂
  rw [← pr_true_eq, pr_eq_ex, law_eq_cval, cval, sim_map, wp_map]
  refine le_sq_of_rt_le (le_trans (le_of_eq ?_) (h₁.trans (add_le_add ?_ le_rfl)))
  · congr 2; funext o φ; simp [out]
  · exact (rt_mono h₂).trans (by rw [rt_mul, rt_of_sq])

end Sylvanite.Quantum
