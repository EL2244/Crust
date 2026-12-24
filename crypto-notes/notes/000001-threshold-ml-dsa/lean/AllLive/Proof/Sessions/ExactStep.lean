import AllLive.Proof.Sessions.ExactBase
/-! # Exact draws: what one request costs -/
noncomputable section
namespace AllLive.Proof.Ex
open Classical Common Common.Hop Common.Hop.Moment Function
open Finset hiding image
open scoped ENNReal
variable {G : Setting} {α : Type} {a : ℝ}

def isMk : Low G → Bool | .mk .. => true | _ => false
theorem law_eq (z : Low G) (h : isMk z = false) : z.law false = z.law true := by
  cases z <;> first | exact Bool.noConfusion h | rfl
abbrev rough (G : Setting) : Sim G (Low.Ans (G := G)) := redrawn true false
abbrev exact (G : Setting) : Sim G (Low.Ans (G := G)) := redrawn true true

/-! ## Code that reads no mask of an honest pair -/
theorem reads_zero (b : Fixed G) (w x) : Law.Calls isMk (reads true b w x) 0 := by
  cases x with
  | commit gid j sd => simp only [reads]; cases w (gid, j, sd) <;> [exact calls_call _ le_rfl; exact calls_pure _]
  | commitPad gid j sd k =>
    simp only [reads]; cases w (gid, j, sd)
    · exact calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => calls_map _ (calls_call _ le_rfl)
    · exact calls_pure _
  | expandA rho =>
    simp only [reads, planted]
    by_cases hr : rho = b.k.a.1 <;> simp only [hr, if_true, if_false] <;> [exact calls_pure _; exact calls_call _ le_rfl]
  | _ => exact calls_call _ le_rfl
variable (b : Fixed G)
theorem ask_zero (x) : KC isMk (ask (rough G) b x) 0 := ⟨fun _ => calls_map _ (reads_zero ..)⟩
theorem noted_zero (x d) : KC isMk (noted (rough G) b x d) 0 := ⟨fun _ => calls_map _ (reads_zero ..)⟩
theorem opens_zero (g j sd) : KC isMk (opens (rough G) b g j sd) 0 := ⟨fun K => calls_map _ (reads_zero b K.written (.commit g j sd))⟩
theorem onF_zero (p : P α) : KC isMk (onF (rough G) p) 0 := ⟨fun K => by
  induction p generalizing K with
  | ret x => trivial
  | draw q k ih => exact fun x _ => ih x K
  | ask y k ih => exact ⟨le_rfl, fun o => ih o _⟩⟩
theorem steer_zero (A t mu w) : Law.Calls isMk (G.r.steer (rough G).f A t mu w) 0 :=
  calls_add (n := 8 * 0) (m := 8 * 0 + 0) (calls_each fun _ => calls_map _ (calls_call _ le_rfl)) fun _ =>
    calls_add (calls_each fun _ => calls_map _ (calls_call _ le_rfl)) fun _ => calls_pure _
theorem kc_each_zero {n : ℕ} {f : Fin n → KS G (Low.Ans (G := G)) α} (h : ∀ i, KC isMk (f i) 0) : KC isMk (each n f) 0 := KC.each h
theorem known_zero (i lb k) : KC isMk (known (rough G) b i lb k) 0 :=
  .bind (n := 0) (k := 0) (kc_each_zero fun _ => .ite (.map _ (ask_zero b _)) (.pure' _)) fun _ => .pure' _
theorem dealing_zero (ek) : KC isMk (dealing (rough G) b ek) 0 := by
  refine .bind (n := 0) (k := 0) (kc_each_zero fun _ => KC.bind (n := 0) (k := 0) (.up (calls_sample _)) fun _ => .ite
    (.bind (n := 0) (k := 0) (ask_zero b _) fun _ => .bind (n := 0) (k := 0) (ask_zero b _) fun _ => .pure' _)
    (.map _ (.up (calls_sample _)))) fun _ => .bind (n := 0) (k := 0) (kc_each_zero fun _ => ?_) fun _ => .pure' _
  exact ask_zero b _
theorem close_zero (g i n) : Law.Calls isMk ((rough G).close b g i n) 0 := by
  refine calls_add (n := 0) (m := 0) (calls_sample _) fun ok => ?_
  cases ok
  · exact calls_pure _
  · exact calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_pure _

/-! ## The charge -/
theorem sum_set {γ : Type} (f : γ → ℝ) {l : List γ} {n : ℕ} {x : γ} (h : l[n]? = some x) (y : γ) :
    ((l.set n y).map f).sum = (l.map f).sum - f x + f y := by
  induction l generalizing n with
  | nil => cases h
  | cons z l ih =>
    cases n with
    | zero => cases h; simp; ring
    | succ n => simp only [List.set_cons_succ, List.map_cons, List.sum_cons, ih (n := n) h]; ring
/-- What a state may still cost, for `t` a Flag and `m` a Respond. -/
def _root_.AllLive.Proof.Phase.left (t m : ℝ) : Phase G.r → ℝ | .revealed .. => t + m | .flagged .. => m | _ => 0
/-- Each binding is charged for its Reveal, Flag and Respond, less what its state has not spent. -/
def charge (n t m : ℝ) (s : Front G) : ℝ := s.bound.length * (n + t + m) - (s.states.map fun x => x.2.2.left t m).sum
theorem charge_put (n t m : ℝ) {s : Front G} {k i gid p} (h : s.states[k]? = some (i, gid, p)) (p' : Phase G.r) :
    charge n t m (s.put k i gid p') = charge n t m s + p.left t m - p'.left t m := by
  simp only [charge, Front.put, sum_set _ h]; ring
variable (ha : 1 < a) {n t c : ℝ} (n0 : 0 ≤ n) (t0 : 0 ≤ t) (c0 : 0 ≤ c)
  (hn : moment a (each G.r.K fun _ => sampLaw (32 * G.r.V, 1) (G.r.V, 1)) (each G.r.K fun _ => nonceLaw G.r) 1 ≤ ex n)
  (ht : moment a (testLaw G.r false) (testLaw G.r true) 1 ≤ ex t) (hc : moment a maskLaw (unif _) 1 ≤ ex c)
include ha
theorem kd_zero {p : KS G (Low.Ans (G := G)) α} (h : KC isMk p 0) : KD a (Low.law false) (Low.law true) p p fun _ => 0 := .same ha law_eq h
include c0 hc in
theorem kd_mask (i ssid lb k v) : KD a (Low.law false) (Low.law true) ((rough G).mask b i ssid lb k v) ((exact G).mask b i ssid lb k v)
    fun _ => G.r.N * c := ⟨fun K => by
  refine .map ha _ ((Dear.each ha (c := fun _ => c) fun j => ?_).mono fun _ => by simp)
  split_ifs
  · exact .call ha hc c0
  · exact .pure' ha c0⟩
include n0 t0 c0 hn ht hc in
theorem kd_step (x : Req G) (s : Front G) : KD a (Low.law false) (Low.law true) (step (rough G) b x s) (step (exact G) b x s)
    fun y => charge n t (2 * (G.r.N * c)) y.2 - charge n t (2 * (G.r.N * c)) s := by
  have m0 : 0 ≤ 2 * (G.r.N * c) := by positivity
  have same : 0 ≤ charge n t (2 * (G.r.N * c)) s - charge n t (2 * (G.r.N * c)) s := (sub_self _).ge
  cases x with
  | deal ek =>
    rw [step, step]
    exact .ite (fun _ => .pure' ha same) (.ite (fun _ => .mapFree ha (kd_zero ha (dealing_zero b _)) fun _ => same) (.pure' ha same))
  | load i p =>
    rw [step, step]; split
    · exact .ite (fun _ => .mapFree ha (kd_zero ha (ask_zero b _)) fun _ => same) (.pure' ha same)
    · exact .pure' ha same
  | commit i =>
    rw [step, step]; split
    · refine .ite (fun _ => .free ha (kd_zero ha (.up (close_zero b _ _ _))) fun o => ?_) (.pure' ha same)
      cases o
      · exact .pure' ha (by simp [charge, Phase.left])
      · exact .free ha (.modify' ha _) fun _ => .pure' ha (by simp [charge, Phase.left])
    · exact .pure' ha same
  | reveal k ctx msg cms sum =>
    rw [step, step]; split
    · rename_i e
      refine .ite (fun _ => .ite (fun _ => .free ha (kd_zero ha (onF_zero _)) fun _ => .free ha (kd_zero ha (noted_zero b ..)) fun _ =>
        .bind ha (c := n) (.up ha ?_) fun _ => .free ha (.modify' ha _) fun _ => .pure' ha ?_) (.pure' ha ?_)) (.pure' ha same)
      · exact .bind ha (c := 0) (.same ha law_eq (calls_sample _)) fun _ => .bind ha (.sample ha hn) fun _ => .pure' ha (by simp)
      · simp only [charge, Front.put, sum_set _ e, Phase.left, List.length_cons]; push_cast; linarith
      · simp [charge_put _ _ _ e, Phase.left]
    · exact .pure' ha same
  | flag k sds =>
    rw [step, step]; split
    · rename_i i gid _ _ e
      have gone : 0 ≤ charge n t (2 * (G.r.N * c)) (s.put k i gid .spent) - charge n t (2 * (G.r.N * c)) s - t := by
        simp only [charge_put _ _ _ e, Phase.left]; linarith
      refine .free ha (kd_zero ha (kc_each_zero fun _ => opens_zero b ..)) fun _ => .ite (fun _ =>
        .free ha (kd_zero ha (kc_each_zero fun _ => kc_each_zero fun _ => ?_)) fun _ => .free ha (kd_zero ha (kc_each_zero fun _ =>
          .up (steer_zero ..))) fun _ => .free ha (kd_zero ha (noted_zero b ..)) fun _ => .bind ha (c := t) (.up ha ?_) fun o => ?_)
        (.pure' ha (by linarith))
      · exact ask_zero b _
      · refine .bind ha (c := 0) (.same ha law_eq (calls_sample _)) fun ok => ?_
        cases ok
        · exact .pure' ha (by simpa using t0)
        · exact .map ha _ ((Dear.sample ha ht).mono fun _ => by simp)
      · cases o
        · exact .pure' ha gone
        · exact .free ha (.modify' ha _) fun _ => .pure' ha (by simp only [charge_put _ _ _ e, Phase.left]; linarith)
    · exact .pure' ha same
  | respond k want =>
    rw [step, step]; split
    · rename_i i gid _ _ _ _ _ e
      have gone : charge n t (2 * (G.r.N * c)) (s.put k i gid .spent) - charge n t (2 * (G.r.N * c)) s = 2 * (G.r.N * c) := by
        simp [charge_put _ _ _ e, Phase.left]
      refine .ite (fun w => .bind ha (.each ha (c := fun j => if j ∈ want then G.r.N * c else 0) fun j => ?_) fun _ => .pure' ha ?_)
        (.pure' ha (m0.trans gone.ge))
      · split
        · split_ifs
          · exact .free ha (kd_zero ha (known_zero b ..)) fun _ => .map ha _ (kd_mask b ha c0 hc ..)
          · exact .pure' ha le_rfl
        · exact .pure' ha (by positivity)
      · rw [gone, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, sub_nonneg]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.2.1) (by positivity)
    · exact .pure' ha same
end AllLive.Proof.Ex
