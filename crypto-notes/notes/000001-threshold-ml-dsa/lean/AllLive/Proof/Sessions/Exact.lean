import AllLive.Proof.Sessions.ExactStep
/-! # Exacts: exact nonces, rounded normal pads and uniform masks, in one step of order `2^14` -/
noncomputable section
namespace AllLive.Proof.Ex
open Classical Common Common.Hop Common.Hop.Moment Function
open Finset hiding image
open scoped ENNReal
variable {G : Setting} {Q α β : Type} {R : Q → Type}

/-! ## The cap on bindings -/
def Capped (s : Front G) : Prop := ∀ i, s.bound.countP (·.1 = i) ≤ G.qs
theorem length_eq_sum (l : List (Binding G)) : l.length = ∑ i, l.countP (·.1 = i) := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.countP_cons, sum_add_distrib, ih]
theorem Capped.length {s : Front G} (h : Capped s) : s.bound.length ≤ G.r.N * G.qs := by
  rw [length_eq_sum]; exact (sum_le_sum fun i _ => h i).trans (by simp)
structure KL (P : α → Prop) (p : KS G R α) : Prop where run : ∀ K, Leaves (fun r => P r.1) (p K)
theorem KL.pure' {P : α → Prop} {x : α} (h : P x) : KL P (pure x : KS G R α) := ⟨fun _ => h⟩
theorem KL.after {P : β → Prop} {p : KS G R α} {f : α → KS G R β} (h : ∀ x, KL P (f x)) : KL P (p >>= f) :=
  ⟨fun K => leaves_bind (p := p K) (leaves_true _) fun r _ => (h r.1).run r.2⟩
theorem KL.map {P : β → Prop} {p : KS G R α} {f : α → β} (h : ∀ x, P (f x)) : KL P (f <$> p) := .after fun x => .pure' (h x)
theorem KL.ite {P : α → Prop} {b : Prop} {_ : Decidable b} {p q : KS G R α} (h : b → KL P p) (h' : KL P q) :
    KL P (if b then p else q) := by split_ifs with c; exacts [h c, h']
theorem capped_step (m : Sim G R) (b x) {s : Front G} (h : Capped s) : KL (fun y => Capped y.2) (step m b x s) := by
  cases x with
  | deal ek => rw [step]; exact .ite (fun _ => .pure' h) (.ite (fun _ => .map fun _ => h) (.pure' h))
  | load i p =>
    rw [step]; split
    · exact .ite (fun _ => .map fun _ => h) (.pure' h)
    · exact .pure' h
  | commit i =>
    rw [step]; split
    · refine .ite (fun _ => .after fun o => ?_) (.pure' h)
      cases o
      · exact .pure' h
      · exact .after fun _ => .pure' h
    · exact .pure' h
  | reveal k ctx msg cms sum =>
    rw [step]; split
    · refine .ite (fun room => .ite (fun _ => .after fun _ => .after fun _ => .after fun _ => .after fun _ => .pure' fun j => ?_)
        (.pure' h)) (.pure' h)
      rename_i i _ _ _ _ _ _ _ _
      simp only [Front.put, List.countP_cons, decide_eq_true_eq]
      split_ifs with e
      · exact e ▸ room
      · exact h j
    · exact .pure' h
  | flag k sds =>
    rw [step]; split
    · refine .after fun _ => .ite (fun _ => .after fun _ => .after fun _ => .after fun _ => .after fun o => ?_) (.pure' h)
      cases o
      · exact .pure' h
      · exact .after fun _ => .pure' h
    · exact .pure' h
  | respond k want =>
    rw [step]; split
    · exact .ite (fun _ => .after fun _ => .pure' h) (.pure' h)
    · exact .pure' h

/-! ## The step -/
abbrev Tb (G : Setting) := Tab (Low.Ans (G := G))
def hostL (e : Bool) (x : Ora G.r G.κ ⊕ Req G) (s : All G × Tb G) : PMF (Reply G x × All G × Tb G) :=
  (lazyT (Low.law e) (reply (redrawn true e) x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def finL (e : Bool) (o : Output) (s : All G × Tb G) : ℝ≥0∞ := lazy (Low.law e) (final (redrawn true e) true o s.1) s.2 true
theorem valued_stored (σ) (e : Bool) (A : Adversary G) : ENNReal.ofReal ((stored σ e (redrawn true e) true).chance A) =
    avg (lazyT (Low.law e) (begin σ) fun _ => none) fun y => val (hostL e) (finL e) (A y.1.1) (y.1.2, y.2) := by
  have r := (plays.1 _ · (Low.Ans (G := G)) |>.1)
  have h : (stored σ e (redrawn true e) true).law = hostL e := by
    funext x s; exact congrArg (fun p => (lazyT (Low.law e) p s.2).map _) (r _ _)
  have f : (stored σ e (redrawn true e) true).fin = finL e := by
    funext o s; exact congrArg (fun p => lazy (Low.law e) p s.2 true) (r _ _)
  rw [valued, h, f]
  exact congrArg (fun p => avg (lazyT (Low.law e) p fun _ => none) _) (r _ _)
theorem finL_eq : finL (G := G) false = finL true := by
  funext o s
  have c : Law.Calls isMk (final (rough G) true o s.1) 0 := calls_map _ ((onF_zero _).run _)
  simp only [finL, lazy_eq_map, lazyT_same law_eq c]; rfl

theorem _root_.AllLive.Proof.exacts : Exacts := by
  intro hS hM G A ok _ σ
  have ha : (1 : ℝ) < 16384 := by norm_num
  have θ : (0 : ℝ) < 1 - 1 / 16384 := by norm_num
  set x : ℝ := 2816 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ) with hx
  set n : ℝ := G.r.K * (16384 * x) with hn
  set t : ℝ := 16384 * (G.r.K * (3 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ) + 1 / 2 ^ 91)) with ht
  set c : ℝ := 16384 * (1280 * 2 ^ (-105.1 : ℝ)) with hc
  have ⟨n0, t0, c0⟩ : 0 ≤ n ∧ 0 ≤ t ∧ 0 ≤ c := by refine ⟨?_, ?_, ?_⟩ <;> positivity
  have mn : moment 16384 (each G.r.K fun _ => sampLaw (32 * G.r.V, 1) (G.r.V, 1)) (each G.r.K fun _ => nonceLaw G.r) 1 ≤ ex n := by
    refine (moment_each ha ..).trans ((prod_le_prod' fun _ _ => (hS G.r ok).1).trans (le_of_eq ?_))
    rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  let F (s : All G × Tb G) : ℝ := charge n t (2 * (G.r.N * c)) s.1.2.1
  have host (y) (s : All G × Tb G) : moment 16384 (hostL false y s) (hostL true y s) (fun r => .ofReal (Real.exp (F s - F r.2))) ≤ 1 := by
    refine (moment_map ha ..).trans ?_
    have d : Dear 16384 (Low.law false) (Low.law true) (reply (rough G) y s.1) (reply (exact G) y s.1)
        fun r => charge n t (2 * (G.r.N * c)) r.2.2.1 - F s := by
      rcases y with (y | y) | y
      · exact .map ha _ ((Dear.same ha law_eq (calls_call _ le_rfl)).mono fun _ => (sub_self _).ge)
      · exact .map ha _ ((Dear.same ha law_eq (reads_zero ..)).mono fun _ => (sub_self _).ge)
      · exact .map ha _ ((kd_step s.1.1 ha n0 t0 c0 mn (hS G.r ok).2 hM y s.1.2.1).run s.1.2.2)
    simpa only [neg_sub] using d s.2
  rw [show (1 - 1 / 2 ^ 14 : ℝ) = 1 - 1 / 16384 by norm_num,
    ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (chance_nonneg _ _) _)),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_rpow_of_nonneg (chance_nonneg _ _) θ.le,
    valued_stored, valued_stored, lazyT_same law_eq (calls_begin σ), finL_eq]
  refine le_trans ?_ (mul_le_mul_right (jensen _ _ θ (by norm_num)) _)
  rw [avg, avg, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ (lazyT (Low.law true) (begin σ : L G _) fun _ => none).support
  swap; · rw [(PMF.apply_eq_zero_iff _ y).2 hy]; simp
  have y0 : y.1.2.2.1 = ⟨false, none, fun _ => none, [], []⟩ :=
    leaves_of_path (P := fun r : Input G × All G => r.2.2.1 = ⟨false, none, fun _ => none, [], []⟩) (t := begin σ)
      (fun _ _ _ => rfl) y hy
  rw [mul_left_comm]
  refine mul_le_mul_right ((((renyiTools 16384 ha).2.2.2.2 _ _ _ _ _ _ F (fun s => Capped s.1.2.1) (fun z s h r hr => ?_)
    (fun z s _ => host z s) _ (A y.1.1) (y.1.2, y.2) (fun _ _ => PMF.coe_le_one _ _) (fun i => by rw [y0]; simp)).2
    (G.r.N * G.qs * (n + t + 2 * (G.r.N * c))) fun s hs => ?_).trans (le_of_eq ?_)) _
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine leaves_of_path (P := fun r : Reply G z × All G => Capped r.2.2.1) ?_ r' hr'
    rcases z with (z | z) | z
    · exact leaves_map _ fun _ => h
    · exact leaves_map _ fun _ => h
    · exact leaves_bind ((capped_step _ _ z h).run _) fun _ a => a
  · have l : (s.1.2.1.bound.length : ℝ) ≤ G.r.N * G.qs := by exact_mod_cast hs.length
    have p : 0 ≤ (s.1.2.1.states.map fun x => x.2.2.left t (2 * (G.r.N * c))).sum := List.sum_nonneg fun v hv => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
      cases u.2.2 <;> simp only [Phase.left] <;> positivity
    have := mul_le_mul_of_nonneg_right l (show 0 ≤ n + t + 2 * (G.r.N * c) by positivity)
    simp only [F, charge, y0, List.length_nil, List.map_nil, List.sum_nil]; push_cast; linarith
  · congr 3
    rw [hn, ht, hc, hx]; unfold Λs Setting.qa; ring
end AllLive.Proof.Ex
