import Adaptive.Tables.Proof.CellBlind
import Adaptive.Tables.Proof.WeakTop
/-! # Theorem K1 over cells -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (pr pr_nonneg)
open scoped ENNReal
section
variable {K G α : Type} {RG : G → Type} {M : Box K} {E : Env G RG} {A : M.Player RG α} {a : G → Bool}
  {q d h : ℕ} (hA : A.Meets strings (Law.Plain (queried a) · 1) q d h) (hE : Tabled E a)
  {pS pT : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {hit : M.State → M.Call G → Prop}
abbrev gfound (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (hit : M.State → M.Call G → Prop)
    (E : Env G RG) (A : M.Player RG α) (w : ℝ) : ℝ := Weak.found (game pt α) E () A hit (fun _ _ => False) w
abbrev gcalls (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (hit : M.State → M.Call G → Prop)
    (E : Env G RG) (A : M.Player RG α) (w : ℝ) : ℝ := Weak.calls (game pt α) E () A hit (fun _ _ => False) w
abbrev gout (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (hit : M.State → M.Call G → Prop)
    (E : Env G RG) (A : M.Player RG α) (w : ℝ) (V : Verdict α → Prop) : ℝ := Weak.outcome (game pt α) E () A hit (fun _ _ => False) w V
include hA hE
omit hA hE in
theorem gcost_pt (pt) {s : ℝ} (hs : 0 < s) {J : ℕ} {B W : ℝ} (hW : 0 ≤ W)
    (hF : Passes s J fun y => gfound pt hit E A (Real.tanh y) ≤ B + 4 * Real.exp (2 * y) * W) :
    Weak.cost (game pt α) E () A hit (fun _ _ => False) d s J ≤ reach s J d B W :=
  cost_reach (F := fun y => gfound pt hit E A (Real.tanh y)) hs d hW hF
theorem gwalk_pt (pt) {s : ℝ} (hs : 0 < s) {J : ℕ} {B W : ℝ} (hW : 0 ≤ W)
    (hF : Passes s J fun y => gfound pt hit E A (Real.tanh y) ≤ B + 4 * Real.exp (2 * y) * W) {V : Verdict α → Prop}
    (hV : ¬ V (.found true)) : |√(gout pt hit E A 1 V) - √(gout pt hit E A 0 V)| ≤ reach s J d B W :=
  ((Complex.abs_re_le_norm _).trans (Weak.sharp _ _ _ _ _ _ _ _ (game pt α) E () A (queried a) strings a 1 q d h (fits_pt hA hE pt)
    hit (fun _ _ => False) s J V hV hs).1).trans (gcost_pt pt hs hW hF)
/-- At full tests the two games are one. -/
theorem gzero_eq (agr : ∀ s c, ¬ hit s c → plain pS RG c s = plain pT RG c s) (V : Verdict α → Prop) : gout pS hit E A 0 V = gout pT hit E A 0 V := by
  have En (pt) := (Weak.ends _ _ _ _ _ _ _ _ (game pt α) E () A (queried a) strings a 1 q d h (fits_pt hA hE pt) hit
    (fun _ _ => False) (fun _ => True) (fun _ _ h => h.elim)).2.1 V
  refine (En pS).trans (Eq.trans ?_ (En pT).symm)
  exact Puncture.blinded _ _ _ _ _ _ _ _ (game pT α) E () A (queried a) strings a 1 q d h (fits_pt hA hE pT)
    (game pS α).host hit (fun _ _ => False) V
    (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) fun s y hy _ => agr s y hy
/-- With no test the run is the game up to classical finds. -/
theorem gone_ends (pt) (P : α → Prop) : gout pt hit E A 1 (fun v => ∃ b, v = .done b ∧ P b) ≤ Box.chance pt E A P ∧
    Box.chance pt E A P ≤ gout pt hit E A 1 (fun v => ∃ b, v = .done b ∧ P b) + gcalls pt hit E A 1 ∧
    gout pt hit E A 1 (fun v => (∃ b, v = .done b ∧ P b) ∨ v = .found false) =
      gout pt hit E A 1 (fun v => ∃ b, v = .done b ∧ P b) + gcalls pt hit E A 1 := by
  have En := Weak.ends _ _ _ _ _ _ _ _ (game pt α) E () A (queried a) strings a 1 q d h (fits_pt hA hE pt) hit
    (fun _ _ => False) P (fun _ _ h => h.elim)
  refine ⟨En.2.2.2.1, En.2.2.2.2.1.trans (add_le_add le_rfl (stops_le_calls (i := ()) (fits_pt hA hE pt) hit zero_le_one le_rfl)),
    pr_apart _ ?_⟩
  rintro _ ⟨b, rfl, -⟩ u; cases u
/-- One side, from bounds on the finds in layers along the walk, and on classical finds and clashes. -/
theorem gcore_one (agr : ∀ s c, ¬ hit s c → plain pS RG c s = plain pT RG c s)
    (real : ∀ P, Box.chance State.point E A P ≤ Box.chance pS E A P + badness M ∧ Box.chance pS E A P ≤ Box.chance State.point E A P + badness M)
    {s : ℝ} (hs : 0 < s) {J : ℕ} {B W Λ : ℝ} (hW : 0 ≤ W)
    (hF : Passes s J fun y => gfound pS hit E A (Real.tanh y) ≤ B + 4 * Real.exp (2 * y) * W)
    (hC : gcalls pS hit E A 1 + M.clashes ≤ Λ) (P : α → Prop) :
    Box.chance State.point E A P ≤ (√(Weak.event (game pT α) E () A hit (fun _ _ => False) 0 P) + reach s J d B W) ^ 2 +
      Λ + Fintype.card M.E * M.fails + M.twins := by
  have wk := (abs_sub_le_iff.1 (gwalk_pt hA hE pS hs hW hF (V := fun v => ∃ b, v = .done b ∧ P b) (by simp))).1
  rw [gzero_eq hA hE agr] at wk
  have sq := le_sq_of_sqrt (a := gout pS hit E A 1 fun v => ∃ b, v = .done b ∧ P b) (pr_nonneg _ _) (sub_le_iff_le_add'.1 wk)
  have en := (gone_ends (hit := hit) hA hE pS P).2.1
  have ps := (real P).1
  have bad : badness M ≤ M.clashes + Fintype.card M.E * M.fails + M.twins := badness_le
  change _ ≤ (√(gout pT hit E A 0 fun v => ∃ b, v = .done b ∧ P b) + _) ^ 2 + _ + _ + _
  linarith
/-- Both sides, from bounds on the finds in layers in both games, and on classical finds in the table game and clashes. -/
theorem gcore_both (agr : ∀ s c, ¬ hit s c → plain pS RG c s = plain pT RG c s)
    (real : ∀ P, Box.chance State.point E A P ≤ Box.chance pS E A P + badness M ∧ Box.chance pS E A P ≤ Box.chance State.point E A P + badness M)
    {s : ℝ} (hs : 0 < s) {J : ℕ} {B W Λ : ℝ} (hW : 0 ≤ W)
    (hF : Passes s J fun y => gfound pS hit E A (Real.tanh y) ≤ B + 4 * Real.exp (2 * y) * W)
    (hF' : Passes s J fun y => gfound pT hit E A (Real.tanh y) ≤ B + 4 * Real.exp (2 * y) * W)
    (hC : gcalls pT hit E A 1 + M.clashes ≤ Λ) (P : α → Prop) :
    let x := reach s J d B W; let ε := Λ + Fintype.card M.E * M.fails + M.twins
    let p := Box.chance State.point E A P; let p' := Box.chance pT E A P
    √p ≤ √(p' + ε) + 2 * x ∧ √p' ≤ √(p + ε) + 2 * x ∧ |p - p'| ≤ 2 * x + ε := by
  intro x ε p p'
  have x0 : 0 ≤ x := reach_nonneg hs J d B W
  have two {V : Verdict α → Prop} (hV : ¬ V (.found true)) : |√(gout pS hit E A 1 V) - √(gout pT hit E A 1 V)| ≤ 2 * x ∧
      |gout pS hit E A 1 V - gout pT hit E A 1 V| ≤ 2 * x := by
    have th := Weak.twoHosts _ _ _ _ _ _ _ _ (game pT α) E () A (queried a) strings a 1 q d h (fits_pt hA hE pT)
      (game pS α).host hit (fun _ _ => False) s J V
      (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) agr
      (fun _ _ u => u.elim) hV hs
    have c : Weak.cost (game pT α) E () A hit (fun _ _ => False) d s J +
        Weak.cost (game pS α) E () A hit (fun _ _ => False) d s J ≤ 2 * x := by
      linarith [gcost_pt (d := d) pS hs hW hF, gcost_pt (d := d) pT hs hW hF']
    exact ⟨(abs_sub_comm _ _).trans_le (th.1.trans c), (abs_sub_comm _ _).trans_le (th.2.trans c)⟩
  have V₁ := two (V := fun v => (∃ b, v = .done b ∧ P b) ∨ v = .found false) (by simp)
  have V₀ := two (V := fun v => ∃ b, v = .done b ∧ P b) (by simp)
  obtain ⟨s1, s2, s3⟩ := gone_ends (hit := hit) hA hE pS P
  obtain ⟨e1, e2, e3⟩ := gone_ends (hit := hit) hA hE pT P
  obtain ⟨ps, sp⟩ := real P
  have bad : badness M ≤ M.clashes + Fintype.card M.E * M.fails + M.twins := badness_le
  have b0 : 0 ≤ badness M := pr_nonneg _ _
  have c0 : 0 ≤ gcalls pT hit E A 1 := pr_nonneg _ _
  have p0 : 0 ≤ p := pr_nonneg _ _
  have p0' : 0 ≤ p' := pr_nonneg _ _
  rw [s3, e3] at V₁
  generalize gout pS hit E A 1 (fun v => ∃ b, v = .done b ∧ P b) = a₁ at *
  generalize hb : gout pT hit E A 1 (fun v => ∃ b, v = .done b ∧ P b) = b₁ at *
  have b₁0 : 0 ≤ b₁ := hb ▸ pr_nonneg _ _
  have ps0 : 0 ≤ Box.chance pS E A P := pr_nonneg _ _
  have r1 := abs_sub_le_iff.1 V₁.1
  have r0 := abs_sub_le_iff.1 V₀.1
  have k1 := abs_sub_le_iff.1 V₁.2
  have k0 := abs_sub_le_iff.1 V₀.2
  refine ⟨?_, ?_, abs_sub_le_iff.2 ⟨by simp only [ε]; linarith, by simp only [ε]; linarith⟩⟩
  · have one : √(Box.chance pS E A P) ≤ √(b₁ + gcalls pT hit E A 1) + 2 * x :=
      (Real.sqrt_le_sqrt s2).trans (by linarith)
    refine (Real.sqrt_le_sqrt ps).trans ((root_add ps0 (add_nonneg b₁0 c0) b0 (by linarith) one).trans ?_)
    exact add_le_add (Real.sqrt_le_sqrt (by simp only [ε]; linarith)) le_rfl
  · have one : √b₁ ≤ √(p + badness M) + 2 * x := by
      have : √a₁ ≤ √(p + badness M) := Real.sqrt_le_sqrt (by linarith)
      linarith
    refine (Real.sqrt_le_sqrt e2).trans ((root_add b₁0 (add_nonneg p0 b0) c0 (by linarith) one).trans ?_)
    exact add_le_add (Real.sqrt_le_sqrt (by simp only [ε]; linarith)) le_rfl
end

variable {K G α : Type} {RG : G → Type} {M : Box K} (C : M.Cells)
theorem whole_agrees (s : M.State) (c : M.Call G) (hc : ¬ C.covered s c) :
    plain (fun s => symbols (C.whole s)) RG c s = plain (fun s => (C.whole s).entry) RG c s := by
  cases c with
  | hash p x =>
    have : symbols (C.whole s) p x = (C.whole s).entry p x := by
      unfold symbols; split_ifs with sp; · rfl
      refine Prod.ext (funext fun j => ?_) rfl
      cases hj : p j <;> simp only [State.entry, State.symbol, hj]
      rw [pick_congr fun e => ?_]
      refine ⟨fun u => ⟨by_contra fun w => hc ⟨sp, e, w, j, ?_, u.2.1⟩, u.2⟩, fun u => ⟨trivial, u.2⟩⟩
      rw [hj]; exact congrArg _ u.2.2.symm
    simp only [host]; rw [this]
  | _ => rfl
theorem serve_whole (p : Prog (M.Call G) (Call.Reply M RG) α) (s : M.State) (g : ¬ s.Tangled) :
    p.serve (plain symbols RG) s = p.serve (plain (fun s => symbols (C.whole s)) RG) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s g)
  | ask c k ih =>
    have e : plain symbols RG c s = plain (fun s => symbols (C.whole s)) RG c s := by
      have : symbols s = symbols (C.whole s) := (if_neg g).trans (if_neg g).symm
      cases c with
      | hash p x => simp only [host]; rw [this]
      | _ => rfl
    rw [Prog.serve, Prog.serve, e]
    exact bind_leaves (host_keeps _ _ _ c s) fun r u => ih r.1 r.2 (by simpa only [State.Tangled, Distinct, u.1, u.2.1] using g)
theorem point_whole (E : Env G RG) (A : M.Player RG α) (P : α → Prop) :
    Box.chance State.point E A P ≤ Box.chance (fun s => symbols (C.whole s)) E A P + badness M ∧
    Box.chance (fun s => symbols (C.whole s)) E A P ≤ Box.chance State.point E A P + badness M := by
  have e (z : M.Coins) (g : ¬ Bad (start z)) : piece E A P State.point z = piece E A P (fun s => symbols (C.whole s)) z := by
    rw [piece_symbols E A P g, piece, piece, serve_whole C _ _ fun u => g (u.imp_right .inr)]
  exact ⟨le_badness E A P _ _ e, le_badness E A P _ _ fun z g => (e z g).symm⟩
theorem card_cells : ∑ γ, (Fintype.card (C.In γ) : ℝ) = Fintype.card M.E := by
  rw [← Nat.cast_sum, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv C.cell)]
theorem cell_sum {f : C.Γ → ℝ} {c : ℝ} (hf : ∀ γ, f γ ≤ Fintype.card (C.In γ) * c) : ∑ γ, f γ ≤ Fintype.card M.E * c :=
  (Finset.sum_le_sum fun γ _ => hf γ).trans (by rw [← Finset.sum_mul, card_cells])

variable [Fintype K] [Nonempty K] {E : Env G RG} {A : M.Player RG α} {a : G → Bool}
  {q d h : ℕ} (hA : A.Meets strings (Law.Plain (queried a) · 1) q d h) (hE : Tabled E a)
omit [Fintype K] [Nonempty K] in
theorem butC {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : pt ∈ [symbols, State.entry]) (γ : C.Γ) :
    ∃ pt₀, ∀ k, Frame (plain (fun s => pt (C.whole s)) RG) (plain pt₀ RG) (InvC C γ k) C.covered (C.exposes γ) (holdsC C γ k)
      (otherC C γ) (withKeys C · γ k) (C.wins γ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
  rcases hpt with rfl | rfl
  · exact ⟨symbolsC C γ, fun k => frameC k (symbolsC_keys · k) fun s c i u => symbolsC_agrees i c u⟩
  · exact ⟨entryC C γ, fun k => frameC k (entryC_keys · k) fun s c i _ => entryC_agrees i c⟩
include hA hE
theorem cfinds_adv {pt} (hpt : pt ∈ [symbols, State.entry]) (cl : Bool) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    gfound (fun s => pt (C.whole s)) C.covered E A w + (if cl then gcalls (fun s => pt (C.whole s)) C.covered E A w else 0) + M.clashes ≤
      ∑ γ, C.advantage pt E A γ cl w + ∑ γ, C.accepts pt E A γ cl w false := by
  refine (cfinds C hA hE (regular_of hpt) cl h0 h1).trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun γ _ => (sub_add_cancel _ _).symm
theorem cwalk {pt} (hpt : pt ∈ [symbols, State.entry]) {s : ℝ} (hs : 0 < s) {J : ℕ} {B : ℝ} (hB : C.Walks pt E A s J B) :
    Passes s J fun y => gfound (fun s => pt (C.whole s)) C.covered E A (Real.tanh y) ≤
      B + Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K +
        4 * Real.exp (2 * y) * (Fintype.card M.E * q * (M.ν / Fintype.card K)) := by
  have one (y : ℝ) (hy : 0 ≤ y) (h1 : ∑ γ, C.advantage pt E A γ false (Real.tanh y) ≤ B) :
      gfound (fun s => pt (C.whole s)) C.covered E A (Real.tanh y) ≤ B + Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K +
        4 * Real.exp (2 * y) * (Fintype.card M.E * q * (M.ν / Fintype.card K)) := by
    have w0 := Weak.tanh_nonneg' hy
    have w1 := Weak.tanh_lt_one' y
    have := cfinds_adv C hA hE hpt false w0 w1.le
    have c0 : 0 ≤ M.clashes := pr_nonneg _ _
    have bl := cell_sum C fun γ => by
      obtain ⟨pt₀, F⟩ := butC (RG := RG) C hpt γ
      exact cblind_linear hA hE (regular_of hpt) w0 w1.le (div_nonneg (by linarith) (by linarith)) le_rfl
        fun E' g x₀ z u hs => (F u).lay (tab E' g) (sure E' g) (hA.2 _) A.start x₀ hs w0 w1
    rw [mul_div_assoc, Weak.ratio_tanh] at bl
    rw [if_neg Bool.false_ne_true] at this
    have e : (Fintype.card M.E : ℝ) * ((Fintype.card M.E - 1) / Fintype.card K + (4 * Real.exp (2 * y) * (q * (M.ν / Fintype.card K)) +
        0 * (h * (M.ν / Fintype.card K)))) = Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K +
        4 * Real.exp (2 * y) * (Fintype.card M.E * q * (M.ν / Fintype.card K)) := by ring
    linarith
  exact ⟨fun j hj => one _ (by positivity) (hB.1 j hj), one _ (by positivity) hB.2⟩
theorem ccalls {pt} (hpt : pt ∈ [symbols, State.entry]) {B Λ : ℝ} (hB : C.AtCalls pt E A B)
    (hC : ∑ γ, C.accepts pt E A γ true 1 false ≤ Λ) : gcalls (fun s => pt (C.whole s)) C.covered E A 1 + M.clashes ≤ B + Λ := by
  have := cfinds_adv C hA hE hpt true zero_le_one le_rfl
  have f0 : 0 ≤ gfound (fun s => pt (C.whole s)) C.covered E A 1 := pr_nonneg _ _
  rw [if_pos rfl] at this
  unfold Cells.AtCalls at hB
  linarith
variable {γ : C.Γ} {m : ℕ} (hm : ∀ s (c : M.Call G),
  ∑' u, funs (C.In γ) K u * Textbook.ind (fun u => holdsC C γ u s c) u ≤ m * ((Fintype.card K : ℝ≥0∞)⁻¹ * M.ν))
include hm in
theorem calls_share : C.accepts symbols E A γ true 1 false ≤ Fintype.card (C.In γ) * ((Fintype.card M.E - 1) / Fintype.card K) +
    m * (√(h * (M.ν / Fintype.card K)) + 2 * √(d * q * (M.ν / Fintype.card K))) ^ 2 := by
  obtain ⟨pt₀, F⟩ := butC (RG := RG) C (pt := symbols) (by simp) γ
  set μ : ℝ := M.ν / Fintype.card K
  set r : ℝ := (m : ℝ)
  have μ0 : 0 ≤ μ := by positivity
  have r0 : 0 ≤ r := by positivity
  set Z := C.accepts symbols E A γ true 1 false - Fintype.card (C.In γ) * ((Fintype.card M.E - 1) / Fintype.card K)
  have lin (τ : ℝ) (hτ : 0 < τ) : Z ≤ (1 + τ) * (r * (h * μ)) + (1 + 1 / τ) * (r * (4 * (d * q * μ))) := by
    have := Textbook.limit (x := Z) (y := (1 + τ) * (r * (h * μ))) (z := (1 + 1 / τ) * (r * (4 * (q * μ)))) (d := d) (by positivity)
      fun x hx => by
        have := cblind_share hA hE hm regular_symbols zero_le_one le_rfl (by positivity) (by positivity)
          fun E' g x₀ z u hs => (F u).calls (tab E' g) (sure E' g) (hA.2 _) A.start x₀ hs hτ hx
        change _ ≤ _ + r * ((1 + 1 / τ) * (4 * (x + d)) * (q * μ) + (1 + τ) * (h * μ)) at this
        simp only [Z]; linarith
    linarith
  have rt := sqrt_le_of_linear (x := Z) (by positivity) (by positivity) lin
  rw [Real.sqrt_mul r0, Real.sqrt_mul r0, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp, ← mul_add] at rt
  have : Z ≤ r * (√(h * μ) + 2 * √(d * q * μ)) ^ 2 := by
    by_cases z0 : 0 ≤ Z
    · rw [← Real.sq_sqrt z0, ← Real.sq_sqrt r0, ← mul_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) rt 2
    · exact (not_le.1 z0).le.trans (by positivity)
  simp only [Z] at this; linarith
include hm in
theorem guess_share : C.accepts State.entry E A γ true 1 false ≤
    Fintype.card (C.In γ) * ((Fintype.card M.E - 1) / Fintype.card K) + m * (h * (M.ν / Fintype.card K)) :=
  (cblind_share hA hE hm regular_entry (pt₀ := entryC C γ) zero_le_one le_rfl le_rfl zero_le_one fun E' g x₀ z u hs =>
    (frameC u (entryC_keys · u) fun s c i _ => entryC_agrees i c).guess (tab E' g) (sure E' g) (hA.2 _) A.start x₀ hs
      fun s c i => entryC_agrees i c).trans (le_of_eq (by ring))
theorem cblind_calls (γ : C.Γ) : C.accepts symbols E A γ true 1 false ≤ Fintype.card (C.In γ) * ((Fintype.card M.E - 1) / Fintype.card K +
    (√(h * (M.ν / Fintype.card K)) + 2 * √(d * q * (M.ν / Fintype.card K))) ^ 2) :=
  (calls_share C hA hE fun s c => share_holdsC s c).trans_eq (mul_add _ _ _).symm
theorem cblind_guess (γ : C.Γ) : C.accepts State.entry E A γ true 1 false ≤
    Fintype.card (C.In γ) * ((Fintype.card M.E - 1) / Fintype.card K + h * (M.ν / Fintype.card K)) :=
  (guess_share C hA hE fun s c => share_holdsC s c).trans_eq (mul_add _ _ _).symm
omit hA hE

theorem cone : COne := by
  intro K G α RG _ _ M E A a q d h hA hE C s J B P hs hB hB' n μ B' p₀
  have := gcore_one hA hE (whole_agrees C) (point_whole C E A) hs (by positivity) (cwalk C hA hE (by simp) hs hB)
    (ccalls C hA hE (by simp) hB' (cell_sum C (cblind_calls C hA hE))) P
  exact this.trans (le_of_eq (by simp only [B', p₀, n, μ]; ring))
theorem cboth : CBoth := by
  intro K G α RG _ _ M E A a q d h hA hE C s J B P hs hB hB' hB'' n μ B'
  have := gcore_both hA hE (whole_agrees C) (point_whole C E A) hs (by positivity) (cwalk C hA hE (by simp) hs hB)
    (cwalk C hA hE (by simp) hs hB') (Λ := B' + n * h * μ)
    ((ccalls C hA hE (by simp) hB'' (cell_sum C (cblind_guess C hA hE))).trans (le_of_eq (by simp only [B', n, μ]; ring))) P
  exact this
end Adaptive.Tables
