import Adaptive.Tables.Witness.Cells
import Adaptive.Tables.Proof.PhaseTop
import Quantum.Witness.HideVec
/-! # Phases on a box with two encapsulations: premises that are met, and a cut that must be counted -/
noncomputable section
namespace Adaptive.Tables.Witness
open Classical Common Quantum Quantum.Puncture Reset Box Function Hiding.Wit
open scoped ENNReal
variable {K : Type} [Fintype K] [Nonempty K]

/-- Each encapsulation is a cell. -/
abbrev apiece (K : Type) [Fintype K] [Nonempty K] : (pair K).Cells := ⟨Bool, id, fun _ => (), fun _ => rfl⟩
/-- An idle layer, a corruption of the second sender, and an honest query under the first secret. Then one quantum query
with the string that f takes from the public data turns a sign if the two answers differ, and a test reads the sign. -/
def turner (f : (pair K).Public → K) : (pair K).Player None Prop := ⟨regs 2, vec (flat 2), fun pub =>
  .layer {0} (fun _ => .ret 0) <| .ask (.sender true) fun _ => .ask (.hash (fun _ => .sent false) ()) fun y =>
    .layer {0} (fun x => .ask (.hash (fun _ => .str (f pub)) ()) fun y' => .ret (if x = 1 ∧ y ≠ y' then 1 else 0)) <|
      .act 1 (test (vec (flat 2))) fun i => .ret (i = 0)⟩
/-- A player that guesses a fixed string makes one cut, and meets the premises of POne and PBoth with B = 2/|K| and B' = 0.
With 2^20 keys the bound y + ε of PBoth is below 1/50. -/
def MetPhases : Prop := let K := Fin (2 ^ 20); ∀ k : K, let A := turner fun _ => k
  A.Meets strings (Law.Plain (queried fun _ => true) · 1) 2 2 0 ∧ (pair K).Few 2 ∧ (apiece K).targets 2 = 2 ∧ Cuts A 1 ∧
  (apiece K).Phased .closed A 1 (2 / 2 ^ 20) ∧ (∀ pt ∈ [symbols, State.entry], (apiece K).AtCalls pt .closed A 0) ∧
  2 * √((2 * 1 + 1) * (2 / 2 ^ 20 + 2 * (√(0 * (1 / 2 ^ 20)) + 2 * √(2 * 2 * (1 / 2 ^ 20))) ^ 2)) +
    (0 + 2 * (2 - 1) / 2 ^ 20 + 2 * 0 * (1 / 2 ^ 20) + 2 * (pair K).fails + (pair K).twins) < 1 / 50
/-- A control. The player that reads the first secret from its ciphertext makes one cut before it uses the secret. The
family for F = 0 reads the bit at that cut and meets B = 2/|K|, and no classical call holds a string. The gap is 1/2,
while the bound is below 1/50 as above. For F = 1, PBoth forces B above 1/50. -/
def CutNeeded : Prop := let K := Fin (2 ^ 20); let A := turner (K := K) (·.2 false)
  A.Meets strings (Law.Plain (queried fun _ => true) · 1) 2 2 0 ∧ Cuts A 1 ∧ ¬ Cuts A 0 ∧ (apiece K).Phased .closed A 0 (2 / 2 ^ 20) ∧
  (apiece K).AtCalls State.entry .closed A 0 ∧ chance State.point .closed A id = 1 ∧
  chance (fun s => ((apiece K).whole s).entry) .closed A id = 1 / 2 ∧ ∀ B, (apiece K).Phased .closed A 1 B → 1 / 50 < B
def PhaseClaim : Prop := MetPhases ∧ CutNeeded

theorem turner_meets (f : (pair K).Public → K) : (turner f).Meets strings (Law.Plain (queried fun _ => true) · 1) 2 2 0 :=
  ⟨mass_flat, fun _ => ⟨fun _ => trivial, one_le_two, one_le_two, by simp [strings], fun _ => ⟨by simp [strings], fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_refl 1, le_refl 1, test_keeps mass_flat, fun _ => trivial⟩⟩⟩⟩
theorem turner_cuts (f : (pair K).Public → K) : Cuts (turner f) 1 ∧ ¬ Cuts (turner f) 0 := by
  have e : Exposure (M := pair K) (G := Empty) (.sender true) := .inl ⟨_, rfl⟩
  have n : ¬ Exposure (M := pair K) (G := Empty) (.hash (fun _ => .sent false) ()) := by rintro (⟨_, u⟩ | ⟨_, u⟩) <;> cases u
  refine ⟨fun i => ?_, fun u => ?_⟩
  · simp [turner, Phases.Tree.Cuts, e, n]
  · simpa [turner, Phases.Tree.Cuts, e] using u (fun _ => (), fun _ => Classical.arbitrary K)
/-- The secrets are uniform. -/
def EvenKeys (M : Box K) : Prop := ∀ φ : (M.E → K) → ℝ≥0∞, ∑' z, unif M.Coins z * φ (start z).key = ∑' g, unif (M.E → K) g * φ g
theorem even_pair : EvenKeys (pair K) := fun φ => (@sum_prod _ _ (_) _ (_) _ _).trans (psum_const _ (∑' g, _ * φ g))
/-- Then a value that reads the keys alone, but for an event δ on the public data, has near means for uniform keys in a cell
and for the true keys. -/
theorem keys_near {M : Box K} (hM : EvenKeys M) (C : M.Cells) (γ) {F : M.State → ℝ≥0∞} (φ : (M.E → K) → ℝ≥0∞) (δ : M.Public → ℝ≥0∞)
    (h : ∀ s : M.State, s.seen = ∅ → F s ≤ φ s.key ∧ φ s.key ≤ F s + δ s.pub) {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hδ : ∑' z, unif M.Coins z * δ (start z).pub ≤ .ofReal c)
    (e : ∀ real : Bool, ENNReal.ofReal (if real then x else y) = ∑' z, unif M.Coins z * ∑' u, funs (C.In γ) K u *
      F (withKeys C (start z) γ fun i => if real then (start z).key i else u i)) : |x - y| ≤ c := by
  have mean (real : Bool) : ∑' z, unif M.Coins z * ∑' u, funs (C.In γ) K u *
      φ (C.patch γ (fun i => if real then (start z).key i else u i) (start z).key) = ∑' g, unif (M.E → K) g * φ g := by
    cases real
    · exact (hM fun g => ∑' u, funs (C.In γ) K u * φ (C.patch γ u g)).trans ((wswap _ _ _).trans (sum_patch C γ φ))
    · simp only [if_true, patch_self, psum_const]; exact hM φ
  have two (r r' : Bool) : ENNReal.ofReal (if r then x else y) ≤ .ofReal (if r' then x else y) + .ofReal c := by
    rw [e, e]
    refine ((wsum_le fun z _ => wsum_le fun u _ => (h _ rfl).1).trans_eq ((mean r).trans (mean r').symm)).trans
      (le_trans ?_ (add_le_add le_rfl hδ))
    rw [← wsum_add]
    exact wsum_le fun z _ => (wsum_le fun u _ => (h (withKeys C (start z) γ fun i => if r' then (start z).key i else u i) rfl).2).trans_eq ((wsum_add _ _ _).trans (congrArg _ (psum_const _ (δ (start z).pub))))
  have a := two true false
  have b := two false true
  simp only [if_true, Bool.false_eq_true, if_false] at a b
  rw [← ENNReal.ofReal_add (by assumption) hc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at a b
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
/-- A state with the keys g. -/
def keyed (g : Bool → K) : (pair K).State := start (fun _ => (), g)
theorem run_turner (f : (pair K).Public → K) (P V γ) {s s' : (pair K).State} (hk : s.key = s'.key) (hs : s.seen = s'.seen)
    (hf : P = 0 ∨ f s.pub = f s'.pub) : runP (apiece K) P V (quits (apiece K) γ) ((turner f).tree s.pub) s 0 false =
      runP (apiece K) P V (quits (apiece K) γ) ((turner f).tree s'.pub) s' 0 false := by
  have e : Exposure (M := pair K) (G := Empty) (.sender true) := .inl ⟨_, rfl⟩
  rcases hf with rfl | hf
  · simp [runP, turner, Phases.phased, e, Prog.serve, Law.map_eq, Prog.bind]
  have n : ¬ Exposure (M := pair K) (G := Empty) (.hash (fun _ => .sent false) ()) := by rintro (⟨_, u⟩ | ⟨_, u⟩) <;> cases u
  show runP _ _ _ _ ((turner fun _ => f s.pub).tree s.pub) _ _ _ = runP _ _ _ _ ((turner fun _ => f s'.pub).tree s.pub) _ _ _
  rw [hf]
  simp [runP, turner, Phases.phased, e, n, Prog.serve, haltP, Cells.onHidden, State.Holds, Box.host, State.Allows, Prog.bind, Law.map_eq,
    Cells.onPoint, State.entry, State.symbol, Cells.whole, hk, hs]
theorem phased_turner (f : (pair K).Public → K) {F} (hf : F = 0 ∨ ∀ i i', f i = f i') :
    (apiece K).Phased .closed (turner f) F (2 / Fintype.card K) := fun P hP => by
  have one (V γ) : |(apiece K).lead .closed (turner f) P V γ| ≤ 1 / Fintype.card K := by
    refine keys_near even_pair (apiece K) γ (F := valP (apiece K) .closed (turner f) P V (quits (apiece K) γ))
      (fun g => (termOf (turner f) (hostsP (apiece K) P V) (haltP (apiece K) P V) (quits (apiece K) γ) P (keyed g)).val .closed
        fun _ => unif (pair K).Y) (Textbook.ind (¬ Distinct ·)) (fun s hs => ?_) (by positivity) ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (le_of_eq ?_) fun real => by
        rw [← phaser_eq (apiece K) (turner_meets f) still P V γ real]; cases real <;> rfl
    · have := run_turner f P V γ (s := s) (s' := keyed s.key) rfl hs (hf.imp (fun u => by omega) fun u => u _ _)
      have le := term_le Env.closed (turner f) (hostsP (apiece K) P V) (haltP (apiece K) P V) (quits (apiece K) γ) P (keyed s.key)
      unfold runP at this; unfold valP termOf at *; rw [this]
      by_cases u : Distinct s.pub
      · rw [if_neg (not_not.2 u)]; exact ⟨le_rfl, le_self_add⟩
      · rw [if_pos u, zero_add]; exact ⟨zero_le, le.trans (if_pos u).ge⟩
    · rw [← tw, twins, ofReal_pr]; rfl
  have two (V : Bool → Set Bool) : |∑ γ, (apiece K).lead .closed (turner f) P (V γ) γ| ≤ 2 / Fintype.card K :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun γ _ => one _ γ).trans_eq (by simp; ring))
  exact ⟨(le_abs_self _).trans (two _), fun _ => (neg_le_abs _).trans (two _)⟩
/-- With no test and no classical call that holds a string, the reduction at calls finds nothing. -/
theorem report_none {Q G α σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs} (E : (y : G) → ε → PMF (RG y × ε)) (val)
    {h : (x : Q) → σ → Prog G RG (R x × σ)} {hit stop : σ → Q → Prop} {c : Q → Bool} (hc : ∀ s x, hit s x → c x = true)
    {φ : Option (Set Q × σ) → ℝ≥0∞} (h₀ : φ none = 0) {t : Tree S Q R α} {ok q d} (ht : t.Caps c ok q d 0) (ψ s e) :
    fm E val (Weak.wreport h true hit stop 1 t s) φ ψ e = 0 := by
  induction t generalizing q d ψ s e with
  | ret a => simp [Weak.wreport, fm_ret, h₀]
  | draw p k ih =>
    refine ENNReal.tsum_eq_zero.2 fun b => ?_
    by_cases hb : p b = 0
    · rw [hb, zero_mul]
    · exact mul_eq_zero_of_right _ (ih b (ht b hb) ψ s e)
  | ask x k ih =>
    have cx : c x = false := by have := ht.1; cases hx : c x <;> simp_all
    rw [Weak.wreport, if_neg fun u => by simp [hc s x u] at cx]
    split_ifs
    · simp [fm_ret, h₀]
    · rw [fm_after]; exact ENNReal.tsum_eq_zero.2 fun r => mul_eq_zero_of_right _ (ih _ (by simpa using ht.2 r.1.1) _ _ _)
  | act m op k ih => rw [Weak.wreport, fm_act]; exact Finset.sum_eq_zero fun o _ => ih o (ht.2 o) _ s e
  | layer l f k ih => simp [fm_wreport_layer, ih ht.2.2.2, Weak.trial_one, Textbook.M, mass]
theorem calls_zero (f : (pair K).Public → K) {pt} (hpt : pt ∈ [symbols, State.entry]) : (apiece K).AtCalls pt .closed (turner f) 0 := by
  have zero (γ s) : cval (apiece K) .closed (turner f) pt γ true 1 s = 0 := by
    refine le_antisymm ((val_congr still _ (t' := ⟨.ret (), 0⟩) fun E hE g x => ?_).trans (by simp [Term.val, avg])) zero_le
    exact ((at_wreport (turner_meets f) hE (plain_pointwise _) _ _ zero_le_one le_rfl _ s _ g x).trans (report_none _ _
      (fun s c ⟨_, e, u⟩ => hidden_strings (apiece K) (V := Set.univ) ⟨e, trivial, u⟩) (if_neg id) ((turner_meets f).2 _) _ _ _)).trans_le zero_le
  refine (Finset.sum_eq_zero fun γ _ => ?_).le
  refine abs_nonpos_iff.1 (keys_near even_pair (apiece K) γ (F := fun s => if (apiece K).Clashes γ s then 1 else if Distinct s.pub then
    cval (apiece K) .closed (turner f) pt γ true 1 s else 0) (fun g => if (apiece K).Clashes γ (keyed g) then 1 else 0) 0
    (fun s _ => by rw [zero, ite_self]; exact ⟨le_rfl, le_self_add⟩) le_rfl ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by simp) fun real => ?_)
  rw [← caccepts_eq (apiece K) (turner_meets f) still (regular_of hpt) zero_le_one le_rfl γ real]; cases real <;> rfl
/-- The player wins if its two queries read the same answer. -/
theorem piece_turner {Z : Type} (pt : (pair K).State → (Fin 1 → (pair K).Place) → Unit → Z) (f : (pair K).Public → K) (z) :
    let s : (pair K).State := { start z with seen := insert true (start z).seen }
    piece .closed (turner f) id pt z = if pt s (fun _ => .sent false) () = pt s (fun _ => .str (f s.pub)) () then 1 else 1 / 2 := by
  intro s
  have pw : Law.Pointwise (queried fun _ : Empty => true) (Sum.elim (fun _ => true) fun _ => true) 1 (plain pt None) :=
    host_pointwise _ _ _ fun x => x.elim
  let a := pt s (fun _ => .sent false) (); let b := pt s (fun _ => .str (f s.pub)) ()
  have ev : ((turner f).tree (start z).pub).Every (Stays (plain pt None)) :=
    ⟨fun _ => stays_plain (j := 0) pw trivial, fun _ _ => ⟨fun _ => stays_plain pw (j := 1) ⟨rfl, one_pos, fun _ => trivial⟩, fun _ => trivial⟩⟩
  have at' (E : Env Empty None) (hE : Still (fun _ => true) E.answer) (g : Z → Bool) (x) : Term.at E (V := fun _ => Bool)
      ⟨(((turner f).shadow (start z).pub).serve (plain pt None) (start z)).bind fun r => .ret r.1, Textbook.ind id⟩ g x =
      Term.at E (V := fun _ => Bool) ⟨.ask (.inr a) fun y => .ask (.inr b) fun y' => .ret ((some y : Option Bool) = some y'), Textbook.ind id⟩ g x := by
    rw [Attacker.shadow, shadow_serve_eq (fun a _ => .ret a) ev]
    refine (at_shadow E hE (caps_serve _ ((turner_meets f).2 _) (fun f s u => plain_served pw u s) _) (turner_meets f).1 _ g x).trans ?_
    have z₀ : (fun _ : Fin 2 => sure (S := regs 2) E g x (.ret 0)) = fun y => if (fun _ => false) y then 1 else 0 :=
      funext fun _ => Phases.sure_of _ rfl
    have z₁ : (fun y : Fin 2 => sure (S := regs 2) E g x (.ask (.inr b) fun v => .ret (if y = 1 ∧ some (g a) ≠ some v then 1 else 0))) =
        fun y => if decide (y = 1 ∧ g a ≠ g b) then 1 else 0 := funext fun y => Phases.sure_of _ (by simp [lawWith, tab])
    simp only [turner, Tree.serve, Prog.serve, Box.host, State.Allows, implies_true, if_true, after_ret, after_ask, fm_layer, Law.map_eq, Prog.bind]
    have ask (k : Bool → Tree (regs 2) (Empty ⊕ Z) (Two None fun _ => Bool) Prop) (φ ψ) :
        fm (tab E g) (sure E g) (.ask (.inr a) k) φ ψ x = fm (tab E g) (sure E g) (k (g a)) φ ψ x :=
      Telling.tsum_pure (g a, x) fun r => fm (tab E g) (sure E g) (k r.1) φ ψ r.2
    refine (ask _ _ _).trans ?_
    erw [fm_layer, z₀, z₁, shift_vec, shift_vec, fm_act, Fin.sum_univ_two, fm_ret, fm_ret, Textbook.M, test_vec_zero]
    have rhs : Term.at E (V := fun _ => Bool) ⟨.ask (.inr a) fun y => .ask (.inr b) fun y' => .ret ((some y : Option Bool) = some y'),
        Textbook.ind id⟩ g x = if g a = g b then 1 else 0 := by
      simp only [Term.at, Quantum.mean, lawWith, tab, PMF.pure_bind]
      exact (Telling.tsum_pure _ _).trans (by simp [Textbook.ind])
    rw [rhs]
    by_cases u : g a = g b
    · have := sum_flat_sq (M := 2)
      simp only [sq] at this
      simp [Textbook.ind, u, this]
    · simp [Textbook.ind, u, Hiding.Wit.flat]
  refine Eq.trans (le_antisymm (val_congr still _ fun E hE g x => (at' E hE g x).le) (val_congr still _ fun E hE g x => (at' E hE g x).ge)) ?_
  exact (two_reads a b).trans (by simp [a, b])
theorem few_two : (pair K).Few 2 ∧ (apiece K).targets 2 = 2 := ⟨(psizes K _ (apiece K)).1, (psizes K _ (apiece K)).2.1⟩
theorem big : (Fintype.card (Fin (2 ^ 20)) : ℝ) = 2 ^ 20 := by rw [Fintype.card_fin]; norm_num
theorem metPhases : MetPhases := fun k => by
  refine ⟨turner_meets _, few_two.1, few_two.2, (turner_cuts _).1, big ▸ phased_turner (fun _ => k) (.inr fun _ _ => rfl),
    fun pt hpt => calls_zero _ hpt, ?_⟩
  have r : √((2 * 1 + 1) * (2 / 2 ^ 20 + 2 * (√(0 * (1 / 2 ^ 20)) + 2 * √(2 * 2 * (1 / 2 ^ 20))) ^ 2) : ℝ) ≤ 99 / 10000 := by
    rw [zero_mul, Real.sqrt_zero, zero_add, mul_pow, Real.sq_sqrt (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [tw, show (pair (Fin (2 ^ 20))).fails = 0 by simp [fails, Textbook.pr], Fintype.card_fin]
  push_cast; linarith
theorem cutNeeded : CutNeeded := by
  unfold CutNeeded
  intro K A
  have p : chance State.point .closed A id = 1 := ENNReal.ofReal_eq_one.1 ((Tables.chance_eq _ _ _ _).trans
    ((tsum_congr fun z => congrArg _ ((piece_turner _ _ z).trans (if_pos rfl))).trans (psum_const _ _)))
  have p' : chance (fun s => ((apiece K).whole s).entry) .closed A id = 1 / 2 := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (by exact Textbook.pr_nonneg _ _) (by norm_num), ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
    refine (Tables.chance_eq _ _ _ _).trans ((tsum_congr fun z => congrArg _ ((piece_turner _ _ z).trans (if_neg fun u => ?_))).trans
      (psum_const _ _))
    have := congrFun (congrArg Prod.fst u) 0
    simp only [State.entry, State.symbol] at this
    unfold pickOne at this
    split_ifs at this with w
    · obtain ⟨e, v, u⟩ := w.choose_spec.1
      rw [← Sum.inl.inj this] at u
      rcases v with rfl | v; exacts [Bool.noConfusion u, v]
    · cases this
  refine ⟨turner_meets _, (turner_cuts _).1, (turner_cuts _).2, big ▸ phased_turner (K := K) (·.2 false) (.inl rfl),
    calls_zero _ (by simp), p, p', fun B h₁ => ?_⟩
  have := (pboth _ _ _ _ _ _ _ _ _ _ _ (turner_meets _) still (apiece K) 2 1 B 0 id few_two.1 (turner_cuts _).1 h₁
    (calls_zero _ (by simp))).2.2
  rw [p, p', tw, few_two.2, show (pair K).fails = 0 by simp [fails, Textbook.pr]] at this
  simp only [K, Fintype.card_fin, Fintype.card_bool, Nat.cast_zero, zero_mul, Real.sqrt_zero, zero_add, mul_pow] at this
  rw [Real.sq_sqrt (by positivity)] at this
  by_contra small
  have r : √((2 * (1 : ℕ) + 1) * (B + (2 : ℕ) * (2 ^ 2 * ((2 : ℕ) * (2 : ℕ) * ((1 : ℕ) / (2 ^ 20 : ℕ))))) : ℝ) ≤ 246 / 1000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by push_cast; linarith [not_lt.1 small]⟩
  have := (le_abs_self _).trans this
  push_cast at this r; linarith
theorem phaseWitnesses : PhaseClaim := ⟨metPhases, cutNeeded⟩
end Adaptive.Tables.Witness
