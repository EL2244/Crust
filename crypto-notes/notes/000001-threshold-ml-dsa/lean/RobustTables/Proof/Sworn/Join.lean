import RobustTables.Proof.Sworn.Shared
import RobustTables.Proof.Sworn.Blind
import RobustTables.Proof.Sworn.Feigned
import Adaptive.Records.Proof.Signing

/-! # Accounts, signatures and pair keys: the steps joined -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinCores (coupled_seq coupled_binds bits)
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g g' : Fns Y C} {ε : ℝ}

/-- Two hosts that agree until a bad event on the right side, which then stays. -/
theorem run_until {Z σ τ α : Type} {V : Z → Type} {h : (x : Z) → σ → PMF (V x × σ)} {h' : (x : Z) → τ → PMF (V x × τ)} {Rel : σ → τ → Prop} {B : τ → Prop}
    (stays : ∀ x t, B t → ∀ r ∈ (h' x t).support, B r.2)
    (step : ∀ x s t, Rel s t → Coupled (fun r r' => B r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t)) (D : Prog Z V α) {s t} (e : Rel s t) :
    Coupled (fun r r' => B r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h D s) (lawWith h' D t) := by
  induction D generalizing s t with
  | ret a => exact .pure (.inr ⟨rfl, e⟩)
  | draw l k ih => exact coupled_binds l fun b _ => ih b e
  | ask x k ih =>
    refine coupled_seq (step x s t e) ?_
    rintro ⟨a, s⟩ ⟨b, t⟩ (c | ⟨rfl, c⟩)
    · exact .of_forall _ fun r hr _ => .inl (lawWith_inv stays _ c r hr)
    · exact ih a c
theorem under_inv {Z Z' σ τ : Type} {V : Z → Type} {V' : Z' → Type} {H : (z : Z') → τ → PMF (V' z × τ)} {P : τ → Prop}
    (h : ∀ z t, P t → ∀ r ∈ (H z t).support, P r.2) (k : (x : Z) → σ → Prog Z' V' (V x × σ)) (x : Z) (u : σ × τ) (e : P u.2) :
    ∀ r ∈ (under H k x u).support, P r.2.2 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_inv h _ e y hy
theorem inner_stays (t : PairKeys X) (z) (u : Note Y C × X.State × Unit) (e : Bad t u.1) : ∀ r ∈ (inner C' Q key g z u).support, Bad t r.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases z with z | z | z <;> obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy
  exacts [e, e.mono (subset_noted ..), e]
theorem right_stays (t : PairKeys X) (x) (u : Right Y C) (e : Bad t u.2.2.2.1) : ∀ r ∈ (right C' Q key g x u).support, Bad t r.2.2.2.2.1 :=
  under_inv (P := fun u : Log Y C × Keys Y × Note Y C × X.State × Unit => Bad t u.2.2.1)
    (under_inv (P := fun u : Keys Y × Note Y C × X.State × Unit => Bad t u.2.1) (under_inv (inner_stays t) _) _) _ x u e
/-- Code that calls no oracle for pads runs alike in both games. -/
theorem fixed_unpadded (k : Linked g g') {α : Type} {c : X.Whole α} (h : Law.Calls Padded c 0) : fixed g (routed c) = fixed g' (lift c) := by
  rw [Blinding.fixed_routed, Pairs.fixed_lift]
  induction c with
  | ret a => rfl
  | draw l f ih => exact ext_mean fun φ => by simp only [fixed, mean_bind]; exact mean_congr l fun b hb => by rw [ih b (h b hb)]
  | ask z f ih =>
    have e : ¬ IsPad z := by rintro ⟨l, rfl | rfl⟩ <;> exact absurd h.1 (by simp [Padded])
    have := h.2 (low g' z)
    rw [Nat.zero_sub] at this
    rw [fixed, fixed, Blinding.routes_base g z e, k.base z e]
    exact ih _ this

/-- Under linked functions. -/
theorem fixed_le (keeps : Keeps) (all : ∀ x, Matches C' Q key g g' x) (fine : X.Fine C C' ε) (k : Linked g g') {α : Type} (A : Y.Player C α) {test : X.Look α}
    (ht : ∀ a F W V, Law.Calls Padded (test a F W V) 0) :
    mean (fixed g (realRun C' Q key A test)) ind ≤ mean (fixed g' (simRun C' Q key A test)) fun r => ind (r.1 ∨ Bad (keysIn g') r.2) := by
  rw [After.mean_fixed, After.mean_fixed, realRun, simRun, mean_lawWith_sample_seq, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_serve, core,
    mean_lawWith_sample_seq]
  refine mean_mono _ fun b hb => ?_
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  simp only [mean_lawWith_seq, lowered, mean_lawWith_serve, mean_lawWith_pure, mean_lawWith_map]
  simp only [law_byFun, mean_map, fixed_unpadded k (ht ..)]
  have := run_until (B := fun u : Right Y C => Bad (keysIn g') u.2.2.2.1) (right_stays _) all A
    (s := ((({}, {}, {}), {}), .start, ⟨w, [], ∅⟩, ())) (t := ((({}, ∅, False), {}), .start, ⟨w, [], ∅⟩, [], ({}, {}, {}), ()))
    ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, by simp⟩, (keeps p X C C' Q ε key _ fine).1, id, nofun, nofun, fun _ _ e => (e rfl).elim, nofun⟩
  refine (this _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro r r' (c | ⟨c, d⟩)
  · exact (mean_ind_le_one _ _).trans (by simp [c])
  · rw [c, d.state]
    exact mean_mono _ fun t _ => ind_mono fun e => .inl (e.resolve_left d.books.fair)

theorem ind_four (a b c d : Prop) : ind (a ∨ b ∨ c ∨ d) ≤ ind a + (ind d + ind b + ind c) := by
  simp only [ind]; split_ifs <;> simp_all
variable (Y) in
/-- Guesses and collisions. -/
def slack (h' m : ℕ) : ℝ≥0∞ := h' / Fintype.card X.R.K + ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card Y.Dg + ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card Y.Sm
theorem slack_le (fine : X.Fine C C' ε) (h' m : ℕ) {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h : a ≤ b + slack Y h' m) :
    a.toReal ≤ b.toReal + (h' * ε + (h' + m) ^ 2 / Fintype.card Y.Dg + (h' + m) ^ 2 / Fintype.card Y.Sm) := by
  have pos (n : ℕ) (hn : 0 < n) (x : ℝ≥0∞) (hx : x ≠ ⊤) : x / n ≠ ⊤ := ENNReal.div_ne_top hx (by exact_mod_cast hn.ne')
  have top : slack Y h' m ≠ ⊤ := by
    simp only [slack, ne_eq, ENNReal.add_eq_top, not_or]
    exact ⟨⟨pos _ Fintype.card_pos _ (by simp), pos _ Fintype.card_pos _ (by simp)⟩, pos _ Fintype.card_pos _ (by simp)⟩
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, top⟩) h).trans ?_
  rw [ENNReal.toReal_add hb top, slack, ENNReal.toReal_add (ENNReal.add_ne_top.1 top).1 (ENNReal.add_ne_top.1 top).2,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 (ENNReal.add_ne_top.1 top).1).1 (ENNReal.add_ne_top.1 (ENNReal.add_ne_top.1 top).1).2]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  rw [Nat.cast_add]
  have := mul_le_mul_of_nonneg_left fine.ok.rings.large.1 (Nat.cast_nonneg (α := ℝ) h')
  rw [mul_one_div] at this
  linarith
/-- The step beside logged signatures. -/
def Logs : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (η : Bytes → PMF Out) (ν : Shares → PMF Pair) (key : Key)
  (α : Type) (A : Y.Player C α) (test : X.Look α) (h h' m : ℕ), X.Fine C C' ε → Y.Ok C → A.Calls h h' m → (∀ a F W V, Law.Calls Padded (test a F W V) 0) →
  (Y.Γ.beside p.N True (Y.oraclesBy C η ν)).law (tested C' Q key A test) True ≤
    lazy η (closed ν (do let r ← played C C' Q key (unsworn C' A); test r.1 r.2.1 r.2.2.1.toCore r.2.2.2)) (fun _ => none) True + slack Y h' m

theorem logs_of (real : Real) (feigned : Feigned) (early : Early) (tables : Tables) (clashes : Clashes) (guesses : Guesses) (keeps : Keeps)
    (a₁ : OnMove) (a₂ : OnSmall) (a₃ : OnProve) (a₄ : OnAnswer) (a₅ : OnSign) (a₆ : OnPoint) : Logs := by
  intro p X Y C C' Q ε η ν key α A test h h' m fine ok calls ht
  have all (g g') (k : Linked g g') (x : Bytes ⊕ Y.Deed C) : Matches C' Q key g g' x := by
    rcases x with z | x
    · exact a₁ p X Y C C' Q ε key g g' _ fine ok k (.inl ⟨z, rfl⟩)
    cases x with
    | move y => exact a₁ p X Y C C' Q ε key g g' _ fine ok k (.inr ⟨y, rfl⟩)
    | prove => exact a₃ p X Y C C' Q ε key g g' _ fine ok k ⟨_, _, rfl⟩
    | answer => exact a₄ p X Y C C' Q ε key g g' _ fine ok k ⟨_, _, _, rfl⟩
    | sign => exact a₅ p X Y C C' Q ε key g g' _ fine ok k ⟨_, _, _, _, _, rfl⟩
    | point => exact a₆ p X Y C C' Q ε key g g' _ fine ok k ⟨_, _, _, _, _, _, _, _, rfl⟩
    | _ => exact a₂ p X Y C C' Q ε key g g' _ fine ok k (by simp)
  have back (φ : Prop × Note Y C → ℝ≥0∞) : (mean (unif (PairKeys X)) fun t => mean (drawn (η, ν) ((simRun C' Q key A test).via (plant t))) φ) =
      mean (drawn (η, ν) (simRun C' Q key A test)) φ := by rw [early p X Y C (η, ν) _ (simRun C' Q key A test), mean_bind]
  obtain ⟨d₁, d₂⟩ := clashes p X Y C C' Q (η, ν) key α A test h h' m calls
  refine (real p X Y C C' Q (η, ν) key α A test ok).trans ?_
  rw [← mean_ind_true, ← feigned p X Y C C' Q (η, ν), ← mean_ind_true]
  refine (tables p X Y C (η, ν) _ _ _ (simRun C' Q key A test) _ (fun t r => ind (r.1 ∨ Bad t r.2)) fun g g' k => fixed_le keeps (all g g' k) fine k _ ht).trans ?_
  calc _ ≤ mean (unif (PairKeys X)) fun t => mean (drawn (η, ν) ((simRun C' Q key A test).via (plant t))) fun r =>
        ind r.1 + (ind (Guess t r.2) + ind (Clash digestOf r.2) + ind (Clash summaryOf r.2)) :=
      mean_mono _ fun t _ => mean_mono _ fun r _ => ind_four ..
    _ ≤ _ := by
      simp only [mean_add, back]
      refine add_le_add (le_of_eq ?_) (add_le_add (add_le_add (guesses p X Y C C' Q (η, ν) key α A test h h' m calls) d₁) d₂)
      rw [drawn, drawn, MoulinCores.Blur.lazy_ro, MoulinCores.Blur.lazy_ro, lawWith_map, mean_map, mean_map, mean_map]

theorem swornSim_of (logs : Logs) (counts : Counts) : SwornSim := by
  intro p X Y C C' Q ε η ν key α A test h h' m fine ok calls ht
  obtain ⟨c₁, c₂⟩ := (counts p X Y C C' Q h h' m ok).1 α A calls
  refine ⟨?_, c₁, c₂ key test⟩
  have a := slack_le fine h' m (PMF.apply_ne_top _ _) (logs p X Y C C' Q ε η ν key α A test h h' m fine ok calls ht)
  have b := (Adaptive.Records.logged _ _ Y.Γ p.N (Y.oraclesBy C η ν)).1 (tested C' Q key A test)
  rw [← Env.law_random] at a
  simp only [Env.Pr] at b ⊢
  linarith

theorem swornStep_of (logs : Logs) (counts : Counts) : SwornStep := by
  intro p X Y C C' Q ε ν A h h' m fine ok calls
  obtain ⟨c₁, c₂⟩ := counts p X Y C C' Q h h' m ok
  refine ⟨?_, fun w => (c₁ _ _ (calls w)).1, c₂ A calls⟩
  have two : (Y.Γ.beside p.N True (Y.oracles C ν)).law (sworn C' Q A) True ≤
      law (game C C' Q ν fun w => unsworn C' (A w)) (fun _ => none) True + slack Y h' m := by
    rw [sworn_eq, Env.law_sample_seq, ← mean_ind_true, ← mean_ind_true, mean_bind]
    show _ ≤ mean (PMF.bind _ _) _ + _
    rw [mean_bind, ← mean_add_const]
    refine mean_mono _ fun key _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    show _ ≤ mean (PMF.bind _ _) _ + _
    rw [mean_bind, ← mean_add_const]
    refine mean_mono _ fun w _ => ?_
    rw [mean_ind_true, mean_ind_true]
    refine (logs p X Y C C' Q ε _ ν key _ (A w) (forgery key) h h' m fine ok (calls w) fun y F W V => ?_).trans_eq ?_
    · simp only [forgery, lift, via_via, via_call]
      exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun z => Prog.Calls.call_zero rfl _) (Prog.Calls.none _ 0)).law
    · rw [← law_eq_lazy]
      simp only [forgery, closed, ← Flat.aside_seq]
      rfl
  have a := slack_le fine h' m (PMF.apply_ne_top _ _) two
  have b := (Adaptive.Records.logged _ _ Y.Γ p.N (Y.oracles C ν)).1 (sworn C' Q A)
  simp only [chance, price, Env.Pr, Pr] at b ⊢
  linarith
/-- A law with one value at each input is a fixed function. -/
theorem random_pure {Z α : Type} {V : Z → Type} (H : (z : Z) → V z) (c : Prog Z V α) : (Env.random fun z => .pure (H z)).law c = (Env.fixed H).law c := by
  rw [Env.law_random, Env.law_fixed]
  suffices ∀ T : Tab V, (∀ z v, T z = some v → v = H z) → lazy (fun z => .pure (H z)) c T = fixed H c from this _ nofun
  induction c with
  | ret a => exact fun _ _ => rfl
  | draw l k ih => exact fun T h => congrArg l.bind (funext fun b => ih b T h)
  | ask z k ih =>
    intro T h
    rcases e : T z with _ | v
    · rw [lazy_ask_none _ e, PMF.pure_bind]
      refine ih _ _ fun y v u => ?_
      by_cases c : y = z
      · subst c; rw [update_self] at u; exact (Option.some.inj u).symm
      · rw [update_of_ne c] at u; exact h y v u
    · rw [lazy_ask_some _ e, h z v e]; exact ih _ T h

set_option exponentiation.threshold 600 in
theorem swornNumbers_of (s : SwornStep) (n : InNumbers) : SwornNumbers := by
  refine ⟨fun p X Y d C C' Q ε a A h h' m fine ok fit dev hQ calls => ?_, ?_⟩
  · obtain ⟨b, c, -⟩ := s p X Y C C' Q ε (MoulinTables.drawn 17 d) A h h' m fine ok calls
    exact b.trans (add_le_add le_rfl (n.1 p X d C C' Q ε a _ _ _ _ fine fit dev hQ c))
  · have root : (1.7 : ℝ) ≤ 2 ^ (0.8 : ℝ) := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) (by
      rw [← Real.rpow_natCast (2 ^ (0.8 : ℝ)), ← Real.rpow_mul zero_le_two]; norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    iterate 2 (simp only [bits, Real.rpow_neg (zero_le_two (α := ℝ))]; norm_num)
    · simp only [MoulinTables.floor, Row.floor, Row.farBits, bits, Real.rpow_neg (zero_le_two (α := ℝ))]
      constructor <;> norm_num
    · rw [show (136.8 : ℝ) = (136 : ℕ) + 0.8 by norm_num, Real.rpow_add two_pos, Real.rpow_natCast]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left root (by positivity))

end RobustTables.Sworn
