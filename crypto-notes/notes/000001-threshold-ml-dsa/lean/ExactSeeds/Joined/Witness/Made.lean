import ExactSeeds.Joined.Witness.MadeEngine
import ExactSeeds.Joined.Proof.CountsPlay
import ExactSeeds.Prep.Witness.KeyPlays
/-! # A key is made, but for a chance of `2⁻⁶⁸` -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setting (Call Hash Real Run engine real)
open SeedEngine.Proof.Honest (rh rh_eq)
open SeedEngine.Setup.Witness.Passing (renamed)
open Prep.Key.Design (program)
open scoped ENNReal

namespace Keygen
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} {E : Rho → Mat} {k : ℕ} {p : S.E.Plan}
theorem fails_eq (B) : fails H C B = mean (unif S.E.Table) fun hid => mean (lawWith (parties H C) B
    ((⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none), Real.first hid, fun _ => none)) fun r => ind (¬ Gave C r.1 r.2.1.1 r.2.1.2) := by
  rw [fails, Env.mean_law]
  refine (mean_bind _ _ _).trans (mean_congr _ fun hid _ => (mean_map _ _ _).trans ((mean_pure _ _).trans ?_))
  exact mean_lawWith_serve (rh S.X) (host call C (apart H C)) B _ _ fun r => ind (¬ Gave C r.1.1 r.1.2.1 r.1.2.2)
variable (none₁ : ∀ s l, p.lasting s l = none) (none₂ : ∀ x, p.prog.target x = none)
include none₁ none₂ in
theorem make_le (hid κ) : mean (lawWith (parties H C) (make p) ((⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none),
      { Real.first hid with known := κ }, fun _ => none)) (fun r => ind (¬ Gave C r.1 r.2.1.1 r.2.1.2)) ≤
    mean (lawWith (rh S.X) (upTo S.X p) ({ Real.first hid with known := κ }, fun _ => none)) fun z => ind (¬ Ended C p z) := by
  have sync : Sync (S := S) ⟨0, 0, fun _ _ => none, fun _ _ => Classical.arbitrary _⟩ ⟨0, fun _ => [], fun _ _ => none⟩
      { Real.first hid with known := κ } := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
  have kept : Kept (S := S) ⟨0, fun _ => [], fun _ _ => none⟩ { Real.first hid with known := κ } :=
    ⟨fun _ _ h => absurd rfl h, fun _ => rfl, fun _ _ => nofun, fun _ _ _ => nofun⟩
  have one : One (S := S) { Real.first hid with known := κ } := ⟨fun _ _ h => absurd rfl h, fun _ _ _ _ => nofun⟩
  rw [make, mean_lawWith_map]
  refine (mean_mirror (ψ := fun z => ind (¬ (One z.2.1 ∧ Ended C p z))) _ (upTo_calls p none₁ none₂) sync kept
    fun a μ m u sync kept => ind_mono fun n h => n (gave (z := (a, u)) sync kept h.1 h.2)).trans (mean_mono _ fun z hz => ?_)
  exact ind_mono fun n e => n ⟨one_stays _ (upTo_first none₁ none₂) (u := (_, _)) one z hz, e⟩
theorem fix_first (κ₀ : S.E.Table) {α : Type} (B : S.Caller α) (u : S.Memory × S.Worlds) (hid) :
    lawWith (parties H C) (call (R := S.Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => B) (u, Real.first hid, fun _ => none) =
      lawWith (parties H C) B (u, { Real.first hid with known := some fun _ => κ₀ }, fun _ => none) := by
  have e : parties H C (.inr (.fix fun _ => κ₀)) (u, Real.first hid, fun _ => none) =
      .pure (.done, u, { Real.first hid with known := some fun _ => κ₀ }, fun _ => none) := by
    rw [parties, Common.under]
    simp only [host]
    rw [lawWith_map, lawWith_call, rh_eq]
    simp only [engine, lawWith_pure, PMF.pure_map]
    rfl
  rw [lawWith_call_seq, e, PMF.pure_bind]
theorem ask_fix {α : Type} (κ : S.E.Program → S.E.Table) (f : Unit → Prog S.E.Call (Call.Ans S.E) α) (s : S.E.Real) (T) :
    lawWith (rh S.X) (.ask (.fix κ) f) (s, T) = lawWith (rh S.X) (f ()) ({ s with known := some (s.known.getD κ) }, T) := by
  rw [lawWith, rh_eq]
  simp only [engine, lawWith_pure, PMF.pure_map, PMF.pure_bind]
variable (f : S.Fits E C k) (fits : p.Fits S.X) (sizes : S.K.c = 6308 ∧ S.K.g = 630)
include none₁ none₂ f fits sizes
theorem fails_make : fails H C (make p) ≤ p.prog.nodeChance + 1 / 2 ^ 69 :=
  (fails_eq _).trans_le ((mean_mono _ fun hid _ => make_le none₁ none₂ hid none).trans (ended_le f fits sizes))
omit f in
theorem fails_any (f : S.Fits E ∅ k) (κ₀ : S.E.Table) :
    fails H ∅ (call (R := S.Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => make p) ≤ p.prog.nodeChance + 1 / 2 ^ 69 := by
  have hon : S.E.corrupt = ∅ := f.sets.2.1.trans (map_empty _)
  let t : S.E.Table := { κ₀ with join := p.known.join }
  refine (fails_eq _).trans_le (le_trans (mean_mono _ fun hid _ => ?_) (ended_le (p := renamed p t) f
    ⟨fits.parse, fits.fresh, fits.allowed, fits.needs, fits.shared, fits.read, fits.back⟩ sizes))
  rw [fix_first]
  refine (make_le none₁ none₂ hid _).trans ?_
  obtain ⟨g, e, e'⟩ := upTo_eq (X := S.X) (p := p) hon t rfl
  rw [e, e', ask_fix, ask_fix]
  have sw := mean_swap hon p.known.join (g ()) (u := ({ Real.first hid with known := some fun _ => κ₀ }, fun _ => none)) rfl
    fun z => ind (¬ Ended ∅ (renamed p t) z)
  refine le_of_le_of_eq (le_trans ?_ sw.le) (by rfl)
  refine mean_mono _ fun z _ => ind_mono fun n h => n ?_
  obtain ⟨s, named, s₁, s₂, im, good, -⟩ := h
  exact ⟨s, named, s₁, s₂, im, good, fun _ h => (notMem_empty _ h).elim⟩

/-! ## Counts -/
omit none₁ none₂ f fits sizes
section Prefix
variable {Q α β γ : Type} {R : Q → Type} {q : Prog Q R α} {g : α → Prog Q R β}
theorem calls_left {o n} (h : (q >>= g).Calls o n) : q.Calls o n := by
  induction q generalizing n with
  | ret a => trivial
  | draw l u ih => exact fun b => ih b (h b)
  | ask c u ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem few_card (some : ∀ c, Nonempty (R c)) {t : (c : Q) → R c → Option γ} {n T} (h : SeedEngine.Setting.Few t n q T) : #T ≤ n := by
  induction q generalizing T with
  | ret a => exact h
  | draw l u ih => exact ih _ (h l.support_nonempty.some)
  | ask c u ih => exact (card_le_card subset_union_left).trans (ih _ (h (some c).some))
theorem few_left (some : ∀ c, Nonempty (R c)) {t : (c : Q) → R c → Option γ} {n T} (h : SeedEngine.Setting.Few t n (q >>= g) T) :
    SeedEngine.Setting.Few t n q T := by
  induction q generalizing T with
  | ret a => exact few_card some h
  | draw l u ih => exact fun b => ih b (h b)
  | ask c u ih => exact fun r => ih r (h r)
end Prefix
theorem mirror_calls (o : S.Calls → Bool) (c : S.E.Call) (μ : Mirror S) : (mirror c μ).Calls o (1 * (!apartFrom c).toNat) := by
  cases c <;> simp only [mirror] <;> first | trivial | exact .map (.call_one _) | skip
  all_goals split <;> first | trivial | exact .map (.call_one _)
theorem mirror_under {o : S.Calls → Bool} (h : ∀ c, o c → ∃ kid x, c = .inr (.under kid x)) (c : S.E.Call) (μ : Mirror S) :
    (mirror c μ).Calls o (0 * false.toNat) := by
  have z (y : S.Calls) (n : ∀ kid x, y ≠ .inr (.under kid x)) : (call (R := S.Answers) y).Calls o 0 :=
    .call_zero (by_contra fun a => let ⟨_, _, e⟩ := h y (by simpa using a); n _ _ e) _
  cases c <;> simp only [mirror] <;> first | trivial | exact .map (z _ nofun) | skip
  all_goals split <;> first | trivial | exact .map (z _ nofun)
theorem make_under {o : S.Calls → Bool} (h : ∀ c, o c → ∃ kid x, c = .inr (.under kid x)) : (make p).Calls o 0 :=
  .map (Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0) (mirror_under h) (.none _ 0) _)
theorem make_names : SeedEngine.Setting.Few taken 1 (make p) ∅ := by
  have some (c : S.E.Call) : Nonempty (Call.Ans S.E c) :=
    ⟨(rh S.X c (.first (Classical.arbitrary _), fun _ => none)).support_nonempty.some.1⟩
  refine Proof.few_map (Proof.few_serve (fun c μ T l hl => ?_) (few_left some (run_eq S.X p ▸ SeedEngine.Proof.Honest.run_names)) _)
  cases c <;> simp only [mirror]
  case start j x u => intro r; cases r <;> exact hl _
  case join | reply | verdict => split <;> first | exact fun _ => hl _ | simpa [Call.taken] using hl _
  all_goals first | exact fun _ => hl _ | simpa [Call.taken] using hl _
theorem make_calls (sh : p.prog.Shape S.X) (o : S.Calls → Bool) : (make p).Calls o (1 * (2 + Fintype.card ((s : S.E.S) × S.E.Las s) +
    Fintype.card S.E.H * 4 + (p.prog.last + 1) * ((Fintype.card S.E.H + 1) * (2 + Fintype.card S.E.H * SeedEngine.parts S.E.deep)))) :=
  .map (Prog.Calls.serve (o := fun c => !apartFrom c) (mirror_calls o)
    (calls_left (run_eq S.X p ▸ Prep.Key.Nine.run_calls sh fun _ _ _ _ => rfl)) _)
theorem on_keys {o : ∀ {J : Setup Γ G}, J.Calls → Bool} (c : S.Calls) (h : onKeys o c) : ∃ kid x, c = .inr (.under kid x) := by
  rcases c with _ | c
  · cases h
  · cases c <;> first | exact ⟨_, _, rfl⟩ | cases h
theorem few_zero {Q α β : Type} {R : Q → Type} {t : (c : Q) → R c → Option β} {o : Q → Bool} (h : ∀ c r, (t c r).isSome → o c)
    {q : Prog Q R α} (hq : q.Calls o 0) : SeedEngine.Setting.Few t 0 q ∅ := by
  simpa using SeedEngine.Setting.Few.of_calls h hq ∅
theorem make_keeps (sh : p.prog.Shape S.X) {n : ℕ} (le : 1 * (2 + Fintype.card ((s : S.E.S) × S.E.Las s) +
    Fintype.card S.E.H * 4 + (p.prog.last + 1) * ((Fintype.card S.E.H + 1) * (2 + Fintype.card S.E.H * SeedEngine.parts S.E.deep))) ≤ n) :
    Suite.Keeps (make p) ⟨n, n, n, n, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩ :=
  have a (o) := (make_calls sh o).mono le
  ⟨a _, a _, a _, a _, make_names, make_under on_keys, make_under on_keys, make_under on_keys, make_under on_keys,
    few_zero (o := onKeys fun _ => true) (fun c r h => by
      rcases c with _ | c
      · cases h
      · cases c <;> first | rfl | cases h) (make_under on_keys),
    make_under on_keys, make_under on_keys, make_under on_keys, make_under on_keys⟩

variable (C : Finset (Fin 9)) (plus : SeedEngine.Sets (Fin 9) 4) (within : C ⊆ plus.1) (expandA : Rho → Mat)
theorem small : (program (order (key C plus within 0) expandA)).nodeChance + 1 / 2 ^ 69 ≤ 1 / 2 ^ 68 := by
  refine (add_le_add_left (key_node_le C plus within expandA) _).trans ?_
  have r (n : ℕ) : (1 : ℝ≥0∞) / 2 ^ n = .ofReal (1 / 2 ^ n) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [r, r, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Keygen
end ExactSeeds.Joined.Witness
