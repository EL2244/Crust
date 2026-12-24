import MoulinMajority.Proof.AllKeys.EndHostTwo
import MoulinMajority.Proof.AllKeys.EndStep
open Common.Hop Moulin.Proof.OneKey MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {α β : Type} (C : Caps) (G : (z : Ora ⊕ Bytes) → OnBytes.Cells z)

theorem fixed_call_bind {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (z : Z) (f : V z → Prog Z V α) :
    fixed g (call z >>= f) = fixed g (f (g z)) := rfl
theorem opens_support (κ : ℕ) (l : List KeyState) (a : Option ((Bool × Bool) × Vec 6 Moulin.Fp) × List KeyState)
    (ha : a ∈ (fixed (fun z => G (.inl z)) (IdealSigner.answer C (step C) (.under κ .publish) l)).support) :
    a = (none, l) ∨ ∃ k rid D ω Xi qm, l[κ]? = some k ∧ k.runs.lookup 0 = some ⟨rid, D, some ω, Xi⟩ ∧ k.shown = none ∧
      a = (some (bits k.cls.row k.s, opened (G (.inl (.a (rhoOf ω)))) k.s qm),
        l.set κ (shownAt k ω (G (.inl (.a (rhoOf ω)))) qm)) := by
  simp only [IdealSigner.answer] at ha
  split at ha
  · rename_i k hk
    rw [fixed_map, PMF.mem_support_map_iff] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    simp only [step] at hr
    rcases h0 : k.runs.lookup 0 with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rcases hs : k.shown with _ | sh <;> rw [h0, hs] at hr <;>
      try (obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .inl rfl)
    rw [fixed_call_bind, fixed_bind, fixed_sample', PMF.mem_support_bind_iff] at hr
    obtain ⟨qm, -, hr⟩ := hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact .inr ⟨k, rid, D, ω, Xi, qm, hk, h0, hs, rfl⟩
  · exact .inl ((PMF.mem_support_pure_iff ..).1 ha)

theorem join_fixed {γ : Type} (cls : Moulin.Proof.Class) (rho : Key) (A : Mat) (s : Pair) (ks : List Kept) (cov : Cover)
    (K : Bool → γ) : fixed G ((Prog.ask (.inl (Ask.join cls rho A s)) fun b => .ret (K b) :
      Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) γ).serve (Hop.under Ora.Ans (reply C fun _ => .first)) (ks, cov)) =
      PMF.pure (if Moulin.Proof.Passes cls.row s ∧ Chain.Good cls A then (K true, ks ++ [⟨cls, rho, A, s, ⟨[], []⟩⟩], cov) else (K false, ks, cov)) := by
  rw [fixed_below_ask]
  simp only [reply]
  split_ifs <;> exact PMF.pure_map _ _
theorem step_opens (κ : ℕ) {l : List KeyState} {js : List ℕ} {ks : List Kept} {cov : Cover} {ss : List Seen}
    (hf : Fit l js ks cov ss) (F : (Call.under κ .publish).Reply × LeftS → ℝ≥0∞) (F' : (Call.under κ .publish).Reply × RightS → ℝ≥0∞)
    (zero : ∀ r, Lost r.2 → F r = 0) (hF : ∀ r s' t', Fits s' t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed G (hostL C (.under κ .publish) ((l, js, false), ks, cov))) F ≤
      avg (fixed (rightOf G) (hostR C (.under κ .publish) ((ss, cov), l))) F' := by
  simp only [hostL, hostR, Law.nest, toKeys, toBare, side]
  rw [avg_side_bind, avg_ask_bind, boxB_eq C _ (by simp), fixed_answer C G _ (by simp) (by simp)]
  refine avg_le_avg fun a ha => ?_
  rcases opens_support C G κ l a ha with rfl | ⟨k, rid, D, ω, Xi, qm, hk, h0, hs, rfl⟩
  · change avg (PMF.pure _) _ ≤ avg (PMF.pure _) _
    rw [avg_pure, avg_pure]; exact hF _ _ _ ⟨rfl, rfl, rfl, hf⟩
  have lt : κ < l.length := (List.getElem?_eq_some_iff.1 hk).1
  have hmem : k ∈ l := List.mem_of_getElem? hk
  obtain ⟨x, hx⟩ := hf.get hk
  have hω : omega0 k = some ω := by simp [omega0, h0]
  have rho : x.rho = rhoOf ω := (hf.seen κ k x hk hx).2.2 ω hω
  obtain ⟨xc, xr, xl, xt⟩ := x
  dsimp only at rho
  subst rho
  have dead : k.live = none := hf.shown k hmem hs
  dsimp only
  rw [List.getElem?_set_self lt, hx]
  set A := G (.inl (.a (rhoOf ω)))
  by_cases hL : Lives (bits k.cls.row k.s) (opened A k.s qm)
  · obtain ⟨φ, main, -⟩ := opened_live A (hf.range k hmem)
    obtain ⟨e, -⟩ := main qm hL.2
    simp only [shownAt, hL, if_true]
    rw [join_fixed]
    change _ ≤ avg (PMF.pure _) _
    by_cases hP : Moulin.Proof.Passes k.cls.row k.s ∧ Chain.Good k.cls A
    · rw [if_pos hP, avg_pure, avg_pure]
      simp only [Function.comp, if_true]
      rw [e]
      exact hF _ _ _ ⟨rfl, rfl, rfl, fit_join hf hk hs hx _ hω A⟩
    · rw [if_neg hP, avg_pure]
      exact le_of_eq_of_le (zero _ rfl) zero_le
  · simp only [shownAt, hL, if_false]
    change avg (PMF.pure _) _ ≤ avg (PMF.pure _) _
    rw [avg_pure, avg_pure]
    exact hF _ _ _ ⟨rfl, rfl, rfl, fit_set (k' := { k with shown := some (qm, opened A k.s qm), live := none }) hf hk rfl rfl dead.symm rfl (fun h => (Option.some_ne_none _ h).elim) rfl
      (fun _ _ => rfl) fun x0 h0' => ⟨x0, h0', rfl, rfl, rfl, fun ω' hω' => (hf.seen κ k x0 hk h0').2.2 ω' hω'⟩⟩
end MoulinMajority.AllKeys.End
