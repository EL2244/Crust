import Freshet.Proof.Views.Moves
/-! # Two locks: the moves that fix and show the target key

The game fixes key `κ` with the share `b` drawn before, and the reduction asks the core, whose share is `b`: the key
vectors agree, and the corrupt parties' shares are drawn alike (`step_key`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- Before its key is fixed, nothing of key `κ` stands in the state. -/
def NoneOf (κ : ℕ) (s : State St) : Prop :=
  (∀ n, s.nonces κ n = none) ∧ (∀ i, s.tabs i κ = none) ∧ (∀ i v, v / St.L = κ → s.v1 i v = none ∧ s.v3 i v = none)

/-- The state with key `κ` fixed to `k`. -/
def withKey (κ : ℕ) (k : Key St) (s : State St) : State St := { s with keys := update s.keys κ (some k) }
/-- The core's state with its key vector fixed. -/
def coreKeyed (t : Vec 6 Fq) (r : ZMod 512) (cs : Core.State St.S) : Core.State St.S := ⟨cs.s, some t, r, cs.slots⟩

theorem hostC_key (a : Rho × Mat) (κ : ℕ) (r : ZMod 512) (o : Vec 6 Fq) (t : RAll St)
    (h : κ < St.U ∧ t.1.1.1.1.keys κ = none) (ht : t.1.2.t = none) :
    hostC St a κ (.key κ r o) t = (unif (St.C → Share St)).map fun co =>
      (some (image a.2 (rotP r t.1.2.s) + o, co),
       ((((withKey κ ⟨0, r, image a.2 (rotP r t.1.2.s) + o, co⟩ t.1.1.1.1, t.1.1.1.2), t.1.1.2),
         coreKeyed (image a.2 (rotP r t.1.2.s) + o) r t.1.2), t.2)) := by
  obtain ⟨⟨⟨⟨sR, e⟩, TG⟩, cs⟩, TH⟩ := t
  simp only at h ht
  simp only [hostC, under, redCore, redTab, redStep, ne_eq, not_true_eq_false, if_false, h, and_self, if_true]
  simp only [serve_seq, serve_call, tabHost, serve_map, Core.step, ht, pure_bind, bind_map_left, serve_pure,
    serve_sample]
  simp only [lawWith_map, lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]
  rfl

theorem hostPre_key (a : Rho × Mat) (κ : ℕ) (b : Pair) (r : ZMod 512) (o : Vec 6 Fq) (j : J1 St)
    (h : κ < St.U ∧ j.1.keys κ = none) :
    hostPre St a κ b (.key κ r o) j = (unif (St.C → Share St)).map fun co =>
      (some (image a.2 (rotP r b) + o, co), withKey κ ⟨b, r, image a.2 (rotP r b) + o, co⟩ j.1, j.2.1,
        j.2.2 ∨ badStep (.key κ r o) j.1 j.2.1 (withKey κ ⟨b, r, image a.2 (rotP r b) + o, co⟩ j.1) j.2.1) := by
  obtain ⟨s, T, bad⟩ := j
  simp only at h
  simp only [hostPre, step1Pre, stepPre, if_true, keyWith, h, and_self, extra, LawfulMonad.bind_assoc,
    LawfulMonad.pure_bind]
  simp only [lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]
  rfl

theorem eraseK_withKey (κ : ℕ) (k : Key St) (s : State St) :
    eraseK κ (withKey κ k s) = withKey κ { k with s := 0 } (eraseK κ s) := by
  simp only [eraseK, withKey]; congr 1
  funext y; by_cases e : y = κ
  · subst e; simp
  · simp [e]

theorem extraOf_none (a : Rho × Mat) (κ : ℕ) (b : Pair) (s : State St) (T : PTab St)
    (h : ∀ i v, v / St.L = κ → s.v1 i v = none ∧ s.v3 i v = none) : extraOf St a κ b s T = .empty := by
  have hb : ∀ v, v / St.L = κ → bindingOf a s T v = none := fun v hv => by
    simp only [bindingOf, fullOf]
    rw [dif_neg]; rintro ⟨t, -, ⟨c, hc⟩, -⟩; rw [(h t.2.2 v hv).1] at hc; cases hc
  simp only [extraOf, Extra.empty]
  congr 1 <;> funext v <;> [skip; funext w] <;> split_ifs with hv
  · rw [hb v hv]
  · rfl
  · rw [(h v w hv.1).2]
  · rfl

theorem gtabOf_none (κ : ℕ) (s : State St) (T : PTab St)
    (h : ∀ i v, v / St.L = κ → s.v1 i v = none ∧ s.v3 i v = none) : gtabOf St κ s T = fun z => T (.g z) := by
  funext z; simp only [gtabOf]
  rw [if_neg]; rintro ⟨i, v, M, hv, -, h3, -⟩; rw [(h i v hv).2] at h3; cases h3

theorem coreOf_withKey (a : Rho × Mat) (κ : ℕ) (b : Pair) (k : Key St) (s : State St) (T : PTab St)
    (hn : ∀ n, s.nonces κ n = none) : coreOf St a κ b (withKey κ k s) T = coreKeyed k.t k.r (coreOf St a κ b s T) := by
  simp only [coreOf, coreKeyed, withKey, update_self, Option.map_some, Option.getD_some]
  congr 1; funext n; simp [hn]

/-- **The step of the move that fixes the target key.** -/
theorem obl_key (a : Rho × Mat) (κ : ℕ) (b : Pair) (r : ZMod 512) (o : Vec 6 Fq) (j : J1 St) (hb : ¬ j.2.2)
    (hN : j.1.keys κ = none → NoneOf κ j.1) (F : (Move.key (St := St) κ r o).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.key κ r o) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.key κ r o) (absR St a κ b j)) F := by
  obtain ⟨s, T, bad⟩ := j
  simp only at hb hN
  by_cases h : κ < St.U ∧ s.keys κ = none
  · obtain ⟨hn, ht, hv⟩ := hN h.2
    have hR : (absR St a κ b (s, T, bad)).1.1.1.1.keys κ = none := by simp [absR, eraseK, h.2]
    have hC : (absR St a κ b (s, T, bad)).1.2.t = none := by simp [absR, coreOf, h.2]
    rw [hostPre_key a κ b r o _ h, hostC_key a κ r o _ ⟨h.1, hR⟩ hC, mean_map, mean_map]
    refine le_of_eq (congrArg _ (funext fun co => ?_))
    have hv' : ∀ i v, v / St.L = κ → (withKey κ ⟨b, r, image a.2 (rotP r b) + o, co⟩ s).v1 i v = none ∧
        (withKey κ ⟨b, r, image a.2 (rotP r b) + o, co⟩ s).v3 i v = none := hv
    simp only [badStep, or_false, hb, not_false_eq_true, ind_pos, one_mul]
    simp only [absR, eraseK_withKey, extraOf_none a κ b _ T hv', extraOf_none a κ b s T hv, gtabOf_none κ _ T hv',
      gtabOf_none κ s T hv, coreOf_withKey a κ b _ s T hn]
    rfl
  · have hJ : hostPre St a κ b (.key κ r o) (s, T, bad) = .pure (none, s, T, bad ∨ False) := by
      simp only [hostPre, step1Pre, stepPre, if_true, keyWith, h, if_false, extra, LawfulMonad.pure_bind]
      simp only [lawWith_pure, PMF.pure_map]; rfl
    have hc : ¬ (κ < St.U ∧ (absR St a κ b (s, T, bad)).1.1.1.1.keys κ = none) := by
      simpa [absR, eraseK] using h
    have hC : hostC St a κ (.key κ r o) (absR St a κ b (s, T, bad)) = .pure (none, absR St a κ b (s, T, bad)) := by
      simp only [hostC, under, redCore, redTab, redStep, ne_eq, not_true_eq_false, if_false, hc]
      simp only [serve_map, serve_pure, lawWith_map, lawWith_pure, PMF.pure_map]
    rw [hJ, hC, mean_pure, mean_pure]
    simp [hb]
end Freshet.Views
