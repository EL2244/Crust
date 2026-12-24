import Freshet.Proof.Views.Target
/-! # Two locks: the move that shows the target's table

The game draws the target's nonces at once, and the reduction asks the core to show each slot in turn, which draws the
same nonces one by one (`lawWith_shows`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The core's slots after showing the slots `f i` with the nonces `ys i` and rotations `g i`. -/
def showAll {m : ℕ} (f : Fin m → ℕ) (g : Fin m → ZMod 512) (ys : Fin m → Pair) (slots : ℕ → Option Core.Slot) :
    ℕ → Option Core.Slot :=
  fun n => if h : ∃ i, f i = n then some ⟨ys (Classical.choose h), g (Classical.choose h), none, false⟩ else slots n

theorem showAll_succ {m : ℕ} (f : Fin (m + 1) → ℕ) (hf : Function.Injective f) (g : Fin (m + 1) → ZMod 512) (y : Pair)
    (ys : Fin m → Pair) (slots : ℕ → Option Core.Slot) :
    showAll f g (Fin.cons y ys) slots =
      showAll (fun i => f i.succ) (fun i => g i.succ) ys (update slots (f 0) (some ⟨y, g 0, none, false⟩)) := by
  funext n
  simp only [showAll]
  by_cases h0 : f 0 = n
  · subst h0
    have hx : ∃ i, f i = f 0 := ⟨0, rfl⟩
    have hc : Classical.choose hx = 0 := hf (Classical.choose_spec hx)
    have hn : ¬ ∃ i : Fin m, f i.succ = f 0 := fun ⟨i, hi⟩ => Fin.succ_ne_zero i (hf hi)
    rw [dif_pos hx, dif_neg hn, hc]; simp
  · have hne : n ≠ f 0 := fun e => h0 e.symm
    by_cases h : ∃ i, f i = n
    · have hs : ∃ i : Fin m, f i.succ = n := by
        obtain ⟨i, hi⟩ := h
        refine Fin.cases (fun e => absurd e h0) (fun i' e => ⟨i', e⟩) i hi
      rw [dif_pos h, dif_pos hs]
      have e1 : Classical.choose h = (Classical.choose hs).succ := hf ((Classical.choose_spec h).trans (Classical.choose_spec hs).symm)
      rw [e1]; simp
    · have hs : ¬ ∃ i : Fin m, f i.succ = n := fun ⟨i, hi⟩ => h ⟨i.succ, hi⟩
      rw [dif_neg h, dif_neg hs, update_of_ne hne]

theorem each_pmf_succ {β : Type} (m : ℕ) (p : PMF β) :
    (each (m + 1) fun _ => p) = p.bind fun y => (each m fun _ => p).bind fun ys => PMF.pure (Fin.cons y ys) :=
  each_succ _

theorem lawWith_shows (a : Rho × Mat) : ∀ (m : ℕ) (f : Fin m → ℕ) (g : Fin m → ZMod 512) (cs : Core.State St.S)
    (TG : GTab St) (TH : HTab), cs.t ≠ none → Function.Injective f → (∀ i, f i < St.S.cap) → (∀ i, cs.slots (f i) = none) →
    lawWith (ro fun _ : Bytes => unif Out)
      (((each m fun i => call (Call.core (Core.Move.show (f i) (g i))) : Prog (Call St) Call.Reply _).serve (tabHost St) TG).serve
        (Core.step St.S a) cs) TH =
      (each m fun _ => St.S.nonce).map fun ys =>
        ((((fun i => some (St.S.form (image a.2 (rotP (g i) (ys i))))), TG),
          (⟨cs.s, cs.t, cs.r, showAll f g ys cs.slots⟩ : Core.State St.S)), TH)
  | 0, f, g, cs, TG, TH, _, _, _, _ => by
    simp only [each, serve_pure, lawWith_pure]
    change _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    congr
    funext i; exact i.elim0
  | m + 1, f, g, cs, TG, TH, ht, hf, hlt, hs => by
    obtain ⟨t, ht'⟩ := Option.ne_none_iff_exists'.1 ht
    have h0 : cs.slots (f 0) = none := hs 0
    rw [each_succ]
    simp only [serve_seq, serve_call, tabHost, Core.step, ht', h0, hlt 0, if_true, serve_pure,
      LawfulMonad.bind_assoc, bind_map_left, LawfulMonad.pure_bind]
    rw [lawWith_sample_seq]
    have hs1 : ∀ y : Pair, ∀ i : Fin m,
        (update cs.slots (f 0) (some (⟨y, g 0, none, false⟩ : Core.Slot))) (f i.succ) = none := fun y i => by
      rw [update_of_ne (fun e => Fin.succ_ne_zero i (hf e))]; exact hs i.succ
    have ih := fun y : Pair => lawWith_shows a m (fun i => f i.succ) (fun i => g i.succ)
      ⟨cs.s, some t, cs.r, update cs.slots (f 0) (some ⟨y, g 0, none, false⟩)⟩ TG TH (by simp)
      (fun i j e => Fin.succ_injective _ (hf e)) (fun i => hlt i.succ) (hs1 y)
    simp only [lawWith_seq, ih, lawWith_pure]
    rw [each_pmf_succ]
    simp only [PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
    refine congrArg _ (funext fun y => congrArg _ (funext fun ys => ?_))
    rw [showAll_succ f hf g y ys cs.slots]
    have hc : (Fin.cons (some (St.S.form (image a.2 (rotP (g 0) y))))
        (fun i : Fin m => some (St.S.form (image a.2 (rotP (g i.succ) (ys i))))) : Fin (m + 1) → Option St.S.X) =
        fun i => some (St.S.form (image a.2 (rotP (g i) ((Fin.cons y ys : Fin (m + 1) → Pair) i)))) := by
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    rw [hc]

/-- The state with the nonces of key `κ` shown. -/
def withNonces (κ : ℕ) (ns : ℕ → Option (Nonce St)) (s : State St) : State St := { s with nonces := update s.nonces κ ns }
/-- The nonces that the table of key `κ` deals. -/
def noncesOf (ys : Fin St.L → Pair) (g : Fin St.L → ZMod 512) (co : Fin St.L → St.C → Share St) : ℕ → Option (Nonce St) :=
  fun n => if h : n < St.L then some ⟨ys ⟨n, h⟩, g ⟨n, h⟩, co ⟨n, h⟩⟩ else none

theorem hostPre_table (a : Rho × Mat) (κ : ℕ) (b : Pair) (g : Fin St.L → ZMod 512) (j : J1 St)
    (h : (j.1.keys κ).isSome ∧ ∀ n, j.1.nonces κ n = none) :
    hostPre St a κ b (.table κ g) j = (each St.L fun _ => St.S.nonce).bind fun ys =>
      (unif (Fin St.L → St.C → Share St)).map fun co =>
        (some fun n => (St.S.form (image a.2 (rotP (g n) (ys n))), co n), withNonces κ (noncesOf ys g co) j.1, j.2.1,
          j.2.2 ∨ badStep (.table κ g) j.1 j.2.1 (withNonces κ (noncesOf ys g co) j.1) j.2.1) := by
  obtain ⟨s, T, bad⟩ := j
  simp only at h
  simp only [hostPre, step1Pre, stepPre, step, h, implies_true, and_self, ite_true, extra, LawfulMonad.bind_assoc,
    LawfulMonad.pure_bind]
  simp only [lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]
  rfl

theorem hostC_table (a : Rho × Mat) (κ : ℕ) (g : Fin St.L → ZMod 512) (t : RAll St)
    (h : (t.1.1.1.1.keys κ).isSome ∧ ∀ n, t.1.1.1.1.nonces κ n = none) (ht : t.1.2.t ≠ none)
    (hs : ∀ n, t.1.2.slots n = none) :
    hostC St a κ (.table κ g) t = (each St.L fun _ => St.S.nonce).bind fun ys =>
      (unif (Fin St.L → St.C → Share St)).map fun co =>
        (some fun n => (St.S.form (image a.2 (rotP (g n) (ys n))), co n),
         ((((withNonces κ (noncesOf (fun _ => 0) g co) t.1.1.1.1, t.1.1.1.2), t.1.1.2),
           (⟨t.1.2.s, t.1.2.t, t.1.2.r, showAll (fun i : Fin St.L => (i : ℕ)) g ys t.1.2.slots⟩ : Core.State St.S)), t.2)) := by
  obtain ⟨⟨⟨⟨sR, e⟩, TG⟩, cs⟩, TH⟩ := t
  simp only at h ht hs
  simp only [hostC, under, redCore, redTab, redStep, ne_eq, not_true_eq_false, if_false, h, implies_true, and_self,
    ite_true]
  simp only [serve_seq, serve_map, serve_sample, serve_pure, bind_map_left, lawWith_map, lawWith_seq]
  rw [lawWith_shows a St.L (fun i => (i : ℕ)) g cs TG TH ht Fin.val_injective (fun i => i.isLt) (fun i => hs _)]
  simp only [lawWith_sample, lawWith_pure, PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
  rfl

theorem eraseK_withNonces (κ : ℕ) (ys : Fin St.L → Pair) (g : Fin St.L → ZMod 512) (co : Fin St.L → St.C → Share St)
    (s : State St) : eraseK κ (withNonces κ (noncesOf ys g co) s) = withNonces κ (noncesOf (fun _ => 0) g co) (eraseK κ s) := by
  simp only [eraseK, withNonces, update_self]
  congr 1
  funext y; by_cases e : y = κ
  · subst e; simp only [update_self]; funext n; simp only [noncesOf]; split_ifs <;> rfl
  · simp [update_of_ne e]

theorem bindingOf_novote (a : Rho × Mat) (s : State St) (T : PTab St) (v : ℕ) (h : ∀ i, s.v1 i v = none) :
    bindingOf a s T v = none := by
  simp only [bindingOf, fullOf]
  rw [dif_neg]; rintro ⟨t, -, ⟨c, hc⟩, -⟩; rw [h] at hc; cases hc

theorem slotView_novote (a : Rho × Mat) (κ : ℕ) (s : State St) (T : PTab St) (n : ℕ)
    (h : ∀ i v, v / St.L = κ → s.v1 i v = none) : slotView a κ s T n = none := by
  simp only [slotView]
  rw [dif_neg]; rintro ⟨p, hp, m, -, hb⟩; rw [bindingOf_novote a s T p.1 (fun i => h i p.1 hp)] at hb; cases hb

theorem coreOf_withNonces (a : Rho × Mat) (κ : ℕ) (b : Pair) (ys : Fin St.L → Pair) (g : Fin St.L → ZMod 512)
    (co : Fin St.L → St.C → Share St) (s : State St) (T : PTab St) (hn : ∀ n, s.nonces κ n = none)
    (hv : ∀ i v, v / St.L = κ → s.v1 i v = none) :
    coreOf St a κ b (withNonces κ (noncesOf ys g co) s) T =
      ⟨(coreOf St a κ b s T).s, (coreOf St a κ b s T).t, (coreOf St a κ b s T).r,
        showAll (fun i : Fin St.L => (i : ℕ)) g ys (coreOf St a κ b s T).slots⟩ := by
  have hv' : ∀ i v, v / St.L = κ → (withNonces κ (noncesOf ys g co) s).v1 i v = none := hv
  simp only [coreOf, slotView_novote a κ _ T _ hv', slotView_novote a κ s T _ hv, Option.map_none]
  simp only [withNonces, update_self]
  congr 1
  funext n
  simp only [showAll, hn, Option.map_none]
  by_cases hl : n < St.L
  · have hx : ∃ i : Fin St.L, (i : ℕ) = n := ⟨⟨n, hl⟩, rfl⟩
    have hc : Classical.choose hx = ⟨n, hl⟩ := Fin.ext (Classical.choose_spec hx)
    rw [if_pos hl, dif_pos hx, hc]
    simp [noncesOf, hl]
  · have hx : ¬ ∃ i : Fin St.L, (i : ℕ) = n := fun ⟨i, hi⟩ => hl (hi ▸ i.isLt)
    rw [if_neg hl, dif_neg hx, if_neg hl]

/-- **The step of the move that shows the target's table.** -/
theorem obl_table (a : Rho × Mat) (κ : ℕ) (b : Pair) (g : Fin St.L → ZMod 512) (j : J1 St) (hb : ¬ j.2.2)
    (hv : (∀ n, j.1.nonces κ n = none) → ∀ i v, v / St.L = κ → j.1.v1 i v = none ∧ j.1.v3 i v = none)
    (F : (Move.table (St := St) κ g).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.table κ g) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.table κ g) (absR St a κ b j)) F := by
  obtain ⟨s, T, bad⟩ := j
  simp only at hb hv
  by_cases h : (s.keys κ).isSome ∧ ∀ n, s.nonces κ n = none
  · have hv0 := hv h.2
    have hv1 : ∀ i v, v / St.L = κ → s.v1 i v = none := fun i v hv' => (hv0 i v hv').1
    have hR : ((absR St a κ b (s, T, bad)).1.1.1.1.keys κ).isSome ∧
        ∀ n, (absR St a κ b (s, T, bad)).1.1.1.1.nonces κ n = none := by
      refine ⟨by simpa [absR, eraseK] using h.1, fun n => by simp [absR, eraseK, h.2 n]⟩
    have hC : (absR St a κ b (s, T, bad)).1.2.t ≠ none := by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h.1
      simp [absR, coreOf, hk]
    have hS : ∀ n, (absR St a κ b (s, T, bad)).1.2.slots n = none := fun n => by
      simp only [absR, coreOf, h.2 n, Option.map_none]; split_ifs <;> rfl
    rw [hostPre_table a κ b g _ h, hostC_table a κ g _ hR hC hS, mean_bind, mean_bind]
    refine le_of_eq (congrArg _ (funext fun ys => ?_))
    rw [mean_map, mean_map]
    refine congrArg _ (funext fun co => ?_)
    have hw : ∀ i v, v / St.L = κ → (withNonces κ (noncesOf ys g co) s).v1 i v = none ∧
        (withNonces κ (noncesOf ys g co) s).v3 i v = none := hv0
    simp only [badStep, or_false, hb, not_false_eq_true, ind_pos, one_mul]
    simp only [absR, eraseK_withNonces, extraOf_none a κ b _ T hw, extraOf_none a κ b s T hv0, gtabOf_none κ _ T hw,
      gtabOf_none κ s T hv0, coreOf_withNonces a κ b ys g co s T h.2 hv1]
  · have hJ : hostPre St a κ b (.table κ g) (s, T, bad) = .pure (none, s, T, bad ∨ False) := by
      simp only [hostPre, step1Pre, stepPre, step, h, if_false, extra, LawfulMonad.pure_bind]
      simp only [lawWith_pure, PMF.pure_map]; rfl
    have hc : ¬ (((absR St a κ b (s, T, bad)).1.1.1.1.keys κ).isSome ∧
        ∀ n, (absR St a κ b (s, T, bad)).1.1.1.1.nonces κ n = none) := by
      intro ⟨h1, h2⟩; refine h ⟨by simpa [absR, eraseK] using h1, fun n => ?_⟩
      have := h2 n; simp only [absR, eraseK, update_self, Option.map_eq_none_iff] at this
      by_cases e : n = n <;> simp_all
    have hC : hostC St a κ (.table κ g) (absR St a κ b (s, T, bad)) = .pure (none, absR St a κ b (s, T, bad)) := by
      simp only [hostC, under, redCore, redTab, redStep, ne_eq, not_true_eq_false, if_false, hc]
      simp only [serve_map, serve_pure, lawWith_map, lawWith_pure, PMF.pure_map]
    rw [hJ, hC, mean_pure, mean_pure]
    simp [hb]
end Freshet.Views
