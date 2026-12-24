import Sylvanite.Proof.Math.Quantum.Resample
import Sylvanite.Proof.Math.Oracle.Bets
import Sylvanite.Proof.Math.Quantum.Closure
/-! Hash values at inputs that hold one of `u` secret masters are as good as coins. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
open Privacy

section Tot
variable {B X σ τ α γ : Type} [Fintype B] {RX : X → Type}

theorem tot_proj {h : ∀ x, σ → KProg B (RX x × σ)} {g : ∀ x, τ → KProg B (RX x × τ)} (π : σ → τ)
    (hg : ∀ x s F ψ, wp (h x s) (fun o => F (o.1, π o.2)) ψ = wp (g x (π s)) F ψ)
    (e : X → τ → Vec B → ℝ≥0∞) (c : Comp X RX α) (s ψ) :
    tot h (fun x s => e x (π s)) c s ψ = tot g e c (π s) ψ := by
  induction c generalizing s ψ with
  | pure a => rfl
  | query x k ih => simp only [tot, ← hg]; congr 2; funext o φ; exact ih _ _ _
  | sample p k ih => simp only [tot, ih]

theorem wp_proj {h : ∀ x, σ → KProg B (RX x × σ)} {g : ∀ x, τ → KProg B (RX x × τ)} (π : σ → τ)
    (hg : ∀ x s F ψ, wp (h x s) (fun o => F (o.1, π o.2)) ψ = wp (g x (π s)) F ψ)
    (c : Comp X RX α) (f : α → Vec B → ℝ≥0∞) (s ψ) :
    wp (c.sim h s) (fun o => f o.1) ψ = wp (c.sim g (π s)) (fun o => f o.1) ψ := by
  induction c generalizing s ψ with
  | pure a => rfl
  | query x k ih => simp only [wp_sim_query, ← hg]; congr 1; funext o φ; exact ih _ _ _
  | sample p k ih => simp only [wp_sim_sample, ih]

theorem tot_ex (h : ∀ x, σ → KProg B (RX x × σ)) (p : PMF γ) (e : γ → X → σ → Vec B → ℝ≥0∞)
    (c : Comp X RX α) (s ψ) :
    (Ex p fun m => tot h (e m) c s ψ) = tot h (fun x s ψ => Ex p fun m => e m x s ψ) c s ψ := by
  induction c generalizing s ψ with
  | pure a => exact ex_const _ _
  | query x k ih => simp only [tot, ex_add, ← wp_Ex, ih]
  | sample q k ih =>
    exact (Hidden.ex_comm p q fun m b => tot h (e m) (k b) s ψ).trans (by simp only [ih]; rfl)

theorem tot_budget {h : ∀ x, σ → KProg B (RX x × σ)} (hh : ∀ x s, Sub (h x s))
    (Inv : ℕ → σ → Vec B → Prop) (w v : X → ℕ) (a : ℝ≥0∞) (T₀ : ℕ) {e : X → σ → Vec B → ℝ≥0∞}
    (inv : ∀ t x s ψ, Inv t s ψ → Always (h x s) (fun o => Inv (t + w x) o.2) ψ)
    (he : ∀ t x s ψ, t ≤ T₀ → Inv t s ψ → e x s ψ ≤ v x * a * nsq ψ)
    {c : Comp X RX α} {T n : ℕ} (hT : c.Cost w T) (hn : c.Cost v n) {t s ψ} (ht : t + T ≤ T₀)
    (h0 : Inv t s ψ) : tot h e c s ψ ≤ n * a * nsq ψ := by
  induction c generalizing T n t s ψ with
  | pure a => exact zero_le
  | sample p k ih => exact ex_le_of_le p fun b _ => ih b (hT.of_sample b) (hn.of_sample b) ht h0
  | query x k ih =>
    obtain ⟨T', rfl, h1⟩ := cost_of_query hT
    obtain ⟨n', rfl, h2⟩ := cost_of_query hn
    rw [tot, Nat.cast_add, add_mul, add_mul]
    exact add_le_add (he t x s ψ (by omega) h0) ((wp_mono_always ((inv t x s ψ h0).mono
      fun o φ ho => ih o.1 (h1 _) (h2 _) (by omega) ho)).trans (wp_mul_nsq_le (hh x s) _ ψ))
end Tot

variable {Q A D Lab α : Type} [DecidableEq Q] [Fintype A] [Nonempty A] [Fintype D] [Nonempty D]
  [DecidableEq Lab] {M : Reg Q} {u : ℕ}

theorem cquery_local {R : Q → Type} [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {L L' : Log Q R}
    {q : Query R M} {b : Bas R M} (h : ∀ c, q.at' b.1 = some c → L.get c = L'.get c) (ψ) :
    cquery L q ψ b = cquery L' q ψ b := by
  have ht : target L q b.1 = target L' q b.1 := target_congr rfl h
  have hs : ∀ db, src L q (b.1, db) = src L' q (b.1, db) := fun db =>
    src_congr rfl fun c e => by simp [view, h c e]
  cases e : target L q b.1 with
  | none => rw [cquery_of_none e, cquery_of_none (ht ▸ e), ctrl_apply, ctrl_apply, hs]
  | some x =>
    rw [cquery_of_some e, cquery_of_some (ht ▸ e)]
    exact swap_congr fun o => by rw [ctrl_apply, ctrl_apply]; exact congrArg (fun w => swap x ψ (w, _)) (hs _)

/-- The calls: those of the model, and the value at master `a` and a label. -/
abbrev KX (A : Type) (M : Reg Q) (u : ℕ) (Lab : Type) := (Op (fun _ : Q => A) M ⊕ Q) ⊕ Fin u × Lab
abbrev KR : KX A M u Lab → Type := SumR (SumR OpR fun _ => A) fun _ => A

/-- `dv` answers the first call for each master and label, a coin the later ones. -/
noncomputable def kdfP (dv : Fin u × Lab → Comp Q (fun _ => A) A) :
    ∀ x : KX A M u Lab, List (Fin u × Lab) → Prog (fun _ => A) M Q (fun _ => A) (KR x × List (Fin u × Lab))
  | .inl x, U => (·, U) <$> ask x
  | .inr y, U => (·, y :: U) <$> liftR (if y ∈ U then coin (PMF.uniformOfFintype A) else dv y)

variable (pt : D → Lab → Q)

def atMaster (q : Q) : Prop := ∃ m l, q = pt m l

open Classical in
noncomputable def wOra : KX A M u Lab → ℕ
  | .inl (.inl (.act _)) => 0
  | .inl (.inl (.query _)) => 1
  | .inl (.inr q) => if atMaster pt q then 1 else 0
  | .inr _ => 0
def wDer : KX A M u Lab → ℕ := Sum.elim (fun _ => 0) fun _ => 1

abbrev KL (Q A : Type) := Log Q fun _ => A
def addL (L : KL Q A) (q : Q) (r : A) : KL Q A := if L.get q = none then ⟨q, r⟩ :: L else L

/-- State: the calls made, the real table and the ideal table. -/
abbrev KS (u : ℕ) (Lab Q A : Type) := List (Fin u × Lab) × KL Q A × KL Q A

noncomputable def hR (ms : Fin u → D) : ∀ x : KX A M u Lab, KS u Lab Q A →
    KProg (Bas (fun _ => A) M) (KR x × KS u Lab Q A)
  | .inl (.inl o), s => (fun r => (r.1, s.1, r.2, s.2.2)) <$> co (.inl o) s.2.1
  | .inl (.inr q), s => (fun r => (r.1, s.1, r.2, addL s.2.2 q r.1)) <$> cread q s.2.1
  | .inr y, s => if y ∈ s.1 then (·, y :: s.1, s.2) <$> coin (PMF.uniformOfFintype A) else
      (fun r => (r.1, y :: s.1, r.2, s.2.2)) <$> cread (pt (ms y.1) y.2) s.2.1

noncomputable def hI (ms : Fin u → D) : ∀ x : KX A M u Lab, KS u Lab Q A →
    KProg (Bas (fun _ => A) M) (KR x × KS u Lab Q A)
  | .inl (.inl o), s => (fun r => (r.1, s.1, s.2.1, r.2)) <$> co (.inl o) s.2.2
  | .inl (.inr q), s => (fun r => (r.1, s.1, addL s.2.1 q r.1, r.2)) <$> cread q s.2.2
  | .inr y, s => if y ∈ s.1 then (·, y :: s.1, s.2) <$> coin (PMF.uniformOfFintype A) else
      (fun r => (r.1, y :: s.1, r.2, s.2.2)) <$> cfresh (pt (ms y.1) y.2) s.2.1

/-- A program of the model with state `U`, on the compressed oracle. -/
noncomputable def onCo (dv : Fin u × Lab → Comp Q (fun _ => A) A) (x : KX A M u Lab)
    (s : List (Fin u × Lab) × KL Q A) :
    KProg (Bas (fun _ => A) M) (KR x × List (Fin u × Lab) × KL Q A) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (toGame (kdfP dv x s.1)).sim co s.2

theorem hR_proj (ms : Fin u → D) (x : KX A M u Lab) (s F ψ) :
    wp (hR pt ms x s) (fun o => F (o.1, o.2.1, o.2.2.1)) ψ =
      wp (onCo (fun y => ask (pt (ms y.1) y.2)) x (s.1, s.2.1)) F ψ := by
  rcases x with (o | q) | y
  · simp only [hR, onCo, kdfP, toGame, subst_map, subst_ask, sim_map, sim_ask, wp_map]
  · simp only [hR, onCo, kdfP, toGame, subst_map, subst_ask, sim_map, sim_ask, wp_map]; rfl
  · simp only [hR, onCo, kdfP]
    split_ifs
    · rfl
    · simp only [liftR, toGame, subst_map, subst_ask, sim_map, sim_ask, wp_map]; rfl

theorem hI_proj (ms : Fin u → D) (x : KX A M u Lab) (s F ψ) :
    wp (hI pt ms x s) (fun o => F (o.1, o.2.1, o.2.2.2)) ψ =
      wp (onCo (fun _ => coin (PMF.uniformOfFintype A)) x (s.1, s.2.2)) F ψ := by
  rcases x with (o | q) | y
  · simp only [hI, onCo, kdfP, toGame, subst_map, subst_ask, sim_map, sim_ask, wp_map]
  · simp only [hI, onCo, kdfP, toGame, subst_map, subst_ask, sim_map, sim_ask, wp_map]; rfl
  · simp only [hI, onCo, kdfP]
    split_ifs <;> rfl

theorem cfresh_sub (q : Q) (L : KL Q A) : Sub (cfresh (M := M) q L) := .sample _ _ fun _ => .pure _

theorem hR_sub (ms : Fin u → D) (x : KX A M u Lab) (s) : Sub (hR pt ms x s) := by
  rcases x with (o | q) | y
  exacts [(co_sub _ _).map _, (cread_sub _ _).map _, by
    simp only [hR]; split_ifs; exacts [(Sub.coin _).map _, (cread_sub _ _).map _]]

theorem hI_sub (ms : Fin u → D) (x : KX A M u Lab) (s) : Sub (hI pt ms x s) := by
  rcases x with (o | q) | y
  exacts [(co_sub _ _).map _, (cread_sub _ _).map _, by
    simp only [hI]; split_ifs; exacts [(Sub.coin _).map _, (cfresh_sub _ _).map _]]

/-- The inputs under one of the masters. -/
def under' (ms : Fin u → D) : Set Q := {q | ∃ a l, q = pt (ms a) l}

structure KInv (ms : Fin u → D) (s : KS u Lab Q A) : Prop where
  off : ∀ q ∉ under' pt ms, s.2.1.get q = s.2.2.get q
  on : ∀ q, s.2.1.get q ≠ none → s.2.2.get q ≠ none ∨ ∃ y ∈ s.1, q = pt (ms y.1) y.2

theorem get_addL (L : KL Q A) (q r x) :
    (addL L q r).get x = if x = q then (L.get q).or (some r) else L.get x := by
  unfold addL
  by_cases h : x = q
  · subst h; cases e : L.get x <;> simp [e]
  · cases e : L.get q <;> simp [h, Log.get_cons_ne]

theorem always_cread' (q : Q) (L : KL Q A) (ψ : Vec (Bas (fun _ => A) M)) :
    Always (cread q L) (fun o _ => o.2 = addL L q o.1 ∧ ∀ r, L.get q = some r → o.1 = r) ψ :=
  always_cread (fun r h => by simp [addL, h]) (fun _ r h => by simp [addL, h])
    fun _ r h => by simp [addL, h]

theorem co_op_log (o : Op (fun _ : Q => A) M) (L ψ) :
    Always (co (.inl o) L) (fun r _ => r.2 = L) ψ := by
  cases o
  exacts [fun _ => rfl, fun _ => rfl]

theorem hI_inv (ms : Fin u → D) (x : KX A M u Lab) (s ψ) (h : KInv pt ms s) :
    Always (hI pt ms x s) (fun o _ => KInv pt ms o.2) ψ := by
  rcases x with (o | q) | y
  · exact (always_map ..).2 ((co_op_log o _ ψ).mono fun r _ e => by simpa only [e] using h)
  · refine (always_map ..).2 ((always_cread' q _ ψ).mono fun r _ e => ⟨fun x hx => ?_, fun x hx => ?_⟩)
    · simp only [e.1, get_addL]; split_ifs with e'
      · subst e'; rw [h.off _ hx]
      · exact h.off x hx
    · simp only [e.1, get_addL] at hx ⊢; split_ifs at hx ⊢ with e'
      · left; cases s.2.2.get q <;> simp
      · exact h.on x hx
  · simp only [hI]; split_ifs
    · exact fun r _ => ⟨h.off, fun q hq => (h.on q hq).imp_right fun ⟨z, hz, e⟩ => ⟨z, by simp [hz], e⟩⟩
    · refine fun r _ => ⟨fun q hq => ?_, fun q hq => ?_⟩
      · exact (Log.get_cons_ne (fun e => hq ⟨_, _, e⟩) _ _).trans (h.off q hq)
      · by_cases e : q = pt (ms y.1) y.2
        · exact .inr ⟨y, by simp, e⟩
        · exact (h.on q (by rwa [Log.get_cons_ne e] at hq)).imp_right
            fun ⟨z, hz, e⟩ => ⟨z, by simp [hz], e⟩

open Classical in
noncomputable def eOra (ms : Fin u → D) : KX A M u Lab → List (Fin u × Lab) × KL Q A →
    Vec (Bas (fun _ => A) M) → ℝ≥0∞
  | .inl (.inl (.query q)), _, ψ => 4 * nsq (proj (fun b => ∃ c ∈ under' pt ms, q.at' b.1 = some c) ψ)
  | .inl (.inr q), _, ψ => if q ∈ under' pt ms then 4 * nsq ψ else 0
  | _, _, _ => 0

open Classical in
noncomputable def eDer (ms : Fin u → D) : KX A M u Lab → List (Fin u × Lab) × KL Q A →
    Vec (Bas (fun _ => A) M) → ℝ≥0∞
  | .inr y, s, ψ => 4 * (known {pt (ms y.1) y.2} s.2 ψ +
      (if ∃ a, a ≠ y.1 ∧ ms a = ms y.1 then 1 else 0) * nsq ψ)
  | _, _, _ => 0

variable {pt} (hpt : ∀ m l m' l', pt m l = pt m' l' → m = m' ∧ l = l')
include hpt

theorem kdf_dev (ms : Fin u → D) (x : KX A M u Lab) (s ψ) (h : KInv pt ms s) :
    let d := rt (eOra pt ms x (s.1, s.2.2) ψ) + rt (eDer pt ms x (s.1, s.2.2) ψ)
    Dev (hR pt ms x s) (hI pt ms x s) ψ d ∧ Dev (hI pt ms x s) (hR pt ms x s) ψ d := by
  classical
  rcases x with (o | q) | y
  · cases o with
    | act I => exact ⟨.refl _ _ _, .refl _ _ _⟩
    | query q =>
      have key : ∀ (L L' : KL Q A), (∀ c ∉ under' pt ms, L.get c = L'.get c) →
          Dev (apply (cquery L q)) (apply (cquery L' q)) ψ
            (rt (4 * nsq (proj (fun b => ∃ c ∈ under' pt ms, q.at' b.1 = some c) ψ))) := by
        intro L L' e
        rw [rt_four_mul]
        refine Dev.of_part (.apply fun _ => (nsq_cquery _).le) (.apply fun _ => (nsq_cquery _).le)
          _ ψ fun f _ => ?_
        rw [wp_apply, wp_apply, cquery_proj (fun b b' h₁ _ => by rw [h₁]),
          cquery_proj (fun b b' h₁ _ => by rw [h₁])]
        congr 1; funext b
        rw [proj_apply, proj_apply]; split_ifs with hb
        · rfl
        · exact cquery_local (fun c hc => e c fun hu => hb ⟨c, hu, hc⟩) ψ
      simp only [hR, hI, co, Functor.map_map, eOra, eDer, rt_zero, add_zero]
      exact ⟨(key _ _ h.off).map _, (key _ _ fun c hc => (h.off c hc).symm).map _⟩
  · simp only [eOra, eDer, rt_zero, add_zero]
    split_ifs with hq
    · have : rt (nsq ψ) ≤ rt (4 * nsq ψ) := rt_mono (le_mul_of_one_le_left' (by norm_num))
      exact ⟨(Dev.triv (hR_sub ..) _ _).mono this, (Dev.triv (hI_sub ..) _ _).mono this⟩
    · have e : hR pt ms (M := M) (.inl (.inr q)) s = hI pt ms (.inl (.inr q)) s := by
        have := h.off q hq
        simp only [hR, hI, cread, addL, ← this]
        cases s.2.1.get q
        exacts [by simp [Functor.map_map], rfl]
      rw [e]; exact ⟨.refl _ _ _, .refl _ _ _⟩
  · simp only [hR, hI, eOra, eDer, rt_zero, zero_add]
    by_cases hy : y ∈ s.1
    · simp only [if_pos hy]; exact ⟨.refl _ _ _, .refl _ _ _⟩
    simp only [if_neg hy]
    have le : known {pt (ms y.1) y.2} s.2.1 ψ ≤ known {pt (ms y.1) y.2} s.2.2 ψ +
        (if ∃ a, a ≠ y.1 ∧ ms a = ms y.1 then 1 else 0) * nsq ψ := by
      split_ifs with hc
      · rw [one_mul]; exact (known_le_nsq ..).trans le_add_self
      rw [zero_mul, add_zero, known_eq, known_eq]
      refine Finset.sum_le_sum fun b _ => ?_
      gcongr
      split_ifs with h1 h2
      any_goals simp
      refine h2 ?_
      obtain ⟨_, rfl, h1⟩ := h1
      refine ⟨_, rfl, ?_⟩
      cases e : s.2.1.get (pt (ms y.1) y.2) with
      | none =>
        simp only [view, e, Option.none_or] at h1 ⊢
        cases s.2.2.get (pt (ms y.1) y.2) <;> simp [h1]
      | some r =>
        rcases h.on _ (by rw [e]; simp) with h3 | ⟨z, hz, h3⟩
        · obtain ⟨r', h3⟩ := Option.ne_none_iff_exists'.1 h3
          simp [view, h3]
        · obtain ⟨e1, e2⟩ := hpt _ _ _ _ h3
          by_cases ez : z.1 = y.1
          · exact absurd ((Prod.ext ez e2.symm : z = y) ▸ hz) hy
          · exact absurd ⟨z.1, ez, e1.symm⟩ hc
    have := dev_cread (M := M) (pt (ms y.1) y.2) s.2.1 ψ
    exact ⟨(this.1.map _).mono (rt_mono (by gcongr)), (this.2.map _).mono (rt_mono (by gcongr))⟩

theorem pr_point (a : Fin u) (q : Q) :
    Pr (PMF.uniformOfFintype (Fin u → D)) (fun ms => ∃ l, q = pt (ms a) l) ≤
      (Fintype.card D : ℝ≥0∞)⁻¹ :=
  Bets.Pr_uniform_le_of_update (M := fun _ => D) a _ fun G => Hidden.pr_unif_unique (by
    rintro m m' ⟨l, e⟩ ⟨l', e'⟩
    simp only [Function.update_self] at e e'
    exact (hpt _ _ _ _ (e.symm.trans e')).1)

theorem pr_under (q : Q) : Pr (PMF.uniformOfFintype (Fin u → D)) (fun ms => q ∈ under' pt ms) ≤
    u * (Fintype.card D : ℝ≥0∞)⁻¹ :=
  (Pr_exists_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ => pr_point hpt a q).trans (by simp))

omit hpt in
theorem pr_clash (a : Fin u) : Pr (PMF.uniformOfFintype (Fin u → D))
    (fun ms => ∃ b, b ≠ a ∧ ms b = ms a) ≤ u * (Fintype.card D : ℝ≥0∞)⁻¹ := by
  have : ∀ b, Pr (PMF.uniformOfFintype (Fin u → D)) (fun ms => b ≠ a ∧ ms b = ms a) ≤
      (Fintype.card D : ℝ≥0∞)⁻¹ := fun b =>
    Bets.Pr_uniform_le_of_update (M := fun _ => D) a _ fun G => Hidden.pr_unif_unique (by
      rintro m m' ⟨h, e⟩ ⟨-, e'⟩
      simp only [Function.update_self, Function.update_of_ne h] at e e'
      exact e.symm.trans e')
  exact (Pr_exists_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun b _ => this b).trans (by simp))

omit hpt in
theorem ex_ite {γ : Type} (p : PMF γ) (E : γ → Prop) [DecidablePred E] :
    (Ex p fun a => if E a then 1 else 0) = Pr p E := by rw [pr_eq_ex]; congr; funext a; congr

theorem ex_eOra (x : KX A M u Lab) (s ψ) :
    (Ex (PMF.uniformOfFintype (Fin u → D)) fun ms => eOra pt ms x s ψ) ≤
      wOra pt x * (4 * (u * (Fintype.card D : ℝ≥0∞)⁻¹)) * nsq ψ := by
  classical
  rcases x with ((I | q) | q) | y
  · exact ex_le_of_le _ fun _ _ => zero_le
  · simp only [eOra, wOra, ex_const_mul, Nat.cast_one, one_mul]
    have : ∀ ms : Fin u → D, nsq (proj (fun b => ∃ c ∈ under' pt ms, q.at' b.1 = some c) ψ) =
        ∑ b, (if ∃ c ∈ under' pt ms, q.at' b.1 = some c then 1 else 0) * ‖ψ b‖ₑ ^ 2 := fun ms =>
      Finset.sum_congr rfl fun b _ => by rw [proj_apply]; split_ifs <;> simp
    simp only [this, ex_finset_sum, ex_mul_const]
    rw [mul_assoc 4]
    refine mul_le_mul_right ?_ _
    rw [nsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_left ?_ _
    rw [ex_ite]
    cases e : q.at' b.1 with
    | none => simp
    | some c => simpa using pr_under hpt c
  · simp only [eOra, wOra]
    split_ifs with hq
    · have : ∀ ms : Fin u → D, (if q ∈ under' pt ms then 4 * nsq ψ else 0) =
          (if q ∈ under' pt ms then 1 else 0) * (4 * nsq ψ) := fun ms => by split_ifs <;> simp
      simp only [this, ex_mul_const, ex_ite]
      grw [pr_under hpt q]
      exact le_of_eq (by push_cast; ring)
    · exact ex_le_of_le _ fun ms _ => (if_neg fun ⟨a, l, e⟩ => hq ⟨_, _, e⟩).le.trans zero_le
  · exact ex_le_of_le _ fun _ _ => zero_le

theorem ex_eDer (x : KX A M u Lab) (s ψ) {T : ℕ} (h : Supp (atMaster pt) T s.2 ψ) :
    (Ex (PMF.uniformOfFintype (Fin u → D)) fun ms => eDer pt ms x s ψ) ≤
      wDer x * (4 * ((T + u : ℕ) * (Fintype.card D : ℝ≥0∞)⁻¹)) * nsq ψ := by
  classical
  rcases x with x | y
  · exact ex_le_of_le _ fun _ _ => zero_le
  simp only [eDer, ex_const_mul, ex_add, ex_mul_const, ex_ite]
  grw [pr_clash, ex_known_le _ (S := fun ms : Fin u → D => {pt (ms y.1) y.2}) (rel := atMaster pt) (fun ms _ q hq => ⟨_, _, hq⟩)
    fun q => (Pr_mono _ fun ms _ hq => ⟨_, hq⟩).trans (pr_point hpt y.1 q), h.pot_le]
  exact le_of_eq (by simp only [wDer, Sum.elim_inr]; push_cast; ring)

omit hpt in
theorem onCo_sub (dv : Fin u × Lab → Comp Q (fun _ => A) A) (x : KX A M u Lab) (s) :
    Sub (onCo dv x s) := (Sub.sim co_sub _ _).map _

omit hpt in
theorem onCo_supp (x : KX A M u Lab) (s) {t ψ} (h : Supp (atMaster pt) t s.2 ψ) :
    Always (onCo (fun _ => coin (PMF.uniformOfFintype A)) x s)
      (fun o => Supp (atMaster pt) (t + wOra pt x) o.2.2) ψ := by
  rcases x with (o | q) | y
  · simp only [onCo, kdfP, toGame, subst_map, subst_ask, sim_map, sim_ask, always_map]
    cases o <;> exact co_supp _ _ h
  · simp only [onCo, kdfP, toGame, subst_map, subst_ask, sim_map, sim_ask, always_map]
    exact co_supp _ (.inr (.ask q)) h
  · simp only [onCo, kdfP, ite_self]; exact fun _ _ => h

omit hpt in
theorem run_onCo (dv : Fin u × Lab → Comp Q (fun _ => A) A) (c : Comp (KX A M u Lab) KR α)
    (g : α → ℝ≥0∞) : Ex (law (toGame (Prod.fst <$> c.sim (kdfP dv) []))) g =
      wp (c.sim (onCo dv) ([], [])) (fun o => out g o.1) (start _ M) := by
  rw [law_eq_cval, cval, toGame, subst_map, subst_sim, sim_map, sim_sim, wp_map,
    wp_map]
  rfl

/-- The loss, for `T` calls that may touch a master's inputs and `n` derivations. -/
noncomputable def kdfErr (D : Type) [Fintype D] (T n u : ℕ) : ℝ≥0∞ :=
  4 * T * rt (u * (Fintype.card D : ℝ≥0∞)⁻¹) + 4 * n * rt ((T + u : ℕ) * (Fintype.card D : ℝ≥0∞)⁻¹)

/-- The amplitude form. -/
theorem kdf_rt {c : Comp (KX A M u Lab) KR α} {T n : ℕ} (hT : c.Cost (wOra pt) T) (hn : c.Cost wDer n)
    (E : α → Prop) :
    let p := Pr ((PMF.uniformOfFintype (Fin u → D)).bind fun ms =>
      law (toGame (Prod.fst <$> c.sim (kdfP fun y => ask (pt (ms y.1) y.2)) []))) E
    let p' := Pr (law (toGame (Prod.fst <$> c.sim (kdfP fun _ => coin (PMF.uniformOfFintype A)) []))) E
    let d := 2 * T * rt (u * (Fintype.card D : ℝ≥0∞)⁻¹) + 2 * n * rt ((T + u : ℕ) * (Fintype.card D : ℝ≥0∞)⁻¹)
    rt p ≤ rt p' + d ∧ rt p' ≤ rt p + d := by
  classical
  let g : α → ℝ≥0∞ := fun a => if E a then 1 else 0
  have hg : ∀ a, g a ≤ 1 := fun a => by simp only [g]; split <;> simp
  let U := PMF.uniformOfFintype (Fin u → D)
  let ψ := start (fun _ : Q => A) M
  let h0 := onCo (M := M) (u := u) (Lab := Lab) fun _ => coin (PMF.uniformOfFintype A)
  let κ := (Fintype.card D : ℝ≥0∞)⁻¹
  let P := fun ms : Fin u → D => wp (c.sim (onCo fun y => ask (pt (ms y.1) y.2)) ([], [])) (fun o => out g o.1) ψ
  let P' := wp (c.sim h0 ([], [])) (fun o => out g o.1) ψ
  let e₁ := fun ms => (T : ℝ≥0∞) * tot h0 (eOra pt ms) c ([], []) ψ
  let e₂ := fun ms => (n : ℝ≥0∞) * tot h0 (eDer pt ms) c ([], []) ψ
  have hyb : ∀ ms, rt (P ms) ≤ rt P' + rt (e₁ ms) + rt (e₂ ms) ∧
      rt P' ≤ rt (P ms) + rt (e₁ ms) + rt (e₂ ms) := fun ms => by
    have := hybrid_tot₂ (h' := hI pt ms) (hR_sub pt ms) (fun s _ => KInv pt ms s) (wOra pt) wDer
      (fun x s => eOra pt ms x (s.1, s.2.2)) (fun x s => eDer pt ms x (s.1, s.2.2))
      (by
        rintro (((I | q) | q) | y) s φ h
        exacts [rfl, by simp [wOra] at h,
          if_neg fun ⟨a, l, e⟩ => by simp [wOra, show atMaster pt q from ⟨_, _, e⟩] at h, rfl])
      (by rintro (x | y) s φ h; exacts [rfl, by simp [wDer] at h])
      (fun x s φ h => hI_inv pt ms x s φ h) hT hn (f := fun o => out g o.1)
      (fun o => Eff.out hg _) (s := ([], [], [])) (ψ := ψ) ⟨fun _ _ => rfl, by simp⟩
    rw [wp_proj (fun s : KS u Lab Q A => (s.1, s.2.1)) (hR_proj pt ms), wp_proj (fun s : KS u Lab Q A => (s.1, s.2.2)) (hI_proj pt ms),
      tot_proj (fun s : KS u Lab Q A => (s.1, s.2.2)) (hI_proj pt ms),
      tot_proj (fun s : KS u Lab Q A => (s.1, s.2.2)) (hI_proj pt ms)] at this
    exact ⟨this.1 fun x s φ h => (kdf_dev hpt ms x s φ h).1,
      this.2 fun x s φ h => (kdf_dev hpt ms x s φ h).2⟩
  have b₁ : rt (Ex U e₁) ≤ 2 * T * rt (u * κ) := by
    simp only [e₁, h0, U, ψ, ex_const_mul, tot_ex]
    refine (rt_mono (mul_le_mul_right (tot_le_mul (onCo_sub _) (fun _ _ => True) (wOra pt) _ _
      (fun x s φ _ => ⟨.of_forall _ (fun _ _ => trivial) _, ex_eOra hpt x s φ⟩) hT trivial) _)).trans ?_
    rw [← rt_sq_mul, nsq_start]; exact le_of_eq (congrArg rt (by ring))
  have b₂ : rt (Ex U e₂) ≤ 2 * n * rt ((T + u : ℕ) * κ) := by
    simp only [e₂, h0, U, ψ, ex_const_mul, tot_ex]
    refine (rt_mono (mul_le_mul_right (tot_budget (onCo_sub _) (fun t s φ => Supp (atMaster pt) t s.2 φ) (wOra pt) wDer _ T
      (fun t x s φ h => onCo_supp x s h) (fun t x s φ ht h => ex_eDer hpt x s φ (h.mono ht)) hT hn
      (t := 0) (s := ([], [])) (by simp) supp_start) _)).trans ?_
    rw [← rt_sq_mul, nsq_start]; exact le_of_eq (congrArg rt (by ring))
  have avg : ∀ {f f' : (Fin u → D) → ℝ≥0∞}, (∀ ms, rt (f ms) ≤ rt (f' ms) + rt (e₁ ms) + rt (e₂ ms)) →
      rt (Ex U f) ≤ rt (Ex U f') + (2 * T * rt (u * κ) + 2 * n * rt ((T + u : ℕ) * κ)) := by
    intro f f' h
    have a := rt_Ex_le U (f := f) (g := fun ms => (rt (f' ms) + rt (e₁ ms)) ^ 2) (e := e₂)
      fun ms _ => by rw [rt_of_sq]; exact h ms
    have b := rt_Ex_le U (f := fun ms => (rt (f' ms) + rt (e₁ ms)) ^ 2) (g := f') (e := e₁)
      fun ms _ => by rw [rt_of_sq]
    grw [a, b, b₁, b₂, add_assoc]
  have h1 := avg (f := P) (f' := fun _ => P') fun ms => (hyb ms).1
  have h2 := avg (f := fun _ => P') (f' := P) fun ms => (hyb ms).2
  rw [ex_const] at h1 h2
  have eP : Pr (U.bind fun ms => law (toGame (Prod.fst <$> c.sim (kdfP fun y => ask (pt (ms y.1) y.2)) []))) E = Ex U P := by
    rw [pr_eq_ex, ex_bind]; simp only [run_onCo]; rfl
  have eP' : Pr (law (toGame (Prod.fst <$> c.sim (kdfP fun _ => coin (PMF.uniformOfFintype A)) []))) E = P' := by
    rw [pr_eq_ex, run_onCo]
  exact ⟨eP ▸ eP' ▸ h1, eP ▸ eP' ▸ h2⟩

theorem kdf_close {c : Comp (KX A M u Lab) KR α} {T n : ℕ} (hT : c.Cost (wOra pt) T)
    (hn : c.Cost wDer n) :
    Close (kdfErr D T n u)
      ((PMF.uniformOfFintype (Fin u → D)).bind fun ms => law (toGame (Prod.fst <$> c.sim (kdfP fun y => ask (pt (ms y.1) y.2)) [])))
      (law (toGame (Prod.fst <$> c.sim (kdfP fun _ => coin (PMF.uniformOfFintype A)) []))) := fun E => by
  have h := kdf_rt hpt hT hn E
  rw [show kdfErr D T n u = 2 * (2 * T * rt (u * (Fintype.card D : ℝ≥0∞)⁻¹) +
    2 * n * rt ((T + u : ℕ) * (Fintype.card D : ℝ≥0∞)⁻¹)) from by unfold kdfErr; ring]
  exact ⟨le_add_of_rt h.1 (Pr_le_one _ _), le_add_of_rt h.2 (Pr_le_one _ _)⟩

end Sylvanite.Quantum
