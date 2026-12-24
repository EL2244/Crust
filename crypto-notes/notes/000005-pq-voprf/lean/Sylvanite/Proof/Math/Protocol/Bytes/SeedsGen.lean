import Sylvanite.Proof.Math.Oracle.Loops
import Sylvanite.Spec.Seeded
/-! Answers to queries under a fresh secret seed are as good as coins. -/
open ENNReal
namespace Sylvanite.Seeds
open Sylvanite.Comp Privacy Suite Seeding

/-! ### Closeness under every oracle -/
section RC
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β T : Type} {ε δ : ℝ≥0∞}

def RC (ε : ℝ≥0∞) (c c' : Comp Q R α) : Prop :=
  ∀ (σ : Type) (h : ∀ q, σ → PMF (R q × σ)) (s : σ), Close ε (c.run h s) (c'.run h s)

theorem RC.of_eq {c c' : Comp Q R α}
    (e : ∀ (σ : Type) (h : ∀ q, σ → PMF (R q × σ)) (s : σ), c.run h s = c'.run h s) : RC ε c c' :=
  fun σ h s => Close.of_eq (e σ h s)

theorem RC.trans {a b c : Comp Q R α} (h : RC ε a b) (h' : RC δ b c) : RC (ε + δ) a c :=
  fun σ g s => (h σ g s).trans (h' σ g s)

theorem RC.mono {a b : Comp Q R α} (h : RC ε a b) (e : ε ≤ δ) : RC δ a b :=
  fun σ g s => (h σ g s).mono e

theorem RC.bind {c c' : Comp Q R α} {f f' : α → Comp Q R β} (h : RC ε c c')
    (hf : ∀ a, RC δ (f a) (f' a)) : RC (ε + δ) (c >>= f) (c' >>= f') := fun σ g s => by
  rw [run_bind, run_bind]; exact (h σ g s).bind fun o => hf o.1 σ g o.2

theorem RC.refl (c : Comp Q R α) : RC ε c c := RC.of_eq fun _ _ _ => rfl

theorem RC.right (c : Comp Q R α) {f f' : α → Comp Q R β} (hf : ∀ a, RC δ (f a) (f' a)) :
    RC δ (c >>= f) (c >>= f') := by simpa using (RC.refl (ε := 0) c).bind hf

theorem RC.subst {c c' : Comp Q R α} (h : RC ε c c') (g : ∀ q, Comp Q' R' (R q)) :
    RC ε (c.subst g) (c'.subst g) := fun σ k s => by
  rw [run_subst, run_subst]; exact h σ _ s

theorem RC.coin_comm (p : PMF T) (c : Comp Q R α) (k : T → α → Comp Q R β) :
    RC 0 (coin p >>= fun t => c >>= k t) (c >>= fun a => coin p >>= fun t => k t a) :=
  RC.of_eq fun σ h s => by
    simp only [coin_bind, run_sample, run_bind]; exact PMF.bind_comm _ _ _

theorem RC.coin_drop (p : PMF T) (c : Comp Q R α) : RC 0 (coin p >>= fun _ => c) c :=
  RC.of_eq fun σ h s => by simp only [coin_bind, run_sample, PMF.bind_const]

theorem coin_pi_succ {n : ℕ} (p : PMF T) (k : (Fin (n + 1) → T) → Comp Q R α) :
    RC 0 (coin (piPMF fun _ => p) >>= k)
      (coin p >>= fun a => coin (piPMF fun _ : Fin n => p) >>= fun r => k (Fin.cons a r)) :=
  RC.of_eq fun σ h s => by
    simp only [coin_bind, run_sample, piPMF_fin_succ, PMF.bind_bind, PMF.bind_map]; rfl

theorem RC.firstSomeN {p : PMF T} {c : T → Comp Q R (Option α)} {c' : Comp Q R (Option α)}
    (h : RC ε (coin p >>= c) c') (n : ℕ) :
    RC (n * ε) (coin (piPMF fun _ : Fin n => p) >>= fun ts => firstSomeN c (List.ofFn ts))
      (retryN c' n) := by
  induction n with
  | zero => simpa [Seeding.firstSomeN, retryN] using RC.coin_drop _ _
  | succ n ih =>
    refine ((coin_pi_succ p _).trans (δ := 0 + (ε + n * ε)) ?_).mono (le_of_eq (by push_cast; ring))
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Seeding.firstSomeN, retryN]
    refine (RC.right _ fun a => RC.coin_comm _ _ _).trans ?_
    rw [← bind_assoc']
    refine h.bind fun o => ?_
    cases o with
    | some a => exact (RC.coin_drop _ _).mono zero_le
    | none =>
      simp only [map_def, ← bind_assoc']
      simpa using ih.bind (δ := 0) fun _ => RC.refl _

theorem RC.firstSome {p : PMF T} {c : T → Comp Q R (Option α)} {c' : Comp Q R (Option α)}
    (h : RC ε (coin p >>= c) c') (n : ℕ) :
    RC (n * ε) (coin (piPMF fun _ : Fin n => p) >>= fun ts => firstSome c (List.ofFn ts))
      (retry c' n) := by
  induction n with
  | zero => simpa [Seeding.firstSome, Suite.retry] using RC.coin_drop _ _
  | succ n ih =>
    refine ((coin_pi_succ p _).trans (δ := 0 + (ε + n * ε)) ?_).mono (le_of_eq (by push_cast; ring))
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Seeding.firstSome, Suite.retry]
    refine (RC.right _ fun a => RC.coin_comm _ _ _).trans ?_
    rw [← bind_assoc']
    refine h.bind fun o => ?_
    cases o with
    | some a => exact (RC.coin_drop _ _).mono zero_le
    | none => exact ih

theorem RC.pi_forFin (p : PMF T) (y : T → Comp Q R α) (n : ℕ) :
    RC 0 (coin (piPMF fun _ : Fin n => p) >>= fun σ => forFin fun a => y (σ a))
      (forFin fun _ => coin p >>= y) := by
  induction n with
  | zero => simpa [forFin_zero] using RC.coin_drop _ _
  | succ n ih =>
    refine ((coin_pi_succ p _).trans (δ := 0) ?_).mono (by simp)
    simp only [forFin_succ, Fin.cons_zero, Fin.cons_succ, bind_assoc']
    refine RC.right _ fun a => ((RC.coin_comm _ _ _).trans (δ := 0) ?_).mono (by simp)
    refine RC.right _ fun b => ?_
    rw [← bind_assoc']
    simpa using ih.bind (δ := 0) fun _ => RC.refl _

theorem firstSome_snd {ι : Type} (c : T → Comp Q R (Option α)) (ts : ι → T) (l : List ι) :
    Option.map Prod.snd <$> firstSome (fun a => Option.map (a, ·) <$> c (ts a)) l
      = firstSome c (l.map ts) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Seeding.firstSome, List.map_cons, map_def, bind_assoc'] at ih ⊢
    congr 1; funext o
    cases o with
    | none => exact ih
    | some b => rfl
end RC

/-! ### Closeness in context, next to a lazy oracle with seeded queries -/
variable {Q X Sd σ : Type} {R : Q → Type} {RX : X → Type} [DecidableEq X]
  [∀ q, Fintype (RX q)] [∀ q, Nonempty (RX q)] (h : ∀ q, σ → PMF (R q × σ))
  (seedOf : X → Option Sd) {α β : Type} {ε δ : ℝ≥0∞}

noncomputable abbrev G := sumH h (ro (unif RX))

/-- Counts the seeded queries. -/
def wS : Q ⊕ X → ℕ
  | .inl _ => 0
  | .inr x => if (seedOf x).isSome then 1 else 0

/-- The number of seeded entries. -/
def wt (L : Log X RX) : ℕ := L.countP fun e => (seedOf e.1).isSome

theorem wt_step (q : Q ⊕ X) (t : σ × Log X RX) :
    ∀ o ∈ (G h q t).support, wt seedOf o.2.2 ≤ wt seedOf t.2 + wS seedOf q := by
  rcases q with q | q <;>
    simp only [G, sumH, PMF.support_map, Set.mem_image, forall_exists_index, and_imp]
  · rintro _ o - rfl; simp
  · rintro _ o ho rfl
    rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e, wt, wS, List.countP_cons]

theorem wt_run {c : Comp (Q ⊕ X) (SumR R RX) α} {n : ℕ} (hc : c.Cost (wS seedOf) n)
    (t : σ × Log X RX) : ∀ o ∈ (c.run (G h) t).support, wt seedOf o.2.2 ≤ wt seedOf t.2 + n :=
  Cost.run_measure (fun t : σ × Log X RX => wt seedOf t.2) (wt_step h seedOf) hc t

/-- Close from every table with at most `TL` seeded entries, before every continuation with at
most `TK` seeded queries. -/
def CC (δ : ℝ≥0∞) (TL TK : ℕ) (c c' : Comp (Q ⊕ X) (SumR R RX) α) : Prop :=
  ∀ (γ : Type) (K : α → Comp (Q ⊕ X) (SumR R RX) γ), (∀ a, (K a).Cost (wS seedOf) TK) →
    ∀ t : σ × Log X RX, wt seedOf t.2 ≤ TL →
      Close δ (((c >>= K).run (G h) t).map Prod.fst) (((c' >>= K).run (G h) t).map Prod.fst)

variable {h seedOf} {TL TK : ℕ}

theorem CC.of_RC {c c' : Comp (Q ⊕ X) (SumR R RX) α} (e : RC ε c c') : CC h seedOf ε TL TK c c' :=
  fun _ K _ t _ => by simpa using ((e.bind (δ := 0) fun a => RC.refl (K a)) _ _ t).map Prod.fst

theorem CC.trans {a b c : Comp (Q ⊕ X) (SumR R RX) α} (e : CC h seedOf ε TL TK a b)
    (e' : CC h seedOf δ TL TK b c) : CC h seedOf (ε + δ) TL TK a c :=
  fun γ K hK t ht => (e γ K hK t ht).trans (e' γ K hK t ht)

theorem CC.mono {a b : Comp (Q ⊕ X) (SumR R RX) α} (e : CC h seedOf ε TL TK a b) (le : ε ≤ δ) :
    CC h seedOf δ TL TK a b := fun γ K hK t ht => (e γ K hK t ht).mono le

theorem CC.left {c c' : Comp (Q ⊕ X) (SumR R RX) α} {f : α → Comp (Q ⊕ X) (SumR R RX) β} {m : ℕ}
    (e : CC h seedOf ε TL (m + TK) c c') (hf : ∀ a, (f a).Cost (wS seedOf) m) :
    CC h seedOf ε TL TK (c >>= f) (c' >>= f) := fun γ K hK t ht => by
  rw [bind_assoc', bind_assoc']; exact e γ _ (fun a => (hf a).bind hK) t ht

theorem CC.right {c : Comp (Q ⊕ X) (SumR R RX) α} {f f' : α → Comp (Q ⊕ X) (SumR R RX) β}
    (hc : c.Cost (wS seedOf) 0) (e : ∀ a, CC h seedOf ε TL TK (f a) (f' a)) :
    CC h seedOf ε TL TK (c >>= f) (c >>= f') := fun γ K hK t ht => by
  rw [bind_assoc', bind_assoc', run_bind, run_bind, PMF.map_bind, PMF.map_bind]
  exact Close.bind_left fun o ho => e o.1 γ K hK o.2 ((wt_run h seedOf hc t o ho).trans ht)

theorem CC.forFin {c : Comp (Q ⊕ X) (SumR R RX) α} {p : PMF α} (hc : c.Cost (wS seedOf) 1)
    (n : ℕ) (e : ∀ m ≤ n, CC h seedOf ε TL (m + TK) c (coin p)) :
    CC h seedOf (n * ε) TL TK (forFin fun _ : Fin n => c) (coin (piPMF fun _ => p)) := by
  induction n with
  | zero =>
    refine CC.of_RC (RC.of_eq fun _ _ _ => ?_)
    rw [show (piPMF fun _ : Fin 0 => p) = PMF.pure Fin.elim0 from by
      rw [← piPMF_pure]; congr; exact Subsingleton.elim _ _]
    simp [forFin_zero, PMF.pure_map]
  | succ n ih =>
    rw [forFin_succ]
    have h1 := (e n n.le_succ).left (f := fun a => Suite.forFin (fun _ : Fin n => c) >>=
      fun r => Comp.pure (Fin.cons a r : Fin (n + 1) → α)) fun a =>
        (cost_forFin fun _ => hc).bind' (m := 0) (fun _ => Cost.pure _ _) (by omega)
    have h2 := CC.right (c := coin p) (Cost.coin _ _) fun a =>
      CC.left (m := 0) (f := fun r => Comp.pure (Fin.cons a r : Fin (n + 1) → α))
        (by simpa using ih fun m hm => e m (by omega)) fun _ => Cost.pure _ _
    refine ((h1.trans h2).trans (δ := 0) (CC.of_RC (RC.of_eq fun _ _ _ => ?_))).mono
      (le_of_eq (by push_cast; ring))
    simp [piPMF_fin_succ, coin_bind, Function.comp_def, PMF.map]

variable (h) in
/-- From a table without entries in `A`, `c` has law `μ` and writes only in `A`. -/
def Fr (A : Set X) (c : Comp (Q ⊕ X) (SumR R RX) α) (μ : PMF α) : Prop :=
  ∀ t : σ × Log X RX, (∀ q ∈ A, t.2.get q = none) →
    Lift (fun o a => o.1 = a ∧ o.2.1 = t.1 ∧ ∀ q ∉ A, o.2.2.get q = t.2.get q) 0
      (c.run (G h) t) μ

theorem Fr.ask (q : X) :
    Fr h {q} (Comp.ask (Q := Q ⊕ X) (R := SumR R RX) (.inr q)) (unif RX q) := fun t ht => by
  rw [run_ask]
  simp only [G, sumH, ro_of_none _ (ht q rfl), PMF.map_comp]
  refine Lift.map_left (Lift.refl _ fun r _ => ⟨rfl, rfl, fun q' hq => Log.get_cons_ne hq _ _⟩)

theorem Fr.mono {A B : Set X} {c : Comp (Q ⊕ X) (SumR R RX) α} {μ} (e : Fr h A c μ) (s : A ⊆ B) :
    Fr h B c μ := fun t ht => (e t fun q hq => ht q (s hq)).mono
      (fun _ _ x => ⟨x.1, x.2.1, fun q hq => x.2.2 q fun h' => hq (s h')⟩) le_rfl

theorem Fr.forFin {n : ℕ} {e : Fin n → X} (he : Function.Injective e)
    {c : Fin n → Comp (Q ⊕ X) (SumR R RX) α} {p : PMF α} (hc : ∀ i, Fr h {e i} (c i) p) :
    Fr h (Set.range e) (forFin c) (piPMF fun _ => p) := by
  induction n with
  | zero =>
    refine fun t _ => Lift.of_forall fun o ho a _ => ?_
    simp only [forFin_zero, run_pure, PMF.mem_support_pure_iff] at ho
    exact ho ▸ ⟨Subsingleton.elim _ _, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro t ht
    rw [forFin_succ, run_bind, piPMF_fin_succ]
    refine ((hc 0 t fun q hq => ht q ⟨0, hq.symm⟩).bind (δ := 0) ?_).mono (fun _ _ x => x) (by simp)
    rintro o - a - ⟨rfl, h1, h2⟩
    have := ih (he.comp (Fin.succ_injective n)) (fun i => hc i.succ) o.2 (by
      rintro _ ⟨i, rfl⟩
      exact (h2 _ fun e' => Fin.succ_ne_zero i (he e')).trans (ht _ ⟨_, rfl⟩))
    rw [← map_def, run_map]
    refine Lift.map_iff (this.mono (fun x y hxy => ⟨by rw [hxy.1], hxy.2.1.trans h1,
      fun q hq => ?_⟩) le_rfl)
    rw [hxy.2.2 q fun ⟨i, hi⟩ => hq ⟨_, hi⟩, h2 q fun e' => hq ⟨0, e'.symm⟩]

omit [DecidableEq X] [∀ q, Fintype (RX q)] [∀ q, Nonempty (RX q)] in
theorem pr_seed [Fintype Sd] [Nonempty Sd] (L : Log X RX) :
    Pr (PMF.uniformOfFintype Sd) (fun s => ∃ e ∈ L, seedOf e.1 = some s)
      ≤ wt seedOf L / Fintype.card Sd := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    refine (Pr_or _ _ _).trans ?_
    cases hs : seedOf e.1 with
    | none => simpa [wt, hs, Pr_false] using ih
    | some s =>
      have : Pr (PMF.uniformOfFintype Sd) (fun s' => some s = some s') = (Fintype.card Sd : ℝ≥0∞)⁻¹ := by
        classical simp
      rw [this, show wt seedOf (e :: L) = wt seedOf L + 1 by simp [wt, hs], Nat.cast_succ,
        ENNReal.add_div, add_comm, one_div]
      gcongr

/-- **A fresh secret seed.** -/
theorem seed_CC [Fintype Sd] [Nonempty Sd] {F : Sd → Comp (Q ⊕ X) (SumR R RX) α} {μ : PMF α}
    (hF : ∀ s, Fr h {q | seedOf q = some s} (F s) μ) :
    CC h seedOf (((TL + TK : ℕ) : ℝ≥0∞) / Fintype.card Sd) TL TK
      (coin (PMF.uniformOfFintype Sd) >>= F) (coin μ) := by
  intro γ K hK t ht
  set I := (coin μ >>= K).run (G h) t with hI
  let bad : Sd → σ × Log X RX → Prop := fun s t => ∃ e ∈ t.2, seedOf e.1 = some s
  have hb : ∀ s q t, bad s t → ∀ o ∈ (G h q t).support, bad s o.2 := by
    rintro s (q | q) t ⟨e, he, hs⟩ <;>
      simp only [G, sumH, PMF.support_map, Set.mem_image, forall_exists_index, and_imp]
    · rintro _ o - rfl; exact ⟨e, he, hs⟩
    · rintro _ o ho rfl; exact ⟨e, (ro_suffix _ ho).subset he, hs⟩
  have key : ∀ s, Lift (fun o o' => bad s o'.2 ∨ o.1 = o'.1) 0 ((F s >>= K).run (G h) t) I := by
    intro s
    by_cases hs : bad s t
    · exact Lift.of_forall fun _ _ o ho => .inl (run_inv _ _ (hb s) _ _ hs o ho)
    rw [hI, run_bind, coin_bind, run_sample]
    refine ((hF s t fun q hq => ?_).bind (δ := 0) ?_).mono (fun _ _ x => x) (by simp)
    · cases e : t.2.get q with
      | none => rfl
      | some r => exact absurd ⟨_, Log.mem_of_get e, hq⟩ hs
    rintro o - a - ⟨rfl, h1, h2⟩
    refine (run_until_bad (fun u v : σ × Log X RX => u.1 = v.1 ∧
      ∀ q, seedOf q ≠ some s → u.2.get q = v.2.get q) (fun _ => False) (bad s) (by simp) (hb s)
      ?_ _ ⟨h1, h2⟩).mono (fun _ _ x => (x.resolve_left id).imp_right And.left) le_rfl
    rintro (q | q) u v ⟨e1, e2⟩ - hv
    · simp only [G, sumH, e1]
      exact Lift.of_map _ _ _ fun c _ => .inr (.inr ⟨rfl, rfl, e2⟩)
    by_cases hq : seedOf q = some s
    · refine Lift.of_forall fun _ _ o ho => .inr (.inl ?_)
      simp only [G, sumH, PMF.support_map, Set.mem_image] at ho
      obtain ⟨o, ho, rfl⟩ := ho
      exact ⟨_, Log.mem_of_get (ro_get _ ho), hq⟩
    · simp only [G, sumH]
      cases e : v.2.get q with
      | some r =>
        rw [ro_of_some _ e, ro_of_some _ ((e2 q hq).trans e), PMF.pure_map, PMF.pure_map]
        exact Lift.pure (.inr (.inr ⟨rfl, e1, e2⟩))
      | none =>
        rw [ro_of_none _ e, ro_of_none _ ((e2 q hq).trans e), PMF.map_comp, PMF.map_comp]
        refine Lift.of_map _ _ _ fun r _ => .inr (.inr ⟨rfl, e1, fun q' hq' => ?_⟩)
        by_cases e' : q' = q
        · subst e'; simp
        · exact (Log.get_cons_ne e' _ _).trans ((e2 q' hq').trans (Log.get_cons_ne e' _ _).symm)
  rw [bind_assoc', coin_bind, run_sample, PMF.map_bind, ← PMF.bind_const
    (PMF.uniformOfFintype Sd) (I.map Prod.fst)]
  refine (Close.bind_left_ex _ (fun s => Pr I fun o => bad s o.2) fun s _ => by
    simpa using (key s).close_bad_right (u := Prod.fst) (v := Prod.fst)
      (bad := fun o => bad s o.2) fun _ _ x => x).mono ?_
  have comm : (Ex (PMF.uniformOfFintype Sd) fun s => Pr I fun o => bad s o.2) =
      Ex I fun o => Pr (PMF.uniformOfFintype Sd) fun s => bad s o.2 := by
    simp only [pr_eq_ex, Ex, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]; simp only [mul_left_comm]
  rw [comm]
  refine ex_le_of_le _ fun o ho => (pr_seed _).trans ?_
  have := wt_run h seedOf ((Cost.coin μ 0).bind hK) t o ho
  gcongr; omega

end Sylvanite.Seeds
