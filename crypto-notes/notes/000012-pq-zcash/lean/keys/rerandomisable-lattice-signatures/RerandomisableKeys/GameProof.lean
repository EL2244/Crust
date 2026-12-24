import RerandomisableKeys.FiniteProbability
/-! Proof of TBound: marks, simulation of marked trials, key hops, embedding. -/
namespace EitherOrderSigning
open DecisionTreeGames Classical Finset Function
variable {Sg : Sig} {n q : ℕ} {α : Type}
theorem real_bd (s : Fin n → Sg.Sk) {ψ} (h : ∀ a b c, 0 ≤ ψ a b c ∧ ψ a b c ≤ 1) (A : Adv Sg n) : ∀ σ, 0 ≤ real s ψ A σ ∧ real s ψ A σ ≤ 1 := by
  induction A with
  | hash x k ih => exact fun σ => look_bd fun _ _ => ih _ _
  | trial i l mu k ih => exact fun σ => avg_bd fun _ => look_bd fun _ _ => ih _ _
  | opn i k ih => exact fun σ => ih _ _ _
  | fin i mu w v => exact fun σ => look_bd fun _ _ =>
      ⟨mul_nonneg (ind_nonneg _) (h ..).1, mul_le_one₀ (ind_le _) (h ..).1 (h ..).2⟩
/-- i is marked; the first reader of the point and all opened slots are not -/
noncomputable def psi (μ : Fin n → Fin (q + 2)) (i : Fin n) (o : Option (Fin n)) (op : List (Fin n)) : ℝ :=
  ind (μ i = 0 ∧ ∀ j ∈ o.toList ++ op, μ j ≠ 0)
theorem psi_bd (μ : Fin n → Fin (q + 2)) (a b c) : 0 ≤ psi μ a b c ∧ psi μ a b c ≤ 1 := ⟨ind_nonneg _, ind_le _⟩
theorem psi_neg {μ : Fin n → Fin (q + 2)} {i o op} (h : μ i = 0 → (∀ j ∈ o.toList ++ op, μ j ≠ 0) → False) : psi μ i o op = 0 :=
  ind_neg fun w => h w.1 w.2
theorem marks (s : Fin n → Sg.Sk) (A : Adv Sg n) : ∀ Q R q' (σ : St Sg n), A.Le Q R q' → σ.opened.length + q' ≤ q →
    (∀ x c j, σ.τ x = some (c, some j) → (j, x.1) ∈ σ.called) →
    1 / (q + 2) * (1 - 1 / (q + 2)) ^ (q + 1) * real s (fun _ _ _ => 1) A σ ≤ avg fun μ => real s (psi (q := q) μ) A σ := by
  induction A with
  | hash x k ih =>
    intro Q R q' σ b l inv
    simp only [real, look_avg, mul_look]
    refine (look_le (e := 0) (fun v _ => ?_) fun _ c => ?_).trans_eq (add_zero _) <;> rw [add_zero]
    · exact ih _ _ _ _ _ (b.2 _) l inv
    · refine ih _ _ _ _ _ (b.2 _) l fun y d j e => inv y d j ?_
      by_cases h : y = x
      · simp [h] at e
      · simpa [update_of_ne h] using e
  | trial i kl mu k ih =>
    intro Q R q' σ b l inv
    simp only [real]; rw [avg_comm, mul_avg]
    refine avg_mono fun y => ?_
    simp only [look_avg, mul_look]
    refine (look_le (e := 0) (fun v _ => ?_) fun _ c => ?_).trans_eq (add_zero _) <;> rw [add_zero]
    · exact ih _ _ _ _ _ (b.2 _) l fun y d j e => .tail _ (inv y d j e)
    · refine ih _ _ _ _ _ (b.2 _) l fun x d j e => ?_
      by_cases h : x = (mu, Sg.pt kl (Sg.f (Sg.sk (s i))) y)
      · subst h; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e; exact e.2 ▸ .head _
      · exact .tail _ (inv x d j (by simpa [update_of_ne h] using e))
  | opn i k ih => exact fun Q R q' σ b l inv => ih _ _ _ _ _ _ (b.2 _ _) (by have := b.1; simp only [List.length_cons]; omega) inv
  | fin i mu w v =>
    intro Q R q' σ _ l inv
    have key : ∀ (c : Sg.Ct) (o : Option (Fin n)) (W : Prop), (∀ j, o = some j → (j, mu) ∈ σ.called) →
        1 / (q + 2) * (1 - 1 / (q + 2)) ^ (q + 1) * (ind (i ∉ σ.opened ∧ (i, mu) ∉ σ.called ∧ W) * 1) ≤
        (avg fun μ => ind (i ∉ σ.opened ∧ (i, mu) ∉ σ.called ∧ W) * psi (q := q) μ i o σ.opened) + 0 := fun c o W h => by
      rw [← mul_avg, mul_one, add_zero, mul_comm]
      by_cases w : i ∉ σ.opened ∧ (i, mu) ∉ σ.called ∧ W
      · refine mul_le_mul_of_nonneg_left (le_trans ?_ (mark q i (o.toList ++ σ.opened) fun m => ?_)) (ind_nonneg _)
        · have p1 : (1 : ℝ) / (q + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) q]
          have p0 : (0 : ℝ) ≤ 1 / (q + 2) := by positivity
          refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) ?_) p0
          cases o <;> simp <;> omega
        · exact (List.mem_append.1 m).elim (fun m => w.2.1 (h i (Option.mem_toList.1 m))) w.1
      · simp [ind_neg w]
    simp only [real, look_avg, mul_look]
    exact (look_le (fun v e => key v.1 _ _ fun j h => inv (mu, Sg.wp w) v.1 j (h ▸ e)) fun _ c => key c none _ fun _ h => by cases h).trans_eq (add_zero _)
theorem dead (s : Fin n → Sg.Sk) (μ : Fin n → Fin (q + 2)) {j} (h : μ j = 0) (A : Adv Sg n) : ∀ σ : St Sg n, j ∈ σ.opened → real s (psi μ) A σ ≤ 0 := by
  induction A with
  | hash x k ih => exact fun σ m => (look_bd fun _ _ => ⟨(real_bd s (psi_bd μ) _ _).1, ih _ _ (by exact m)⟩).2
  | trial i l mu k ih => exact fun σ m => avg_le fun _ => (look_bd fun _ _ => ⟨(real_bd s (psi_bd μ) _ _).1, ih _ _ (by exact m)⟩).2
  | opn i k ih => exact fun σ m => ih _ _ _ (.tail _ m)
  | fin i mu w v => exact fun σ m => (look_bd (a := 0) fun c _ => by
      rw [psi_neg fun _ w => w j (List.mem_append_right _ m) h, mul_zero]; exact ⟨le_rfl, le_rfl⟩).2

variable {μ : Fin n → Fin (q + 2)} {t : Fin n → Sg.Y} {s s' : Fin n → Sg.Sk}
theorem read_Le {π x M} {k : Sg.Ct → Prog Sg α} (h : ∀ c, (k c).Le M) : (read π x k).Le (M + 1) := by
  unfold read; split
  · exact Prog.Le.mono _ (Nat.le_succ _) (h _)
  · exact ⟨Nat.succ_pos _, h⟩
theorem red_Le {e : Fin n → Sg.Mu → Sg.Wc → Sg.X → Prog Sg α} {m} (h : ∀ i x w v, (e i x w v).Le m) (A : Adv Sg n) :
    ∀ Q R q' π u, A.Le Q R q' → (red μ t s e A π u).Le (Q + R + m) := by
  induction A with
  | hash x k ih => exact fun Q R q' π u b => Prog.Le.mono _ (by have := b.1; omega) (read_Le fun c => ih c _ _ _ π u (b.2 c))
  | trial i l mu k ih =>
    intro Q R q' π u b y c
    have := b.1
    split
    · exact Prog.Le.mono _ (by omega) (ih _ _ _ _ _ u (b.2 _))
    · exact Prog.Le.mono _ (by omega) (read_Le fun c => ih _ _ _ _ π _ (b.2 _))
  | opn i k ih => intro Q R q' π u b; unfold red; split; trivial; exact ih _ _ _ _ _ π u (b.2 _ _)
  | fin i mu w v => intro Q R q' π u b; unfold red; split; exact Prog.Le.mono _ (by omega) (h ..); trivial
/-- the real table is the programmed table over the base table; programmed points belong to marked slots -/
structure TR (μ : Fin n → Fin (q + 2)) (τ : Sg.Pt → Option (Sg.Ct × Option (Fin n))) (π τ0 : Sg.Pt → Option Sg.Ct) (m : ℕ) : Prop where
  tab : ∀ x, (τ x).map (·.1) = (π x).or (τ0 x)
  own : ∀ x v, τ x = some v → π x ≠ none → ∃ j, v.2 = some j ∧ μ j = 0
  dom : ∃ D : List Sg.Pt, D.length ≤ m ∧ ∀ x, τ x ≠ none → x ∈ D
variable {τ : Sg.Pt → Option (Sg.Ct × Option (Fin n))} {π τ0 : Sg.Pt → Option Sg.Ct} {m : ℕ}
theorem TR.succ (h : TR μ τ π τ0 m) : TR μ τ π τ0 (m + 1) := ⟨h.1, h.2, let ⟨D, a, b⟩ := h.3; ⟨D, by omega, b⟩⟩
theorem TR.dom' (h : TR μ τ π τ0 m) (x v) : ∃ D : List Sg.Pt, D.length ≤ m + 1 ∧ ∀ y, update τ x v y ≠ none → y ∈ D :=
  let ⟨D, a, b⟩ := h.3; ⟨x :: D, by simpa using a, fun y e => by
    by_cases c : y = x
    · exact c ▸ .head _
    · exact .tail _ (b y (by rwa [update_of_ne c] at e))⟩
theorem TR.base (h : TR μ τ π τ0 m) {x} (e : π x = none) (c o) : TR μ (update τ x (some (c, o))) π (update τ0 x (some c)) (m + 1) :=
  ⟨fun y => by by_cases a : y = x <;> simp [a, e, update_of_ne, h.tab], fun y v a b => by
    rw [update_of_ne fun r : y = x => b (r ▸ e)] at a; exact h.own y v a b, h.dom' ..⟩
theorem TR.prog (h : TR μ τ π τ0 m) (x c) {i} (e : μ i = 0) : TR μ (update τ x (some (c, some i))) (update π x (some c)) τ0 (m + 1) :=
  ⟨fun y => by by_cases a : y = x <;> simp [a, update_of_ne, h.tab], fun y v a b => by
    by_cases r : y = x
    · subst r; rw [update_self] at a; cases a; exact ⟨i, rfl, e⟩
    · rw [update_of_ne r] at a b; exact h.own y v a b, h.dom' ..⟩
theorem TR.read (h : TR μ τ π τ0 m) {φ : Sg.Pt → α → Sg.Ct → Prop} {x o K k e g}
    (ih : ∀ v τ τ0, TR μ τ π τ0 (m + 1) → K v τ ≤ g * (k v.1).val φ τ0 + e) : look τ x (·, o) K ≤ g * (read π x k).val φ τ0 + e := by
  have := h.tab x
  unfold EitherOrderSigning.read; cases a : π x <;> cases b : τ0 x <;> cases c : τ x <;> simp [a, b, c] at this <;> simp only [look, Prog.val, b, c]
  · rw [mul_avg]; exact avg_le_add fun d => ih _ _ _ (h.base a d o)
  all_goals exact this ▸ ih _ _ _ h.succ
/-- classical: marked trials are replaced by Sim -/
theorem sim_hop (ht : ∀ i, t i = Sg.f (Sg.sk (s i))) (hs : ∀ i, μ i ≠ 0 → s' i = s i) (M : ℕ) (A : Adv Sg n) :
    ∀ Q R q' (σ : St Sg n) π τ0 u m, A.Le Q R q' → TR μ σ.τ π τ0 m → (∀ i, μ i ≠ 0 → u i = σ.past i) → m + Q + R + 1 ≤ M →
      real s (psi μ) A σ ≤ Sg.γ ^ R * (red μ t s' (fun i mu w v => .out (mu, Sg.wp w) (i, w, v)) A π u).val
        (fun _ a c => Sol (t a.1) a.2.1 a.2.2 c) τ0 + Sg.γ ^ R * (R * ((1 + Fintype.card Sg.Rj) * (M * Sg.p))) := by
  have p0 := Sg.p0; have γ1 := Sg.γ1; have γ0 : 0 ≤ Sg.γ := by linarith
  have c0 : 0 ≤ (1 + Fintype.card Sg.Rj : ℝ) * (M * Sg.p) := by positivity
  induction A with
  | hash x k ih =>
    exact fun Q R q' σ π τ0 u m b tr pa l => tr.read fun v τ τ0 tr => ih _ _ _ _ _ _ _ _ _ (b.2 _) tr pa (by have := b.1; omega)
  | opn i k ih =>
    intro Q R q' σ π τ0 u m b tr pa l
    unfold red; split
    · next e => exact (dead s μ e (k _ _) { σ with opened := i :: σ.opened } (.head _)).trans (by simp only [Prog.val]; positivity)
    · next e => rw [hs i e, pa i e]; exact ih _ _ _ _ _ _ _ _ _ _ (b.2 _ _) tr pa l
  | fin i mu w v =>
    intro Q R q' σ π τ0 u m b tr pa l
    refine le_add_of_le_of_nonneg (le_trans ?_ (le_mul_of_one_le_left (val_bd _ _).1 (one_le_pow₀ γ1))) (by positivity)
    unfold red; split
    · next e =>
      have := tr.tab (mu, Sg.wp w)
      cases b : τ0 (mu, Sg.wp w) <;> cases c : σ.τ (mu, Sg.wp w) <;> simp [e.2, b, c] at this <;> simp only [real, look, Prog.val, b, c, id]
      · exact avg_mono fun d => (mul_le_of_le_one_right (ind_nonneg _) (ind_le _)).trans (ind_mono fun w => ht i ▸ w.2.2)
      · exact (mul_le_of_le_one_right (ind_nonneg _) (ind_le _)).trans (ind_mono fun w => this ▸ ht i ▸ w.2.2)
    · next e =>
      refine (look_le (k' := fun _ _ => 0) (e := 0) (fun c a => ?_) fun a c => ?_).trans_eq (by rw [look_const]; simp [Prog.val])
      · rw [psi_neg fun w w' => ?_]; simp
        obtain ⟨j, o, z⟩ := tr.own _ c a fun r => e ⟨w, r⟩
        exact w' j (by simp [o]) z
      · rw [psi_neg fun z _ => e ⟨z, ?_⟩]; simp
        have := tr.tab (mu, Sg.wp w); rw [a] at this; exact (Option.or_eq_none_iff.1 this.symm).1
  | trial i l mu k ih =>
    rintro Q (_ | R) q' σ π τ0 u m b tr pa lm; cases b.1
    have g1 : 1 ≤ Sg.γ ^ R := one_le_pow₀ γ1
    have g2 : Sg.γ ^ R ≤ Sg.γ ^ (R + 1) := pow_le_pow_right₀ γ1 (Nat.le_succ _)
    by_cases e : μ i = 0
    swap
    · simp only [real, red, Prog.val, if_neg e, avg_const, hs i e, ← ht]
      rw [mul_avg]
      refine avg_le_add fun y => tr.read fun v τ τ0 tr => (ih _ _ _ _ _ _ _ _ _ (b.2 _) tr (fun j z => ?_) (by omega)).trans
        (add_le_add (mul_le_mul_of_nonneg_right g2 (val_bd _ _).1) (by simp only [Nat.add_sub_cancel]; gcongr; omega))
      by_cases a : j = i
      · subst a; simp [pa j z]
      · simp [update_of_ne a, pa j z]
    simp only [real, red, Prog.val, if_pos e, ← ht]
    set P : Sg.O → Prog Sg (Fin n × Sg.Wc × Sg.X) := fun o => red μ t s' (fun i mu w v => .out (mu, Sg.wp w) (i, w, v)) (k o) (prog π mu o) u
    set φ : Sg.Pt → Fin n × Sg.Wc × Sg.X → Sg.Ct → Prop := fun _ a c => Sol (t a.1) a.2.1 a.2.2 c
    obtain ⟨D, dl, dm⟩ := tr.dom
    have mass : ∀ x, Pr (fun y => (mu, Sg.pt l (t i) y) = x) ≤ Sg.p := fun x => (Pr_mono fun y h => congrArg Prod.snd h).trans (Sg.g2 l _ x.2)
    have pa' : ∀ y j, μ j ≠ 0 → u j = update σ.past i (y :: σ.past i) j := fun y j z => by
      rw [update_of_ne fun r : j = i => z (r ▸ e)]; exact pa j z
    have hn : ∀ c y, 0 ≤ ∑ r, (P (.rej r, Sg.hide c)).hit (mu, Sg.pt l (t i) y) τ0 := fun c y => sum_nonneg fun _ _ => hit_nonneg ..
    refine (avg_le_add (c := Sg.γ ^ R * (R * ((1 + Fintype.card Sg.Rj) * (M * Sg.p)))) (g := fun y => ind ((mu, Sg.pt l (t i) y) ∈ D) + avg fun c =>
      Sg.γ ^ R * ((P (Sg.run l (s i) c y)).val φ τ0 + ∑ r, (P (.rej r, Sg.hide c)).hit (mu, Sg.pt l (t i) y) τ0)) fun y => ?_).trans ?_
    · cases a : σ.τ (mu, Sg.pt l (t i) y) with
      | some v =>
        rw [ind_pos (dm _ (by simp [a]))]
        refine (look_bd fun _ _ => real_bd s (psi_bd μ) _ _).2.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right
          (avg_nonneg fun c => mul_nonneg (by positivity) (add_nonneg (val_bd _ _).1 (hn c y)))) (by positivity))
      | none =>
        simp only [look, a]
        refine (avg_le_add fun c => ?_).trans (add_le_add_left (le_add_of_nonneg_left (ind_nonneg _)) _)
        unfold Sig.run
        cases o : Sg.trial l (s i) c y with
        | ok z w =>
          obtain rfl := (Sg.g1pt _ _ _ _ _ _ o).trans (by rw [← ht])
          exact (ih _ _ _ _ _ _ _ _ _ (b.2 _) (tr.prog _ c e) (pa' y) (by omega)).trans
            (add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hn c y)) (by positivity)) _)
        | rej r =>
          have pn : π (mu, Sg.pt l (t i) y) = none := by
            have := tr.tab (mu, Sg.pt l (t i) y); rw [a] at this; exact (Option.or_eq_none_iff.1 this.symm).1
          refine (ih _ _ _ _ _ _ _ _ _ (b.2 _) (tr.base pn c _) (pa' y) (by omega)).trans (add_le_add_left (mul_le_mul_of_nonneg_left
            ((until_bad _ _ (P (.rej r, Sg.hide c)) τ0).trans (add_le_add_right ?_ _)) (by positivity)) _)
          exact single_le_sum (f := fun r => (P (.rej r, Sg.hide c)).hit (mu, Sg.pt l (t i) y) τ0) (fun _ _ => hit_nonneg ..) (mem_univ r)
    · have h1 : avg (fun y => ind ((mu, Sg.pt l (t i) y) ∈ D)) ≤ M * Sg.p :=
        (Pr_mem _ mass D).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast by omega) p0)
      have h2 : avg (fun c => avg fun y => ∑ r, (P (.rej r, Sg.hide c)).hit (mu, Sg.pt l (t i) y) τ0) ≤ Fintype.card Sg.Rj * (M * Sg.p) :=
        avg_le fun c => by
          rw [avg_sum]
          exact (sum_le_card_nsmul _ _ _ fun r _ => hit_avg _ p0 mass _ M τ0 (Prog.Le.mono _ (by omega)
            (red_Le (m := 1) (fun _ _ _ _ => by exact Nat.one_pos) _ _ _ _ _ _ (b.2 _)))).trans_eq (by simp)
      have h3 := Sg.g1 l (s i) (fun o => (P o).val φ τ0) fun _ => (val_bd _ _).1
      rw [← ht] at h3
      have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 h2) (zero_le_one.trans g1)
      have h5 := mul_le_mul_of_nonneg_right g2 (show 0 ≤ (R + 1) * ((1 + Fintype.card Sg.Rj : ℝ) * (M * Sg.p)) by positivity)
      have h6 := le_mul_of_one_le_left (show 0 ≤ M * Sg.p by positivity) g1
      rw [avg_add, avg_comm]; simp only [← mul_avg, avg_add]; push_cast
      rw [pow_succ] at h5 ⊢; unfold Sig.run; linarith
theorem red_mono {β} {φ : Sg.Pt → α → Sg.Ct → Prop} {φ' : Sg.Pt → β → Sg.Ct → Prop} {e e'}
    (h : ∀ i x w v τ, μ i = 0 → (e i x w v).val φ τ ≤ (e' i x w v).val φ' τ) (A : Adv Sg n) :
    ∀ π u τ, (red μ t s e A π u).val φ τ ≤ (red μ t s e' A π u).val φ' τ := by
  have rd : ∀ {π x k k' τ}, (∀ c τ, (k c).val φ τ ≤ (k' c).val φ' τ) → (read π x k).val φ τ ≤ (read π x k').val φ' τ := fun h => by
    unfold read; split
    · exact h _ _
    · exact (look_le (e := 0) (fun _ _ => by simpa using h _ _) fun _ _ => by simpa using h _ _).trans_eq (add_zero _)
  induction A with
  | hash x k ih => exact fun π u τ => rd fun c τ => ih c π u τ
  | trial i l mu k ih =>
    refine fun π u τ => avg_mono fun c => avg_mono fun y => ?_
    split
    · exact ih ..
    · exact rd fun c τ => ih ..
  | opn i k ih => intro π u τ; unfold red; split; exact le_rfl; exact ih ..
  | fin i mu w v => intro π u τ; unfold red; split; (next a => exact h _ _ _ _ _ a.1); exact le_rfl

variable (A : (Fin n → Sg.Y) → Adv Sg n) (q)
noncomputable def H (k : ℕ) : ℝ := avg fun ω : Tape Sg n q => avg fun t0 => hyb A ω.1 ω.2.1 (keys k ω t0)
/-- x - c a_i solves the self-target problem for t0 -/
theorem embed : H q A n ≤ avg fun ω => gameST (solver A q ω) := avg_mono fun ω => avg_mono fun t0 =>
  red_mono (fun i mu w v τ e => by
    have key : ∀ c, ind (Sol (keys n ω t0 i) w v c) ≤ ind (ST t0 (mu, Sg.wp w) (w, v - ((Sg.sib c w).map (Sg.cX · (Sg.sk (ω.2.2 i)))).getD 0) c) :=
      fun c => ind_mono fun ⟨h, a, b, d⟩ => ⟨rfl, h, a, by
      simp only [keys, e, i.2, if_true, map_add] at b
      simp only [a, Option.map_some, Option.getD_some, map_sub, Sg.comm, ← b]; abel, by simpa [a] using d _ (Sg.skS _)⟩
    simp only [Prog.val]
    exact (look_le (e := 0) (fun c a => by simpa [look, a] using key c) fun _ c => by simpa [look] using key c).trans_eq (add_zero _)) _ _ _ _
/-- two key hops for a marked slot -/
theorem key_hop (k : Fin n) : H q A k - H q A (k + 1) = 1 / (q + 2) * (advKey (test A q k false) - advKey (test A q k true)) := by
  have u : avg (test A q k true) = avg (test A q k false) := by
    unfold test; rw [avg_comm, avg_comm (Ω := Sg.Y)]
    refine congrArg avg (funext fun ω => ?_)
    rw [avg_comm, avg_comm (Ω := Sg.Y) (fun u t0 => hyb A _ _ (update _ k (if false = true then t0 + u else u)))]
    exact congrArg avg (funext fun t0 => avg_equiv (Equiv.addLeft t0) fun u => hyb A _ _ (update _ k u))
  have rs : ∀ g : Tape Sg n q → ℝ, avg g = avg fun ω : Tape Sg n q => avg fun y : Fin (q + 2) × Sg.Sk =>
      g (update ω.1 k y.1, ω.2.1, update ω.2.2 k y.2) :=
    avg_resample (fun ω => (ω.1 k, ω.2.2 k)) (fun ω y => (update ω.1 k y.1, ω.2.1, update ω.2.2 k y.2)) (by simp) (by simp)
  have e : (1 : ℝ) / (q + 2) = avg fun a : Fin (q + 2) => ind (a = 0) := by rw [avg_eq]; simp
  rw [advKey, advKey, u, sub_sub_sub_cancel_right, H, H, ← avg_sub, rs, ← avg_sub]
  simp only [test, ← avg_sub]
  rw [avg_comm (Ω := Sg.Sk), mul_avg]
  refine congrArg avg (funext fun ω => ?_)
  rw [avg_prod, e, ← avg_mul]
  refine congrArg avg (funext fun a => ?_)
  by_cases z : a = 0
  · rw [ind_pos z, one_mul, z]
    refine congrArg avg (funext fun b => congrArg avg (funext fun t0 => ?_))
    congr 2 <;> funext i <;> by_cases c : i = k
    · simp [c, keys]
    · simp [keys, update_of_ne c]
    · simp [c, keys]
    · have : i.val < k + 1 ↔ i.val < k := by have := Fin.val_ne_of_ne c; omega
      simp only [keys, update_of_ne c, this]
  · rw [ind_neg z, zero_mul, ← avg_const (Ω := Sg.Sk) 0]
    refine congrArg avg (funext fun b => ?_)
    rw [← avg_const (Ω := Sg.Y) 0]
    refine congrArg avg (funext fun t0 => sub_eq_zero.2 ?_)
    congr 1; funext i; by_cases c : i = k
    · simp [c, keys, z]
    · have : i.val < k + 1 ↔ i.val < k := by have := Fin.val_ne_of_ne c; omega
      simp only [keys, update_of_ne c, this]
theorem tbound : TBound := fun Sg n Q R q A b => by
  refine ⟨fun ω t0 => red_Le (m := 2) (fun _ _ _ _ => by exact ⟨Nat.two_pos, fun _ => Nat.one_pos⟩) _ _ _ _ _ _ (b _),
    fun k c u => avg_bd fun _ => avg_bd fun _ => val_bd _ _, ?_⟩
  have tel : H q A 0 - H q A n = 1 / (q + 2) * ∑ k, (advKey (test A q k false) - advKey (test A q k true)) := by
    rw [mul_sum, ← sum_range_sub', ← Fin.sum_univ_eq_sum_range fun k => H q A k - H q A (k + 1)]
    exact sum_congr rfl fun k _ => key_hop q A k
  have h0 : 1 / (q + 2) * (1 - 1 / (q + 2)) ^ (q + 1) * gameT A ≤
      Sg.γ ^ R * H q A 0 + Sg.γ ^ R * (R * ((1 + Fintype.card Sg.Rj) * ((Q + R + 1 : ℕ) * Sg.p))) := by
    rw [gameT, mul_avg]
    refine (avg_mono fun s => marks s _ Q R q _ (b _) (by simp [St.init]) fun _ _ _ h => by cases h).trans ?_
    rw [avg_comm, H, avg_prod, mul_avg]
    refine avg_le_add fun μ => ?_
    let sw : (Fin n → Sg.Sk) × (Fin n → Sg.Sk) → _ := fun y => (fun i => if μ i = 0 then y.2 i else y.1 i, fun i => if μ i = 0 then y.1 i else y.2 i)
    have inv : Involutive sw := fun y => by ext i <;> by_cases c : μ i = 0 <;> simp [sw, c]
    rw [← avg_marginal (Ω := (Fin n → Sg.Sk) × (Fin n → Sg.Sk)) (·.1) (fun y a => (a, y.2)) (by simp) (by simp), ← avg_equiv inv.toPerm, mul_avg]
    refine avg_le_add fun y => ?_
    have kk : ∀ t0, keys 0 (μ, y) t0 = fun i => Sg.f (Sg.sk ((sw y).1 i)) := fun t0 => funext fun i => by
      by_cases c : μ i = 0 <;> simp [keys, sw, c]
    simp only [kk, avg_const]
    exact sim_hop (fun _ => rfl) (fun i c => by simp [sw, c]) _ _ Q R q _ _ _ _ 0 (b _)
      ⟨fun _ => rfl, nofun, [], le_rfl, fun _ h => (h rfl).elim⟩ (fun _ _ => rfl) (by omega)
  have := embed q A
  refine h0.trans ?_
  rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans Sg.γ1) _)
  push_cast; linarith
/-- T <= γ^R (e (q_k + 2) (eST + e_0) + 2 e N eKey), e_0 = (1 + rejections) R (Q + R + 1) p -/
theorem tbound' (Sg : Sig) (n Q R q : ℕ) (A : (Fin n → Sg.Y) → Adv Sg n) (b : ∀ t, (A t).Le Q R q) (eST eKey : ℝ)
    (st : avg (fun ω => gameST (solver A q ω)) ≤ eST) (ky : ∀ k c, |advKey (test A q k c)| ≤ eKey) :
    gameT A ≤ Sg.γ ^ R * (Real.exp 1 * (q + 2) * (eST + (1 + Fintype.card Sg.Rj) * R * (Q + R + 1) * Sg.p) + 2 * Real.exp 1 * n * eKey) := by
  have h := (tbound Sg n Q R q A b).2.2
  have g : 0 ≤ gameT A := avg_nonneg fun s => (real_bd s (fun _ _ _ => ⟨zero_le_one, le_rfl⟩) _ _).1
  have s : ∑ k, (advKey (test A q k false) - advKey (test A q k true)) ≤ n * (2 * eKey) :=
    (sum_le_card_nsmul _ _ (2 * eKey) fun k _ => by linarith [abs_le.1 (ky k false), abs_le.1 (ky k true)]).trans_eq (by simp)
  have e := Real.exp_pos 1
  have k : (0 : ℝ) < q + 2 := by positivity
  have a := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left st _)
    (mul_le_mul_of_nonneg_left s (by positivity))) (pow_nonneg (zero_le_one.trans Sg.γ1) _)))
    (mul_pos e k).le
  calc gameT A ≤ Real.exp 1 * (1 - 1 / (q + 2)) ^ (q + 1) * gameT A := le_mul_of_one_le_left g (mark_const q)
    _ = Real.exp 1 * (q + 2) * (1 / (q + 2) * (1 - 1 / (q + 2)) ^ (q + 1) * gameT A) := by field_simp
    _ ≤ _ := a
    _ = _ := by field_simp
end EitherOrderSigning
#print axioms EitherOrderSigning.tbound
#print axioms EitherOrderSigning.tbound'
