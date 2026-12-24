import Nunatak.Engine.Keygen.Proof.Coupling.Joint
/-! # Random oracles whose answers a program may not see

The host `seen ν view` answers a call at `z` from a lazily drawn table and shows the program the answer through `view z`. A
point whose view is constant is a *mark*: the program makes the table draw a value there and learns nothing of it. This file
bounds the chance that the keys drawn at marks meet each other or a key that the rest of the table holds (`hit_le`), and the
chance that two marked points get one answer (`birthday_le`). It also shows that a call whose answer nothing reads may be
dropped (`Lazily`), and counts the calls of a served program by a potential of the host's state (`calls_serve`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Function Common Finset
open scoped ENNReal
variable {Z α β σ : Type} {V W : Z → Type}

/-- Answers from a lazily drawn table, shown through `view`. -/
def seen (ν : (z : Z) → PMF (V z)) (view : (z : Z) → V z → W z) (z : Z) (T : Tab V) : PMF (W z × Tab V) :=
  (ro ν z T).map fun r => (view z r.1, r.2)

variable (ν : (z : Z) → PMF (V z)) (view : (z : Z) → V z → W z)

theorem seen_some {z : Z} {T : Tab V} {v : V z} (h : T z = some v) : seen ν view z T = .pure (view z v, T) := by
  rw [seen, ro_some ν h, PMF.pure_map]
theorem seen_none {z : Z} {T : Tab V} (h : T z = none) :
    seen ν view z T = (ν z).map fun v => (view z v, update T z (some v)) := by
  rw [seen, ro_none ν h, PMF.map_comp]; rfl
theorem mem_seen {z : Z} {T : Tab V} {r : W z × Tab V} (hr : r ∈ (seen ν view z T).support) :
    ∃ v, r = (view z v, update T z (some v)) ∧ (T z = some v ∨ (T z = none ∧ v ∈ (ν z).support)) := by
  rcases h : T z with _ | v
  · rw [seen_none ν view h, PMF.mem_support_map_iff] at hr
    obtain ⟨v, hv, rfl⟩ := hr; exact ⟨v, rfl, Or.inr ⟨rfl, hv⟩⟩
  · rw [seen_some ν view h, PMF.mem_support_pure_iff] at hr
    refine ⟨v, ?_, Or.inl rfl⟩
    rw [hr, ← h, update_eq_self]

/-- A table extends another: it keeps each of its values. -/
def Extends (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Extends.refl (T : Tab V) : Extends T T := fun _ _ h => h
theorem Extends.trans {T T' T'' : Tab V} (a : Extends T T') (b : Extends T' T'') : Extends T T'' :=
  fun z v h => b z v (a z v h)
theorem extends_update {T : Tab V} {z : Z} {v : V z} (h : T z = some v ∨ T z = none) :
    Extends T (update T z (some v)) := fun y w e => by
  by_cases hy : y = z
  · subst hy; rcases h with h | h
    · rw [update_self, ← h, e]
    · rw [h] at e; cases e
  · rw [update_of_ne hy]; exact e
theorem seen_extends {z : Z} {T : Tab V} {r : W z × Tab V} (hr : r ∈ (seen ν view z T).support) : Extends T r.2 := by
  obtain ⟨v, rfl, h⟩ := mem_seen ν view hr
  exact extends_update (h.imp id And.left)
theorem run_extends (p : Prog Z W α) (T : Tab V) : ∀ r ∈ (lawWith (seen ν view) p T).support, Extends T r.2 :=
  lawWith_inv (Inv := Extends T) (fun _ _ hs _ hr => hs.trans (seen_extends ν view hr)) p (Extends.refl T)
/-- A property that extensions keep is sticky. -/
theorem sticky_of_extends {D : Tab V → Prop} (hD : ∀ T T', Extends T T' → D T → D T') : Sticky (seen ν view) D :=
  fun _ s d _ hr => hD _ _ (seen_extends ν view hr) d

theorem lawWith_seen (p : Prog Z W α) (T : Tab V) :
    lawWith (seen ν view) p T = lawWith (ro ν) (p.via fun z => view z <$> call z) T := by
  rw [lawWith_via]
  exact congrArg (fun h => lawWith h p T) (funext fun z => funext fun T => by rw [lawWith_map, lawWith_call]; rfl)

/-! ## Calls whose answers nothing reads -/

/-- Two programs that give one result under every continuation, for every test that reads the table off the points
`M`. -/
def Lazily (M : Z → Prop) (p p' : Prog Z W α) : Prop :=
  ∀ (β : Type) (k : α → Prog Z W β) (T : Tab V) (φ : β × Tab V → ℝ≥0∞),
    (∀ z, M z → ∀ b T' (w : Option (V z)), φ (b, update T' z w) = φ (b, T')) →
    mean (lawWith (seen ν view) (p >>= k) T) φ = mean (lawWith (seen ν view) (p' >>= k) T) φ

namespace Lazily
variable {ν view} {M : Z → Prop}
theorem refl (p : Prog Z W α) : Lazily ν view M p p := fun _ _ _ _ _ => rfl
theorem of_eq {p p' : Prog Z W α} (e : p = p') : Lazily ν view M p p' := e ▸ refl p
theorem trans {p p' p'' : Prog Z W α} (a : Lazily ν view M p p') (b : Lazily ν view M p' p'') : Lazily ν view M p p'' :=
  fun β k T φ h => (a β k T φ h).trans (b β k T φ h)
theorem bind {p p' : Prog Z W α} {f f' : α → Prog Z W β} (a : Lazily ν view M p p')
    (b : ∀ x, Lazily ν view M (f x) (f' x)) : Lazily ν view M (p >>= f) (p' >>= f') := fun γ k T φ h => by
  rw [bind_assoc, bind_assoc, a _ _ T φ h, mean_lawWith_seq, mean_lawWith_seq]
  exact congrArg _ (funext fun r => b r.1 γ k r.2 φ h)
theorem map {p p' : Prog Z W α} (f : α → β) (a : Lazily ν view M p p') : Lazily ν view M (f <$> p) (f <$> p') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact a.bind fun _ => refl _
/-- A call at a point of `M` whose answer is dropped. -/
theorem drop {z : Z} (hz : M z) (p : Prog Z W α) : Lazily ν view M (call z >>= fun _ => p) p := fun β k T φ h => by
  rw [bind_assoc, mean_lawWith_call_seq]
  rcases e : T z with _ | v
  · rw [seen_none ν view e, mean_map, lawWith_seen ν view (p >>= k) T, ro_early ν z _ T e (h z hz)]
    simp only [lawWith_seen ν view (p >>= k)]
  · rw [seen_some ν view e, mean_pure]
theorem serve {Q : Type} {R : Q → Type} {h h' : (x : Q) → σ → Prog Z W (R x × σ)}
    (e : ∀ x s, Lazily ν view M (h x s) (h' x s)) (p : Prog Q R α) (s : σ) :
    Lazily ν view M (p.serve h s) (p.serve h' s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => exact refl _
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left]; exact (refl _).bind fun r => ih r s
  | hc x k ih => simp only [serve_seq, serve_call]; exact (e x s).bind fun r => ih r.1 r.2
theorem mean_eq {p p' : Prog Z W α} (a : Lazily ν view M p p') (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lawWith (seen ν view) p T) (fun r => φ r.1) = mean (lawWith (seen ν view) p' T) fun r => φ r.1 := by
  simpa using a α pure T (fun r => φ r.1) fun _ _ _ _ _ => rfl
end Lazily

/-! ## Counting the calls of a served program -/

section Count
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool}
theorem calls_bind_leaves {p : Prog Q' R' α} {f : α → Prog Q' R' β} {a b : ℕ} {P : α → Prop} (hp : p.Calls o a)
    (hl : Leaves P p) (hf : ∀ x, P x → (f x).Calls o b) : (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x hl).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x) (hl x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r) (hl r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]

/-- If each answer of the host makes at most as many marked calls as its cost and the fall of a potential allow, then a
served program makes at most the potential and the costs. -/
theorem calls_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {pot : σ → ℕ} {cost : Q → ℕ} {Inv : σ → Prop}
    (hh : ∀ x s, Inv s → ∃ a ≤ pot s + cost x, (h x s).Calls o a ∧ Leaves (fun r => Inv r.2 ∧ a + pot r.2 ≤ pot s + cost x) (h x s))
    {p : Prog Q R α} {n : ℕ} (hp : p.Spent cost n) {s : σ} (hs : Inv s) : (p.serve h s).Calls o (pot s + n) := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) hs
  | ask x k ih =>
    obtain ⟨a, ha, h1, h2⟩ := hh x s hs
    have := calls_bind_leaves (b := pot s + n - a) h1 h2 (f := fun r => (k r.1).serve h r.2) fun r hr =>
      (ih r.1 (hp.2 r.1) hr.1).mono (by have := hr.2; have := hp.1; omega)
    exact this.mono (by have := hp.1; omega)

theorem spent_two {o₁ o₂ : Q → Bool} (w₁ w₂ : ℕ) {p : Prog Q R α} {a b : ℕ} (h₁ : p.Calls o₁ a) (h₂ : p.Calls o₂ b) :
    p.Spent (fun x => w₁ * (o₁ x).toNat + w₂ * (o₂ x).toNat) (w₁ * a + w₂ * b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h₁ x) (h₂ x)
  | ask x k ih =>
    have e₁ := h₁.1; have e₂ := h₂.1
    refine ⟨Nat.add_le_add (Nat.mul_le_mul_left _ e₁) (Nat.mul_le_mul_left _ e₂), fun r => ?_⟩
    have := ih r (h₁.2 r) (h₂.2 r)
    rwa [show w₁ * a + w₂ * b - (w₁ * (o₁ x).toNat + w₂ * (o₂ x).toNat) =
      w₁ * (a - (o₁ x).toNat) + w₂ * (b - (o₂ x).toNat) by
        rw [Nat.mul_sub, Nat.mul_sub]
        have := Nat.mul_le_mul_left w₁ e₁; have := Nat.mul_le_mul_left w₂ e₂; omega]
end Count

/-! ## Values drawn at marks -/

section Marks
variable {ν view}
theorem mean_swap_mark {m : Z} (hm : ∀ v v', view m v = view m v') (v : V m) (p : Prog Z W α) {T : Tab V}
    (hT : T m ≠ none) (φ : α × Tab V → ℝ≥0∞) :
    mean (lawWith (seen ν view) p T) (fun r => φ (r.1, update r.2 m (some v))) =
      mean (lawWith (seen ν view) p (update T m (some v))) φ := by
  induction p generalizing T with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind]; exact congrArg _ (funext fun b => ih b hT)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    by_cases hx : x = m
    · subst hx
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hT
      rw [seen_some ν view hw, seen_some ν view (update_self _ _ _), mean_pure, mean_pure, hm w v]
      exact ih _ hT
    · have e : update T m (some v) x = T x := update_of_ne hx _ _
      rcases h : T x with _ | w
      · rw [seen_none ν view h, seen_none ν view (e.trans h), mean_map, mean_map]
        refine congrArg _ (funext fun w => ?_)
        rw [ih _ (show update T x (some w) m ≠ none by rw [update_of_ne (Ne.symm hx)]; exact hT), update_comm (Ne.symm hx)]
      · rw [seen_some ν view h, seen_some ν view (e.trans h), mean_pure, mean_pure]; exact ih _ hT

/-- The value at a mark may be drawn again after the run. -/
theorem mean_redraw {m : Z} (hm : ∀ v v', view m v = view m v') (p : Prog Z W α) {T : Tab V} (hT : T m = none)
    (φ : α × Tab V → ℝ≥0∞) :
    mean (lawWith (seen ν view) p T) φ = mean (ν m) fun v => mean (lawWith (seen ν view) p T) fun r =>
      φ (r.1, if r.2 m = none then r.2 else update r.2 m (some v)) := by
  induction p generalizing T with
  | ret a => simp only [lawWith, mean_pure, if_pos hT, mean_const]
  | draw l k ih =>
    simp only [lawWith, mean_bind]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b hT)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    by_cases hx : x = m
    · subst hx
      simp only [seen_none ν view hT, mean_map]
      have e : ∀ v w : V x, mean (lawWith (seen ν view) (k (view x w)) (update T x (some w))) (fun r =>
          φ (r.1, if r.2 x = none then r.2 else update r.2 x (some v))) =
          mean (lawWith (seen ν view) (k (view x v)) (update T x (some v))) φ := fun v w => by
        rw [← update_idem (a := x) (some w) (some v) T, ← mean_swap_mark hm v _ (by simp) φ, hm w v]
        refine mean_congr _ fun r hr => ?_
        rw [if_neg (by rw [run_extends ν view _ _ r hr x w (update_self _ _ _)]; simp)]
      simp only [e, mean_const]
    · rw [mean_comm]
      refine mean_congr _ fun r hr => ih r.1 ?_
      obtain ⟨w, rfl, -⟩ := mem_seen ν view hr
      show update T x (some w) m = none
      rw [update_of_ne (Ne.symm hx)]; exact hT

variable {N K : Type} (pt : N → Z) (kv : N → Tab V → Option K) (pk : Z → Option K)
/-- A key drawn at a mark is the key of a point that the table holds, or another key drawn at a mark. -/
def Hit (T : Tab V) : Prop :=
  ∃ n κ, kv n T = some κ ∧ ((∃ x, T x ≠ none ∧ pk x = some κ) ∨ ∃ n', n' ≠ n ∧ kv n' T = some κ)

/-- **Hidden keys are rarely hit.** Let each name `n` read a key from the value at the mark `pt n`, where the key meets a
given value, or the key of another name at the same mark, with chance at most `ε`. If a run ends with at most `H` names drawn,
and at most `B` names and points with a key, it hits a key with chance at most `H B ε`. -/
theorem hit_le {ε : ℝ≥0∞} (hm : ∀ n v v', view (pt n) v = view (pt n) v')
    (hkv : ∀ n T T', T (pt n) = T' (pt n) → kv n T = kv n T') (hdef : ∀ n T, T (pt n) = none → kv n T = none)
    (h1 : ∀ n T κ, mean (ν (pt n)) (fun v => ind (kv n (update T (pt n) (some v)) = some κ)) ≤ ε)
    (h2 : ∀ n n' T, n' ≠ n → pt n' = pt n →
      mean (ν (pt n)) (fun v => ind (kv n' (update T (pt n) (some v)) = kv n (update T (pt n) (some v)))) ≤ ε)
    (p : Prog Z W α) {H B : ℕ}
    (hs : ∀ r ∈ (lawWith (seen ν view) p fun _ => none).support, {n | r.2 (pt n) ≠ none}.encard ≤ H ∧
      {x | r.2 x ≠ none ∧ pk x ≠ none}.encard + {n | r.2 (pt n) ≠ none}.encard ≤ B) :
    mean (lawWith (seen ν view) p fun _ => none) (fun r => ind (Hit kv pk r.2)) ≤ H * (B * ε) := by
  set μ := lawWith (seen ν view) p fun _ => none
  let HitAt (n : N) (T : Tab V) : Prop :=
    ∃ κ, kv n T = some κ ∧ ((∃ x, T x ≠ none ∧ pk x = some κ) ∨ ∃ n', n' ≠ n ∧ kv n' T = some κ)
  have hone : ∀ n, mean μ (fun r => ind (HitAt n r.2)) ≤ mean μ fun r => ind (r.2 (pt n) ≠ none) * (B * ε) := by
    intro n
    rw [mean_redraw (hm n) p rfl, mean_comm]
    refine mean_mono _ fun r hr => ?_
    by_cases hn : r.2 (pt n) = none
    · simp only [if_pos hn]
      rw [ind_neg (fun ⟨κ, e, _⟩ => by rw [hdef n _ hn] at e; cases e), mean_const]; exact zero_le
    simp only [if_neg hn, ind_pos hn, one_mul]
    obtain ⟨-, hB⟩ := hs r hr
    let S : Set (Z ⊕ N) := Sum.inl '' {x | r.2 x ≠ none ∧ pk x ≠ none} ∪ Sum.inr '' {n | r.2 (pt n) ≠ none}
    have hS : S.encard ≤ B := (Set.encard_union_le _ _).trans
      ((add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _)).trans hB)
    have hf : S.Finite := Set.finite_of_encard_le_coe hS
    have hc : (hf.toFinset.card : ℝ≥0∞) ≤ B := by
      rw [hf.encard_eq_coe_toFinset_card] at hS; exact_mod_cast hS
    let E (y : Z ⊕ N) (v : V (pt n)) : Prop := match y with
      | .inl x => kv n (update r.2 (pt n) (some v)) = pk x
      | .inr n' => n' ≠ n ∧ kv n' (update r.2 (pt n) (some v)) = kv n (update r.2 (pt n) (some v)) ∧
          kv n' (update r.2 (pt n) (some v)) ≠ none
    have hdom : ∀ v x, update r.2 (pt n) (some v) x ≠ none → r.2 x ≠ none := fun v x h => by
      by_cases e : x = pt n
      · subst e; exact hn
      · rwa [update_of_ne e] at h
    calc mean (ν (pt n)) (fun v => ind (HitAt n (update r.2 (pt n) (some v))))
        ≤ mean (ν (pt n)) fun v => ind (∃ y ∈ hf.toFinset, E y v) := mean_mono _ fun v _ => ind_mono fun ⟨κ, e, h⟩ => by
          rcases h with ⟨x, hx, hk⟩ | ⟨n', hne, hk⟩
          · exact ⟨.inl x, by simp [S, hdom v x hx, hk], e.trans hk.symm⟩
          · refine ⟨.inr n', ?_, hne, hk.trans e.symm, by rw [hk]; simp⟩
            have : r.2 (pt n') ≠ none := hdom v _ fun h0 => by rw [hdef n' _ h0] at hk; cases hk
            simp [S, this]
      _ ≤ ∑ y ∈ hf.toFinset, mean (ν (pt n)) fun v => ind (E y v) := mean_ind_exists_le ..
      _ ≤ ∑ _y ∈ hf.toFinset, ε := sum_le_sum fun y hy => by
          rcases y with x | n'
          · have hx : pk x ≠ none := by simpa [S] using (show r.2 x ≠ none ∧ pk x ≠ none by simpa [S] using hy).2
            obtain ⟨κ, hκ⟩ := Option.ne_none_iff_exists'.1 hx
            simp only [E, hκ]; exact h1 n _ κ
          · by_cases hne : n' = n
            · simp [E, hne]
            by_cases e : pt n' = pt n
            · exact (mean_mono _ fun v _ => ind_mono fun h => h.2.1).trans (h2 n n' _ hne e)
            · have hk : ∀ v, kv n' (update r.2 (pt n) (some v)) = kv n' r.2 := fun v => hkv _ _ _ (update_of_ne e _ _)
              rcases hκ : kv n' r.2 with _ | κ
              · simp [E, hk, hκ]
              · exact (mean_mono _ fun v _ => ind_mono fun h => by rw [← h.2.1, hk, hκ]).trans (h1 n r.2 κ)
      _ ≤ B * ε := by rw [sum_const, nsmul_eq_mul]; gcongr
  calc mean μ (fun r => ind (Hit kv pk r.2)) ≤ mean μ fun r => ∑' n, ind (HitAt n r.2) := mean_mono _ fun r _ => by
        by_cases h : Hit kv pk r.2
        · obtain ⟨n, h⟩ := h
          exact (ind_le_one _).trans (le_trans (by exact (ind_pos h).symm.le) (ENNReal.le_tsum n))
        · simp [ind_neg h]
    _ = ∑' n, mean μ fun r => ind (HitAt n r.2) := by
        unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
    _ ≤ ∑' n, mean μ fun r => ind (r.2 (pt n) ≠ none) * (B * ε) := ENNReal.tsum_le_tsum hone
    _ = mean μ fun r => (∑' n, ind (r.2 (pt n) ≠ none)) * (B * ε) := by
        unfold mean; simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]; exact ENNReal.tsum_comm
    _ ≤ H * (B * ε) := mean_le _ fun r hr => by
        gcongr
        have hH := (hs r hr).1
        have hf : {n | r.2 (pt n) ≠ none}.Finite := Set.finite_of_encard_le_coe hH
        rw [tsum_eq_sum (s := hf.toFinset) fun n hn => ind_neg (by simpa using hn)]
        calc ∑ n ∈ hf.toFinset, ind (r.2 (pt n) ≠ none) ≤ ∑ _n ∈ hf.toFinset, 1 := sum_le_sum fun _ _ => ind_le_one _
          _ ≤ H := by
            rw [sum_const, nsmul_eq_mul, mul_one]
            rw [hf.encard_eq_coe_toFinset_card] at hH; exact_mod_cast hH

/-- The points that a mark picks and the table holds are at most the marked calls. -/
theorem encard_marked_le {o : Z → Bool} {p : Prog Z W α} {m : ℕ} (hp : p.Calls o m) :
    ∀ r ∈ (lawWith (seen ν view) p fun _ => none).support, {z | r.2 z ≠ none ∧ o z}.encard ≤ m := by
  have := lawWith_grows (h := seen ν view) (μ := fun T : Tab V => {z | T z ≠ none ∧ o z}.encard) (k := 1) (o := o)
    (fun x T r hr => ?_) hp.law fun _ => none
  · simpa using this
  obtain ⟨v, rfl, -⟩ := mem_seen ν view hr
  cases ho : o x
  · refine le_trans (Set.encard_le_encard fun z hz => ?_) le_self_add
    have : z ≠ x := fun e => by subst e; simp [ho] at hz
    simpa [update_of_ne this] using hz
  · refine le_trans (Set.encard_le_encard (t := insert x {z | T z ≠ none ∧ o z}) fun z hz => ?_) ?_
    · by_cases e : z = x
      · exact Or.inl e
      · exact Or.inr (by simpa [update_of_ne e] using hz)
    · simpa using Set.encard_insert_le _ _

/-- **The birthday bound among marked points.** -/
theorem birthday_le {Y : Type} (o : Z → Bool) (f : (z : Z) → V z → Y) {γ : ℝ≥0∞}
    (hγ : ∀ x y, o x → mean (ν x) (fun v => ind (f x v = y)) ≤ γ) (p : Prog Z W α) {m : ℕ} (hp : p.Calls o m) :
    mean (lawWith (seen ν view) p fun _ => none) (fun r => ind (∃ z z' v v', z ≠ z' ∧ o z ∧ o z' ∧ r.2 z = some v ∧
      r.2 z' = some v' ∧ f z v = f z' v')) ≤ m * (m * γ) := by
  let Coll := fun T : Tab V => ∃ z z' v v', z ≠ z' ∧ o z ∧ o z' ∧ T z = some v ∧ T z' = some v' ∧ f z v = f z' v'
  have := mean_lawWith_le_calls (h := seen ν view) (Ψ := fun T => ind (Coll T)) (δ := m * γ) (o := o) (c := o)
    (Inv := fun k (T : Tab V) => {z | T z ≠ none ∧ o z}.encard + k ≤ m) (fun x T k l i r hr => ?_)
    (fun x T k l i => ?_) hp.law hp.law (s := fun _ => none) (by simp)
  · simpa [Coll] using this
  · obtain ⟨v, rfl, -⟩ := mem_seen ν view hr
    refine le_trans ?_ i
    cases ho : o x
    · simp only [Bool.toNat_false, Nat.sub_zero]
      refine add_le_add (Set.encard_le_encard fun z hz => ?_) le_rfl
      have : z ≠ x := fun e => by subst e; simp [ho] at hz
      simpa [update_of_ne this] using hz
    · simp only [ho, Bool.toNat_true] at l ⊢
      calc _ ≤ {z | T z ≠ none ∧ o z}.encard + 1 + ((k - 1 : ℕ) : ℕ∞) := by
            gcongr
            refine le_trans (Set.encard_le_encard (t := insert x {z | T z ≠ none ∧ o z}) fun z hz => ?_)
              (Set.encard_insert_le _ _)
            by_cases e : z = x
            · exact Or.inl e
            · exact Or.inr (by simpa [update_of_ne e] using hz)
        _ = _ := by rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' l]
  have hfin : {z | T z ≠ none ∧ o z}.Finite := Set.finite_of_encard_le_coe (le_self_add.trans i)
  have hcard : (hfin.toFinset.card : ℝ≥0∞) ≤ m := by
    have : (hfin.toFinset.card : ℕ∞) ≤ m := by rw [← hfin.encard_eq_coe_toFinset_card]; exact le_self_add.trans i
    exact_mod_cast this
  rcases h : T x with _ | w
  · rw [seen_none ν view h, mean_map]
    have key : ∀ v, Coll (update T x (some v)) → Coll T ∨ (o x ∧ ∃ z ∈ hfin.toFinset, ∃ u, T z = some u ∧ f x v = f z u) := by
      rintro v ⟨z, z', u, u', ne, o1, o2, e1, e2, e3⟩
      by_cases hz : z = x
      · subst hz
        have hz' : z' ≠ z := fun e => ne e.symm
        rw [update_of_ne hz'] at e2; simp only [update_self, Option.some.injEq] at e1; subst e1
        exact Or.inr ⟨o1, z', by simp [e2, o2], u', e2, e3⟩
      · by_cases hz' : z' = x
        · subst hz'; rw [update_of_ne hz] at e1; simp only [update_self, Option.some.injEq] at e2; subst e2
          exact Or.inr ⟨o2, z, by simp [e1, o1], u, e1, e3.symm⟩
        · rw [update_of_ne hz] at e1; rw [update_of_ne hz'] at e2
          exact Or.inl ⟨z, z', u, u', ne, o1, o2, e1, e2, e3⟩
    cases ho : o x
    · refine le_trans (mean_le _ fun v _ => ind_mono fun c => (key v c).resolve_right (by simp [ho])) le_self_add
    simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    calc _ ≤ mean (ν x) (fun v => ind (Coll T) + ind (∃ z ∈ hfin.toFinset, ∃ u, T z = some u ∧ f x v = f z u)) :=
          mean_mono _ fun v _ => (ind_mono fun c => (key v c).imp id And.right).trans (ind_or_le _ _)
      _ ≤ ind (Coll T) + ∑ z ∈ hfin.toFinset, mean (ν x) (fun v => ind (∃ u, T z = some u ∧ f x v = f z u)) := by
          rw [mean_add, mean_const]; gcongr
          exact (mean_mono _ fun v _ => ind_exists_mem_le _ _).trans (mean_sum ..).le
      _ ≤ ind (Coll T) + ∑ _z ∈ hfin.toFinset, γ := by
          gcongr with z hz
          rcases e : T z with _ | u
          · simp
          · exact (mean_mono _ fun v _ => ind_mono fun ⟨u', e1, e2⟩ => by
              simp only [Option.some.injEq] at e1; exact e1 ▸ e2).trans (hγ x (f z u) ho)
      _ ≤ ind (Coll T) + m * γ := by rw [sum_const, nsmul_eq_mul]; gcongr
  · rw [seen_some ν view h, mean_pure]; exact le_self_add
end Marks

end Nunatak.Engine.Keygen.Couple
