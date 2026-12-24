import Resets.Proof.Settled
/-! # A random oracle under hidden keys is a private random function, and its values are tags -/
noncomputable section
namespace Resets
open Classical Function Common Finset
open scoped ENNReal
attribute [local instance 2000] Classical.propDecidable
variable {O Sl K N σ σ' α : Type} {RO : O → Type} {Val : Sl → Type}

/-- Two hosts that agree until the second goes bad. -/
theorem coupled_run' {Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')}
    {Inv : σ → σ' → Prop} {Bad : σ' → Prop}
    (agree : ∀ x s t, Inv s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r'.2) 1 0 (h x s) (h' x t))
    (stay : ∀ x s, Bad s → ∀ r ∈ (h' x s).support, Bad r.2) (p : Prog Q R α) {s : σ} {t : σ'} (hs : Inv s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inl ⟨rfl, hs⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r'.2)
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b hs
    simpa [lawWith] using this
  | ask x k ih =>
    have := (agree x s t hs).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r'.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with ⟨e1, e2⟩ | b
        · have := ih r.1 e2; rwa [e1] at this ⊢
        · exact Coupled.of_forall _ fun a ha _ => .inr (lawWith_inv (Inv := Bad) stay _ b a ha)
    simpa [lawWith] using this

variable (K N) (val : (t : Sl) → PMF (Val t)) (hid : Sl → Prop) (δ : ℝ≥0∞)
/-- A call under a named key, a call under a hidden key, and the test of a value under a hidden key. -/
inductive Keyed.Call
  | pub (t : Sl) (k : K) (n : N) | priv (t : Sl) (h : hid t) (n : N)
  | test (t : Sl) (h : hid t ∧ ∀ a, val t a ≤ δ) (n : N) (a : Val t)
variable {K N val hid δ}
namespace Keyed
abbrev Call.Ans : Call K N val hid δ → Type | .pub t .. => Val t | .priv t .. => Val t | .test .. => Prop
abbrev Table (K N : Type) (Val : Sl → Type) := Tab fun z : Sl × Option K × N => Val z.1
abbrev rd (val : (t : Sl) → PMF (Val t)) (z : Sl × Option K × N) (T : Table K N Val) : PMF (Val z.1 × Table K N Val) :=
  ro (fun z : Sl × Option K × N => val z.1) z T
variable (h : (x : O) → σ → PMF (RO x × σ))
/-- Hidden keys sit at `key t` in the table, where `none` is a place that no named key reaches. -/
def host (key : Sl → Option K) (peek : Bool) : (x : O ⊕ Call K N val hid δ) → Table K N Val × σ →
    PMF (Two RO Call.Ans x × Table K N Val × σ)
  | .inl o, u => (h o u.2).map fun r => (r.1, u.1, r.2)
  | .inr (.pub t k n), u => (rd val (t, some k, n) u.1).map fun r => (r.1, r.2, u.2)
  | .inr (.priv t _ n), u => (rd val (t, key t, n) u.1).map fun r => (r.1, r.2, u.2)
  | .inr (.test t _ n a), u => bif peek then .pure (u.1 (t, key t, n) = some a, u) else
      (rd val (t, key t, n) u.1).map fun r => (r.1 = a, r.2, u.2)
abbrev D (O : Type) (RO : O → Type) (K N : Type) (val : (t : Sl) → PMF (Val t)) (hid : Sl → Prop) (δ : ℝ≥0∞) :=
  Prog (O ⊕ Call K N val hid δ) (Two RO Call.Ans)

/-- A named key has met a hidden one. -/
def Met (hid : Sl → Prop) (key : Sl → K) (T : Table K N Val) : Prop := ∃ t n, hid t ∧ T (t, some (key t), n) ≠ none
def Split (hid : Sl → Prop) (key : Sl → K) (T T' : Table K N Val) : Prop := ∀ t k n,
  T (t, some k, n) = if hid t ∧ k = key t then T' (t, none, n) else T' (t, some k, n)
theorem rd_coupled {t n} {k : K} {k' : Option K} {key : Sl → K} {T T' : Table K N Val} (s : Split hid key T T')
    (e : if hid t ∧ k = key t then k' = none else k' = some k) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Split hid key r.2 r'.2) 1 0 (rd val (t, some k, n) T) (rd val (t, k', n) T') := by
  have e1 : T (t, some k, n) = T' (t, k', n) := by rw [s]; split_ifs at e ⊢ <;> rw [e]
  rcases c : T' (t, k', n) with _ | v
  · rw [rd, rd, ro_none _ (e1.trans c), ro_none _ c]
    refine coupled_maps _ _ _ fun v _ => ⟨rfl, fun t₁ k₁ n₁ => ?_⟩
    by_cases d : (t₁, k₁, n₁) = (t, k, n)
    · cases d; split_ifs at e ⊢ <;> subst e <;> simp
    · have d1 : ((t₁, some k₁, n₁) : Sl × Option K × N) ≠ (t, some k, n) := fun y => d (by cases y; rfl)
      simp only []
      rw [update_of_ne d1, s]
      split_ifs with g
      · rw [update_of_ne]; rintro ⟨⟩
        split_ifs at e with g'
        · exact d (by rw [g.2, g'.2])
      · rw [update_of_ne]; rintro ⟨⟩
        split_ifs at e with g'
        exact d (by cases e; rfl)
  · rw [rd, rd, ro_some _ (e1.trans c), ro_some _ c]; exact Coupled.pure ⟨rfl, s⟩
theorem rd_keeps {z z'} {T : Table K N Val} {r} (hr : r ∈ (rd val z T).support) (c : T z' ≠ none) : r.2 z' ≠ none := by
  rw [(mem_ro _ hr).1]
  by_cases d : z' = z
  · subst d; simp
  · rwa [update_of_ne d]

theorem hidden_le (key : Sl → K) (p : D O RO K N val hid δ Prop) (s : σ) :
    mean (lawWith (host h (fun t => some (key t)) false) p (fun _ => none, s)) (fun r => ind r.1) ≤
      mean (lawWith (host h (fun _ => none) false) p (fun _ => none, s)) fun r => ind r.1 + ind (Met hid key r.2.1) := by
  have := coupled_run' (h := host h (fun t => some (key t)) false) (h' := host h (fun _ => none) false)
    (Inv := fun u u' => u.2 = u'.2 ∧ Split hid key u.1 u'.1) (Bad := fun u => Met hid key u.1) ?_ ?_ p
    (s := (fun _ => none, s)) (t := (fun _ => none, s)) ⟨rfl, fun _ _ _ => by simp⟩ (fun r => ind r.1)
    (fun r => ind r.1 + ind (Met hid key r.2.1)) (fun _ => ind_le_one _) ?_
  · simpa using this
  · rintro (o | ⟨t, k, n⟩ | ⟨t, ht, n⟩ | ⟨t, ht, n, a⟩) ⟨T, s⟩ ⟨T', s'⟩ ⟨rfl, e⟩
    · exact coupled_maps _ _ _ fun _ _ => .inl ⟨rfl, rfl, e⟩
    · by_cases c : hid t ∧ k = key t
      · refine Coupled.of_forall _ fun b hb _ => .inr ⟨t, n, c.1, ?_⟩
        obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
        rw [← c.2]; simp [(mem_ro _ hr).1]
      · exact Coupled.map ((rd_coupled e (by rw [if_neg c])).mono (fun _ _ y => .inl ⟨y.1, rfl, y.2⟩) le_rfl le_rfl)
    · exact Coupled.map ((rd_coupled e (by simp [ht])).mono (fun _ _ y => .inl ⟨y.1, rfl, y.2⟩) le_rfl le_rfl)
    · exact Coupled.map ((rd_coupled e (by simp [ht.1])).mono
        (fun _ _ y => .inl ⟨congrArg (· = a) y.1, rfl, y.2⟩) le_rfl le_rfl)
  · rintro (o | ⟨t, k, n⟩ | ⟨t, ht, n⟩ | ⟨t, ht, n, a⟩) ⟨T, s⟩ ⟨t', n', b1, b2⟩ r hr <;>
      obtain ⟨r₁, hr₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exacts [⟨t', n', b1, b2⟩, ⟨t', n', b1, rd_keeps hr₁ b2⟩, ⟨t', n', b1, rd_keeps hr₁ b2⟩, ⟨t', n', b1, rd_keeps hr₁ b2⟩]
  · rintro a b (y | y)
    · rw [y.1]; exact le_self_add
    · rw [ind_pos y]; exact (ind_le_one _).trans le_add_self

/-- The calls that name a key at a hidden place. -/
def tries : O ⊕ Call K N val hid δ → Bool | .inr (.pub t ..) => hid t | _ => false
def tests : O ⊕ Call K N val hid δ → Bool | .inr (.test ..) => true | _ => false
variable [Fintype K] [Nonempty K] [Fintype Sl] [Fintype (Sl → K)]
theorem mean_key (t : Sl) (k : K) : mean (unif (Sl → K)) (fun key => ind (key t = k)) = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  have := mean_unif_congr (Equiv.funSplitAt t K) fun x => ind (x.1 = k)
  rw [mean_unif_prod] at this
  simp only [mean_const, mean_ind_eq, unif_apply] at this
  exact this
theorem met_le {p : D O RO K N val hid δ α} {q : ℕ} (hp : p.Calls tries q) (s : σ) :
    mean (unif (Sl → K)) (fun key => mean (lawWith (host h (fun _ => none) false) p (fun _ => none, s))
      fun r => ind (Met hid key r.2.1)) ≤ q / Fintype.card K := by
  rw [mean_comm]
  refine mean_le _ fun r hr => ?_
  let S (T : Table K N Val) : Set (Sl × K × N) := {z | hid z.1 ∧ T (z.1, some z.2.1, z.2.2) ≠ none}
  have grow : ∀ z (T : Table K N Val), ∀ r ∈ (rd val z T).support, ∀ y ∈ S r.2,
      y ∈ S T ∨ hid z.1 ∧ z = (y.1, some y.2.1, y.2.2) := fun z T r hr y hy => by
    by_cases c : (y.1, some y.2.1, y.2.2) = z
    · exact .inr ⟨c ▸ hy.1, c.symm⟩
    · exact .inl ⟨hy.1, by have := hy.2; rwa [(mem_ro _ hr).1, update_of_ne c] at this⟩
  have size := lawWith_grows (h := host h (fun _ => none) false) (o := tries) (μ := fun u => (S u.1).encard) (k := 1)
    (fun x u r hr => ?_) hp.law (fun _ => none, s) r hr
  · have hS : (S r.2.1).encard ≤ q := by simpa [S] using size
    have hf := Set.finite_of_encard_le_coe hS
    have hc : #hf.toFinset ≤ q := by rw [hf.encard_eq_coe_toFinset_card] at hS; exact_mod_cast hS
    refine (mean_ind_mono _ (E' := fun key => ∃ z ∈ hf.toFinset, key z.1 = z.2.1)
      fun key _ ⟨t, n, a, b⟩ => ⟨(t, key t, n), hf.mem_toFinset.2 ⟨a, b⟩, rfl⟩).trans ((mean_ind_exists_le ..).trans ?_)
    simp only [mean_key, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    gcongr
  · rcases x with o | ⟨t, k, n⟩ | ⟨t, ht, n⟩ | ⟨t, ht, n, a⟩ <;>
      obtain ⟨r₁, hr₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    · exact le_self_add
    · by_cases c : hid t
      · refine (Set.encard_le_encard (t := insert (t, k, n) (S u.1)) fun y hy => ?_).trans
          ((Set.encard_insert_le ..).trans (by simp [tries, c]))
        exact (grow _ _ r₁ hr₁ y hy).symm.imp_left fun e => by cases e.2; rfl
      · exact (Set.encard_le_encard fun y hy => (grow _ _ r₁ hr₁ y hy).resolve_right fun e => c e.1).trans le_self_add
    · exact (Set.encard_le_encard fun y hy => (grow _ _ r₁ hr₁ y hy).resolve_right fun e => by cases e.2).trans le_self_add
    · exact (Set.encard_le_encard fun y hy => (grow _ _ r₁ hr₁ y hy).resolve_right fun e => by cases e.2).trans le_self_add
/-- Uniform keys, with the hidden ones drawn again. -/
theorem mean_mix (φ : (Sl → K) → ℝ≥0∞) : mean (unif (Sl → K)) φ =
    mean (unif (Sl → K)) fun k => mean (unif (Sl → K)) fun k' => φ fun t => if hid t then k' t else k t := by
  let e : (Sl → K) × (Sl → K) ≃ (Sl → K) × (Sl → K) := Involutive.toPerm
    (fun x => (fun t => if hid t then x.2 t else x.1 t, fun t => if hid t then x.1 t else x.2 t)) fun x => by
      ext t <;> by_cases c : hid t <;> simp [c]
  have := mean_unif_equiv e fun x => φ x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm

omit [Fintype K] [Nonempty K] [Fintype Sl] [Fintype (Sl → K)]
/-- A value of the table may be drawn before the run. -/
theorem early (z : Sl × Option K × N) (p : D O RO K N val hid δ α) (φ : α → ℝ≥0∞) (T : Table K N Val) (s : σ)
    (c : T z = none) : mean (val z.1) (fun v => mean (lawWith (host h (fun _ => none) false) p (update T z (some v), s))
      fun r => φ r.1) = mean (lawWith (host h (fun _ => none) false) p (T, s)) fun r => φ r.1 := by
  induction p generalizing T s with
  | ret a => simp [lawWith]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b T s c
  | ask x k ih =>
    have step : ∀ y (G : Val y.1 → Table K N Val → ℝ≥0∞),
        (∀ a T, T z = none → mean (val z.1) (fun v => G a (update T z (some v))) = G a T) →
        mean (val z.1) (fun v => mean (rd val y (update T z (some v))) fun r => G r.1 r.2) =
          mean (rd val y T) fun r => G r.1 r.2 := fun y G hG => by
      by_cases d : y = z
      · subst d
        simp only [rd, ro_none _ c, mean_map]
        exact mean_congr _ fun v _ => by rw [ro_some _ (update_self ..), mean_pure]
      rcases e : T y with _ | w
      · have : ∀ v, update T z (some v) y = none := fun v => (update_of_ne d ..).trans e
        simp only [rd, ro_none _ e, ro_none _ (this _), mean_map]
        rw [mean_comm]
        refine mean_congr _ fun w _ => ?_
        simp only [update_comm (Ne.symm d)]
        exact hG w _ ((update_of_ne (Ne.symm d) ..).trans c)
      · have : ∀ v, update T z (some v) y = some w := fun v => (update_of_ne d ..).trans e
        simp only [rd, ro_some _ e, ro_some _ (this _), mean_pure]
        exact hG w T c
    simp only [lawWith, mean_bind]
    rcases x with o | ⟨t, k', n⟩ | ⟨t, ht, n⟩ | ⟨t, ht, n, a⟩ <;> simp only [host, mean_map, cond_false]
    · rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 T r.2 c
    · exact step (t, some k', n) (fun v T => mean (lawWith (host h (fun _ => none) false) (k v) (T, s)) fun r => φ r.1)
        fun a T => ih a T s
    · exact step (t, none, n) (fun v T => mean (lawWith (host h (fun _ => none) false) (k v) (T, s)) fun r => φ r.1)
        fun a T => ih a T s
    · exact step (t, none, n) (fun v T => mean (lawWith (host h (fun _ => none) false) (k (v = a)) (T, s)) fun r => φ r.1)
        fun v T => ih _ T s
/-- A test of a value that was never given succeeds by a guess alone. -/
theorem peek_le {p : D O RO K N val hid δ Prop} {n : ℕ} (hp : p.Calls tests n) (u : Table K N Val × σ) :
    mean (lawWith (host h (fun _ => none) false) p u) (fun r => ind r.1) ≤
      mean (lawWith (host h (fun _ => none) true) p u) (fun r => ind r.1) + n * δ := by
  induction p generalizing n u with
  | ret a => exact le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]; rw [← mean_add_const]; exact mean_mono _ fun b _ => ih b (hp b) u
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases x with o | ⟨t, k', m⟩ | ⟨t, ht, m⟩ | ⟨t, ht, m, a⟩
    · rw [← mean_add_const]; exact mean_mono _ fun r _ => ih r.1 (hp.2 r.1) r.2
    · rw [← mean_add_const]; exact mean_mono _ fun r _ => ih r.1 (hp.2 r.1) r.2
    · rw [← mean_add_const]; exact mean_mono _ fun r _ => ih r.1 (hp.2 r.1) r.2
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hp.1).symm⟩
    have hk : ∀ r, (k r).Calls tests n := hp.2
    obtain ⟨T, s⟩ := u
    simp only [host, mean_map, cond_false, cond_true, mean_pure]
    rcases c : T (t, none, m) with _ | v
    · rw [rd, ro_none _ c, mean_map]
      refine (mean_le_add_bad _ (B := (· = a)) (g' := fun v => mean (lawWith (host h (fun _ => none) false) (k False)
        (update T (t, none, m) (some v), s)) fun r => ind r.1) (fun _ => mean_le_one _ fun _ => ind_le_one _)
        fun v _ b => le_of_eq (by simp only [eq_false b])).trans ?_
      rw [early h (t, none, m) (k False) ind T s c, mean_ind_eq, show ((none : Option (Val t)) = some a) = False by simp,
        Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact add_le_add (ih _ (hk _) _) (ht.2 a)
    · rw [rd, ro_some _ c, mean_pure, show (some v = some a) = (v = a) by simp]
      exact (ih _ (hk _) _).trans (by gcongr; simp)
end Keyed
end Resets
