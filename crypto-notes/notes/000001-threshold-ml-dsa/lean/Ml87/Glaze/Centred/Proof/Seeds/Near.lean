import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Same
-- A copy of `Glaze.Centred.Proof.Seeds.Near` at the constants of ML-DSA-87.
/-! # Reads under hidden names beside private draws -/
noncomputable section
namespace Glaze.Game.Generated.Secret
open Common Classical Function Finset
open scoped ENNReal
variable {Z Ω Ω' α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (name : Z → Option Dig) (W : ℕ)

/-- The chance of a true result from the table `T`. -/
def val (p : Prog Z V Prop) (T : Tab V) : ℝ≥0∞ := mean (lawWith (ro ν) p T) fun r => ind r.1
theorem val_le_one (p T) : val ν p T ≤ 1 := mean_ind_le_one ..
theorem val_bind (p : Prog Z V α) (k : α → Prog Z V Prop) (T) : val ν (p >>= k) T = mean (lawWith (ro ν) p T) fun r => val ν (k r.1) r.2 :=
  mean_lawWith_seq ..
theorem val_sample (l : PMF α) (k : α → Prog Z V Prop) (T) : val ν (sample l >>= k) T = mean l fun a => val ν (k a) T := mean_lawWith_sample_seq ..
theorem val_call (z : Z) (k : V z → Prog Z V Prop) (T) : val ν (call z >>= k) T = mean (ro ν z T) fun r => val ν (k r.1) r.2 := mean_lawWith_call_seq ..
/-- The table with one more value. -/
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem put_self (T : Tab V) (z v) : put T z v z = some v := update_self ..
theorem put_ne {T : Tab V} {z y : Z} {v} (e : y ≠ z) : put T z v y = T y := update_of_ne e ..
theorem only_put {T : Tab V} {z v} (y : Z) (q : put T z v y ≠ T y) : y = z := by_contra fun e => q (put_ne e)
variable {ν} in
theorem val_new {z : Z} {T : Tab V} (h : T z = none) (k : V z → Prog Z V Prop) :
    val ν (call z >>= k) T = mean (ν z) fun v => val ν (k v) (put T z v) := by rw [val_call, ro_none ν h, mean_map]; rfl
variable {ν} in
theorem val_old {z : Z} {T : Tab V} {v} (h : T z = some v) (k : V z → Prog Z V Prop) : val ν (call z >>= k) T = val ν (k v) T := by
  rw [val_call, ro_some ν h, mean_pure]
variable {ν} in
theorem val_same {p p' : Prog Z V Prop} (e : p.Same p') : val ν p = val ν p' := funext fun T => by rw [val, val, e]

/-- The chance of one guess. -/
def eps : ℝ≥0∞ := (2 ^ 512)⁻¹
theorem unif_eps (x : Dig) : unif Dig x = eps := by rw [unif_apply, card_Dig, eps]
/-- Hidden values, the hidden names, and the table. -/
abbrev World (Ω : Type) (V : Z → Type) := Ω × Finset Dig × Tab V
/-- A world that has ended counts nothing. -/
def live (φ : World Ω V → ℝ≥0∞) : Option (World Ω V) → ℝ≥0∞ := (·.elim 0 φ)
/-- The table agrees with `T'` outside the hidden names, and few names are in use. -/
structure Fits (I : World Ω V → Prop) (n : ℕ) (T' : Tab V) (w : World Ω V) : Prop where
  inv : I w
  agree : ∀ z, (∀ d ∈ name z, d ∉ w.2.1) → w.2.2 z = T' z
  cover : ∃ F : Finset Dig, #F + n ≤ W ∧ w.2.1 ⊆ F ∧ ∀ z, w.2.2 z ≠ none → ∀ d ∈ name z, d ∈ F
/-- With `n` guesses and births to come, the first chance exceeds the second by at most `n (W + 1)` guesses. -/
def Near (I : World Ω V → Prop) (n : ℕ) (d : Ω → Prog Z V Prop) (d' : Prog Z V Prop) : Prop := ∀ (μ : PMF (Option (World Ω V))) (T' : Tab V),
  (∀ x, mean μ (live fun w => ind (x ∈ w.2.1)) + n * eps ≤ W * eps) → (∀ w, some w ∈ μ.support → Fits name W I n T' w) →
  mean μ (live fun w => val ν (d w.1) w.2.2) ≤ val ν d' T' + n * ((W + 1) * eps)
variable {ν name W} {I J : World Ω V → Prop} {I' : World Ω' V → Prop} {n m : ℕ} {d e : Ω → Prog Z V Prop} {d' e' : Prog Z V Prop}
theorem live_mono {μ : PMF (Option (World Ω V))} {φ ψ : World Ω V → ℝ≥0∞} (h : ∀ w, some w ∈ μ.support → φ w ≤ ψ w) : mean μ (live φ) ≤ mean μ (live ψ) :=
  mean_mono _ fun | none, _ => le_rfl | some w, m => h w m
namespace Near
theorem mono (h : Near ν name W J m d d') (i : ∀ w, I w → J w) (l : m ≤ n) : Near ν name W I n d d' := fun μ T' a b =>
  (h μ T' (fun x => le_trans (by gcongr) (a x)) fun w c => ⟨i w (b w c).inv, (b w c).agree,
    let ⟨F, p, q⟩ := (b w c).cover; ⟨F, by omega, q⟩⟩).trans (by gcongr)
theorem congr (h : Near ν name W I n d d') (a : ∀ w, I w → val ν (e w.1) w.2.2 = val ν (d w.1) w.2.2) (b : val ν e' = val ν d') :
    Near ν name W I n e e' := fun μ T' p q => (live_mono fun w c => (a w (q w c).inv).le).trans (b ▸ h μ T' p q)
theorem right (b : val ν e' = val ν d') (h : Near ν name W I n d d') : Near ν name W I n d e' := h.congr (fun _ _ => rfl) b
theorem of_eq (a : ∀ ω, e ω = d ω) (b : e' = d') (h : Near ν name W I n d d') : Near ν name W I n e e' := funext a ▸ b ▸ h
theorem pure (a : Prop) : Near ν name W I n (fun _ => pure a) (pure a) := fun μ T' _ _ =>
  (mean_le _ fun | none, _ => zero_le | some w, _ => by simp only [live, Option.elim, val, mean_lawWith_pure, le_refl]).trans le_self_add
/-- One move on both sides. The second side draws from `l T'`, and each world moves by `η` or ends. -/
theorem step {k : β → Ω' → Prog Z V Prop} {k' : β → Prog Z V Prop} {J : β → World Ω' V → Prop} (c : ℕ) (l : Tab V → PMF (β × Tab V))
    (h : ∀ T', ∀ r ∈ (l T').support, Near ν name W (J r.1) n (k r.1) (k' r.1)) (run' : ∀ T', val ν d' T' = mean (l T') fun r => val ν (k' r.1) r.2)
    (η : World Ω V → β × Tab V → PMF (Option (World Ω' V))) (bad : World Ω V → ℝ≥0∞)
    (run : ∀ T' w, Fits name W I (n + c) T' w → val ν (d w.1) w.2.2 ≤ mean (l T') (fun r => mean (η w r) (live fun w' => val ν (k r.1 w'.1) w'.2.2)) + bad w)
    (rare : ∀ (μ : PMF (Option (World Ω V))) T', (∀ x, mean μ (live fun w => ind (x ∈ w.2.1)) ≤ W * eps) →
      (∀ w, some w ∈ μ.support → Fits name W I (n + c) T' w) → mean μ (live bad) ≤ c * ((W + 1) * eps))
    (fits : ∀ T' w, Fits name W I (n + c) T' w → ∀ r ∈ (l T').support, ∀ w', some w' ∈ (η w r).support → Fits name W (J r.1) n r.2 w')
    (hid : ∀ w r x, mean (η w r) (live fun w' => ind (x ∈ w'.2.1)) ≤ ind (x ∈ w.2.1) + c * eps) : Near ν name W I (n + c) d d' := fun μ T' a b => by
  let next (r : β × Tab V) : PMF (Option (World Ω' V)) := μ.bind fun o => o.elim (.pure none) (η · r)
  have sum (r) (φ : World Ω' V → ℝ≥0∞) : mean (next r) (live φ) = mean μ (live fun w => mean (η w r) (live φ)) := by
    rw [mean_bind]; refine congrArg _ (funext fun | none => mean_pure .. | some w => rfl)
  have split (φ ψ : World Ω V → ℝ≥0∞) : mean μ (live fun w => φ w + ψ w) = mean μ (live φ) + mean μ (live ψ) := by
    rw [← mean_add]; refine congrArg _ (funext fun | none => (add_zero _).symm | some w => rfl)
  have one (r) (hr : r ∈ (l T').support) : mean (next r) (live fun w => val ν (k r.1 w.1) w.2.2) ≤ val ν (k' r.1) r.2 + n * ((W + 1) * eps) := by
    refine h T' r hr (next r) r.2 (fun x => ?_) fun w' m => ?_
    · refine le_trans ?_ (a x)
      rw [sum, Nat.cast_add, add_mul, add_comm (n * eps), ← add_assoc]
      refine add_le_add_left ((live_mono fun w _ => hid w r x).trans ((split ..).le.trans (add_le_add_right (mean_le _ ?_) _))) _
      exact fun | none, _ => zero_le | some _, _ => le_rfl
    · obtain ⟨_ | w, p, q⟩ := (PMF.mem_support_bind_iff ..).1 m
      · cases (PMF.mem_support_pure_iff ..).1 q
      · exact fits T' w (b w p) r hr w' q
  calc _ ≤ _ := live_mono fun w c => run T' w (b w c)
    _ = mean (l T') (fun r => mean (next r) (live fun w => val ν (k r.1 w.1) w.2.2)) + mean μ (live bad) := by
        rw [split]; simp only [sum]; rw [mean_comm]
        refine congrArg (· + _) (congrArg _ (funext fun | none => (mean_const ..).symm | some w => rfl))
    _ ≤ mean (l T') (fun r => val ν (k' r.1) r.2 + n * ((W + 1) * eps)) + c * ((W + 1) * eps) :=
        add_le_add (mean_mono _ one) (rare μ T' (fun x => le_self_add.trans (a x)) b)
    _ = _ := by rw [mean_add_const, ← run']; push_cast; ring
/-- A read on both sides. It costs one guess if the point has a name. -/
theorem read (z : Z) {k : V z → Ω → Prog Z V Prop} {k' : V z → Prog Z V Prop} (c : ℕ) (cost : name z ≠ none → c = 1)
    (keep : ∀ w v, I w → (∀ d ∈ name z, d ∉ w.2.1) → (∀ u, w.2.2 z = some u → v = u) → I (w.1, w.2.1, put w.2.2 z v))
    (h : ∀ v, Near ν name W I n (k v) (k' v)) : Near ν name W I (n + c) (fun ω => call z >>= (k · ω)) (call z >>= k') := by
  refine step (J := fun _ => I) c (ro ν z) (fun _ r _ => h r.1) (val_call ν z k') (fun w r => .pure (if ∃ d ∈ name z, d ∈ w.2.1 then none else some (w.1, w.2.1, update w.2.2 z (some r.1))))
    (fun w => ind (∃ d ∈ name z, d ∈ w.2.1)) (fun T' w f => ?_) (fun μ T' a _ => ?_) (fun T' w f r hr w' m => ?_) fun w r x => ?_
  · by_cases q : ∃ d ∈ name z, d ∈ w.2.1
    · exact (val_le_one ..).trans (ind_pos q ▸ le_add_self)
    · have e := f.agree z (by simpa using q)
      refine le_trans (le_of_eq ?_) le_self_add
      simp only [if_neg q, mean_pure, live, Option.elim]
      rcases t : T' z with _ | v
      · rw [val_new (e.trans t), ro_none ν t, mean_map]; rfl
      · rw [val_old (e.trans t), ro_some ν t, mean_pure, ← e.trans t, update_eq_self]
  · rcases t : name z with _ | x
    · exact (mean_le _ fun | none, _ => le_rfl | some w, _ => (ind_neg (by simp)).le).trans zero_le
    · rw [cost (by simp [t]), Nat.cast_one, one_mul]
      exact (live_mono fun w _ => ind_mono (by simp)).trans ((a x).trans (by gcongr; exact le_self_add))
  · have m := (PMF.mem_support_pure_iff ..).1 m
    split at m <;> cases m
    next q =>
    have q : ∀ d ∈ name z, d ∉ w.2.1 := by simpa using q
    obtain ⟨F, p, s, t⟩ := f.cover
    refine ⟨keep w _ f.inv q fun u hu => (mem_ro ν hr).2 u ((f.agree z q).symm.trans hu), fun y hy => ?_, F ∪ (name z).toFinset, ?_,
      s.trans subset_union_left, fun y hy x hx => ?_⟩
    · rw [(mem_ro ν hr).1]
      by_cases u : y = z
      · subst u; simp
      · simpa [update_of_ne u] using f.agree y hy
    · have := card_union_le F (name z).toFinset
      rcases u : name z with _ | x
      · simp; omega
      · have := cost (by simp [u]); simp [u] at *; omega
    · by_cases u : y = z
      · subst u; exact mem_union_right _ (by simpa using hx)
      · exact mem_union_left _ (t y (by simpa [update_of_ne u] using hy) x hx)
  · rw [mean_pure]; split
    exacts [zero_le, le_self_add]
/-- The first side reads at new points under hidden names, and the second draws. -/
theorem look {k : β → Ω' → Prog Z V Prop} {k' : β → Prog Z V Prop} {J : β → World Ω' V → Prop} (l : PMF β) (f : Ω → β → Ω') (τ : World Ω V → β → Tab V)
    (run : ∀ w, I w → val ν (d w.1) w.2.2 = mean l fun v => val ν (k v (f w.1 v)) (τ w v))
    (own : ∀ w v z, I w → τ w v z ≠ w.2.2 z → ∃ x ∈ name z, x ∈ w.2.1) (inv : ∀ w v, I w → J v (f w.1 v, w.2.1, τ w v))
    (h : ∀ v ∈ l.support, Near ν name W (J v) n (k v) (k' v)) : Near ν name W I n d (sample l >>= k') := by
  refine step 0 (fun T' => l.map (·, T')) (fun T' r hr => by obtain ⟨v, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h v m)
    (fun T' => by rw [val_sample, mean_map]) (fun w r => .pure (some (f w.1 r.1, w.2.1, τ w r.1))) (fun _ => 0)
    (fun T' w a => ?_) (fun μ _ _ _ => (mean_le _ fun | none, _ => le_rfl | some w, _ => le_rfl).trans zero_le) (fun T' w a r hr w' m => ?_)
    fun w r x => by rw [mean_pure]; exact le_self_add
  · simp only [run w a.inv, mean_map, mean_pure, live, Option.elim, add_zero, le_refl]
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 m
    obtain ⟨F, p, s, t⟩ := a.cover
    refine ⟨inv w v a.inv, fun z hz => .trans (by_contra fun q => ?_) (a.agree z hz), F, p, s, fun z hz x hx => ?_⟩
    · obtain ⟨x, b, c⟩ := own w v z a.inv q; exact hz x b c
    · by_cases q : τ w v z = w.2.2 z
      · exact t z (q ▸ hz) x hx
      · obtain ⟨y, b, c⟩ := own w v z a.inv q
        cases Option.mem_unique hx b; exact s c
/-- The hidden values may be set anew. -/
theorem move {k : Ω' → Prog Z V Prop} (f : Ω → Ω') (inv : ∀ w, I w → I' (f w.1, w.2)) (h : Near ν name W I' n k d') : Near ν name W I n (fun ω => k (f ω)) d' :=
  right (val_same (Prog.Same.sample_pure () fun _ => d').symm) (look (k := fun _ => k) (J := fun _ => I') (.pure ()) (fun ω _ => f ω) (fun w _ => w.2.2)
    (fun _ _ => by rw [mean_pure]) (fun _ _ _ _ q => (q rfl).elim) (fun w _ => inv w) fun _ _ => h)
/-- The first side alone gets a uniform value, which becomes a hidden name. -/
theorem born {k : Ω' → Prog Z V Prop} (f : Ω → Dig → Ω') (τ : World Ω V → Dig → Tab V)
    (run : ∀ w, I w → ∃ φ : Dig → ℝ≥0∞, val ν (d w.1) w.2.2 = mean (unif Dig) φ ∧ (∀ v, φ v ≤ 1) ∧
      ∀ v ≠ 0, (∀ z, name z = some v → w.2.2 z = none) → φ v = val ν (k (f w.1 v)) (τ w v))
    (own : ∀ w v z, I w → τ w v z ≠ w.2.2 z → ∃ x ∈ name z, x ∈ w.2.1)
    (inv : ∀ w v, I w → v ∉ w.2.1 → (∀ z, name z = some v → w.2.2 z = none) → I' (f w.1 v, insert v w.2.1, τ w v))
    (h : Near ν name W I' n k d') : Near ν name W I (n + 1) d d' := by
  let Used (w : World Ω V) : Set Dig := {v | v = 0 ∨ v ∈ w.2.1 ∨ ∃ z, name z = some v ∧ w.2.2 z ≠ none}
  have new {w v} (q : v ∉ Used w) : v ≠ 0 ∧ v ∉ w.2.1 ∧ ∀ z, name z = some v → w.2.2 z = none := by simpa [Used, not_or] using q
  refine step (β := Unit) (k := fun _ => k) (k' := fun _ => d') (J := fun _ => I') 1 (fun T' => .pure ((), T')) (fun _ _ _ => h) (fun _ => by rw [mean_pure])
    (fun w _ => (unif Dig).map fun v => if v ∈ Used w then none else some (f w.1 v, insert v w.2.1, τ w v))
    (fun w => mean (unif Dig) fun v => ind (v ∈ Used w)) (fun T' w a => ?_) (fun μ T' _ b => mean_le _ ?_) (fun T' w a r hr w' m => ?_) fun w r x => ?_
  · obtain ⟨φ, e, one, good⟩ := run w a.inv
    rw [e, mean_pure, mean_map]
    refine mean_le_add_bad _ one fun v _ q => ?_
    rw [if_neg q, good v (new q).1 (new q).2.2]; rfl
  · rintro (_ | w) m
    · exact zero_le
    obtain ⟨F, p, s, t⟩ := (b w m).cover
    refine (mean_ind_mem_le _ (fun x => (unif_eps x).le) _ (W + 1) ((Set.encard_le_encard (t := ↑(insert 0 F)) ?_).trans ?_)).trans (by simp)
    · rintro v (rfl | q | ⟨z, e, q⟩)
      exacts [mem_insert_self .., mem_insert_of_mem (s q), mem_insert_of_mem (t z q v e)]
    · rw [Set.encard_coe_eq_coe_finsetCard]; have := card_insert_le 0 F; exact_mod_cast (by omega : #(insert 0 F) ≤ W + 1)
  · cases (PMF.mem_support_pure_iff ..).1 hr
    obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
    split at e <;> cases e
    next q =>
    obtain ⟨F, p, s, t⟩ := a.cover
    refine ⟨inv w v a.inv (new q).2.1 (new q).2.2, fun z hz => ?_, insert v F, by have := card_insert_le v F; omega, insert_subset_insert _ s, fun z hz x hx => ?_⟩
    · have hz' : ∀ d ∈ name z, d ∉ w.2.1 := fun d b c => hz d b (mem_insert_of_mem c)
      refine .trans (by_contra fun q => ?_) (a.agree z hz')
      obtain ⟨x, b, c⟩ := own w v z a.inv q; exact hz' x b c
    · refine mem_insert_of_mem ?_
      by_cases q : τ w v z = w.2.2 z
      · exact t z (q ▸ hz) x hx
      · obtain ⟨y, b, c⟩ := own w v z a.inv q
        cases Option.mem_unique hx b; exact s c
  · rw [mean_map, Nat.cast_one, one_mul, ← unif_eps x, ← mean_ind_eq, ← mean_const (unif Dig) (ind (x ∈ w.2.1)), ← mean_add]
    refine mean_mono _ fun v _ => ?_
    split
    · exact zero_le
    · exact (ind_mono fun c => (mem_insert.1 c).symm.imp_right Eq.symm).trans (ind_or_le ..)
end Near

end Glaze.Game.Generated.Secret
