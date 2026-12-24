import Common.Threshold.Statement.Rounds.Reject
import Common.Threshold.Proof.Rounds.Beside
/-! # Signers with rejection: steps, algebra, chances and one attempt beside any cheaters -/
noncomputable section
namespace Common.Threshold.Rounds.Reject
open Classical Finset Function Common Common.Threshold.Witness Frost
open scoped ENNReal
variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {N : ℕ}
variable {Φ : Setting F G N} {bad : Finset F} {ex : Bool} (g : Hash F G N → F)

theorem up_self {A B : Type} (f : A → B) (a : A) (b : B) : @update A (fun _ => B) (fun x y => propDecidable (x = y)) f a b a = b :=
  @update_self A (fun _ => B) (_) a b f
theorem up_ne {A B : Type} (f : A → B) {a a' : A} (b : B) (h : a' ≠ a) :
    @update A (fun _ => B) (fun x y => propDecidable (x = y)) f a b a' = f a' := @update_of_ne A (fun _ => B) (_) a' a h b f

/-! ## Steps at a fixed hash -/
/-- The binding factors, the commitment and the challenge at a fixed hash. -/
def chal (r : Request (types F G N)) : (Fin N → F) × G × F :=
  let R := ∑ j ∈ r.signers, ((r.aux j).1 + g (.inl (j, r)) • (r.aux j).2)
  (fun j => g (.inl (j, r)), R, g (.inr (R, r.share.key, r.msg)))
omit [Fintype F] in
theorem chal_eq (r : Request (types F G N)) : ∀ x ∈ (fixed (V := fun _ => F) g (challenge r)).support, x = chal g r := by
  intro x hx
  rw [challenge, mem_support_fixed_bind] at hx
  obtain ⟨ρ, hρ, hx⟩ := hx
  have : ρ = fun j => g (.inl (j, r)) := funext fun j => by simpa [call] using mem_support_each g _ ρ hρ j
  subst this
  simpa [call, chal] using hx
variable (Φ bad ex) in
/-- The result of a step. -/
def act (i : Fin N) (run : ℕ) (x : Command (types F G N) ⊕ (scheme Φ bad ex).In) (n : (F × F) × F) (s : Store F G N) :
    (Reply F G × List (Note (types F G N))) × Store F G N := match x, s.slot run with
  | .inl (.sign r), _ => if r.share = Φ.holding s.key ∧ i ∈ r.signers then
      ((.token (Φ.token n.1) (n.2 • Φ.b), []), { s with slot := update s.slot run (some (r, n)) }) else ((.idle, []), s)
  | .inr y, some (r, d, u) =>
    let s' := { s with slot := update s.slot run none }; let r := { r with aux := y.1 }
    if y.1 i ≠ Φ.token d then ((.idle, []), s')
    else if (if ex then u + y.2 i else n.2) ∈ bad then ((.reject (if ex then some u else none), []), s')
    else ((.share (d.1 + (chal g r).1 i * d.2 + Φ.weight r i * (chal g r).2.2 * s.share), [.release ()]), s')
  | _, _ => ((.idle, []), s)
omit [Fintype F] in
theorem chal_law (r : Request (types F G N)) : fixed (V := fun _ => F) g (challenge r) = .pure (chal g r) := by
  rw [← PMF.bind_pure (fixed _ _), Witness.bind_congr_support _ _ (fun _ => .pure (chal g r)) fun a ha => by rw [chal_eq g r a ha],
    PMF.bind_const]
theorem act_law (i run x n s bd) : fixed (V := fun _ => F) g
    (((scheme Φ bad ex).step i run x n s).serve ((scheme Φ bad ex).link bd i) ()) = .pure (act Φ bad ex g i run x n s, ()) := by
  unfold act
  rcases x with (_ | _ | r | _ | _) | y <;> rcases h : s.slot run with _ | ⟨r', d, u⟩ <;> simp only [h] <;> try rfl
  split_ifs <;> first | rfl | rw [serve_onOracles, fixed_map, chal_law, PMF.pure_map]
theorem act_eq {i run x n s bd} {y} (h : y ∈ (fixed (V := fun _ => F) g
    (((scheme Φ bad ex).step i run x n s).serve ((scheme Φ bad ex).link bd i) ())).support) : y = (act Φ bad ex g i run x n s, ()) := by
  rw [act_law] at h; exact (PMF.mem_support_pure_iff _ _).1 h
variable {g}
theorem act_keeps (i run x n) (s : Store F G N) : (act Φ bad ex g i run x n s).2.key = s.key ∧
    (act Φ bad ex g i run x n s).2.share = s.share ∧ (∀ k ≠ run, (act Φ bad ex g i run x n s).2.slot k = s.slot k) ∧
    ∀ y ∈ (act Φ bad ex g i run x n s).1.2, y = .release () := by
  unfold act
  split
  · split_ifs <;> simp +contextual [update_of_ne]
  · dsimp only; split_ifs <;> simp +contextual [update_of_ne]
  · simp
theorem Steps.act {c c' : Config (scheme Φ bad ex)} {i run x y} (h : Steps g c i run x y c') :
    ∃ n ∈ (scheme Φ bad ex).coins.support, y = (act Φ bad ex g i run x n (c.state i)).1 ∧
      c'.state i = (act Φ bad ex g i run x n (c.state i)).2 ∧ ∀ j ≠ i, c'.state j = c.state j := by
  obtain ⟨-, -, n, hn, st, z, h, rfl⟩ := h
  have := act_eq g h
  exact ⟨n, hn, congrArg (·.1.1) this, (up_self _ _ _).trans (congrArg (·.1.2) this), fun j hj => up_ne _ _ hj⟩
def Rejects : Reply F G → Prop | .reject _ => True | _ => False

/-! ## Algebra -/
variable (Φ) in
/-- The public values come from a polynomial of degree below `T`. -/
def Dealt (pub : G × (Fin N → G)) : Prop :=
  ∃ p : Polynomial F, p.degree < Φ.T ∧ pub.1 = p.eval 0 • Φ.b ∧ ∀ j, pub.2 j = p.eval (Φ.point j) • Φ.b
omit [Fintype F] in
theorem passes_honest (r : Request (types F G N)) (x) (i : Fin N) {Y : G} {d : F × F} {a : F} (e : r.aux i = Φ.token d)
    (h : a • Φ.b = Y) : Φ.Passes r x i Y (d.1 + x.1 i * d.2 + Φ.weight r i * x.2.2 * a) := by
  simp only [Setting.Passes, e, Setting.token, ← h, add_smul, mul_smul]
omit [Fintype F] in
theorem sum_valid {pub : G × (Fin N → G)} (hp : Dealt Φ pub) (r : Request (types F G N)) (hT : Φ.T ≤ #r.signers)
    (hk : r.share.key = pub.1) (z : Fin N → F) (h : ∀ c ∈ r.signers, Φ.Passes r (chal g r) c (pub.2 c) (z c)) :
    (∑ c ∈ r.signers, z c) • Φ.b = (chal g r).2.1 + g (.inr ((chal g r).2.1, pub.1, r.msg)) • pub.1 := by
  obtain ⟨p, deg, e₁, e₂⟩ := hp
  have lag : ∑ c ∈ r.signers, Φ.weight r c * p.eval (Φ.point c) = p.eval 0 := by
    have := Lagrange.eq_interpolate (s := r.signers) (v := Φ.point) Φ.point.injective.injOn (f := p)
      (deg.trans_le (by exact_mod_cast hT))
    conv_rhs => rw [this]
    simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Setting.weight, mul_comm]
  have c_eq : (chal g r).2.2 = g (.inr ((chal g r).2.1, pub.1, r.msg)) := by rw [← hk]; rfl
  rw [Finset.sum_smul, Finset.sum_congr rfl h, Finset.sum_add_distrib, ← c_eq]
  congr 1
  simp only [e₁, e₂, smul_smul, ← Finset.sum_smul, ← lag, Finset.mul_sum]
  exact congrArg (· • Φ.b) (Finset.sum_congr rfl fun c _ => by ring)

/-! ## Chances -/
omit [Field F] in
theorem rate_mem [Nonempty F] : 0 ≤ rate bad ∧ rate bad ≤ 1 :=
  ⟨by unfold rate; positivity, div_le_one_of_le₀ (by exact_mod_cast card_le_univ bad) (by positivity)⟩
theorem rest_eq {a b : ℝ≥0∞} {x : ℝ} (e : a + b = 1) (x0 : 0 ≤ x) (h : a = .ofReal x) : b = .ofReal (1 - x) := by
  rw [ENNReal.ofReal_sub _ x0, ENNReal.ofReal_one, ← h, ← e]
  exact (ENNReal.add_sub_cancel_left (h ▸ ENNReal.ofReal_ne_top)).symm
theorem mean_bad (u : F) : mean (unif F) (fun v => ind (u + v ∈ bad)) = .ofReal (rate bad) := by
  rw [← mean_map (unif F) (u + ·) fun v => ind (v ∈ bad), unif_map_add, mean_unif, rate, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
  simp only [ENNReal.ofReal_natCast]
  congr 1
  rw [← Finset.sum_subset (subset_univ bad) fun a _ h => ind_neg h, Finset.sum_congr rfl fun a h => ind_pos h]; simp
theorem mean_good (u : F) : mean (unif F) (fun v => ind (u + v ∉ bad)) = .ofReal (1 - rate bad) :=
  rest_eq (mean_ind_add_not _ _) rate_mem.1 (mean_bad u)
theorem mean_prod {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] [inst : Fintype (ι → β)] (f : ι → β → ℝ≥0∞) :
    mean (unif (ι → β)) (fun x => ∏ i, f i (x i)) = ∏ i, mean (unif β) (f i) := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  simp only [mean_unif, div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]
/-- For coins that are fixed first, a uniform `v` makes some signer reject with this chance. -/
theorem mean_some_bad (Q : Finset (Fin N)) (u : Fin N → F) :
    mean (unif (Fin N → F)) (fun v => ind (∃ c ∈ Q, u c + v c ∈ bad)) = .ofReal (1 - (1 - rate bad) ^ #Q) := by
  have r0 : 0 ≤ 1 - rate bad := sub_nonneg.2 rate_mem.2
  refine rest_eq (a := mean (unif (Fin N → F)) fun v => ind (¬ ∃ c ∈ Q, u c + v c ∈ bad))
    ((add_comm _ _).trans (mean_ind_add_not _ _)) (pow_nonneg r0 _) ?_
  have : ∀ v : Fin N → F, ind (¬ ∃ c ∈ Q, u c + v c ∈ bad) = ∏ c, if c ∈ Q then ind (u c + v c ∉ bad) else 1 := fun v => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    by_cases h : ∃ c ∈ Q, u c + v c ∈ bad
    · obtain ⟨c, a, b⟩ := h
      rw [ind_neg (not_not.2 ⟨c, a, b⟩), Finset.prod_eq_zero a (ind_neg (not_not.2 b))]
    · rw [ind_pos h, Finset.prod_eq_one fun c a => ind_pos fun b => h ⟨c, a, b⟩]
  simp only [this]
  rw [mean_prod fun c v => if c ∈ Q then ind (u c + v ∉ bad) else 1]
  have e : ∀ c, mean (unif F) (fun v => if c ∈ Q then ind (u c + v ∉ bad) else 1) = if c ∈ Q then .ofReal (1 - rate bad) else 1 :=
    fun c => by split_ifs; exacts [mean_good _, mean_const _ _]
  simp only [e]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ENNReal.ofReal_pow r0]
theorem mean_coins (φ : F → ℝ≥0∞) : mean (scheme Φ bad ex).coins (fun n => φ n.2) = mean (unif F) φ := by
  simp only [mean_bind, mean_map, mean_const]
/-- With no excuses a step rejects with chance at most the rate, on any input and state. -/
theorem rejects_le (i run x) (s : Store F G N) :
    mean (scheme Φ bad false).coins (fun n => ind (Rejects (act Φ bad false g i run x n s).1.1)) ≤ .ofReal (rate bad) := by
  rw [← mean_bad 0, ← mean_coins (Φ := Φ) (bad := bad) (ex := false)]
  refine mean_mono _ fun n _ => ind_mono ?_
  unfold act
  split
  · split_ifs <;> simp [Rejects]
  · dsimp only; split_ifs <;> simp_all [Rejects]
  · simp [Rejects]
end Common.Threshold.Rounds.Reject
