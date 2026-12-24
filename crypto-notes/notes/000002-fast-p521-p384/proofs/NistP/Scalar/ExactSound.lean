import NistP.Scalar.ExactLayers

/-!
# The exact test is sound and exact
-/
namespace NistP.Sched

theorem isPow2_iff {a : ℕ} : isPow2 a = true ↔ ∃ t, a = 2 ^ t := by
  rw [show (∃ t, a = 2 ^ t) ↔ a.isPowerOfTwo from Iff.rfl,
    ← Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo]
  simp [isPow2, ← Bool.not_eq_true, Nat.beq_eq]

theorem layers_spec {α : Type} {u sp : ℕ} (l : Groups)
    (hsp : ∀ v, (l.special u).testBit v = true → sp.testBit v = true)
    (k : List Layer → ℕ → ℕ → ℕ → α) :
    ∃ ls neg, l.layers u sp k = k ls (coins ls).sum (carriesAll (coins ls)) neg ∧ Good ls ∧
      (∀ v, (bitsL ls).testBit v = true → sp.testBit v = false ∧ l.bits.testBit v = true) ∧
      ∀ x, l.eval x = l.eval (x &&& sp) + u * ((parts x ls : ℤ) - neg) := by
  induction l generalizing k with
  | nil => exact ⟨[], 0, rfl, trivial, by simp [bitsL], by simp [Groups.eval]⟩
  | cons g l ih =>
    simp only [Groups.special, Nat.testBit_or, Bool.or_eq_true] at hsp
    rw [Groups.layers]
    obtain ⟨ls, neg, e, h1, h2, h3⟩ := ih (fun v hv => hsp v (.inr hv)) _
    rw [e]
    simp only [forceNat_eq, test_eq, Nat.beq_eq]
    generalize hm : g.m ^^^ (g.m &&& sp >>> g.s) = m
    have bit : ∀ i, m.testBit i = (g.m.testBit i && !sp.testBit (g.s + i)) := fun i => by
      rw [← hm, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
      cases g.m.testBit i <;> cases sp.testBit (g.s + i) <;> rfl
    have split : ∀ x, x >>> g.s &&& g.m = ((x &&& sp) >>> g.s &&& g.m) + (x >>> g.s &&& m) := fun x => by
      rw [← or_eq_add_of_and_eq_zero]
      · apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, bit]
        cases g.m.testBit i <;> cases sp.testBit (g.s + i) <;> simp
      · rw [and_eq_zero_iff]; intro i
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, bit]
        cases sp.testBit (g.s + i) <;> simp
    have bit' : ∀ v, (m <<< g.s).testBit v = true →
        sp.testBit v = false ∧ (g.m <<< g.s).testBit v = true := fun v => by
      simp only [Nat.testBit_shiftLeft, bit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      exact fun h => ⟨by rw [← h.2.2]; congr 1; omega, h.1, h.2.1⟩
    split
    · rename_i h0
      refine ⟨ls, neg, rfl, h1, fun v hv => ⟨(h2 v hv).1, ?_⟩, fun x => ?_⟩
      · simp [Groups.bits, Nat.testBit_or, (h2 v hv).2]
      · rw [Groups.eval, Groups.eval, h3 x, Group.eval, Group.eval, split x, h0]
        simp; ring
    rename_i h0
    have hdy : g.dyadic u = true := by
      by_contra hn
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0
      have := bit' (g.s + i) (by simp [Nat.testBit_shiftLeft, hi])
      have h4 := hsp (g.s + i) (.inl (by rw [Bool.not_eq_true] at hn; rw [hn]; exact this.2))
      simp [h4] at this
    rw [hdy] at hsp
    simp only [Group.dyadic, Bool.and_eq_true, Nat.beq_eq, isPow2_iff] at hdy
    have hc : u * (g.c.natAbs / u) = g.c.natAbs := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdy.1)
    have good : ∀ b, Good (⟨b, g.c.natAbs / u, g.s, m⟩ :: ls) := fun b =>
      ⟨hdy.2, and_eq_zero_iff.2 fun v a1 a2 => by
        have := hsp v (.inl (by simp [Nat.testBit_and, (bit' v a1).2, (h2 v a2).2]))
        simp [(bit' v a1).1] at this, h1⟩
    have bits : ∀ b v, (bitsL (⟨b, g.c.natAbs / u, g.s, m⟩ :: ls)).testBit v = true →
        sp.testBit v = false ∧ (Groups.bits (g :: l)).testBit v = true := fun b v => by
      simp only [bitsL, Groups.bits, Nat.testBit_or, Bool.or_eq_true]
      rintro (h | h)
      · exact ⟨(bit' v h).1, .inl (bit' v h).2⟩
      · exact ⟨(h2 v h).1, .inr (h2 v h).2⟩
    have hle : ∀ x, x >>> g.s &&& m ≤ m := fun x => Nat.and_le_right
    generalize g.c.natAbs / u = a at *
    split
    · rename_i c hg
      refine ⟨_, neg, rfl, good false, bits false, fun x => ?_⟩
      have hc' : g.c = u * a := by
        rw [hg] at hc ⊢; exact (congrArg Int.ofNat hc.symm).trans (Nat.cast_mul u a)
      rw [Groups.eval, Groups.eval, h3 x, Group.eval, Group.eval, split x, parts_cons, Layer.part_eq, hc']
      simp; ring
    · rename_i c hg
      refine ⟨_, neg + a * m, rfl, good true, bits true, fun x => ?_⟩
      have hc' : g.c = -(u * a) := by
        have : ((u * a : ℕ) : ℤ) = (g.c.natAbs : ℕ) := by rw [hc]
        rw [hg] at this ⊢; push_cast at this; rw [this]; rfl
      rw [Groups.eval, Groups.eval, h3 x, Group.eval, Group.eval, split x, parts_cons, Layer.part_eq, hc',
        xor_and_eq_sub]
      simp only [if_true]
      push_cast [hle x]; ring

theorem subsets_spec {f m : ℕ} {l : List ℕ} (h : subsets f m = some l) :
    (∀ x, x &&& m ∈ l) ∧ ∀ σ ∈ l, σ &&& m = σ := by
  induction f generalizing m l with
  | zero =>
    simp only [subsets, cond_eq_ite, Nat.beq_eq] at h
    split at h
    · cases h; simp [*]
    · cases h
  | succ f ih =>
    simp only [subsets, cond_eq_ite, Nat.beq_eq, forceNat_eq] at h
    split at h
    · cases h; simp [*]
    split at h
    swap
    · cases h
    rename_i hb
    obtain ⟨t, ht⟩ := isPow2_iff.1 hb
    obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨i1, i2⟩ := ih h1
    have hm : m = (m &&& (m - 1)) ||| 2 ^ t := by
      rw [← ht]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
      cases m.testBit i <;> cases (m - 1).testBit i <;> rfl
    rw [ht]
    generalize m &&& (m - 1) = r at *
    subst hm
    refine ⟨fun x => ?_, fun σ hσ => ?_⟩
    · rw [Nat.and_or_distrib_left, Nat.and_two_pow, List.mem_append, List.mem_map]
      cases x.testBit t
      · exact .inl (by simpa using i1 x)
      · exact .inr ⟨_, i1 x, by simp⟩
    · rcases List.mem_append.1 hσ with hσ | hσ
      · have := and_eq_left_iff.1 (i2 σ hσ)
        exact and_eq_left_iff.2 fun v hv => by simp [Nat.testBit_or, this v hv]
      · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
        rw [← Nat.or_and_distrib_right, i2 τ hτ]

theorem liveFrom_spec {α : Type} {n u : ℕ} (hu : 0 < u) (T C σ : ℕ) (k : List (ℕ × ℕ) → α) (cnt v : ℕ)
    (acc : List (ℕ × ℕ)) : ∃ l, liveFrom n u T C σ k cnt v acc = k l ∧ l.length ≤ cnt + acc.length ∧
      ∀ p, p ∈ l ↔ p ∈ acc ∨
      (p.1 = σ ∧ fitsPurse T C p.2 = true ∧ ∃ i < cnt, u * p.2 = v + i * n) := by
  induction cnt generalizing v acc with
  | zero => exact ⟨acc, rfl, by simp, by simp⟩
  | succ cnt ih =>
    have e2 : Nat.mod v u = v % u := rfl
    have e3 : Nat.div v u = v / u := rfl
    simp only [liveFrom, fits_eq, forceNat_eq, test_eq, Nat.add_eq, e2, e3, Nat.beq_eq]
    have step : ∀ N, (∃ i < cnt + 1, u * N = v + i * n) ↔ u * N = v ∨ ∃ i < cnt, u * N = v + n + i * n := by
      intro N
      rw [Nat.exists_lt_succ_left]
      simp only [zero_mul, add_zero, add_mul, one_mul, add_assoc, add_comm n]
    have one : ∀ N, u * N = v ↔ v % u = 0 ∧ N = v / u := fun N =>
      ⟨by rintro rfl; simp [hu], by
        rintro ⟨h, rfl⟩; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)⟩
    simp only [step, one]
    split_ifs with h1 h2
    · obtain ⟨l, e, hl, h⟩ := ih (v + n) ((σ, v / u) :: acc)
      refine ⟨l, e, by simp at hl; omega, fun ⟨a, b⟩ => ?_⟩
      simp only [h, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ((⟨rfl, rfl⟩ | h) | h) <;> tauto
      · tauto
    · obtain ⟨l, e, hl, h⟩ := ih (v + n) acc
      refine ⟨l, e, by omega, fun ⟨a, b⟩ => ?_⟩
      simp only [h]
      constructor
      · tauto
      · rintro (h | ⟨h3, h4, ⟨-, rfl⟩ | h⟩) <;> tauto
    · obtain ⟨l, e, hl, h⟩ := ih (v + n) acc
      exact ⟨l, e, by omega, fun ⟨a, b⟩ => by simp only [h]; tauto⟩

theorem liveAll_spec {α : Type} {n u : ℕ} (hn : 0 < n) (hu : 0 < u) (T C neg : ℕ) (f : Form)
    (k : List (ℕ × ℕ) → α) (σs : List ℕ) (acc : List (ℕ × ℕ)) :
    ∃ l, liveAll n u T C neg f k σs acc = k l ∧
      l.length ≤ σs.length * (u * T / n + 1) + acc.length ∧ ∀ p, p ∈ l ↔ p ∈ acc ∨
      (p.1 ∈ σs ∧ fitsPurse T C p.2 = true ∧ (n : ℤ) ∣ f.eval p.1 + u * ((p.2 : ℤ) - neg)) := by
  induction σs generalizing acc with
  | nil => exact ⟨acc, rfl, by simp, by simp⟩
  | cons σ σs ih =>
    simp only [liveAll, forceNat_eq]
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    generalize hd : (((u * neg : ℕ) - f.eval σ) % (n : ℤ)).toNat = d
    have hd0 : (d : ℤ) = ((u * neg : ℕ) - f.eval σ) % (n : ℤ) :=
      hd ▸ Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
    have hdn : d < n := by have := hd0 ▸ Int.emod_lt_of_pos _ hn'; omega
    have h1 : (n : ℤ) ∣ ((u * neg : ℕ) - f.eval σ) - d := by rw [hd0]; exact Int.dvd_self_sub_emod
    obtain ⟨l₁, e₁, n₁, c₁⟩ := liveFrom_spec (n := n) hu T C σ (liveAll n u T C neg f k σs)
      ((u * T + n - d) / n) d acc
    obtain ⟨l₂, e₂, n₂, c₂⟩ := ih l₁
    refine ⟨l₂, e₁.trans e₂, ?_, fun ⟨a, N⟩ => ?_⟩
    · have : (u * T + n - d) / n ≤ u * T / n + 1 := by
        rw [← Nat.add_div_right _ hn]; exact Nat.div_le_div_right (by omega)
      rw [List.length_cons, add_mul, one_mul]; omega
    have key : fitsPurse T C N = true → ((∃ i < (u * T + n - d) / n, u * N = d + i * n) ↔
        (n : ℤ) ∣ f.eval σ + u * ((N : ℤ) - neg)) := fun hf => by
      have hN : N ≤ T := by
        simp only [fitsPurse, Bool.and_eq_true, Nat.ble_eq] at hf; exact hf.1
      have hN' := Nat.mul_le_mul_left u hN
      have e : f.eval σ + u * ((N : ℤ) - neg) =
          ((u * N : ℕ) - d : ℤ) - (((u * neg : ℕ) - f.eval σ) - d) := by push_cast; ring
      rw [e, dvd_sub_left h1]
      constructor
      · rintro ⟨i, -, hi⟩
        exact ⟨i, by rw [hi]; push_cast; ring⟩
      · rintro ⟨q, hq⟩
        have hq0 : 0 ≤ q := by
          by_contra hq0
          have : (n : ℤ) * q ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) hn'.le
          omega
        obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
        have hi : u * N = d + i * n := by
          have : ((d + i * n : ℕ) : ℤ) = d + n * i := by push_cast; ring
          omega
        refine ⟨i, ?_, hi⟩
        rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hn, add_mul]
        omega
    simp only [c₂, c₁, List.mem_cons]
    constructor
    · rintro ((h | ⟨rfl, h2, h3⟩) | h)
      · exact .inl h
      · exact .inr ⟨.inl rfl, h2, (key h2).1 h3⟩
      · exact .inr ⟨.inr h.1, h.2⟩
    · rintro (h | ⟨rfl | h, h2, h3⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨rfl, h2, (key h2).2 h3⟩)
      · exact .inr ⟨h, h2, h3⟩

/-- STATUS: One relation, for positive `n` and `u` and a range whose ends agree from `fix` on.  If the test
gives a list for the affine form `f`, its members are increasing,
lie in the range and make `f` a multiple of `n`; and if there are at most `cap` of them, there is no other
such number in the range. -/
theorem Form.solve_spec {R : Range} {n u cap : ℕ} {f : Form} {l : List ℕ} (hR : R.ok = true)
    (hn : 0 < n) (hu : 0 < u) (h : f.solve R n u cap = some l) :
    (∀ x ∈ l, R.lo ≤ x ∧ x ≤ R.hi ∧ (n : ℤ) ∣ f.eval x) ∧ l.Pairwise (· < ·) ∧
    (l.length ≤ cap → ∀ x, R.lo ≤ x → x ≤ R.hi → (n : ℤ) ∣ f.eval x → x ∈ l) := by
  simp only [Form.solve, Form.force_eq, forceNat_eq] at h
  split at h
  · cases h
  rename_i σs hσ
  obtain ⟨s1, s2⟩ := subsets_spec hσ
  obtain ⟨ls, neg, e, hg, hb, hv⟩ := layers_spec f.groups (fun _ h => h) _
  rw [e, test_eq] at h
  split at h
  swap
  · cases h
  obtain ⟨live, e₂, -, c⟩ := liveAll_spec hn hu _ _ neg f _ σs []
  rw [e₂] at h
  have P : ∀ x, (∃ p ∈ live, x &&& f.groups.special u = p.1 ∧ parts x ls = p.2) ↔
      (n : ℤ) ∣ f.eval x := fun x => by
    have e : f.eval x = f.eval (x &&& f.groups.special u) + u * ((parts x ls : ℤ) - neg) := by
      rw [Form.eval, hv x, Form.eval, add_assoc]
    rw [e]
    constructor
    · rintro ⟨p, hp, h1, h2⟩
      rw [h1, h2]; exact (((c p).1 hp).resolve_left (by simp)).2.2
    · exact fun hd => ⟨(_, _), (c _).2 (.inr ⟨s1 x,
        (payable_iff _ _).2 (sumOfParts_parts hg x), hd⟩), rfl, rfl⟩
  split at h
  · cases h
    exact ⟨by simp, by simp, fun _ x _ _ hd => by simpa using (P x).2 hd⟩
  rw [test_eq] at h
  split at h
  swap
  · cases h
  cases h
  have hdec := meets_decides (live := live) hg
    (and_eq_zero_iff.2 fun v h1 h2 => by simp [(hb v h2).1] at h1)
    fun p hp => s2 _ (((c p).1 hp).resolve_left (by simp)).1
  simp only [P] at hdec
  obtain ⟨h1, h2, h3⟩ := listFrom_spec hdec (lo := R.lo) (hi := R.hi) (fix := R.fix)
    (fun x a b => Range.Mem.shift ⟨hR, a, b⟩) (cap + 1) R.lo le_rfl
  exact ⟨h1, h2, fun hl => h3 (by omega)⟩

/-! ## Schedules -/

section Group
variable {A : Type*} [AddCommGroup A] {H : A} {n : ℕ} {R : Range} {x : ℕ}

theorem allForms_spec {α : Type} {S : Schedule} (fail : α)
    (k : List (Form × Bool) → ℕ → List (List Form) → α) (ss : List Step) (env len acc) :
    allForms R S.tables fail k ss env len acc = fail ∨
    ∃ env' len' acc', allForms R S.tables fail k ss env len acc = k env' len' acc' ∧
      ∀ {A : Type*} [AddCommGroup A] {H : A} {x : ℕ} {T : ℕ → ℕ → A} {pts : List A}, R.Mem x →
        S.TablesOk H T → Inv H x env len pts [x] →
        (∀ i, (reg env len i).2 = true → (reg env len i).1 ∈ acc.flatten) →
        Inv H x env' len' (run T x pts ss) [x] ∧
        ((∀ f ∈ acc'.flatten, f.eval x • H ≠ 0) ↔
          (∀ f ∈ acc.flatten, f.eval x • H ≠ 0) ∧ Safe T x pts ss) := by
  induction ss generalizing env len acc with
  | nil => exact .inr ⟨env, len, acc, rfl, fun _ _ h _ => ⟨h, by simp [Safe]⟩⟩
  | cons s ss ih =>
    simp only [allForms]
    split
    · exact .inl rfl
    rename_i f hf
    simp only [Form.force_eq, forceNat_eq]
    refine (ih _ _ _).imp_right ?_
    rintro ⟨env', len', acc', e, h⟩
    refine ⟨env', len', acc', e, fun {A} _ {H x T pts} hx hT hI hK => ?_⟩
    have hv := hI.step hx hT hf
    obtain ⟨h1, h2⟩ := h hx hT (hI.snoc (b := !s.mayVanish) hv id (by simp)) fun i => by
      rw [reg_cons, List.flatten_cons, List.mem_append]
      split
      · intro hb
        exact .inl (by simp_all [Step.relations])
      · exact fun hb => .inr (hK i hb)
    refine ⟨h1, ?_⟩
    rw [h2, Safe, List.flatten_cons, List.forall_mem_append, and_comm (a := ∀ f ∈ s.relations _ _ _, _),
      and_assoc]
    refine and_congr_right fun ha => and_congr_left fun _ => ?_
    simp only [Step.relations, List.forall_mem_append, List.forall_mem_map, List.mem_filter, Step.Ok,
      hI.lin, hv]
    refine and_congr ⟨fun h l hl => ?_, fun h l hl => h l hl.1⟩ (by cases s.mayVanish <;> simp)
    by_cases hk : l.known env len = true
    · unfold Lin.known at hk
      split at hk
      · simpa [Lin.form] using ha _ (hK _ hk)
      · cases hk
    · exact h l ⟨hl, by simpa using hk⟩

theorem solveAll_spec {u cap : ℕ} (hR : R.ok = true) (hn : 0 < n) (hu : 0 < u) (fs : List Form)
    (acc : List ℕ) :
    (∀ E, solveAll R n u cap fs acc = .exact E → ∀ x, R.lo ≤ x → x ≤ R.hi →
      (x ∈ E ↔ x ∈ acc ∨ ∃ f ∈ fs, (n : ℤ) ∣ f.eval x)) ∧
    ∀ E, solveAll R n u cap fs acc = .many E → cap < E.length ∧ E.Pairwise (· < ·) ∧
      ∀ x ∈ E, R.lo ≤ x ∧ x ≤ R.hi ∧ ∃ f ∈ fs, (n : ℤ) ∣ f.eval x := by
  induction fs generalizing acc with
  | nil => exact ⟨fun E e => (by cases e; simp), fun E e => by cases e⟩
  | cons f fs ih =>
    have next : ∀ l, f.solve R n u cap = some l → l.length ≤ cap →
        (∀ E, solveAll R n u cap fs (l ++ acc) = .exact E → ∀ x, R.lo ≤ x → x ≤ R.hi →
          (x ∈ E ↔ x ∈ acc ∨ ∃ g ∈ f :: fs, (n : ℤ) ∣ g.eval x)) ∧
        ∀ E, solveAll R n u cap fs (l ++ acc) = .many E → cap < E.length ∧ E.Pairwise (· < ·) ∧
          ∀ x ∈ E, R.lo ≤ x ∧ x ≤ R.hi ∧ ∃ g ∈ f :: fs, (n : ℤ) ∣ g.eval x := fun l hl hc => by
      obtain ⟨h1, -, h3⟩ := Form.solve_spec hR hn hu hl
      refine ⟨fun E e x a b => ?_, fun E e => ?_⟩
      · have : x ∈ l ↔ (n : ℤ) ∣ f.eval x := ⟨fun h => (h1 x h).2.2, h3 hc x a b⟩
        simp only [(ih _).1 E e x a b, List.mem_append, this, List.mem_cons, exists_eq_or_imp]
        tauto
      · obtain ⟨h4, h5, h6⟩ := (ih _).2 E e
        exact ⟨h4, h5, fun x hx => ⟨(h6 x hx).1, (h6 x hx).2.1,
          (h6 x hx).2.2.imp fun g hg => ⟨List.mem_cons_of_mem _ hg.1, hg.2⟩⟩⟩
    rw [solveAll]
    split
    · exact ⟨fun E e => (by cases e), fun E e => by cases e⟩
    · exact next [] ‹_› (by simp)
    · rename_i l _ hl
      simp only [test_eq, Nat.blt_eq]
      split
      · obtain ⟨h1, h2, -⟩ := Form.solve_spec hR hn hu hl
        refine ⟨fun E e => (by cases e), fun E e => ?_⟩
        cases e
        exact ⟨‹_›, h2, fun x hx => ⟨(h1 x hx).1, (h1 x hx).2.1, f, List.mem_cons_self, (h1 x hx).2.2⟩⟩
      · exact next l hl (by omega)

theorem solveAll_range {u cap : ℕ} (hR : R.ok = true) (hn : 0 < n) (hu : 0 < u) {fs : List Form}
    {acc E : List ℕ} (h : solveAll R n u cap fs acc = .exact E)
    (ha : ∀ x ∈ acc, R.lo ≤ x ∧ x ≤ R.hi) : ∀ x ∈ E, R.lo ≤ x ∧ x ≤ R.hi := by
  induction fs generalizing acc with
  | nil => cases h; exact ha
  | cons f fs ih =>
    rw [solveAll] at h
    split at h
    · cases h
    · exact ih h ha
    · rename_i l _ hl
      rw [test_eq] at h
      split at h
      · cases h
      · exact ih h (List.forall_mem_append.2 ⟨fun x hx =>
          ((Form.solve_spec hR hn hu hl).1 x hx).imp_right (·.1), ha⟩)

theorem Schedule.decide_spec {S : Schedule} {goal : Goal} {u cap : ℕ}
    (hv : S.decide n u R goal cap ≠ .value) :
    R.ok = true ∧ 0 < n ∧ 0 < u ∧ ∃ fs, S.decide n u R goal cap = solveAll R n u cap fs [] ∧
      ∀ {A : Type*} [AddCommGroup A] {H : A} {T : ℕ → ℕ → A} {x : ℕ}, addOrderOf H = n →
        S.TablesOk H T → R.lo ≤ x → x ≤ R.hi → S.result T x = goal.eval x • H ∧
          (¬ S.Safe T x ↔ ∃ f ∈ fs, (n : ℤ) ∣ f.eval x) := by
  simp only [Schedule.decide, forceNat_eq, cond_eq_ite, Bool.and_eq_true, Nat.blt_eq] at hv ⊢
  split at hv
  swap
  · exact absurd rfl hv
  rename_i hc
  rw [if_pos hc]
  refine ⟨hc.1.1, hc.1.2, hc.2, ?_⟩
  obtain ⟨env, len, acc, e, h⟩ := (allForms_spec (S := S) _ _ S.steps [] 0 []).resolve_left hv
  rw [e] at hv ⊢
  split at hv
  swap
  · exact absurd rfl hv
  rename_i hd
  refine ⟨acc.flatten, if_pos hd, fun {A} _ {H T x} hH hT hlo hhi => ?_⟩
  have hx : R.Mem x := ⟨hc.1.1, hlo, hhi⟩
  obtain ⟨h2, h3⟩ := h hx hT (pts := []) ⟨rfl, rfl, by simp [reg], by simp [reg]⟩ (by simp [reg])
  constructor
  · have := Form.allDvd_sound hd x
    rw [← hH, addOrderOf_dvd_iff_zsmul_eq_zero] at this
    simp only [Form.eval_addMul, Goal.eval_form hx] at this
    rw [Schedule.result, h2.val, ← sub_eq_zero, ← sub_smul, ← this]
    congr 1; ring
  · simp only [List.flatten_nil, List.not_mem_nil, false_imp_iff, implies_true, true_and] at h3
    rw [Schedule.Safe, ← h3, ← hH]
    simp only [addOrderOf_dvd_iff_zsmul_eq_zero]
    push Not; rfl

/-- STATUS: If the exact test answers `exact E`, then for every point `H` of order `n`, tables that hold
the named multiples of `H`, and every `x` of the interval, the schedule's result is `goal x` times `H`,
and some step is exceptional if and only if `x` is in `E`. -/
theorem Schedule.decide_exact {S : Schedule} {goal : Goal} {u cap : ℕ} {E : List ℕ}
    (h : S.decide n u R goal cap = .exact E) (hH : addOrderOf H = n) {T : ℕ → ℕ → A}
    (hT : S.TablesOk H T) (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) :
    S.result T x = goal.eval x • H ∧ (S.Safe T x ↔ x ∉ E) := by
  obtain ⟨h1, h2, h3, fs, e, h4⟩ := S.decide_spec (by rw [h]; simp)
  obtain ⟨h5, h6⟩ := h4 hH hT hlo hhi
  refine ⟨h5, ?_⟩
  rw [(solveAll_spec h1 h2 h3 fs []).1 E (e ▸ h) x hlo hhi, ← h6]
  simp

theorem Schedule.decide_exact_range {S : Schedule} {goal : Goal} {u cap : ℕ} {E : List ℕ}
    (h : S.decide n u R goal cap = .exact E) : ∀ x ∈ E, R.lo ≤ x ∧ x ≤ R.hi := by
  obtain ⟨h1, h2, h3, fs, e, -⟩ := S.decide_spec.{0} (by rw [h]; simp)
  exact solveAll_range h1 h2 h3 (e ▸ h) (by simp)

/-- STATUS: Unless the exact test answers `value`, the schedule's result is `goal x` times `H` for every `x`
of the interval. -/
theorem Schedule.decide_value {S : Schedule} {goal : Goal} {u cap : ℕ}
    (h : S.decide n u R goal cap ≠ .value) (hH : addOrderOf H = n) {T : ℕ → ℕ → A}
    (hT : S.TablesOk H T) (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) : S.result T x = goal.eval x • H := by
  obtain ⟨-, -, -, _, -, h4⟩ := S.decide_spec h
  exact (h4 hH hT hlo hhi).1

/-- STATUS: If the exact test answers `many E`, then `E` holds more than `cap` different numbers of the
interval, and for each of them some step is exceptional, for every point of order `n` and right tables. -/
theorem Schedule.decide_many {S : Schedule} {goal : Goal} {u cap : ℕ} {E : List ℕ}
    (h : S.decide n u R goal cap = .many E) : cap < E.length ∧ E.Pairwise (· < ·) ∧
    ∀ x ∈ E, R.lo ≤ x ∧ x ≤ R.hi ∧ ∀ {A : Type*} [AddCommGroup A] (H : A) (T : ℕ → ℕ → A),
      addOrderOf H = n → S.TablesOk H T → ¬ S.Safe T x := by
  obtain ⟨h1, h2, h3, fs, e, h4⟩ := S.decide_spec (by rw [h]; simp)
  obtain ⟨h5, h6, h7⟩ := (solveAll_spec h1 h2 h3 fs []).2 E (e ▸ h)
  exact ⟨h5, h6, fun x hx => ⟨(h7 x hx).1, (h7 x hx).2.1, fun H T hH hT =>
    (h4 hH hT (h7 x hx).1 (h7 x hx).2.1).2.2 (h7 x hx).2.2⟩⟩

end Group
end NistP.Sched
