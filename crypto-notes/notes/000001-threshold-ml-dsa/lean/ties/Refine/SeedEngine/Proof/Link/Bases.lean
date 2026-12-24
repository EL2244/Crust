import Refine.SeedEngine.Proof.Link.Factors
/-! # The bases of the numbers -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {y : Linked} {χ : ℕ → Expo}

theorem slice_words {l s : List U32} {a b : ℕ} (e : s = List.slice a b l) (hb : b ≤ l.length) :
    s.length = b - a ∧ ∀ k < b - a, s[k]! = l[a + k]! := by
  subst e
  refine ⟨by simp [List.slice]; omega, fun k hk => ?_⟩
  simp [List.slice, List.getElem!_eq_getElem?_getD, hk]

theorem ite_then {α β : Type} (c : Prop) [Decidable c] (a b : Result α) (k : α → Result β) :
    (if c then a >>= k else b >>= k) = (if c then a else b) >>= k := by split <;> rfl

theorem scaled_spec (st : link.State) (a : U32) (i t tie lo hi : Usize) (scaled : alloc.vec.Vec U32)
    (h1 : tie.val < st.weights.val.length) (h2 : t.val < (st.weights.val[tie.val]).val.length)
    (hr : ∀ z ∈ ((st.weights.val[tie.val]).val[t.val]).val, z.val < modValue i.val) (ha : a.val < modValue i.val) (hl : lo.val ≤ hi.val)
    (hh : hi.val ≤ ((st.weights.val[tie.val]).val[t.val]).val.length) (h0 : scaled.val = []) :
    link.State.bases_loop0_loop0 ⟨lo, hi⟩ st a i scaled t tie ⦃ st' r => st' = st ∧ r.val.length = hi.val - lo.val ∧
      ∀ k < hi.val - lo.val, (r.val[k]!).val = (((st.weights.val[tie.val]).val[t.val]).val[lo.val + k]!).val * a.val % modValue i.val ⦄ := by
  unfold link.State.bases_loop0_loop0
  refine index_loop _ (fun n (x : alloc.vec.Vec U32 × Tie) => lo.val ≤ n ∧ x.2 = tie ∧ x.1.val.length = n - lo.val ∧
    ∀ k < n - lo.val, (x.1.val[k]!).val = (((st.weights.val[tie.val]).val[t.val]).val[lo.val + k]!).val * a.val % modValue i.val) _ _ _ _ hl
    ⟨le_rfl, rfl, by simp [h0], by simp⟩ ?_ ?_
  · rintro l it it' ⟨o, w⟩ hl' e ⟨g0, gw, g1, g2⟩
    dsimp only at gw g1 g2
    subst gw
    simp only [link.State.bases_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    subst hv
    step as ⟨v1, hv1⟩
    subst hv1
    step as ⟨z, hz⟩
    rw [ite_then]
    refine spec_bind (mulMod_spec i z a (hz ▸ hr _ (List.getElem_mem _)) ha) fun m hm => ?_
    step as ⟨o', ho⟩
    refine ⟨_, rfl, by omega, rfl, by simp [ho, g1]; omega, fun k hk => ?_⟩
    dsimp only
    rw [ho]
    by_cases c : k < l.val - lo.val
    · rw [← g2 k c]; simp_lists
    · have : k = o.val.length := by omega
      subst this
      rw [show lo.val + o.val.length = l.val by omega, getElem!_pos _ l.val (by omega), ← hz, ← hm]; simp
  · rintro it it' ⟨o, w⟩ e ⟨-, -, g1, g2⟩
    simp only [link.State.bases_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, g1, g2⟩

/-- The product over the first t sums, on len lanes from lane lo on. -/
def Raised (P : Plan) (y : Linked) (χ : ℕ → Expo) (n lo len rows t : ℕ) (out : List (Array k.K 64#usize)) : Prop :=
  out.length = rows ∧ (0 < t → ∀ i < rows, ∀ a < 64, 64 * i + a < len →
    SeedEngine.cell out i a = ∏ j ∈ range t, (gen ^ (χ (9 * (numbersAt P n).modulus.val + j)).val) ^ factor P y n j (lo + (64 * i + a)))
/-- The tables for the modulus m. -/
abbrev TablesFor (χ : ℕ → Expo) (m : ℕ) (s : link.powers.Tables) : Prop :=
  Tabled s ((List.range (sumCount m)).map fun t => gen ^ (χ (9 * m + t)).val) (widthN m)
theorem raise_spec (W : Words64) (h : LinkOk P) (hs : Shaped P y) {n lo len rows : ℕ} (hn : n < P.numbers.val.length) {tables}
    (ht : TablesFor χ (numbersAt P n).modulus.val tables) (t : Usize) (h9 : t.val < sumCount (numbersAt P n).modulus.val) (e : Slice U32)
    (out : Slice (Array k.K 64#usize)) (ho : Raised P y χ n lo len rows t.val out.val) (hl : 64 * (rows - 1) ≤ len)
    (he : e.val.length = len ∧ ∀ k < len, (e.val[k]!).val = factor P y n t.val (lo + k)) :
    link.powers.Tables.apply tables t e out ⦃ r => Raised P y χ n lo len rows (t.val + 1) r.val ⦄ := by
  refine spec_mono (PowerTables.apply_spec W t e out ht (by simpa using h9) (fun z hz => ?_) (by rw [ho.1, he.1]; exact hl))
    fun r hr => ⟨hr.1.trans ho.1, fun _ i hi a ha hc => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have := factor_lt h hs hn t.val (lo + j)
    rw [← he.2 j (he.1 ▸ hj), getElem!_pos _ j hj] at this
    exact this.trans_le (sizes (numbersOk h hn).1).2.2.2.2.2.2.2.2
  · rw [hr.2 i (by rw [hr.1, ho.1]; exact hi) a ha, prod_range_succ, nats_getD, he.2 _ hc, getElem!_pos _ _ (by simpa using h9),
      List.getElem_map, List.getElem_range]
    congr 1
    split_ifs with c
    · rw [c, prod_range_zero]
    · exact ho.2 (by omega) i hi a ha hc

theorem bases_loop_spec (W : Words64) (h : LinkOk P) {st} {n : ℕ} (hk : KnownAt P st y n) (hn : n < P.numbers.val.length) {tables}
    (ht : TablesFor χ (numbersAt P n).modulus.val tables) (nine lo hi : Usize) (out : Slice (Array k.K 64#usize))
    (scaled : alloc.vec.Vec U32) (h9 : nine.val = sumCount (numbersAt P n).modulus.val) (hl : lo.val ≤ hi.val) (hh : hi.val ≤ (numbersAt P n).count.val)
    (hr : 64 * (out.val.length - 1) ≤ hi.val - lo.val) :
    link.State.bases_loop0 ⟨0#usize, nine⟩ st (numbersAt P n).factors (numbersAt P n).modulus tables out lo scaled hi
      ⦃ r => Raised P y χ n lo.val (hi.val - lo.val) out.val.length (sumCount (numbersAt P n).modulus.val) r.val ⦄ := by
  unfold link.State.bases_loop0
  refine index_loop _ (fun t (x : link.State × Factors × Slice (Array k.K 64#usize) × alloc.vec.Vec U32) => x.1 = st ∧
    x.2.1 = (numbersAt P n).factors ∧ Raised P y χ n lo.val (hi.val - lo.val) out.val.length t x.2.2.1.val) _ _ _ _ (by simp)
    ⟨rfl, rfl, rfl, by simp⟩ ?_ ?_
  · rintro t it it' ⟨s, f, o, sc⟩ ht9 e ⟨hs, hf, g⟩
    dsimp only at hs hf g
    subst hs
    rw [h9] at ht9
    simp only [link.State.bases_loop0.body, e, bind_tc_ok]
    cases f with
    | Given j =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := given_source h hk hn hf.symm ht9
      dsimp only
      step as ⟨v, hv⟩
      subst hv
      step as ⟨v1, hv1⟩
      subst hv1
      step as ⟨z, hz⟩
      have := slice_words hz (by omega)
      step with raise_spec W h hk.2.2.1 hn ht t ht9 z o g hr ⟨this.1, fun k hk => by rw [this.2 k hk, h5]⟩ as ⟨r, gr⟩
      exact ⟨_, rfl, rfl, hf, gr⟩
    | Direct j a =>
      obtain ⟨h1, h2, h3, h4, ha, h5⟩ := direct_source h hk hn hf.symm ht9
      dsimp only
      split
      · step as ⟨v, hv⟩
        subst hv
        step as ⟨v1, hv1⟩
        subst hv1
        step as ⟨z, hz⟩
        have := slice_words hz (by omega)
        step with raise_spec W h hk.2.2.1 hn ht t ht9 z o g hr ⟨this.1, fun k hk => by
          rw [this.2 k hk, h5]; exact (Nat.mod_eq_of_lt (under_get (modValue_pos _) h4 _)).symm.trans (congrArg (· % _) (Nat.mul_one _).symm)⟩ as ⟨r, gr⟩
        exact ⟨_, rfl, rfl, hf, gr⟩
      · simp only [alloc.vec.Vec.clear, bind_tc_ok]
        step with scaled_spec s a _ t j lo hi (alloc.vec.Vec.new U32) h1 h2 h4 ha hl (by omega) rfl as ⟨s1, z, e1, z1, z2⟩
        step with raise_spec W h hk.2.2.1 hn ht t ht9 z.deref o g hr ⟨by simpa using z1, fun k hk => by
          rw [deref_val, z2 k hk, h5]⟩ as ⟨r, gr⟩
        exact ⟨_, rfl, e1, hf, gr⟩
  · rintro it it' ⟨s, f, o, sc⟩ e ⟨-, -, g⟩
    simp only [link.State.bases_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h9 ▸ g⟩

theorem bases_spec (W : Words64) (h : LinkOk P) {st} {n : ℕ} (hk : KnownAt P st y n) (hn : n < P.numbers.val.length) {t}
    (ht : TablesFor χ (numbersAt P n).modulus.val t) (first : Usize) (out : Slice (Array k.K 64#usize))
    (h0 : 0 < out.val.length) (ho : first.val + out.val.length ≤ wordsN P n) :
    link.State.bases st (numbersAt P n) t first out ⦃ r => r.val.length = out.val.length ∧ ∀ i < out.val.length, ∀ a < 64,
      64 * (first.val + i) + a < (numbersAt P n).count.val → SeedEngine.cell r.val i a = gen ^ (etaBase P y χ n (64 * (first.val + i) + a)).val ⦄ := by
  unfold link.State.bases
  have hm := umax W
  have hc := (numbersOk h hn).2.1
  have hL := lanes_val
  have h9 := (sizes (numbersOk h hn).1).1
  unfold wordsN at ho
  step as ⟨lo, hlo⟩
  step as ⟨i, hi⟩
  step as ⟨i2, hi2⟩
  rw [hL] at hlo hi2
  have hlen : out.len.val = out.val.length := by simp
  have key : ∀ hi : Usize, hi.val = min (numbersAt P n).count.val (lo.val + 64 * out.val.length) →
      (do let m ← Array.index_usize program.MODULI (numbersAt P n).modulus
          link.State.bases_loop0 ⟨0#usize, m.sums⟩ st (numbersAt P n).factors (numbersAt P n).modulus t out lo (alloc.vec.Vec.new U32) hi)
      ⦃ r => r.val.length = out.val.length ∧ ∀ i < out.val.length, ∀ a < 64, 64 * (first.val + i) + a < (numbersAt P n).count.val →
        SeedEngine.cell r.val i a = gen ^ (etaBase P y χ n (64 * (first.val + i) + a)).val ⦄ := fun e he => by
    step with moduli_spec _ (numbersOk h hn).1 as ⟨m, _, _, m9, _, _⟩
    refine spec_mono (bases_loop_spec W h hk hn ht _ lo e out _ m9 (by omega) (by omega) (by omega)) fun r hr =>
      ⟨hr.1, fun i hi a ha hc => ?_⟩
    rw [hr.2 (by omega) i hi a ha (by omega), etaBase, pw_sum, show lo.val + (64 * i + a) = 64 * (first.val + i) + a by omega]
    exact prod_congr rfl fun j _ => (pw_mul' _ _).symm
  split
  · simp only [bind_tc_ok]
    exact key _ (by scalar_tac)
  · simp only [bind_assoc]
    step as ⟨i4, hi4⟩
    step as ⟨e, he⟩
    exact key _ (by scalar_tac)
/-- The tables of the modulus of vector n. -/
theorem table_at (h : LinkOk P) {g w} (hw : Expanded P y g χ w) {n : ℕ} (hn : n < P.numbers.val.length) :
    Proof.cell w.tables (numbersAt P n).modulus ⦃ t => TablesFor χ (numbersAt P n).modulus.val t ⦄ := by
  have l : (numbersAt P n).modulus.val < w.tables.val.length := hw.tables.1 ▸ number_moduli h hn
  step as ⟨t, ht⟩
  exact ht ▸ hw.tables.2 _ l
/-- The factors of added wire number j, whose modulus is m and whose side is i. -/
theorem fixed_at (h : LinkOk P) {d} (hd : DealerOk P d) {g w} (hw : Expanded P y g χ w) {j : ℕ} (hj : j < 2 * d.sums.val.length) {m i : Usize}
    (hm : m = (sumsAt d (j / 2)).modulus) (hi : i.val = j % 2) : Proof.cell w.fixed m ⦃ a => Array.index_usize a i ⦃ r =>
      Rows r.val (moreCount d j) fun i => gen ^ (moreEta χ d j i).val + 1 ⦄ ⦄ := by
  have l : m.val < w.fixed.val.length := hw.fixed.1 ▸ hm ▸ sums_moduli h hd (sumsAt_mem (by omega))
  obtain ⟨b, c, e, h1, h2⟩ := hw.fixed.2 _ l
  step as ⟨a, ha⟩
  refine spec_mono (Residue.at_spec a i (by show _ < 2; omega)) fun r hr => ?_
  rw [hr, ha, e, hi, moreCount, moreEta, ← hm]
  rcases Nat.mod_two_eq_zero_or_one j with z | z <;> simp only [z] <;> simpa

end Refine.SeedEngine.Batch.Proof.Link
