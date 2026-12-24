import NistP.Inversion.InverseCurves
import NistP.Inversion.SizeCutDefs

/-!
# Cutting the long numbers does not change the inverse

Two reasons make a cut harmless: the number fits, or only its low bits can still influence a step.
-/
namespace NistP.Inversion

theorem cut_dvd (w : Nat) (a : Int) : (2 : Int) ^ w ∣ a - cut w a := by
  have := Int.dvd_self_sub_bmod (x := a) (m := 2 ^ w)
  simpa [cut] using this

theorem cut_eq {w : Nat} {a a' : Int} (h : (2 : Int) ^ w ∣ a - a') (ha : 2 * |a| < 2 ^ w) :
    cut w a' = a := by
  have hp : 0 < 2 ^ w := by positivity
  rw [cut, Int.bmod_eq_iff hp]
  push_cast
  have := le_abs_self a; have := neg_abs_le a
  exact ⟨by omega, by omega, h⟩

theorem cut_zero (w : Nat) : cut w 0 = 0 := Int.zero_bmod

/-- A cut keeps the low `R` bits if it is as wide, or if the true number fits. -/
theorem cut_cong {w R : Nat} {a a' : Int} (h : (2 : Int) ^ R ∣ a - a')
    (hw : R ≤ w ∨ 2 * |a| < 2 ^ w) : (2 : Int) ^ R ∣ a - cut w a' := by
  rcases le_or_gt R w with h1 | h1
  · have := h.add ((pow_dvd_pow 2 h1).trans (cut_dvd w a'))
    simpa using this
  · rw [cut_eq ((pow_dvd_pow 2 h1.le).trans h) (hw.resolve_left (by omega))]; simp

/-- STATUS: a row of the update that is cut to `w` bits reads only the low `w + N` bits of its operands. -/
theorem cut_row {w N : Nat} {f g f' g' : Int} (u v : Int) (hf : (2 : Int) ^ (w + N) ∣ f - f')
    (hg : (2 : Int) ^ (w + N) ∣ g - g') :
    cut w ((u * f + v * g) / 2 ^ N) = cut w ((u * f' + v * g') / 2 ^ N) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have e : u * f + v * g = u * f' + v * g' + 2 ^ N * (2 ^ w * (u * a + v * b)) := by
    linear_combination u * ha + v * hb
  rw [e, Int.add_mul_ediv_left _ _ (by positivity), cut, cut]
  exact_mod_cast Int.add_mul_bmod_self_left _ (2 ^ w) _

/-- STATUS: to hold `f` and `g` as a long and a short number, exchange the columns of a pass's matrix if the counter was
negative before the pass, and its rows if it is negative after it. -/
theorem mat_exchange (r : Rule) (s : State) (hf : s.f % 2 = 1) (n : Nat) :
    let A := (mat r s n).exchange (decide (s.y < 0)) (decide ((run r s n).y < 0))
    2 ^ n * (run r s n).long = A.u * s.long + A.v * s.short ∧
      2 ^ n * (run r s n).short = A.q * s.long + A.r * s.short := by
  obtain ⟨h1, h2⟩ := mat_spec r s hf n
  unfold State.long State.short Mat.exchange
  by_cases a : 0 ≤ s.y <;> by_cases b : 0 ≤ (run r s n).y <;>
    simp only [a, b, ← not_le, not_true, not_false_iff, decide_true, decide_false, if_true, if_false,
      Bool.false_eq_true] <;> constructor <;> linarith

/-! ## The input 0 -/

theorem cutBlocks_zero (r : Rule) (M w : Int) (N : Nat) (plan : Nat → Widths) (s : Long)
    (hg : s.g = 0) (hd : s.d = 0) (b : Nat) :
    (cutBlocks r M w N plan s b).g = 0 ∧ (cutBlocks r M w N plan s b).d = 0 := by
  induction b with
  | zero => exact ⟨hg, hd⟩
  | succ b ih =>
    rw [cutBlocks]
    generalize cutBlocks r M w N plan s b = t at ih
    have hm := mat_of_g_zero (r.drop (N * b)) (t.state.low N) (by simp [State.low, Long.state, ih.1]) N
    change mat _ ((t.raise (plan b).a).state.low N) N = _ at hm
    have h1 : (block (r.drop (N * b)) M w N (plan b).k (t.raise (plan b).a)).g = 0 := by
      simp only [block, runMat_eq, hm]; simp [Long.raise, ih.1]
    have h2 : (block (r.drop (N * b)) M w N (plan b).k (t.raise (plan b).a)).d = 0 := by
      simp only [block, runMat_eq, hm]; simp [Long.raise, ih.2, montDiv]
    unfold Long.cut
    split_ifs <;> simp [h1, h2, cut_zero]

/-- STATUS: whatever the plan cuts, the input 0 gives 0. -/
theorem cutInverse_zero (r : Rule) (M w : Int) (N : Nat) (plan : Nat → Widths) (e₀ : Int) (b : Nat) :
    cutInverse r M w N plan e₀ b 0 = 0 := by
  simp [cutInverse, (cutBlocks_zero r M w N plan ⟨0, M, 0, 0, e₀⟩ rfl rfl b).2]

/-! ## The cofactors of the run without cuts -/

/-- The cofactors after the matrices `T 0, .., T (i - 1)`. -/
def coSeq (M w : Int) (plan : Nat → Widths) (T : Nat → Mat) (e₀ : Int) : Nat → Int × Int
  | 0 => (0, e₀)
  | i + 1 =>
    let p := coSeq M w plan T e₀ i
    (montDiv M w (plan i).k (2 ^ (plan i).a * ((T i).u * p.1 + (T i).v * p.2)),
     montDiv M w (plan i).k (2 ^ (plan i).a * ((T i).q * p.1 + (T i).r * p.2)))

section
variable {M w x e₀ : Int} {N : Nat} {plan : Nat → Widths} {T : Nat → Mat}

theorem coSeq_tracks (hw : ∀ i, (2 : Int) ^ (plan i).k ∣ w * M + 1) {F G : Nat → Int} (hF : M ∣ F 0)
    (hG : G 0 = x) (h : ∀ i, 2 ^ N * F (i + 1) = (T i).u * F i + (T i).v * G i ∧
      2 ^ N * G (i + 1) = (T i).q * F i + (T i).r * G i) (i : Nat) :
    M ∣ (coSeq M w plan T e₀ i).1 * x * 2 ^ divided plan i - e₀ * 2 ^ (N * i + raised plan i) * F i ∧
    M ∣ (coSeq M w plan T e₀ i).2 * x * 2 ^ divided plan i - e₀ * 2 ^ (N * i + raised plan i) * G i := by
  induction i with
  | zero => simp [coSeq, divided, raised, hG, hF.mul_left]
  | succ i ih =>
    obtain ⟨a1, a2⟩ := h i
    simp only [coSeq, divided, raised, Nat.mul_succ, pow_add] at ih ⊢
    generalize coSeq M w plan T e₀ i = p at *
    constructor
    · have := ((montDiv_dvd (hw i) (2 ^ (plan i).a * ((T i).u * p.1 + (T i).v * p.2))).mul_left
        (x * 2 ^ divided plan i)).add (((ih.1.mul_left (T i).u).add (ih.2.mul_left (T i).v)).mul_left (2 ^ (plan i).a))
      convert this using 1
      linear_combination (-e₀ * 2 ^ (N * i) * 2 ^ raised plan i * 2 ^ (plan i).a) * a1
    · have := ((montDiv_dvd (hw i) (2 ^ (plan i).a * ((T i).q * p.1 + (T i).r * p.2))).mul_left
        (x * 2 ^ divided plan i)).add (((ih.1.mul_left (T i).q).add (ih.2.mul_left (T i).r)).mul_left (2 ^ (plan i).a))
      convert this using 1
      linear_combination (-e₀ * 2 ^ (N * i) * 2 ^ raised plan i * 2 ^ (plan i).a) * a2

theorem montDiv_le {M A : Nat} {w a : Int} {k : Nat} (hw : (2 : Int) ^ k ∣ w * M + 1) (ha : |a| ≤ A) :
    |montDiv M w k a| ≤ ((A + (2 ^ k - 1) * M) / 2 ^ k : Nat) := by
  have hp : (0 : Int) < 2 ^ k := by positivity
  have h0 := Int.emod_nonneg (a * w) hp.ne'
  have h1 := Int.emod_lt_of_pos (a * w) hp
  have e := montDiv_exact hw a
  have h2 : a * w % 2 ^ k * M ≤ (2 ^ k - 1) * M := by gcongr; omega
  have h3 : 0 ≤ a * w % 2 ^ k * M := by positivity
  have h4 : |montDiv M w k a| * 2 ^ k ≤ A + (2 ^ k - 1) * M := by
    have : |montDiv M w k a| * 2 ^ k = |2 ^ k * montDiv M w k a| := by
      rw [abs_mul, abs_of_pos hp, mul_comm]
    rw [abs_le] at ha
    rw [this, e, abs_le]
    constructor <;> omega
  rw [Int.natCast_ediv, Int.le_ediv_iff_mul_le (by positivity)]
  push_cast [Nat.cast_sub Nat.one_le_two_pow]
  exact h4

theorem abs_raise_le {a N B : Nat} {u v d e : Int} (h : |u| + |v| ≤ 2 ^ N) (hd : |d| ≤ B) (he : |e| ≤ B) :
    |2 ^ a * (u * d + v * e)| ≤ (2 ^ a * (2 ^ N * B) : Nat) := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : Int) < 2 ^ a)]
  push_cast
  exact mul_le_mul_of_nonneg_left (abs_row_le h hd he) (by positivity)

theorem coSeq_le {M e₀ : Nat} (hw : ∀ i, (2 : Int) ^ (plan i).k ∣ w * M + 1)
    (hT : ∀ i, (T i).RowsLe (2 ^ N)) (i : Nat) :
    |(coSeq M w plan T e₀ i).1| ≤ coBound M N e₀ plan i ∧ |(coSeq M w plan T e₀ i).2| ≤ coBound M N e₀ plan i := by
  induction i with
  | zero => simp [coSeq, coBound]
  | succ i ih =>
    exact ⟨montDiv_le (hw i) (abs_raise_le (hT i).1 ih.1 ih.2), montDiv_le (hw i) (abs_raise_le (hT i).2 ih.1 ih.2)⟩

/-- While nothing has been divided the cofactors are the second column of the product of the matrices. -/
theorem coSeq_exact {P : Nat → Mat} (h0 : P 0 = .one) (hP : ∀ i, P (i + 1) = (T i).mul (P i)) (i : Nat)
    (h : divided plan i = 0) :
    coSeq M w plan T e₀ i = ((P i).v * (e₀ * 2 ^ raised plan i), (P i).r * (e₀ * 2 ^ raised plan i)) := by
  induction i with
  | zero => simp [coSeq, h0, Mat.one, raised]
  | succ i ih =>
    simp only [divided, Nat.add_eq_zero_iff] at h
    simp only [coSeq, ih h.1, h.2, montDiv, hP, Mat.mul, raised, pow_zero, Int.emod_one,
      zero_mul, add_zero, Int.ediv_one, Prod.mk.injEq]
    constructor <;> ring

end

theorem two_abs_lt {a : Int} {k w : Nat} (h : a.natAbs < 2 ^ k) (hk : k < w) : 2 * |a| < 2 ^ w := by
  have h1 : |a| < 2 ^ k := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  have h2 : (2 : Int) ^ (k + 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hk
  rw [pow_succ] at h2; omega

/-- What a true table and an allowed plan say of the cut after pass `i + 1`. -/
theorem Sizes.fits {S : Sizes} {r : Rule} (hS : S.Holds r) {M e₀ spare : Nat} {plan : Nat → Widths}
    (ha : S.allows M e₀ spare plan = true) (h2 : 2 ≤ spare) {x : Int} (hM : (M : Int) % 2 = 1)
    (hb : (M : Int) ≤ 2 ^ S.bits) (h0 : 0 ≤ x) (hx : x ≤ M) (hc : Int.gcd M x = 1) {i : Nat} (hi : i < S.passes)
    {s : State} (hs : s = run r (start M x) (S.N * (i + 1))) {d e : Int}
    (b1 : |d| ≤ coBound M S.N e₀ plan (i + 1)) (b2 : |e| ≤ coBound M S.N e₀ plan (i + 1))
    (ex : divided plan (i + 1) = 0 →
      |d| = |(mat r (start M x) (S.N * (i + 1))).v| * (e₀ * 2 ^ raised plan (i + 1)) ∧
      |e| = |(mat r (start M x) (S.N * (i + 1))).r| * (e₀ * 2 ^ raised plan (i + 1))) :
    (S.N * (S.passes - (i + 1)) + spare ≤ (if 0 ≤ s.y then (plan i).long else (plan i).short) ∨
      2 * |s.f| < 2 ^ (if 0 ≤ s.y then (plan i).long else (plan i).short)) ∧
    (S.N * (S.passes - (i + 1)) + spare ≤ (if 0 ≤ s.y then (plan i).short else (plan i).long) ∨
      2 * |s.g| < 2 ^ (if 0 ≤ s.y then (plan i).short else (plan i).long)) ∧
    2 * |d| < 2 ^ (if 0 ≤ s.y then (plan i).colong else (plan i).coshort) ∧
    2 * |e| < 2 ^ (if 0 ≤ s.y then (plan i).coshort else (plan i).colong) := by
  obtain ⟨s1, s2, s3⟩ := (hS M x hM h0 hx hb).1 i hi
  obtain ⟨a0, a1, a2, a3, a4⟩ := of_decide_eq_true (List.all_eq_true.1 ha i (List.mem_range.2 hi))
  have unit := natAbs_f_of_g_zero r (start M x) hM (S.N * (i + 1))
  rw [show Int.gcd (start (M : Int) x).f (start (M : Int) x).g = 1 from hc] at unit
  rw [← hs] at s1 s2 s3 unit
  generalize mat r (start M x) (S.N * (i + 1)) = T at *
  have hl : S.N * (S.passes - (i + 1)) + spare ≤ (plan i).long ∨ 2 * |s.long| < 2 ^ (plan i).long := by
    refine a1.symm.imp_right fun h => s1.elim (fun h' => two_abs_lt h' h) fun h' => ?_
    refine two_abs_lt (k := 1) ?_ (by omega)
    unfold State.long
    split_ifs
    · rw [unit h']; decide
    · rw [h']; decide
  have hs : S.N * (S.passes - (i + 1)) + spare ≤ (plan i).short ∨ 2 * |s.short| < 2 ^ (plan i).short :=
    a2.symm.imp_right fun h => two_abs_lt s2 h
  have a3' : 2 * (coBound M S.N e₀ plan (i + 1) : Int) < 2 ^ (plan i).colong := by exact_mod_cast a3
  have hco : 2 * |if 0 ≤ s.y then e else d| < 2 ^ (plan i).coshort := by
    rcases a4 with a4 | ⟨a4, a5⟩
    · have : 2 * (coBound M S.N e₀ plan (i + 1) : Int) < 2 ^ (plan i).coshort := by exact_mod_cast a4
      split_ifs <;> omega
    · have a5' : 2 * ((e₀ : Int) * 2 ^ raised plan (i + 1)) * 2 ^ S.co.getD i 0 ≤ 2 ^ (plan i).coshort := by
        exact_mod_cast a5
      have s3' : |if 0 ≤ s.y then T.r else T.v| < 2 ^ S.co.getD i 0 := by
        rw [← Int.natCast_natAbs]; exact_mod_cast s3
      have : |if 0 ≤ s.y then e else d| = |if 0 ≤ s.y then T.r else T.v| * (e₀ * 2 ^ raised plan (i + 1)) := by
        split_ifs
        exacts [(ex a4).2, (ex a4).1]
      rw [this]
      rcases Nat.eq_zero_or_pos e₀ with h | h
      · simp [h]
      · have : (0 : Int) < e₀ * 2 ^ raised plan (i + 1) := by positivity
        nlinarith
  unfold State.long at hl
  unfold State.short at hs
  split_ifs at hl hs hco ⊢
  · exact ⟨hl, hs, by omega, hco⟩
  · exact ⟨hs, hl, hco, by omega⟩

/-- The matrix of pass `i + 1` of the true run. -/
def blockMat (r : Rule) (s : State) (N i : Nat) : Mat := mat (r.drop (N * i)) (run r s (N * i)) N

theorem blockMat_spec (r : Rule) (s : State) (hf : s.f % 2 = 1) (N i : Nat) :
    2 ^ N * (run r s (N * (i + 1))).f =
      (blockMat r s N i).u * (run r s (N * i)).f + (blockMat r s N i).v * (run r s (N * i)).g ∧
    2 ^ N * (run r s (N * (i + 1))).g =
      (blockMat r s N i).q * (run r s (N * i)).f + (blockMat r s N i).r * (run r s (N * i)).g := by
  rw [Nat.mul_succ, run_add]; exact mat_spec _ _ (run_odd r s hf _) N

theorem mat_succ_pass (r : Rule) (s : State) (N i : Nat) :
    mat r s (N * (i + 1)) = (blockMat r s N i).mul (mat r s (N * i)) := by
  rw [Nat.mul_succ, mat_add]; rfl

/-- The run with cuts has the counter, the bits that still matter and the cofactors of the true run. -/
theorem cutBlocks_true {S : Sizes} {r : Rule} (hS : S.Holds r) {M e₀ : Nat} {plan : Nat → Widths}
    (ha : S.allows M e₀ 2 plan = true) {w x : Int} (hM : (M : Int) % 2 = 1) (hb : (M : Int) ≤ 2 ^ S.bits)
    (hw : ∀ i, (2 : Int) ^ (plan i).k ∣ w * M + 1) (h0 : 0 ≤ x) (hx : x ≤ M) (hc : Int.gcd M x = 1)
    (i : Nat) (hi : i ≤ S.passes) :
    State.Cong (S.N * (S.passes - i) + 2) (run r (start M x) (S.N * i))
      (cutBlocks r M w S.N plan ⟨0, M, x, 0, e₀⟩ i).state ∧
    (cutBlocks r M w S.N plan ⟨0, M, x, 0, e₀⟩ i).d = (coSeq M w plan (blockMat r (start M x) S.N) e₀ i).1 ∧
    (cutBlocks r M w S.N plan ⟨0, M, x, 0, e₀⟩ i).e = (coSeq M w plan (blockMat r (start M x) S.N) e₀ i).2 := by
  induction i with
  | zero => simp [cutBlocks, coSeq, State.Cong, Long.state, start]
  | succ i ih =>
    obtain ⟨c, hd, he⟩ := ih (by omega)
    have ho := run_odd r (start M x) hM (S.N * i)
    rw [show S.N * (S.passes - i) + 2 = S.N + (S.N * (S.passes - (i + 1)) + 2) by
      rw [show S.passes - i = S.passes - (i + 1) + 1 by omega]; ring] at c
    have ho' : (cutBlocks r M w S.N plan ⟨0, M, x, 0, e₀⟩ i).f % 2 = 1 :=
      ((c.mono (j := 0 + 1) (by omega)).parity.1).symm.trans ho
    obtain ⟨c', hm⟩ := run_cong (r.drop (S.N * i)) S.N _ c ho
    obtain ⟨e1, e2⟩ := block_de (r.drop (S.N * i)) M w S.N (plan i).k
      ((cutBlocks r M w S.N plan ⟨0, M, x, 0, e₀⟩ i).raise (plan i).a) ho'
    change State.Cong _ _ (run _ ((cutBlocks r M w S.N plan ⟨0, M, x, 0, e₀⟩ i).raise (plan i).a).state _) at c'
    change _ = mat _ ((cutBlocks r M w S.N plan ⟨0, M, x, 0, e₀⟩ i).raise (plan i).a).state _ at hm
    rw [← block_state _ M w S.N (plan i).k
      ((cutBlocks r M w S.N plan ⟨0, M, x, 0, e₀⟩ i).raise (plan i).a) ho', ← run_add, ← Nat.mul_succ] at c'
    rw [← hm] at e1 e2
    replace e1 := e1.trans (c := (coSeq M w plan (blockMat r (start M x) S.N) e₀ (i + 1)).1) (by
      simp only [Long.raise, hd, he, coSeq, blockMat]; congr 1; ring)
    replace e2 := e2.trans (c := (coSeq M w plan (blockMat r (start M x) S.N) e₀ (i + 1)).2) (by
      simp only [Long.raise, hd, he, coSeq, blockMat]; congr 1; ring)
    obtain ⟨b1, b2⟩ := coSeq_le (N := S.N) (e₀ := e₀) (T := blockMat r (start M x) S.N) hw
      (fun _ => mat_rowsLe _ _ _) (i + 1)
    obtain ⟨f1, f2, f3, f4⟩ := S.fits hS ha le_rfl hM hb h0 hx hc (i := i) (by omega) rfl b1 b2 fun h => by
      rw [coSeq_exact (P := fun i => mat r (start M x) (S.N * i)) rfl (mat_succ_pass r _ S.N) _ h]
      simp [abs_mul]
    rw [cutBlocks]
    generalize block (r.drop (S.N * i)) M w S.N (plan i).k _ = t at *
    obtain ⟨cy, cf, cg⟩ := c'
    simp only [Long.state] at cy cf cg
    unfold Long.cut
    rw [← cy]
    split_ifs at f1 f2 f3 f4 ⊢ <;>
      exact ⟨⟨rfl, cut_cong cf f1, cut_cong cg f2⟩, cut_eq (by simp [e1]) f3, cut_eq (by simp [e2]) f4⟩

/-- STATUS: if a table of sizes holds for the rule and allows the plan, then for odd `M ≤ 2^bits` and
`0 ≤ x ≤ M` prime to `M` the inversion with cuts returns `y` in `[0, M)` with
`y x 2^K = e₀ 2^(N passes + A)` modulo `M`, where the plan divides by `K` bits in all and scales by `A` bits
(`w = -1/M` modulo each divisor). -/
theorem cutInverse_mul {S : Sizes} {r : Rule} (hS : S.Holds r) {M e₀ : Nat} {plan : Nat → Widths}
    (ha : S.allows M e₀ 2 plan = true) {w x : Int} (hM : (M : Int) % 2 = 1) (hb : (M : Int) ≤ 2 ^ S.bits)
    (hw : ∀ i, (2 : Int) ^ (plan i).k ∣ w * M + 1) (h0 : 0 ≤ x) (hx : x ≤ M) (hc : Int.gcd M x = 1) :
    0 ≤ cutInverse r M w S.N plan e₀ S.passes x ∧ cutInverse r M w S.N plan e₀ S.passes x < M ∧
    (M : Int) ∣ cutInverse r M w S.N plan e₀ S.passes x * x * 2 ^ divided plan S.passes -
      e₀ * 2 ^ (S.N * S.passes + raised plan S.passes) := by
  have hp : (0 : Int) < M := by omega
  refine ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp, ?_⟩
  obtain ⟨⟨-, c, -⟩, hd, -⟩ := cutBlocks_true hS ha hM hb hw h0 hx hc S.passes le_rfl
  have hu := (hS M x hM h0 hx hb).2 hc
  have ht := (coSeq_tracks (N := S.N) (e₀ := e₀) (x := x) hw (F := fun i => (run r (start M x) (S.N * i)).f)
    (G := fun i => (run r (start M x) (S.N * i)).g) (dvd_refl _) rfl (blockMat_spec r _ hM S.N) S.passes).1
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Long.state] at c
  unfold cutInverse
  simp only []
  rw [hd]
  generalize (cutBlocks r M w S.N plan ⟨0, M, x, 0, e₀⟩ S.passes).f = f' at *
  generalize (coSeq M w plan (blockMat r (start M x) S.N) e₀ S.passes).1 = d at *
  generalize (run r (start (M : Int) x) (S.N * S.passes)).f = f at *
  have h4 : (M : Int) ∣ (if f' % 4 = 3 then -d else d) % M - (if f' % 4 = 3 then -d else d) :=
    Int.dvd_emod_sub_self
  have h5 : (if f' % 4 = 3 then -d else d) = f * d := by
    obtain rfl | rfl : f = 1 ∨ f = -1 := by omega
    · rw [if_neg (by omega)]; ring
    · rw [if_pos (by omega)]; ring
  have h6 : f * f = 1 := by obtain rfl | rfl : f = 1 ∨ f = -1 := by omega
                            all_goals rfl
  convert (h4.mul_right (x * 2 ^ divided plan S.passes)).add (ht.mul_left f) using 1
  rw [h5]; linear_combination (e₀ * 2 ^ (S.N * S.passes + raised plan S.passes)) * h6

/-- STATUS: if a table of sizes holds for the rule and allows the plan, then for an odd prime `p ≤ 2^bits`, every `0 ≤ x < p`
and a start `e₀` with `e₀ 2^(N passes + A) = 2^K` modulo `p`, the inversion with cuts returns the canonical inverse of
`x`, and 0 for 0 (`w = -1/p` modulo each divisor). -/
theorem cutInverse_prime {S : Sizes} {r : Rule} (hS : S.Holds r) {p e₀ : Nat} [hp : Fact p.Prime]
    {plan : Nat → Widths} (ha : S.allows p e₀ 2 plan = true) {w x : Int} (ho : (p : Int) % 2 = 1)
    (hb : (p : Int) ≤ 2 ^ S.bits) (hw : ∀ i, (2 : Int) ^ (plan i).k ∣ w * p + 1)
    (he : (p : Int) ∣ e₀ * 2 ^ (S.N * S.passes + raised plan S.passes) - 2 ^ divided plan S.passes)
    (h0 : 0 ≤ x) (hx : x < p) :
    cutInverse r p w S.N plan e₀ S.passes x = ((x : ZMod p)⁻¹).val := by
  by_cases h : x = 0
  · subst h; rw [cutInverse_zero]; simp
  · obtain ⟨a, b, c⟩ := cutInverse_mul hS ha ho hb hw h0 hx.le (gcd_prime hp.out (not_dvd_of_lt h0 hx h))
    refine eq_inv_val a b (.inr (odd_dvd_of_dvd_pow_mul ho (divided plan S.passes) ?_))
    convert c.add he using 1; ring

/-- STATUS: if a table of sizes holds for the rule and allows the plan, with the divisor `2^(N+j)` and no scale in every pass
and the start of `inverse`, then for an odd prime `p ≤ 2^bits` the inversion with cuts and the full one return the same
number for every `0 ≤ x < p` (`w = -1/p` modulo `2^(N+j)`). -/
theorem cutInverse_eq_inverse {S : Sizes} {r : Rule} (hS : S.Holds r) {p j : Nat} [hp : Fact p.Prime]
    {plan : Nat → Widths} (hk : ∀ i, (plan i).k = S.N + j ∧ (plan i).a = 0)
    (ha : S.allows p (2 ^ (j * S.passes) % p) 2 plan = true) {w x : Int} (ho : (p : Int) % 2 = 1)
    (hb : (p : Int) ≤ 2 ^ S.bits) (hw : (2 : Int) ^ (S.N + j) ∣ w * p + 1) (h0 : 0 ≤ x) (hx : x < p) :
    cutInverse r p w S.N plan (2 ^ (j * S.passes) % p) S.passes x = inverse r p w S.N j S.passes x := by
  have hd : ∀ i, divided plan i = (S.N + j) * i ∧ raised plan i = 0 := fun i => by
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih => rw [divided, raised, ih.1, ih.2, (hk i).1, (hk i).2]; exact ⟨by ring, rfl⟩
  rw [inverse_prime r ho hw h0 hx fun hc => by have := (hS p x ho h0 hx.le hb).2 hc; omega]
  have := cutInverse_prime hS ha (w := w) ho hb (fun i => (hk i).1 ▸ hw) (by
    have h : (p : Int) ∣ 2 ^ (j * S.passes) % p - 2 ^ (j * S.passes) := Int.dvd_emod_sub_self
    rw [(hd _).1, (hd _).2]; push_cast
    convert h.mul_right (2 ^ (S.N * S.passes)) using 1; ring) h0 hx
  exact_mod_cast this

end NistP.Inversion
