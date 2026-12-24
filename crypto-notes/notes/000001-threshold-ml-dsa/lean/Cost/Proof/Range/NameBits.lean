import Cost.Proof.Range.Queries
import RangeKeys.Statement.HashedPlain
/-! # Bits of names, as programs and as circuits -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Circuit Shape
variable {E : Library} {v : Val} {c c' c'' : Code} {x y m m' n n' p q w : ℕ} {Λ : Lent} {a g : ℕ} {t u u' : Shape}

/-! ## Numbers from their bits -/
def packs : ℕ → (ℕ → ℕ) → ℕ | 0, _ => 0 | n + 1, f => f 0 + packs n (fun i => f (i + 1)) * 2
theorem packs_lt : ∀ n {f : ℕ → ℕ}, (∀ i, f i < 2) → packs n f < 2 ^ n
  | 0, _, _ => Nat.one_pos | n + 1, f, h => by have := packs_lt n (f := fun i => f (i + 1)) fun _ => h _; have := h 0; rw [packs, pow_succ]; omega
theorem packs_bit : ∀ n {f : ℕ → ℕ}, (∀ i, f i < 2) → ∀ k < n, packs n f / 2 ^ k % 2 = f k
  | n + 1, f, h, 0, _ => by have := h 0; rw [packs]; omega
  | n + 1, f, h, k + 1, hk => by
    have := h 0
    rw [packs, pow_succ', ← Nat.div_div_eq_div_mul, show (f 0 + packs n (fun i => f (i + 1)) * 2) / 2 = packs n fun i => f (i + 1) by omega]
    exact packs_bit n (fun _ => h _) k (by omega)
theorem packs_sum : ∀ n (f : ℕ → ℕ), packs n f = ∑ i : Fin n, f i * 2 ^ i.val
  | 0, _ => rfl | n + 1, f => by rw [packs, packs_sum n, Fin.sum_univ_succ, sum_mul]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]
/-- The number of set bits among the lowest. -/
def ones (n x : ℕ) : ℕ := ∑ i : Fin n, x / 2 ^ i.val % 2
theorem ones_succ (n x : ℕ) : ones (n + 1) x = x % 2 + ones n (x / 2) := by
  simp only [ones, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
theorem ones_le (n x : ℕ) : ones n x ≤ n := (sum_le_card_nsmul _ _ 1 fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)).trans (by simp)
/-- The number has the bit 1 at the places of the set. -/
def Marks {N : ℕ} (S : Finset (Fin N)) (s : ℕ) : Prop := s < 2 ^ N ∧ ∀ i : Fin N, s / 2 ^ i.val % 2 = if i ∈ S then 1 else 0
def rank (N s i : ℕ) : ℕ := if s / 2 ^ i % 2 = 0 then ones N s + (i - ones N (s % 2 ^ i)) else ones N (s % 2 ^ i)
theorem sort_symm {N : ℕ} (f : Fin N → ℕ) (i : Fin N) : ((Tuple.sort f).symm i).val = #{j | f j * N + j.val < f i * N + i.val} := by
  obtain ⟨h₁, h₂⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort f = Tuple.sort f)
  have mono : StrictMono fun k => f (Tuple.sort f k) * N + (Tuple.sort f k).val := fun k l h => by
    rcases (h₁ h.le).eq_or_lt with e | e
    · have := h₂ k l h e; simp only [comp_apply] at e; beta_reduce; rw [e]; omega
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt e); have := (Tuple.sort f k).isLt; simp only [comp_apply, Nat.succ_mul] at *; omega
  obtain ⟨k, rfl⟩ := (Tuple.sort f).surjective i
  rw [Equiv.symm_apply_apply, ← Fin.card_Iio]
  exact card_bij (fun l _ => Tuple.sort f l) (fun l hl => mem_filter.2 ⟨mem_univ _, mono (mem_Iio.1 hl)⟩) (fun _ _ _ _ e => (Tuple.sort f).injective e)
    fun j hj => ⟨(Tuple.sort f).symm j, mem_Iio.2 (mono.lt_iff_lt.1 (by simpa using (mem_filter.1 hj).2)), by simp⟩
theorem ones_marks {N : ℕ} {S : Finset (Fin N)} {s : ℕ} (h : Marks S s) (k : ℕ) : ones N (s % 2 ^ k) = #{j ∈ S | j.val < k} := by
  have e (j : Fin N) : s % 2 ^ k / 2 ^ j.val % 2 = if j ∈ S ∧ j.val < k then 1 else 0 := by
    have := h.2 j
    rw [← Nat.toNat_testBit, Nat.testBit_mod_two_pow] at *
    by_cases u : j.val < k <;> simp [u, this]
  simp only [ones, e, sum_boole, Nat.cast_id]
  exact congrArg _ (by ext j; simp)
theorem leading_rank {G : Setting} {S : Finset (Party G)} {s : ℕ} (h : Marks S s) (i : Party G) : ((RangeKeys.Lists.leading S).symm i).val = rank G.N s i := by
  have all : ones G.N s = #S := by
    rw [← Nat.mod_eq_of_lt h.1, ones_marks h]; exact congrArg _ (filter_true_of_mem fun j _ => j.isLt)
  rw [RangeKeys.Lists.leading, sort_symm, rank, h.2 i, all, ones_marks h]
  by_cases u : i ∈ S
  · simp only [if_pos u, one_ne_zero, if_false]
    refine congrArg _ (Finset.ext fun j => ?_)
    have := i.isLt
    by_cases v : j ∈ S <;> simp [v]; omega
  · simp only [if_neg u, if_true]
    have split : #{j ∈ S | j.val < i.val} + #{j | j ∉ S ∧ j.val < i.val} = i.val := by
      rw [← card_union_of_disjoint (disjoint_left.2 fun j a b => (mem_filter.1 b).2.1 (mem_filter.1 a).1)]
      exact (congrArg _ (Finset.ext fun j => by simp only [mem_union, mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]; tauto)).trans (Fin.card_Iio i)
    rw [show i.val - #{j ∈ S | j.val < i.val} = #{j | j ∉ S ∧ j.val < i.val} by omega, ← card_union_of_disjoint (disjoint_left.2 fun j a b => (mem_filter.1 b).2.1 a)]
    refine congrArg _ (Finset.ext fun j => ?_)
    have := j.isLt
    by_cases v : j ∈ S <;> simp [v]; omega
theorem leading_first {G : Setting} (f : ℕ) : RangeKeys.Lists.leading (G := G) {i | i.val < f} = Equiv.refl _ :=
  (Tuple.eq_sort_iff.2 ⟨fun i j h => by
    have : i.val ≤ j.val := h
    by_cases u : j.val < f
    · simp [u, this.trans_lt u]
    · by_cases u' : i.val < f <;> simp [u, u'], fun _ _ h _ => h⟩).symm

/-! ## The code -/
abbrev bitC : Code := ap .low (ap .add (.comp .fst .fst) (ap .low .snd (.num 1))) (.num 1)
abbrev nextC : Code := .pair (.comp .snd .fst) (ap .shr .snd (.num 1))
abbrev horner (c c' : Code) (k : ℕ) : Code := ap .low (ap .add c (ap .shl c' (.num 1))) (.num k)
/-- On (a list of bits, a number): the sums modulo 2 of the lowest `n + 1` bits. -/
def mask : ℕ → Code | 0 => bitC | n + 1 => horner bitC (.comp (mask n) nextC) (n + 2)
abbrev badC : Code := .ite .fst (.num 0) (.num 1)
/-- On a list of options: a bit for each that is empty. -/
def bads : ℕ → Code | 0 => badC | n + 1 => horner badC (.comp (bads n) .snd) (n + 2)
def count : ℕ → Code | 0 => ap .low .id (.num 1) | n + 1 => ap .low (ap .add (ap .low .id (.num 1)) (.comp (count n) (ap .shr .id (.num 1)))) (.num 8)
/-- On (the number of a set, a place): the rank of the place. -/
def rankC (n : ℕ) : Code := ap .low (.comp (.ite (.comp (ap .low (ap .shr .fst .snd) (.num 1)) .fst) .snd (ap .add (.comp (count n) (.comp .fst .fst)) (ap .sub (.comp .snd .fst) .snd)))
  (.pair .id (.comp (count n) (ap .low .fst .snd)))) (.num 7)
theorem s8 {n : ℕ} (h : n < 254) : (n + 2).size ≤ 8 := Nat.size_le.2 (by omega)
theorem mask_size : ∀ n < 128, (mask n).size ≤ 60 * (n + 1)
  | 0, _ => by decide | n + 1, h => by have := mask_size n (by omega); have := s8 (n := n) (by omega); simp only [mask, Code.size, Nat.size_one]; omega
theorem bads_size : ∀ n < 128, (bads n).size ≤ 40 * (n + 1)
  | 0, _ => by decide | n + 1, h => by have := bads_size n (by omega); have := s8 (n := n) (by omega); simp only [bads, Code.size, Nat.size_one, Nat.size_zero]; omega
theorem count_size : ∀ n, (count n).size ≤ 40 * (n + 1)
  | 0 => by decide | n + 1 => by have := count_size n; simp only [count, Code.size, Nat.size_one, show Nat.size 8 = 4 by decide]; omega
theorem mask_simple : ∀ n, (mask n).simple | 0 => rfl | n + 1 => by simp only [mask, Code.simple, mask_simple n]; rfl
theorem bads_simple : ∀ n, (bads n).simple | 0 => rfl | n + 1 => by simp only [bads, Code.simple, bads_simple n]; rfl
theorem count_simple : ∀ n, (count n).simple | 0 => rfl | n + 1 => by simp only [count, Code.simple, count_simple n]; rfl
instance mask_plain {k} : ∀ n, Cost.Plain k (mask n) 0
  | 0 => Plain.mono (by unfold mask; infer_instance) (by decide) | n + 1 => have := mask_plain (k := k) n; Plain.mono (by unfold mask; infer_instance) (by decide)
instance bads_plain {k} : ∀ n, Cost.Plain k (bads n) 0
  | 0 => Plain.mono (by unfold bads; infer_instance) (by decide) | n + 1 => have := bads_plain (k := k) n; Plain.mono (by unfold bads; infer_instance) (by decide)
instance count_plain {k} : ∀ n, Cost.Plain k (count n) 0
  | 0 => Plain.mono (by unfold count; infer_instance) (by decide) | n + 1 => have := count_plain (k := k) n; Plain.mono (by unfold count; infer_instance) (by decide)
instance {k} : Cost.Plain k (rankC n) 0 := Plain.mono (by unfold rankC; infer_instance) (by decide)

/-! ## As programs -/
/-- The code gives the number `x`, of at most `p` bits. -/
abbrev Num (v : Val) (x p : ℕ) (c : Code) (m : ℕ) : Prop := Ev lib v x (fun n w => w = num n ∧ n.size ≤ p) c m
theorem Num.op (o : Op) {z k r : ℕ} (h : Num v x p c m) (h' : Num v y q c' m') (e : (o.run (num x) (num y)).1 = num z) (hz : z.size ≤ r)
    (hk : (o.run (num x) (num y)).2 ≤ x.size + y.size + k) : Num v z r (ap o c c') (m + m' + p + q + k + 2) :=
  (Ev.op o h h' (k := p + q + k) fun _ _ a b => by obtain ⟨rfl, a⟩ := a; obtain ⟨rfl, b⟩ := b; exact ⟨⟨e, hz⟩, by omega⟩).le (by omega)
theorem num_const (k : ℕ) (h : k.size ≤ p) : Num v k p (.num k) (p + 1) := ⟨_, _, rfl, ⟨rfl, h⟩, Nat.succ_le_succ h⟩
theorem Num.add (h : Num v x p c m) (h' : Num v y q c' m') : Num v (x + y) (max p q + 1) (ap .add c c') (m + m' + p + q + 3) := by
  obtain ⟨_, _, -, ⟨-, a⟩, -⟩ := h.out; obtain ⟨_, _, -, ⟨-, b⟩, -⟩ := h'.out
  have := Nat.size_le.1 (a.trans (le_max_left p q)); have := Nat.size_le.1 (b.trans (le_max_right p q))
  exact h.op .add h' (k := 1) rfl (Nat.size_le.2 (by rw [pow_succ]; omega)) le_rfl
theorem Num.sub (h : Num v x p c m) (h' : Num v y q c' m') : Num v (x - y) p (ap .sub c c') (m + m' + p + q + 3) := by
  obtain ⟨_, _, -, ⟨-, a⟩, -⟩ := h.out
  exact h.op .sub h' (k := 1) rfl ((Nat.size_le_size (Nat.sub_le ..)).trans a) le_rfl
theorem Num.shr (h : Num v x p c m) (h' : Num v y q c' m') : Num v (x / 2 ^ y) p (ap .shr c c') (m + m' + p + q + 3) := by
  obtain ⟨_, _, -, ⟨-, a⟩, -⟩ := h.out
  exact h.op .shr h' (k := 1) rfl ((Nat.size_le_size (Nat.div_le_self ..)).trans a) le_rfl
theorem Num.low (h : Num v x p c m) (h' : Num v y q c' m') : Num v (x % 2 ^ y) (min p y) (ap .low c c') (m + m' + p + q + 3) := by
  obtain ⟨_, _, -, ⟨-, a⟩, -⟩ := h.out
  exact h.op .low h' (k := 1) rfl (le_min ((Nat.size_le_size (Nat.mod_le ..)).trans a) (Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _)))) le_rfl
theorem Num.shl (h : Num v x p c m) (h' : Num v y q c' m') : Num v (x * 2 ^ y) (p + y) (ap .shl c c') (m + m' + p + q + y + 3) := by
  obtain ⟨_, _, -, ⟨-, a⟩, -⟩ := h.out
  exact (h.op .shl h' (k := 1 + y) rfl (Nat.size_le.2 (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (Nat.size_le.1 a) (Nat.two_pow_pos _))) (by
    change x.size + y.size + 1 + y ≤ _; omega)).le (by omega)
theorem Num.cast {z r : ℕ} (h : Num v x p c m) (e : x = z) (hp : p ≤ r) (hm : m ≤ m') : Num v z r c m' := e ▸ (h.as fun _ u => ⟨u.1, u.2.trans hp⟩).le hm
theorem Num.at {w : Val} {k : ℕ} (h : Num w x p c m) (e : run lib c' v = pure (w, k)) : Num v x p (.comp c c') (k + m + 1) :=
  (⟨_, _, e, rfl, le_rfl⟩ : Ev lib v () (fun _ u => u = w) c' k).comp fun _ u => u ▸ h
theorem num_at {k : ℕ} (c : Code) (h : x.size ≤ p) (e : run lib c v = pure (num x, k) := by rfl) : Num v x p c k := ⟨_, _, e, ⟨rfl, h⟩, le_rfl⟩
theorem num_horner (h : Num v x 1 c m) (h' : Num v y (n + 1) c' m') (hn : n < 128) : Num v (x + y * 2) (n + 2) (horner c c' (n + 2)) (m + m' + 3 * n + 40) := by
  obtain ⟨_, _, -, ⟨-, a⟩, -⟩ := h.out; obtain ⟨_, _, -, ⟨-, b⟩, -⟩ := h'.out
  have := Nat.size_le.1 a; have := Nat.size_le.1 b
  exact ((h.add (h'.shl (num_const (p := 1) 1 le_rfl))).low (num_const (p := 8) _ (s8 (by omega)))).cast (Nat.mod_eq_of_lt (by rw [pow_succ 2 (n + 1)]; omega)) (min_le_right ..) (by omega)
theorem mask_ev : ∀ n < 128, ∀ (l : List (ZMod 2)) d, n < l.length → d.size ≤ 128 →
    Num (pair (code l) (num d)) (packs (n + 1) fun i => ((l.getD i 0).val + d / 2 ^ i) % 2) (n + 1) (mask n) (800 * (n + 1))
  | n, hn, b :: l, d, hl, hd => by
    have hb : b.val.size ≤ 1 := Nat.size_le.2 (ZMod.val_lt b)
    have bit : Num (pair (code (b :: l)) (num d)) ((b.val + d) % 2) 1 bitC 170 :=
      (((num_at (.comp .fst .fst) hb).add ((num_at .snd hd).low (num_const (p := 1) 1 le_rfl))).low (num_const (p := 1) 1 le_rfl)).cast (by omega) (min_le_right ..) (by omega)
    cases n with
    | zero => exact bit.cast (by simp [packs]) le_rfl (by omega)
    | succ n =>
      have := Nat.size_le_size (Nat.div_le_self d (2 ^ 1))
      have next := (mask_ev n (by omega) l (d / 2 ^ 1) (by simpa using hl) (this.trans hd)).at (v := pair (code (b :: l)) (num d)) (c' := nextC) rfl
      exact (num_horner bit next (by omega)).cast (by
        simp only [packs, List.getD_cons_zero, List.getD_cons_succ, pow_zero, Nat.div_one, pow_succ', Nat.div_div_eq_div_mul, pow_one, mul_one]) le_rfl (by
          simp only [Op.run, Val.fst, Val.snd, Val.nat, Nat.size_one]; omega)
theorem bads_ev {α : Type} [Data α] : ∀ n < 128, ∀ l : List (Option α), n < l.length →
    Num (code l) (packs (n + 1) fun i => if l.getD i none = none then 1 else 0) (n + 1) (bads n) (500 * (n + 1))
  | n, hn, o :: l, hl => by
    have bit : Num (code (o :: l)) (if o = none then 1 else 0) 1 badC 5 := by
      cases o
      exacts [⟨num 1, _, run_else (m := 1) rfl rfl, ⟨rfl, Nat.size_one.le⟩, by decide⟩, ⟨num 0, _, run_then (x := code (some _)) (m := 1) rfl nofun rfl, ⟨rfl, Nat.zero_le _⟩, by decide⟩]
    cases n with
    | zero => exact bit.cast (by simp [packs]) le_rfl (by omega)
    | succ n => exact (num_horner bit ((bads_ev n (by omega) l (by simpa using hl)).at (c' := .snd) (k := 1) rfl) (by omega)).cast (by
        simp only [packs, List.getD_cons_zero, List.getD_cons_succ]) le_rfl (by omega)
theorem count_ev : ∀ n < 128, ∀ s, s.size ≤ 128 → Num (num s) (ones (n + 1) s) 8 (count n) (320 * (n + 1))
  | 0, _, s, h => ((num_at .id h).low (num_const (p := 1) 1 le_rfl)).cast (by simp [ones]) (by omega) (by omega)
  | n + 1, hn, s, h => by
    have := Nat.size_le_size (Nat.div_le_self s (2 ^ 1)); have := ones_le (n + 1) (s / 2)
    exact ((((num_at .id h).low (num_const (p := 1) 1 le_rfl)).add ((count_ev n (by omega) (s / 2 ^ 1) (by omega)).at (c' := ap .shr .id (.num 1)) rfl)).low
      (num_const (p := 4) 8 (by decide))).cast (by rw [ones_succ (n + 1), pow_one]; omega) (min_le_right ..) (by simp only [Op.run, Val.fst, Val.snd, Val.nat, Nat.size_one]; omega)
theorem rank_ev (hn : n < 128) {s i : ℕ} (hs : s.size ≤ 128) (hi : i.size ≤ 7) (hr : rank (n + 1) s i < 128) : Num (pair (num s) (num i)) (rank (n + 1) s i) 7 (rankC n) 83000 := by
  have l := Nat.size_le_size (Nat.mod_le s (2 ^ i))
  let p := ones (n + 1) (s % 2 ^ i); let v := pair (pair (num s) (num i)) (num p)
  have hp : p.size ≤ 8 := Nat.size_le.2 (by have := ones_le (n + 1) (s % 2 ^ i); omega)
  obtain ⟨_, k, e, ⟨rfl, -⟩, hk⟩ := ((count_ev n hn _ (l.trans hs)).at (v := pair (num s) (num i)) (c' := ap .low .fst .snd) rfl).out
  obtain ⟨_, j, e', ⟨rfl, -⟩, hj⟩ := ((((num_at (v := pair (num s) (num i)) .fst hs).shr (num_at .snd hi)).low (num_const (p := 1) 1 le_rfl)).at (v := v) (c' := .fst) rfl).out
  have pick : Num v (rank (n + 1) s i) 9 (.ite (.comp (ap .low (ap .shr .fst .snd) (.num 1)) .fst) .snd (ap .add (.comp (count n) (.comp .fst .fst)) (ap .sub (.comp .snd .fst) .snd))) 41500 := by
    rw [rank]
    split_ifs with u
    · obtain ⟨_, _, f, ⟨rfl, z⟩, hf⟩ := (((count_ev n hn s hs).at (v := v) (c' := .comp .fst .fst) rfl).add ((num_at (.comp .snd .fst) hi).sub (num_at .snd hp))).out
      exact ⟨_, _, run_else (by rw [pow_one, u] at e'; exact e') f, ⟨rfl, z⟩, by omega⟩
    · exact ⟨_, _, run_then e' (fun z => u (by rw [← pow_one 2]; exact num.inj z)) rfl, ⟨rfl, hp.trans (by decide)⟩, by omega⟩
  have got : run lib (.pair .id (.comp (count n) (ap .low .fst .snd))) (pair (num s) (num i)) = pure (v, 1 + k + 1) := by
    rw [run]; change Prog.bind (run lib (.comp (count n) _) _) _ = _; rw [e]; rfl
  exact ((pick.at got).low (num_const (p := 3) 7 (by decide))).cast (Nat.mod_eq_of_lt hr) (min_le_right ..) (by
    simp only [Op.run, Val.fst, Val.snd, Val.nat] at hk; omega)

/-! ## As circuits -/
/-- A layout whose units do not depend on what is read. -/
abbrev Flat (Λ : Lent) (a g : ℕ) (c : Code) (t u : Shape) (m n : ℕ) : Prop := Lays Λ a g c t u m (fun _ => n) fun _ => .all
theorem Flat.of {N K} (h : Lays Λ a g c t u m N K) (hm : m ≤ m') (hn : ∀ d, N d ≤ n) : Flat Λ a g c t u m' n := h.mono hm hn fun _ => Need.sub_all _
theorem Flat.le (h : Flat Λ a g c t u m n) (hm : m ≤ m') (hn : n ≤ n') : Flat Λ a g c t u m' n' := .of h hm fun _ => hn
theorem Flat.feed {N K} (h : Flat Λ a g c' t u m n) (h' : Lays Λ a g c u u' m' N K) : Lays Λ a g (.comp c c') t u' (m + m' + 1) (fun d => N d + n) fun _ => .all :=
  h.comp (N := fun _ => n) h' fun _ _ _ => ⟨le_rfl, trivial⟩
theorem Flat.two (h : Flat Λ a g c t u m n) (h' : Flat Λ a g c' t u' m' n') : Flat Λ a g (.pair c c') t (Shape.both u u') (m + m' + 1) (n + n') := .of (h.pair h') le_rfl fun _ => le_rfl
theorem flat_fst {x y : Shape} : Flat Λ a g .fst (.node x y) x 1 0 := .of lays_fst le_rfl fun _ => le_rfl
theorem flat_snd {x y : Shape} : Flat Λ a g .snd (.node x y) y 1 0 := .of lays_snd le_rfl fun _ => le_rfl
theorem flat_id : Flat Λ a g .id t t 1 0 := .of Nilas.lays_id le_rfl fun _ => le_rfl
theorem flat_num (k : ℕ) : Flat Λ a g (.num k) t (known (num k)) 1 0 := .of lays_num le_rfl fun _ => le_rfl
theorem cut_small {x : ℕ} (h : x < 2 ^ 12) : x / 2 ^ 64 = 0 := Nat.div_eq_of_lt (h.trans (by decide))
theorem Flat.lowK {k : ℕ} (h : Flat Λ a g c t (reg w) m n) (hw : 0 < k ∧ k ≤ w ∧ w ≤ 600) : Flat Λ a g (ap .low c (.num k)) t (reg k) (m + k.size + 4) n := by
  have := Nat.size_le.2 (show k < 2 ^ 10 by omega)
  exact .of ((h.two (flat_num k)).feed (lays_out lays_low (by rw [min_eq_right hw.2.1, bits_pos hw.1]))) (by rw [cut_small (by omega)]; omega) fun _ => by omega
theorem Flat.shrK {k : ℕ} (h : Flat Λ a g c t (reg w) m n) (hw : k < w ∧ w ≤ 600) : Flat Λ a g (ap .shr c (.num k)) t (reg (w - k)) (m + k.size + 4) n := by
  have := Nat.size_le.2 (show k < 2 ^ 10 by omega)
  exact .of ((h.two (flat_num k)).feed (lays_out lays_shr (bits_pos (by omega)))) (by rw [cut_small (by omega)]; omega) fun _ => by omega
theorem Flat.shlK {k : ℕ} (h : Flat Λ a g c t (reg w) m n) (hw : 0 < w ∧ w + k ≤ 600) : Flat Λ a g (ap .shl c (.num k)) t (reg (w + k)) (m + k.size + 4) n := by
  have := Nat.size_le.2 (show k < 2 ^ 10 by omega)
  exact .of ((h.two (flat_num k)).feed (lays_out lays_up (bits_pos (by omega)))) (by rw [cut_small (by omega)]; omega) fun _ => by omega
theorem Flat.add (h : Flat Λ a g c t (reg p) m n) (h' : Flat Λ a g c' t (reg q) m' n') (hw : p ≤ 600 ∧ q ≤ 600) :
    Flat Λ a g (ap .add c c') t (reg (max p q + 1)) (m + m' + 3) (n + n' + p + q) :=
  .of ((h.two h').feed (lays_sum (x := reg p) rfl)) (by change _ + ((p + q + (max p q + 1)) / 2 ^ 64 + 1) + 1 ≤ _; rw [cut_small (by omega)])
    fun _ => by change p + q + _ ≤ _; omega
/-- An operation that reads both registers whole. -/
theorem Flat.eager (o : Op) {k : ℕ} (h : Flat Λ a g c t (reg p) m n) (h' : Flat Λ a g c' t (reg q) m' n') (hw : 0 < p ∧ p ≤ 600 ∧ q ≤ 600)
    (e : wired a o (reg p) (reg q) = laid (bits p) (0 + (p + q + p) / 2 ^ 64) fun d => let n := d.cut (p + 1); if n ≤ 1 then (0, .none) else (k, .part 0 (.low (p + 1)) (.low (q + 1)))) :
    Flat Λ a g (ap o c c') t (reg p) (m + m' + 3) (n + n' + k) :=
  .of ((h.two h').feed (lays_out (lays_of (m := 1) (n := fun _ => k) (K := fun _ => .all) e (by rw [cut_small (by omega)]) fun d _ =>
    ⟨by dsimp only; split <;> simp, Need.sub_all _⟩) (bits_pos hw.1))) (by omega) fun _ => by omega
theorem Flat.next (h : Flat Λ a g c' t u m n) (h' : Flat Λ a g c u u' m' n') : Flat Λ a g (.comp c c') t u' (m + m' + 1) (n' + n) := h.feed h'
theorem flat_horner (h : Flat Λ a g c t (reg 1) m n) (h' : Flat Λ a g c' t (reg (w + 1)) m' n') (hw : w < 128) :
    Flat Λ a g (horner c c' (w + 2)) t (reg (w + 2)) (m + m' + 20) (n + n' + w + 3) := by
  have := s8 (n := w) (by omega)
  exact ((h.add (h'.shlK (k := 1) (by omega)) (by omega)).lowK (k := w + 2) (by omega)).le (by rw [Nat.size_one]; omega) (by omega)
theorem mask_lays : ∀ n < 128, ∀ k w, n < w → w ≤ 128 → Flat Λ a g (mask n) (.node (entries (n + 1 + k) (reg 1)) (reg w)) (reg (n + 1)) (48 * (n + 1)) (n * (n + 11) / 2 + 2)
  | n, hn, k, w, h, hw => by
    rw [show n + 1 + k = n + k + 1 by omega]
    have bit : Flat Λ a g bitC (.node (entries (n + k + 1) (reg 1)) (reg w)) (reg 1) 17 2 :=
      (((Flat.of (lays_free flat_fst flat_fst) le_rfl fun _ => le_rfl).add (flat_snd.lowK (k := 1) (by omega)) (by omega)).lowK (k := 1) (by omega)).le (by rw [Nat.size_one]) (by omega)
    cases n with
    | zero => exact bit.le (by omega) (by omega)
    | succ n =>
      have next := (Flat.two (Flat.of (lays_free (flat_fst (Λ := Λ) (a := a) (g := g) (x := entries (n + 1 + k + 1) (reg 1)) (y := reg w)) flat_snd) le_rfl fun _ => le_rfl)
        (flat_snd.shrK (k := 1) (by omega)))
      rw [show Shape.both (entries (n + 1 + k) (reg 1)) (reg (w - 1)) = .node (entries (n + 1 + k) (reg 1)) (reg (w - 1)) by rw [show n + 1 + k = n + k + 1 by omega]; rfl] at next
      exact (flat_horner bit (next.next (mask_lays n (by omega) k (w - 1) (by omega) (by omega))) (by omega)).le (by simp only [Nat.size_one]; omega) (by
        have : (n + 1) * (n + 1 + 11) = n * (n + 11) + 2 * (n + 6) := by ring
        omega)
abbrev slot : Shape := Shape.cell 0 (known (num 1)) (reg 20)
theorem bads_lays : ∀ n < 128, ∀ k, Flat Λ a g (bads n) (entries (n + 1 + k) slot) (reg (n + 1)) (35 * (n + 1)) (n * (n + 17) / 2 + 5)
  | n, hn, k => by
    rw [show n + 1 + k = n + k + 1 by omega]
    have bit : Flat Λ a g badC (entries (n + k + 1) slot) (reg 1) 10 5 :=
      .of (Lays.test (w := 0) (lays_fst (x := slot) (y := entries (n + k) slot)) (lays_num (k := 0)) (lays_num (k := 1))) (by decide) fun d => by
        have := Nilas.reads_reg' 1 d; change 0 + 0 + 0 + 0 + 1 + (reg 1).reads d ≤ _; omega
    cases n with
    | zero => exact bit.le (by omega) (by omega)
    | succ n => exact (flat_horner bit ((flat_snd (x := slot)).next (bads_lays n (by omega) k)) (by omega)).le (by omega) (by
        have : (n + 1) * (n + 1 + 17) = n * (n + 17) + 2 * (n + 9) := by ring
        omega)
theorem count_lays : ∀ n < 128, ∀ w, n < w → w ≤ 128 → Flat Λ a g (count n) (reg w) (reg (min (n + 1) 8)) (25 * (n + 1)) (9 * n)
  | 0, _, w, h, hw => (flat_id.lowK (k := 1) (by omega)).le (by rw [Nat.size_one]; omega) le_rfl
  | n + 1, hn, w, h, hw => by
    have one := ((flat_id (Λ := Λ) (a := a) (g := g)).lowK (k := 1) (w := w) (by omega)).add ((flat_id.shrK (k := 1) (by omega)).next (count_lays n (by omega) (w - 1) (by omega) (by omega))) (by omega)
    have s : Nat.size 8 = 4 := by decide
    by_cases u : n + 1 < 8
    · refine .of ((one.two (flat_num 8)).feed (lays_out lays_low (by rw [← bits_pos (by omega)]; congr 1; omega))) (by rw [cut_small (by omega), s, Nat.size_one]; omega) fun _ => by omega
    · rw [min_eq_right (by omega)]
      exact (one.lowK (k := 8) (by omega)).le (by rw [s, Nat.size_one]; omega) (by omega)
theorem join_regs (p q : ℕ) : (reg p).join (reg q) = reg (max p q) := by simp [Shape.join, Shape.orVal, Shape.orNum, Shape.width, Shape.left, Shape.right]
theorem rank_lays (hn : n < 128) : Flat Λ a g (rankC n) (.node (reg (n + 1)) (reg 7)) (reg 7) 6500 4500 := by
  let k := min (n + 1) 8; let t := Shape.node (reg (n + 1)) (reg 7)
  have p : Flat Λ a g (.comp (count n) (ap .low .fst .snd)) t (reg k) _ _ :=
    (Flat.eager .low (k := (n + 1) * 8) flat_fst flat_snd (by omega) rfl).next (count_lays n hn _ (by omega) (by omega))
  have bit : Flat Λ a g _ (.node t (reg k)) (reg 1) _ _ := flat_fst.next ((Flat.eager .shr (k := (n + 1) * 8) flat_fst flat_snd (by omega) rfl).lowK (k := 1) (by omega))
  have other : Flat Λ a g _ (.node t (reg k)) (reg (max k 7 + 1)) _ _ := ((flat_fst.next flat_fst).next (count_lays n hn (n + 1) (by omega) (by omega))).add
    (Flat.eager .sub (k := 7 + k) (flat_fst.next flat_snd) flat_snd (by omega) rfl) (by omega)
  have pick := Lays.test bit flat_snd other
  rw [join_regs] at pick
  have pick' : Flat Λ a g _ _ _ 3250 2300 := .of pick (by simp only [Shape.text, Val.size, Nat.size_zero, Nat.size_one]; omega) fun d => by
    have := Nilas.reads_reg' (max k (max k 7 + 1)) d; omega
  exact (Flat.lowK (k := 7) ((flat_id.two p).feed pick') (by omega)).le (by rw [show Nat.size 7 = 3 by decide]; omega) (by omega)
end Cost.Range.Lists
