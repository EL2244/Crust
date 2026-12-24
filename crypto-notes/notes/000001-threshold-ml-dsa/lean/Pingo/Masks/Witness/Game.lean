import Pingo.Masks.Witness.Piece
import Pingo.Bound.Witness.Figures
/-! # Pingo, Game 5: the premises can be met, and controls

A program that masks the 311 entries of a proof, with signs that depend on what it has seen, meets the premises at the
total `305/4^43` of the table of entries. A layout with two streams meets the premises on streams, and a
ledger can be kept. A piece that is read
twice is not fresh, a kept set that holds the owner hides nothing, and a mask can pass its length. -/
noncomputable section
namespace Pingo.Masks.Witness
open Common Finset Function Classical Proof
open scoped ENNReal

/-- Masks a list of entries. The sign of each shift follows the parity of the masked value before it. -/
def sends : List (ℕ × ℤ) → List ℤ → Masking Empty (fun _ => Unit) Entry (List ℤ)
  | [], seen => .ret seen
  | (m, D) :: l, seen => .ask (.inr ⟨m, if Even (seen.headD 0) then D else -D, false⟩) fun v => sends l (v :: seen)

theorem sends_keeps (h : (x : Empty) → Unit → PMF (Unit × Unit)) : ∀ (l : List (ℕ × ℤ)) (seen : List ℤ) (t : ℝ),
    (∀ e ∈ l, |e.2| ≤ 2 ^ (e.1 + 4)) → (((l.map fun e => (e.2 : ℚ) ^ 2 / 4 ^ e.1).sum : ℚ) : ℝ) / 4 ^ 43 ≤ t →
    Keeps id h (sends l seen) () l.length t
  | [], _, _, _, ht => by simpa [sends, Keeps] using ht
  | (m, D) :: l, seen, t, hl, ht => by
    refine ⟨?_, Nat.le_add_left .., fun v => sends_keeps h l _ _ (fun e he => hl e (.tail _ he)) ?_⟩
    · have := hl (m, D) (.head _)
      simp only [id]; split_ifs <;> simpa using this
    · have e : (((if Even (seen.headD 0) then D else -D : ℤ) : ℝ)) ^ 2 = D ^ 2 := by split_ifs <;> simp
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_div] at ht
      simp only [id, Entry.square, Bool.false_eq_true, if_false, e, pow_add]
      push_cast at ht ⊢
      rw [div_div] at ht
      linarith

/-- Sizes and shifts of the 311 entries of a proof, in their order. The first shift is at the end of its range. -/
def table : List (ℕ × ℤ) := (9, 2 ^ 13) :: .replicate 256 (9, 0) ++ [(31, 2 ^ 31), (0, 1), (0, 1)] ++ .replicate 14 (0, 0) ++
  [(15, 2 ^ 15), (19, 2 ^ 19), (57, 2 ^ 56), (63, 2 ^ 63)] ++ .replicate 14 (0, 1) ++ .replicate 3 (9, 2 ^ 9) ++
  (31, 2 ^ 31) :: .replicate 3 (16, 2 ^ 16) ++ .replicate 3 (15, 2 ^ 15) ++ .replicate 6 (11, 2 ^ 10) ++
  [(63, 2 ^ 64), (32, 2 ^ 32), (33, 2 ^ 33)]

/-- A program that masks 311 entries of the sizes of a proof meets the premises of Game 5 at the total `305/4^43`, and its
squares sum to more than `293/4^43`. -/
theorem proof_keeps : Keeps id Env.closed.answer (sends table []) () 311 (305 / 4 ^ 43) ∧
    293 < (table.map fun e => (e.2 : ℚ) ^ 2 / 4 ^ e.1).sum := by
  have h : (table.map fun e => (e.2 : ℚ) ^ 2 / 4 ^ e.1).sum = 293.75 := by decide +kernel
  refine ⟨(show table.length = 311 by decide +kernel) ▸ sends_keeps _ table [] _ (by decide +kernel) ?_, by rw [h]; norm_num⟩
  rw [h]; norm_num

/-- Pieces of the sizes `m 0, .., m (n - 1)` in turn, in each stream, and one more bit. -/
def turns (G : Type) (m : ℕ → ℕ) (n : ℕ) : Layout G (G × Fin n) (start m n + 1) where
  stream x := x.1
  pos x := start m x.2
  size x := m x.2
  inside x := (Masks.inTurn m _ _ x.2.2).trans (Nat.le_succ _)
  apart x y h e := (lt_or_gt_of_ne fun c : x.2 = y.2 => h (Prod.ext e c)).imp (Masks.inTurn m _ _) (Masks.inTurn m _ _)

/-- Two hidden sets, each with a stream of two pieces, of the sizes 9 and 31, which fill 316 of its 317 bits. -/
def pair : Layout Bool (Bool × Fin 2) (start (fun j => if j = 0 then 9 else 31) 2 + 1) := turns ..

/-- One entry with the shift `D` on two pieces. Then a bit outside the pieces and the first value decide which of the other two pieces is handed
out and which is kept for a second entry. -/
def twoCalls (D : ℤ) (st : Bool → Stream) : Reading Empty (fun _ => Unit) (Bool × Fin 2) Prop :=
  .ask (.inr ⟨(false, 0), some (true, 0), D⟩) fun (v : ℤ) =>
    .ask (.inl (.inr (xor (st true 316) (decide (Even v)), 1))) fun (u : ℤ) =>
      .ask (.inr ⟨(!xor (st true 316) (decide (Even v)), 1), none, 2 ^ 31⟩) fun (v' : ℤ) => .ret (v < u + v')

/-- The premises on streams can be met, with three kept pieces, one piece in the clear and the total `130/4^43`. -/
theorem streams_met (st : Bool → Stream) : pair.Once Env.closed.answer (twoCalls (2 ^ 13) st) () ∅ ∧
    Keeps pair.entry (pair.plain Env.closed).answer (twoCalls (2 ^ 13) st) () 3 (130 / 4 ^ 43) := by
  refine ⟨⟨by simp, by simp [pair, turns], fun v => ⟨by simp, fun u => ⟨by simp, by simp, fun _ => trivial⟩⟩⟩,
    ?_, ?_, fun v r _ => ⟨?_, ?_, fun v' => ?_⟩⟩
  · simp [pair, turns, Layout.entry]
  · simp [Layout.entry, Entry.pieces]
  · simp [pair, turns, Layout.entry]
  · simp [Layout.entry, Entry.pieces]
  · show (0 : ℝ) ≤ _
    simp only [pair, turns, Layout.entry, Entry.square]
    simp; norm_num

/-- The bit that the program reads lies inside the stream and outside the named pieces. -/
theorem last_bit (st : Bool → Stream) :
    316 < start (fun j => if j = 0 then 9 else 31) 2 + 1 ∧ pair.blank st true 316 = st true 316 :=
  ⟨by decide, if_neg (by decide)⟩

theorem among {ι : Type} [Fintype ι] (F : ι → Entry) (e : ι) : {F e} ≤ ∑ _i : Fin 1, ∑ e, ({F e} : Multiset Entry) := by
  rw [Fin.sum_univ_one]
  exact single_le_sum (f := fun e => ({F e} : Multiset Entry)) (fun _ _ => Multiset.zero_le _) (mem_univ e)

set_option maxRecDepth 4000 in
/-- The premises of the hop on a row can be met: single use, and a ledger of two blocks whose entries meet the table. -/
theorem ledger_met : ∀ ρ ∈ Coin.rows, ∀ st, pair.Once Env.closed.answer (twoCalls 511 st) () ∅ ∧
    Logs (pair.plain Env.closed).answer (Booked pair.entry 2 0 (IsBlock ρ) (IsPool ρ)) (twoCalls 511 st) () [] := by
  intro ρ hρ st
  have n : ∀ ρ ∈ Coin.rows, ∀ two : Bool, 1 ≤ if two then ρ.active else min ρ.active (ρ.T - ρ.f) := by decide
  have one (two : Bool) (e : Relation.Entry) : IsBlock ρ {Bound.proofEntry 0 Bound.Witness.spread two e} :=
    ⟨two, 1, fun _ => 0, fun _ => Bound.Witness.spread, fun _ => Bound.Witness.splitNeeded.1, n ρ hρ two,
      among (Bound.proofEntry 0 Bound.Witness.spread two) e⟩
  refine ⟨⟨by simp, by simp [pair, turns], fun v => ⟨by simp, fun u => ⟨by simp, by simp, fun _ => trivial⟩⟩⟩,
    fun v r _ v' => ⟨by simp [pair, turns, Layout.entry], [{Bound.proofEntry 0 Bound.Witness.spread false (.inl .u)},
      {Bound.proofEntry 0 Bound.Witness.spread true (.inl (.dir 0))}], [], ?_, le_rfl, le_rfl,
      List.forall_mem_cons.2 ⟨one .., List.forall_mem_singleton.2 (one ..)⟩, fun _ h => absurd h List.not_mem_nil⟩⟩
  simp [pair, turns, Layout.entry, Bound.proofEntry, Bound.Witness.spread_distance, Relation.Entry.size, Relation.Leaf.size]
  rfl

/-- The same piece is asked for twice, with the shifts 0 and 1. -/
def twice : Reading Empty (fun _ => Unit) (Unit × Fin 1) Prop :=
  .ask (.inr ⟨((), 0), none, 0⟩) fun (v : ℤ) => .ask (.inr ⟨((), 0), none, 1⟩) fun (v' : ℤ) => .ret (v' = v + 1)

/-- Control: a piece that is read twice shows the difference of the shifts, which fresh pieces do not. -/
theorem once_needed : (turns Unit (fun _ => 0) 1).real Env.closed (fun _ => twice) ≠
    (turns Unit (fun _ => 0) 1).fresh Env.closed Entry.real fun _ => twice := by
  intro h
  have e := congrArg (mean · fun b : Prop => ind (¬ b)) h
  simp only [Layout.real, Layout.fresh, Layout.plain, Env.law, masked, Env.closed, Env.fixed, twice, mean_bind, mean_map,
    mean_pure, lawWith_ask, lawWith_ret, host, mean_map', mean_pure', mean_const,
    show ∀ D, ((turns Unit (fun _ => 0) 1).entry ⟨((), 0), none, D⟩).real = shift D (piece 43) from fun _ => rfl, shift,
    show ∀ st D, (turns Unit (fun _ => 0) 1).answer st ⟨((), 0), none, D⟩ =
      D + ((turns Unit (fun _ => 0) 1).piece st ((), 0) + 0) from fun _ _ => rfl] at e
  rw [(mean_ind_eq_zero ..).2 fun st _ c => c (by ring)] at e
  have s (r : ℤ) (hr : |r| < 17 * 2 ^ 43) : piece 43 r ≠ 0 := by rw [piece_eq]; simpa using pr_pos hr
  have z := mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 e.symm 0)
  exact (mean_ind_eq_zero ..).1 (z.resolve_left (s 0 (by norm_num))) 1 (s 1 (by norm_num)) (by norm_num)

/-- Control: at 9 signers with 4 corrupt a half reaches 35, beyond `2^(0 + 4)`, so Game 5 needs the centre that the bits handed
out give, and the bound on lengths needs a wider range. -/
theorem half_far : ∃ b : Sets 9 4 → Bool, Coin.bitSum 0 b / 2 = 35 :=
  ⟨fun _ => true, by rw [Coin.bitSum, value_without, sum_const, card_without]; rfl⟩

/-- Control: at each size, if the kept set holds the owner, the parity follows from the bits that are handed out. -/
theorem owner_outside_needed (T f : ℕ) (i : Fin T) (U : Sets T f) (hi : i ∈ U.1) :
    (fun b => (fun l => update (b l) U false, fun l => decide (Coin.maskBit i (b l) = 1))) <$> unif (Unit → Sets T f → Bool) ≠
      (do pure ((fun b l => update (b l) U false) (← unif (Unit → Sets T f → Bool)), ← unif (Unit → Bool))) := by
  intro h
  have e := congrArg (mean · fun y => ind (y.2 () ≠ decide (Coin.maskBit i (y.1 ()) = 1))) h
  simp only [mean_map', mean_bind', mean_pure'] at e
  have z (b : Sets T f → Bool) : Coin.maskBit i (update b U false) = Coin.maskBit i b := by
    rw [Coin.maskBit, Coin.bitSum, value_without, Coin.maskBit, Coin.bitSum, value_without]
    refine congrArg (· % 2) (sum_congr rfl fun V hV => ?_)
    rw [update_of_ne fun c : V = U => (mem_filter.1 hV).2 (c ▸ hi)]
  rw [(mean_ind_eq_zero ..).2 fun b _ c => c (by rw [z])] at e
  have y := (mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 e.symm fun _ _ => false)).resolve_left
    (PMF.mem_support_uniformOfFintype _)
  exact (mean_ind_eq_zero ..).1 y (fun _ => !decide (Coin.maskBit i (update (fun _ => false) U false) = 1))
    (PMF.mem_support_uniformOfFintype _) (Bool.not_ne_self _)

/-- Control: at 5 signers with 2 corrupt, some streams give a mask that misses the length `m + 50`, so the test is needed. -/
theorem length_missed (m : ℕ) : ∃ st : Sets 5 2 → Stream, ¬ Relation.Fits (m + 50) (mask 0 (m + 43) st 0) := by
  refine ⟨fun _ _ => true, fun h => absurd h.2 (not_lt.2 ?_)⟩
  have : (0 : ℤ) < 2 ^ m := by positivity
  simp only [mask, value_without, read_ones, sum_const, card_without, show (5 - 1).choose 2 = 6 from rfl, nsmul_eq_mul,
    show m + 50 - 1 = m + 49 from rfl, pow_add]
  omega

end Pingo.Masks.Witness
