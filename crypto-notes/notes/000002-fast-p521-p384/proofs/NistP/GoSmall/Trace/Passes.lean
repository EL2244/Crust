import NistP.GoSmall.Trace.Ways
import NistP.GoSmall.Check.TracePasses
/-! # The sets of numbers, and the fast forms of the passes that follow secrets -/
namespace NistP.GoSmall.Trace

/-- STATUS: `Bits.put` changes the membership of one number. -/
theorem Bits.put_spec (s : Bits) (i b j) : (s.put i b).testBit j = if j = i then b else s.testBit j := by
  unfold Bits.put
  by_cases c : j = i
  · subst c; split <;> cases b <;> simp_all [Nat.one_shiftLeft]
  · split <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, c, Ne.symm c]
/-- STATUS: `Bits.more` adds a range. -/
theorem Bits.more_spec (s : Bits) (a n j) : (s.more a n).testBit j = (s.testBit j || decide (a ≤ j ∧ j < a + n)) := by
  simp only [Bits.more, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  congr 1; by_cases a ≤ j <;> simp [*]; omega

theorem bitsAt_spec (s a n j) : (bitsAt s a n).testBit j = (decide (j < n) && s.testBit (a + j)) := by
  show (s >>> a % 2 ^ n).testBit j = _; simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem putBits_eq {s d x} {g : ℕ → Bool} {n} (h : ∀ j, x.testBit j = (decide (j < n) && g j)) :
    putBits s d n x = ((List.range n).map fun i => (d + i, g i)).foldl (fun (s : Bits) x => s.put x.1 x.2) s := by
  have : ∀ n j, (((List.range n).map fun i => (d + i, g i)).foldl (fun (s : Bits) x => s.put x.1 x.2) s).testBit j = if d ≤ j ∧ j < d + n then g (j - d) else s.testBit j := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Bits.put_spec, ih]
      split <;> split <;> (try split) <;> first | rfl | omega | (subst_vars; simp)
  refine Nat.eq_of_testBit_eq fun j => ?_
  show (s ^^^ (bitsAt s d n ^^^ x) <<< d).testBit j = _
  simp only [this, Nat.testBit_xor, Nat.testBit_shiftLeft, bitsAt_spec, h]
  by_cases a : d ≤ j <;> by_cases b : j < d + n <;> simp [a, b, show d ≤ j → (j - d < n ↔ j < d + n) by omega]

theorem putRun_eq (s a n b) : putRun s a n b = ((List.range n).map fun i => (a + i, b)).foldl (fun (s : Bits) x => s.put x.1 x.2) s :=
  putBits_eq fun j => by cases b <;> simp [Nat.testBit_two_pow_sub_one]
theorem putAll_eq : ∀ l a n b s, putAll l a n b s = l.foldl (fun (s : Bits) x => s.put x.1 x.2) (putRun s a n b)
  | [], _, _, _, _ => rfl
  | (i, c) :: r, a, n, b, s => by
    simp only [putAll, forced_eq, forcedC, putAll_eq r, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, putRun_eq, List.foldl_cons]
    by_cases h : i = a + n ∧ (if c = true then b else !b) = true
    · rw [if_pos h]
      obtain rfl : c = b := by have := h.2; revert this; cases c <;> cases b <;> simp
      simp [List.range_succ, h.1]
    · rw [if_neg h]; rfl

theorem any_bits (s w) (a : ℕ × ℕ) : (consecutive w a).cells.any (Nat.testBit s) = !Nat.beq (bitsAt s a.1 w) 0 := by
  rw [Bool.eq_iff_iff]
  simp only [consecutive, List.any_map, List.any_eq_true, List.mem_range, Function.comp, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨j, hj, e⟩ z
    have := bitsAt_spec s a.1 w j
    simp [z, hj, e] at this
  · intro z
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero z
    simp only [bitsAt_spec, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact ⟨j, hj⟩

theorem fast_eq {L : Ways} {D} (W : L.Right D) : Secrets.step L.toLayout = Secrets.fast L := by
  funext T ⟨name, args, first, count⟩
  have kind : Call.kind ⟨name, args, first, count⟩ = kindOf name args := rfl
  have prim : kindOf name args = .prim → T.step L.toLayout ⟨name, args, first, count⟩ = T.prim L name args first count := fun k => by
    simp only [Secrets.step, kind, k, Secrets.prim, W.opened, forced_eq, forcedC, putAll_eq, putRun_eq]
    refine congrArg _ (funext fun a => congrArg _ (funext fun _ => ?_))
    split <;> rename_i h
    · exact congrArg (fun d => some (Secrets.mk d _)) (if_pos h).symm
    · exact congrArg (fun d => some (Secrets.mk d _)) (if_neg h).symm
  simp only [Secrets.fast, forced_eq, forcedC]
  split
  · rename_i op w z c x cx y cy hq
    obtain ⟨k, a1, -, a3⟩ := W.quick _ _ _ _ first hq
    rw [prim k, Bool.cond_eq_ite]
    split; swap; · rfl
    rename_i e
    simp only [Bool.and_eq_true, Nat.beq_eq] at e
    obtain ⟨rfl, q⟩ := e
    have t : Call.takes ⟨name, args, first, 0⟩ T.data = false := List.any_eq_false.2 fun x hx => by obtain ⟨_, rfl⟩ := a1 x hx; simp
    have u : ∀ r, putBits T.cells z w (bif r then 0 else Nat.pow 2 w - 1) = ((List.range w).map fun i => (z + i, !r)).foldl (fun (s : Bits) x => s.put x.1 x.2) T.cells :=
      fun r => putBits_eq fun j => by cases r <;> simp [Nat.testBit_two_pow_sub_one]
    simp only [Secrets.prim, forced_eq, forcedC, putAll_eq, putRun_eq, W.opened, a3, t, Call.quiet, q, u, Quick.act]
    split_ifs <;> simp only [Option.bind_eq_bind, Option.bind_some, List.map_cons, List.map_nil, List.any_cons, List.any_nil, any_bits] <;>
      simp [Secrets.mark, consecutive, Bits.more, Function.comp_def]
  · split <;> rename_i k
    · simp only [Secrets.step, kind, k, Secrets.mark, putBits_eq (bitsAt_spec _ _ _)]
    · simp only [Secrets.step, kind, k, Secrets.mark, putBits_eq (x := 0) (g := fun _ => false) (by simp)]
    · simp only [Secrets.step, kind, k]
    · exact prim k

theorem fastBlind_eq {L : Ways} {D} (W : L.Right D) : Secrets.blind L.toLayout = Secrets.fastBlind L := by
  funext T ⟨name, args, first, count⟩
  simp only [Secrets.blind, Secrets.fastBlind, fast_eq W, Bool.cond_eq_ite, guard]
  split <;> rename_i h
  exacts [(if_pos h).symm, (if_neg h).symm]

theorem keeps_of {L : Ways} {D} (W : L.Right D) {out} {l : List Call} (h : l.all (keepsFast L out) = true) : l.all (Call.keeps L.toLayout out) = true := by
  refine List.all_eq_true.2 fun ⟨name, args, first, count⟩ hc => ?_
  have h := List.all_eq_true.1 h _ hc
  have kind : Call.kind ⟨name, args, first, count⟩ = kindOf name args := rfl
  have run {d n} (e : bitsAt out d n = 0) : ((List.range n).all fun i => !out.testBit (d + i)) = true := List.all_eq_true.2 fun j hj => by
    have := bitsAt_spec out d n j; simp [e, List.mem_range.1 hj] at this; simp [this]
  simp only [keepsFast, Call.keeps, kind] at h ⊢
  split at h
  · rename_i q hq
    obtain ⟨k, -, -, a⟩ := W.quick _ _ _ _ first hq
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    simpa [k, a, Quick.act, consecutive] using run h
  · split at h <;> rename_i k <;> simp only [k]
    · exact run (Nat.eq_of_beq_eq_true h)
    · rwa [W.opened] at h

theorem right384 (V) : (forms384 V).ways.Right ⟨fun _ l => l, fun _ _ => True⟩ := ways_right ⟨V, .inl rfl⟩ fun _ _ _ => trivial
theorem right521 (V) : (forms521 V).ways.Right ⟨fun _ l => l, fun _ _ => True⟩ := ways_right ⟨V, .inr rfl⟩ fun _ _ _ => trivial

end NistP.GoSmall.Trace
