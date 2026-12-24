import Selection.Proof.Mqom.Meaning
/-! A search over all keys wins PGOW with few guesses, and distinguishes. -/
namespace Selection.Mqom
open Faest Faest.Enum Ratio Uniform
open Faest.Prog hiding pure bind
variable {P : Params}

/-- An element of a list without repeats that is not among the first `Q` has `Q` others before it. -/
theorem others_before {α : Type} {l : List α} {a : α} {Q : Nat} (ha : a ∈ l) (h : a ∉ l.take Q) :
    (l.take Q).length = Q := by
  rw [List.length_take]
  refine Nat.min_eq_left (Nat.le_of_not_lt fun hl => h ?_)
  rwa [List.take_of_length_le (Nat.le_of_lt hl)]

def headsIn (blocks : List K) (eqs : Equations P) (y : Vector (L P) P.m) : List K :=
  blocks.filter fun u => blocks.any fun u' => values eqs #v[u, u'] == y

theorem pair_eta (w : Vector K 2) : #v[w[0], w[1]] = w := by
  ext i hi : 1
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

/-- If the first `Q` heads miss the key, then `Q` other points have the same value. -/
theorem missed_le {blocks : List K} (hn : blocks.Nodup) (hb : ∀ u, u ∈ blocks) (s : System P) (w : Vector K 2) (Q : Nat) :
    Q * ind (w[0] ∉ (headsIn blocks (read P (s.streams P)) (values (read P (s.streams P)) w)).take Q) ≤
      lsum elems fun x' : Point P => ind (x' ≠ unpack w ∧ s.eval x' = s.eval (unpack w)) := by
  generalize hl : headsIn blocks (read P (s.streams P)) (values (read P (s.streams P)) w) = l
  have mem (u) : u ∈ l ↔ ∃ u', s.eval (unpack #v[u, u']) = s.eval (unpack w) := by
    simp only [← hl, headsIn, List.mem_filter, hb, true_and, List.any_eq_true, beq_iff_eq, packedValues P s]
    exact exists_congr fun u' => ⟨packInjective P _ _, congrArg _⟩
  by_cases h : w[0] ∈ l.take Q
  · rw [ind_false (fun n => n h), Rat.mul_zero]; exact lsum_nonneg fun _ _ => ind_nonneg _
  have hQ := others_before ((mem _).2 ⟨w[1], by rw [pair_eta]⟩) h
  have hN : (l.take Q).Nodup := (hl ▸ hn.filter _ : l.Nodup).sublist (List.take_sublist ..)
  rw [ind_true h, ← hQ, ← lsum_const]
  refine Rat.le_trans (lsum_mono (g := fun u => lsum elems fun x' : Point P =>
    ind (u = x'.head) * ind (x' ≠ unpack w ∧ s.eval x' = s.eval (unpack w))) fun u hu => ?_) ?_
  · obtain ⟨u', e⟩ := (mem u).1 (List.mem_of_mem_take hu)
    refine Rat.le_trans ?_ (le_lsum_of_mem (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))
      (complete (unpack (P := P) #v[u, u'])))
    have ne : unpack (P := P) #v[u, u'] ≠ unpack w := fun n => by
      have := congrArg Point.head n
      rw [head_unpack, head_unpack] at this
      exact h (this ▸ hu)
    rw [← ind_and, ind_true ⟨(head_unpack #v[u, u']).symm, ne, e⟩]
    exact Rat.le_refl
  · rw [lsum_comm]
    refine lsum_mono fun x' _ => ?_
    rw [lsum_mul_right, lsum_ind_eq_of_nodup hN, ← ind_and]
    exact ind_mono And.right

/-- On average at most one other point has the value of `x`. -/
theorem others_le (x : Point P) :
    avg (fun s : System P => lsum elems fun x' : Point P => ind (x' ≠ x ∧ s.eval x' = s.eval x)) ≤ 1 := by
  rw [avg_lsum]
  have : Nonempty (Point P) := ⟨x⟩
  have hc : (0 : Rat) < card (Point P) := card_pos'
  refine Rat.le_trans (lsum_le_length_mul (c := 1 / card (Point P)) fun x' _ => ?_) (le_of_eq' ?_)
  · by_cases h : x' = x
    · rw [avg_congr fun s => ind_false fun n => n.1 h, avg_zero]
      rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 hc)
    · rw [← (reg_difference h).ind_eq 0]
      exact avg_mono fun s => ind_mono fun n => (add_eq_zero _ _).2 n.2
  · show (card (Point P) : Rat) * _ = _
    grind

def allBlocks : List K := (List.range (2 ^ 128)).map fun u => ⟨.ofNat _ u⟩

theorem allBlocks_eq : allBlocks = (blocks 128).map GF.mk := by simp only [allBlocks, List.map_map]; rfl
theorem nodup_allBlocks : allBlocks.Nodup :=
  allBlocks_eq ▸ nodup_map_of_inj (nodup_blocks 128) fun _ _ h => by cases h; rfl
theorem mem_allBlocks (u : K) : u ∈ allBlocks := allBlocks_eq ▸ List.mem_map.2 ⟨u.val, mem_blocks _, rfl⟩

theorem solutionHeads_eq (pk : PK P) :
    solutionHeads pk = (equations pk.seed).bind fun eqs => .pure (headsIn allBlocks eqs pk.y) := rfl

attribute [local irreducible] allBlocks solutionHeads

theorem one_sub_delta : 1 - 1 / 2 ^ 104 ≤ 1 - delta P := by have := delta_le (P := P); grind

open Classical in
theorem searchWins : SearchWins := by
  refine fun P H Q hQ => ⟨?_, fun pk => solutionHeads_eq pk ▸ (calls_equations _).last⟩
  let miss (w : Vector K 2) (s : Streams 128 P.m P.ne) := w[0] ∉ (headsIn allBlocks (read P s) (values (read P s) w)).take Q
  have step := streams_step uniformStreams streamsUniform H fun w _ s => .pure (decide (miss w s))
  have lose : 1 - advPgow H (guessFirst Q solutionHeads) = icm fun E => avg fun w => avg fun seed =>
      (withFns ((cipherIn H).fns E) (.pure (decide (miss w (E.streams (keys H seed) P.ne))))).prob := by
    have e : ∀ a b : Cipher 128 128 → Rat, (∀ E, a E + b E = 1) → 1 - icm a = icm b := fun a b h => by
      have := expect_add (idealCipher 128 128) a b
      rw [funext h, expect_const] at this
      simp only [icm]; grind
    refine e _ _ fun E => ?_
    rw [pgow_guessFirst, ← avg_add]
    refine (avg_congr fun w => ?_).trans (avg_const 1)
    rw [← avg_add]
    refine (avg_congr fun seed => ?_).trans (avg_const 1)
    rw [solutionHeads_eq, ← bind_eq, ex_bind, ex_det (det_equations _), ev_publicKey, ev_equations]
    show ind (_ ∈ _) + (if decide _ then (1 : Rat) else 0) = 1
    by_cases h : miss w (E.streams (keys H seed) P.ne)
    · rw [ind_false h, ite_eq_left (decide_eq_true h)]; exact Rat.zero_add 1
    · rw [ind_true (Classical.not_not.1 h), ite_eq_right (by simpa using h)]; exact Rat.add_zero 1
  rw [lose]
  refine Rat.le_trans step (avg_le fun w => ?_)
  have hQ' : (0 : Rat) < Q := by exact_mod_cast hQ
  have h1 : avg (fun s : System P => ind (miss w (s.streams P))) ≤ 1 / Q := by
    have := Rat.le_trans (avg_mono fun s => missed_le nodup_allBlocks mem_allBlocks s w Q) (others_le (P := P) (unpack w))
    rw [avg_mul_left] at this
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (Rat.inv_pos.2 hQ'))
    rwa [Rat.mul_comm (Q : Rat), Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hQ'), Rat.mul_one, ← Rat.div_def] at this
  rw [isUnif_system]
  refine Rat.le_trans (avg_mono fun s => avg_le fun seed => ?_) h1
  split
  · exact ind_nonneg _
  · exact le_of_eq' ((ind_bool _).trans (ind_congr decide_eq_true_iff))

theorem sel_mean (H : Hashes P) : 1 - 1 / 2 ^ 1000 ≤ icm fun E => selProb ((cipherIn H).fns E) := by
  have e (f : Fns P) : selProb f = 1 + -1 * avg fun R => (scheme P).probOthers f (do pure (← (scheme P).sel R).isNone) := by
    rw [← avg_mul_left]
    refine Eq.trans ?_ ((avg_add (fun _ => 1) _).trans (congrArg (· + _) (avg_const 1)))
    show ex f _ _ = _
    rw [ex_bind, ex_vec (ex_bits _)]
    refine avg_congr fun R => ?_
    rw [Scheme.fails_eq, ex_bind, ex_det ((scheme P).sel_det _), ex_pure]
    cases ev f ((scheme P).sel R)
    · rw [ind_true rfl]; show (0 : Rat) = _; grind
    · rw [ind_false nofun]; show (1 : Rat) = _; grind
  rw [funext fun E => e _, icm, expect_add, expect_const, expect_mul_left, expect_avg_comm]
  have := avg_le (c := 1 / 2 ^ 1000) fun R : (scheme P).Row => by
    have := (signs P H).1 fun _ => R
    rw [bind_eq, expect_bind] at this
    exact this
  simp only [pure_eq, expect_pure] at this ⊢
  grind

theorem search_distinguishes (H : Hashes P) (e : Fin P.tau) :
    1 / 2 - 1 / 2 ^ 103 - keysAgree H ≤ advZkIdeal H 1 (testFirst e 2 solutionHeads) := by
  have win := (searchWins P H 2 (by decide)).1
  have each (E) : (scheme P).probOthers ((cipherIn H).fns E) (pgowGame (guessFirst 2 solutionHeads)) +
      (selProb ((cipherIn H).fns E) + -(1 + 2 / 2 ^ 256)) ≤
      (scheme P).advZk ((cipherIn H).fns E) sim 1 (testFirst e 2 solutionHeads) := by
    refine Rat.le_trans ?_ (keyGuessing P _ e solutionHeads 2 _ (searchWins P H 2 (by decide)).2).1
    have h1 : (scheme P).probOthers ((cipherIn H).fns E) (pgowGame (guessFirst 2 solutionHeads)) ≤ 1 := prob_le_one _
    have h2 : selProb ((cipherIn H).fns E) ≤ 1 := prob_le_one _
    generalize (scheme P).probOthers _ _ = x at *
    generalize selProb _ = y at *
    have h3 : (0 : Rat) ≤ 2 / 2 ^ 256 := by decide +kernel
    have : ((2 : Nat) : Rat) = 2 := rfl
    rw [this]
    generalize (2 : Rat) / 2 ^ 256 = ε at *
    have := Rat.mul_nonneg (show 0 ≤ 1 - y by grind) (show 0 ≤ 1 - (x - ε) by grind)
    grind
  have sum := icm_mono each
  rw [icm, expect_add, expect_add, expect_const] at sum
  have hs := sel_mean H
  have hδ := one_sub_delta (P := P)
  unfold advPgow icm at win; unfold icm at hs; unfold advZkIdeal
  clear each
  generalize icm _ = z at sum ⊢
  generalize Prog.expect _ _ = a at sum win
  generalize Prog.expect _ _ = s at sum hs
  generalize keysAgree H = k at *
  generalize 1 - delta P = d at *
  have hm : 1 - a - k ≤ 1 / 2 + 1 / 2 ^ 104 := Rat.not_lt.1 fun h => by
    have h0 : (0 : Rat) ≤ 1 / 2 + 1 / 2 ^ 104 := by decide +kernel
    have h1 := Rat.mul_nonneg (show 0 ≤ d - (1 - 1 / 2 ^ 104) by grind) (show 0 ≤ 1 - a - k by grind)
    have h2 := Rat.mul_nonneg (show (0 : Rat) ≤ 1 - 1 / 2 ^ 104 by decide +kernel)
      (show 0 ≤ 1 - a - k - (1 / 2 + 1 / 2 ^ 104) by grind)
    have h3 : (1 : Rat) / (2 : Nat) < (1 - 1 / 2 ^ 104) * (1 / 2 + 1 / 2 ^ 104) := by decide +kernel
    generalize (1 : Rat) / (2 : Nat) = h' at *
    generalize (1 : Rat) / 2 + 1 / 2 ^ 104 = c at *
    generalize (1 : Rat) - 1 / 2 ^ 104 = d' at *
    grind
  have : (1 : Rat) / 2 ^ 104 + 1 / 2 ^ 1000 + 2 / 2 ^ 256 ≤ 1 / 2 ^ 103 := by decide +kernel
  generalize (1 : Rat) / 2 ^ 104 = c₁ at *
  generalize (1 : Rat) / 2 ^ 1000 = c₂ at *
  generalize (2 : Rat) / 2 ^ 256 = c₃ at *
  generalize (1 : Rat) / 2 ^ 103 = c₄ at *
  grind

theorem pgowNeeded : PgowNeeded := by
  intro P H e D q
  refine ⟨(keyGuessing P (fun q => (cipherIn H).fns (.const 0) q) e _ 2 _ (searchWins P H 2 (by decide)).2).2.1,
    by cases P <;> decide +kernel, Rat.le_trans ?_ (search_distinguishes H e), ?_⟩
  · have : (1 : Rat) / 2 ^ 103 ≤ 1 / 2 ^ 100 := by decide +kernel
    generalize (1 : Rat) / 2 ^ 103 = c at *
    generalize (1 : Rat) / 2 ^ 100 = c' at *
    grind
  · have h := expect_mono (randomKeys H) fun H' => (show (1 / 2 - 1 / 2 ^ 103) + -1 * keysAgree H' ≤ advZkIdeal H' 1 D by
      have := search_distinguishes H' e; grind)
    rw [expect_add, expect_const, expect_mul_left] at h
    have h1 := (uniformLevels P).1 H
    have h2 := (uniformLevels P).2.2
    refine Rat.le_trans ?_ h
    have : (1 : Rat) / 2 ^ 103 + 1 / 2 ^ 119 ≤ 1 / 2 ^ 100 := by decide +kernel
    generalize (1 : Rat) / 2 ^ 103 = c at *
    generalize (1 : Rat) / 2 ^ 100 = c' at *
    generalize (1 : Rat) / 2 ^ 119 = c'' at *
    generalize (randomKeys H).expect keysAgree = k at *
    generalize (choose P.m 2 : Rat) / 2 ^ 128 = b at *
    clear h
    grind

end Selection.Mqom
