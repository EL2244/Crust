import Selection.Proof.Sdith.Lines
/-! The leaves that `expand` gives for an opening. -/
namespace Selection.Sdith
open Faest Seeds
open Eval (ev ev_bind ev_pure)
variable {P : Params} (f : Fns P) (salt : Block) (i : Indices P) (z : List Block) (c : Vector Com P.tau)

abbrev leavesOf (θ : Vector (Blocks 128 9) P.tau) : Leaves P := (ev (S := O P) f (expand salt (openingOf i z c θ))).2

theorem expand_leaf (o : Opening 128 11) {j : Nat} (hj : j < P.leaves) : (ev (S := O P) f (expand salt o)).2[j] =
    (o.outs.lookup (P.leaves + j)).getD (ev (S := O P) f (expand salt ⟨o.z, []⟩)).2[j] := by
  simp only [expand, ev_bind, ev_pure, ev_each, Vector.getElem_ofFn]
  cases h : o.outs.lookup (P.leaves + j) <;> simp [hj, h]

theorem lookup_zip {α : Type} {names : List Nat} (hn : names.Nodup) {xs : List α} {e : Nat} (h : e < names.length)
    (h' : e < xs.length) : (names.zip xs).lookup names[e] = some xs[e] := by
  induction names generalizing xs e with
  | nil => cases h
  | cons v names ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.1 hn
    match xs, e with
    | x :: xs, 0 => simp
    | x :: xs, e + 1 =>
      have : (names[e]'(by simpa using h) == v) = false := by
        exact beq_false_of_ne fun e' => hv (e' ▸ List.getElem_mem _)
      simp only [List.zip_cons_cons, List.getElem_cons_succ, List.lookup_cons, this]
      exact ih hn _ _

theorem lookup_zip_none {α : Type} {names : List Nat} {v : Nat} (h : v ∉ names) (xs : List α) :
    (names.zip xs).lookup v = none :=
  List.lookup_eq_none_iff.2 fun p hp => by
    simpa using fun e : v = p.1 => h (e ▸ (List.of_mem_zip hp).1)

theorem leaf_hidden (θ) {e : Nat} (he : e < P.tau) :
    (leavesOf f salt i z c θ)[i.get e * P.tau + e]'(place_lt he (get_lt i e)) = leafOf c[e] θ[e] := by
  have := lookup_zip (nodup_leaves i) (xs := List.zipWith leafOf c.toList θ.toList) (e := e)
    (by rwa [length_leaves]) (by simpa using he)
  simp only [Indices.leaves, List.getElem_map, List.getElem_range, Nat.add_assoc] at this
  rw [expand_leaf]
  simp only [openingOf, Indices.leaves, Nat.add_assoc, this]
  simp

theorem leaf_open (θ θ') {e j : Nat} (he : e < P.tau) (hj : j < P.N) (h : j ≠ i.get e) :
    (leavesOf f salt i z c θ)[j * P.tau + e]'(place_lt he hj) =
      (leavesOf f salt i z c θ')[j * P.tau + e]'(place_lt he hj) := by
  have : P.leaves + (j * P.tau + e) ∉ i.leaves := fun hm => by
    obtain ⟨e', he', hm⟩ := mem_leaves.1 hm
    obtain ⟨rfl, rfl⟩ := place_inj he he' (j := j) (j' := i.get e') (by omega)
    exact h rfl
  rw [expand_leaf, expand_leaf (o := openingOf i z c θ')]
  simp only [openingOf, lookup_zip_none this]

theorem rOf_eq (l : Leaves P) {e j : Nat} (he : e < P.tau) (hj : j < P.N) :
    rOf l e j = stream (l[j * P.tau + e]'(place_lt he hj)) := by
  rw [rOf, vec_getD_eq _ _ (place_lt he hj), Vector.getElem_map]

theorem sameOpen (θ θ') : SameOpen i (rOf (leavesOf f salt i z c θ)) (rOf (leavesOf f salt i z c θ')) :=
  fun _ he _ hj h => by rw [rOf_eq _ he hj, rOf_eq _ he hj, leaf_open f salt i z c θ θ' he hj h]

theorem commitment_leafOf (c θ) : commitment (leafOf c θ) = c :=
  Prod.ext (Vector.getElem_append_left (n := 2) (m := 9) (by decide))
    (Vector.getElem_append_left (n := 2) (m := 9) (by decide))

theorem leafOf_stream (c θ) {b : Nat} (hb : b < 9) : (leafOf c θ)[2 + b] = θ[b] :=
  (Vector.getElem_append_right (m := 9) (by omega) (by omega)).trans (by simp)

theorem coms_eq (θ θ') : (leavesOf f salt i z c θ).map commitment = (leavesOf f salt i z c θ').map commitment := by
  ext v hv : 1
  have he : v % P.tau < P.tau := Nat.mod_lt _ (tau_pos P)
  have hj : v / P.tau < P.N := Nat.div_lt_of_lt_mul hv
  have key (j) (hj : j < P.N) : commitment ((leavesOf f salt i z c θ)[j * P.tau + v % P.tau]'(place_lt he hj)) =
      commitment ((leavesOf f salt i z c θ')[j * P.tau + v % P.tau]'(place_lt he hj)) := by
    by_cases h : j = i.get (v % P.tau)
    · subst h; rw [leaf_hidden _ _ _ _ _ _ he, leaf_hidden _ _ _ _ _ _ he, commitment_leafOf, commitment_leafOf]
    · rw [leaf_open f salt i z c θ θ' he hj h]
  simpa only [Nat.div_add_mod', Vector.getElem_map] using key _ hj

theorem bit_stream (o : Blocks 128 11) (b : Fin 9) {t : Nat} (ht : t < 128) (h : 128 * b + t < 1144) :
    (stream o).bit (128 * b + t) = o[2 + b.val].getLsbD t := by
  simp only [stream, Word.bit, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, h, decide_true, Bool.true_and]
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    repeat rw [ite_eq_right (by omega)]
    try rw [ite_eq_left (by omega)]
    exact congrArg _ (by omega)

theorem stream_inj {c c' : Com} {θ θ' : Blocks 128 9} (h : stream (leafOf c θ) = stream (leafOf c' θ'))
    (h' : θ[8].extractLsb' 120 8 = θ'[8].extractLsb' 120 8) : θ = θ' := by
  ext b hb : 1
  refine bv_ext fun t ht => ?_
  by_cases hl : 128 * b + t < 1144
  · have := congrArg (Word.bit · (128 * b + t)) h
    simpa only [bit_stream _ ⟨b, hb⟩ ht hl, leafOf_stream _ _ hb] using this
  · obtain rfl : b = 8 := by omega
    have := congrArg (·.getLsbD (t - 120)) h'
    simpa only [BitVec.getLsbD_extractLsb', show t - 120 < 8 by omega, decide_true, Bool.true_and,
      show 120 + (t - 120) = t by omega] using this

end Selection.Sdith
