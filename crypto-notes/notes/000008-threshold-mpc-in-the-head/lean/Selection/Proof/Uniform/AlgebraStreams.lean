import Selection.Proof.Uniform.AlgebraGames
/-! The streams of a system: their entries, their law, and the values of the equations read from them. -/
namespace Selection.Mqom.Uniform
open Faest Faest.Enum
open Faest.Prog hiding pure bind
variable {P : Params} {α β : Type}

def next (P : Params) (stream : Vector (BitVec 128) P.ne) (t : Nat) : L P :=
  elem (stream.getD (t / P.eta) 0) (t % P.eta)

def pos (p : Fin P.n × Fin P.n) : Nat := p.1 * (p.1 + 1) / 2 + p.2

def triangle (P : Params) : List (Fin P.n × Fin P.n) :=
  (List.finRange P.n).flatMap fun j => ((List.finRange P.n).filter (· ≤ j)).map fun c => (j, c)

set_option maxRecDepth 100000 in
theorem pos_triangle : (triangle P).map pos = List.range P.tri := by cases P <;> decide +kernel

theorem length_triangle : (triangle P).length = P.tri := by simpa using congrArg List.length pos_triangle

theorem mem_triangle {j c : Fin P.n} : (j, c) ∈ triangle P ↔ c ≤ j := by simp [triangle]

theorem pos_getElem (t : Nat) (h : t < (triangle P).length) : pos (triangle P)[t] = t := by
  have := congrArg (·[t]?) (pos_triangle (P := P))
  simpa [h, length_triangle ▸ h] using this

theorem index_cases {t : Nat} (h : t < P.tri + P.n) :
    (∃ j c : Fin P.n, c ≤ j ∧ t = pos (j, c)) ∨ ∃ c : Fin P.n, t = P.tri + c := by
  by_cases h' : t < (triangle P).length
  · exact .inl ⟨_, _, mem_triangle.1 (List.getElem_mem h'), (pos_getElem t h').symm⟩
  · rw [length_triangle] at h'
    exact .inr ⟨⟨t - P.tri, by omega⟩, by simp only; omega⟩

theorem eta_pos : 0 < P.eta := by cases P <;> decide
theorem eta_mul_ne : P.eta * P.ne = P.tri + P.n := by cases P <;> decide
theorem div_eta_lt {t : Nat} (h : t < P.tri + P.n) : t / P.eta < P.ne :=
  Nat.div_lt_of_lt_mul (eta_mul_ne ▸ h)

theorem next_of_lt (stream : Vector (BitVec 128) P.ne) {t : Nat} (h : t < P.tri + P.n) :
    next P stream t = elem (stream[t / P.eta]'(div_eta_lt h)) (t % P.eta) := by
  simp [next, Vector.getD, div_eta_lt h]

theorem next_ext {u v : Vector (BitVec 128) P.ne} (h : ∀ t < P.tri + P.n, next P u t = next P v t) : u = v := by
  refine Vector.ext fun k hk => congrArg GF.val (eq_of_elem (P := P) (a := ⟨_⟩) (b := ⟨_⟩) fun c => ?_)
  have hc := c.isLt
  have ht : P.eta * k + c < P.tri + P.n := by
    have := Nat.mul_le_mul_left P.eta hk
    rw [eta_mul_ne, Nat.mul_succ] at this; omega
  have := h _ ht
  simpa only [next_of_lt _ ht, Nat.mul_add_div eta_pos, Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hc] using this

def fold (s : System P) (j c e : Fin P.n) : Base P := if c = j then s.A[e][j][j] else s.A[e][j][c] + s.A[e][c][j]

theorem next_streams (s : System P) (i : Fin P.m) {t : Nat} (h : t < P.tri + P.n) : next P (s.streams P)[i] t =
    (((triangle P).map fun p : Fin P.n × Fin P.n => packed i (fold s p.1 p.2)) ++
      (List.finRange P.n).map fun c => packed i fun e => s.b[e][c]).getD t 0 := by
  rw [next_of_lt _ h]
  simp only [System.streams, Fin.getElem_fin, Vector.getElem_ofFn]
  refine (elem_pack _ ⟨_, Nat.mod_lt _ eta_pos⟩).trans ?_
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Nat.div_add_mod', triangle, List.map_flatMap, List.map_map]
  rfl

theorem pos_lt {j c : Fin P.n} (h : c ≤ j) : ∃ h : pos (j, c) < (triangle P).length, (triangle P)[pos (j, c)] = (j, c) := by
  obtain ⟨t, ht, e⟩ := List.getElem_of_mem (mem_triangle.2 h)
  have := pos_getElem t ht
  rw [e] at this
  subst this
  exact ⟨ht, e⟩

theorem next_triangle (s : System P) (i : Fin P.m) {j c : Fin P.n} (h : c ≤ j) :
    next P (s.streams P)[i] (pos (j, c)) = packed i (fold s j c) := by
  obtain ⟨hp, e⟩ := pos_lt h
  rw [next_streams _ _ (by rw [length_triangle] at hp; omega), List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, List.getElem?_eq_getElem hp, e]
  rfl

theorem next_linear (s : System P) (i : Fin P.m) (c : Fin P.n) :
    next P (s.streams P)[i] (P.tri + c) = packed i fun e => s.b[e][c] := by
  rw [next_streams _ _ (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_map, length_triangle]; omega), List.length_map, length_triangle,
    Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem (by simp), List.getElem_finRange]
  rfl

/-! ## The law of the streams -/

def xorAll (u v : Streams 128 P.m P.ne) : Streams 128 P.m P.ne := u.zipWith (Vector.zipWith (· ^^^ ·)) v

theorem next_xorAll (u v : Streams 128 P.m P.ne) (i : Fin P.m) {t : Nat} (h : t < P.tri + P.n) :
    next P (xorAll u v)[i] t = next P u[i] t + next P v[i] t := by
  simp only [next_of_lt _ h, xorAll, Fin.getElem_fin, Vector.getElem_zipWith]
  exact L.ext (extract_xor ..)

theorem streams_ext {u v : Streams 128 P.m P.ne}
    (h : ∀ (i : Fin P.m) (j c : Fin P.n), c ≤ j → next P u[i] (pos (j, c)) = next P v[i] (pos (j, c)))
    (h' : ∀ (i : Fin P.m) (c : Fin P.n), next P u[i] (P.tri + c) = next P v[i] (P.tri + c)) : u = v :=
  Vector.ext fun i hi => next_ext fun _ ht => by
    obtain ⟨j, c, hc, rfl⟩ | ⟨c, rfl⟩ := index_cases ht
    · exact h ⟨i, hi⟩ j c hc
    · exact h' ⟨i, hi⟩ c

theorem pos_lt' {j c : Fin P.n} (h : c ≤ j) : pos (j, c) < P.tri + P.n := by
  have := length_triangle ▸ (pos_lt h).1; omega

theorem streams_add (s r : System P) :
    System.streams P ⟨s.A + r.A, s.b + r.b⟩ = xorAll (s.streams P) (r.streams P) := by
  refine streams_ext (fun i j c h => ?_) fun i c => ?_
  · rw [next_xorAll _ _ _ (pos_lt' h), next_triangle _ _ h, next_triangle _ _ h, next_triangle _ _ h, ← packed_add]
    refine congrArg _ (funext fun e => ?_)
    simp only [fold, Fin.getElem_fin, Vector.getElem_add]
    split
    · rfl
    · exact up_inj (by simp only [up_add]; grind)
  · rw [next_xorAll _ _ _ (by omega), next_linear, next_linear, next_linear, ← packed_add]
    refine congrArg _ (funext fun e => ?_)
    simp only [Fin.getElem_fin, Vector.getElem_add]

theorem streams_onto (d : Streams 128 P.m P.ne) : ∃ s : System P, s.streams P = d := by
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice fun t => packAll_onto (P := P) (.ofFn fun i => next P d[i] t)
  have ha (i : Fin P.m) t : packed i ((a t)[·]) = next P d[i] t := by
    simpa only [packAll, Fin.getElem_fin, Vector.getElem_ofFn] using congrArg (·[i]) (ha t)
  refine ⟨⟨.ofFn fun e => .ofFn fun j => .ofFn fun c => if c ≤ j then (a (pos (j, c)))[e] else 0,
    .ofFn fun e => .ofFn fun c => (a (P.tri + c))[e]⟩, streams_ext (fun i j c h => ?_) fun i c => ?_⟩
  · rw [next_triangle _ _ h, ← ha]
    refine congrArg _ (funext fun e => ?_)
    simp only [fold, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    split
    · subst c; rw [ite_eq_left h]
    · simp only [ite_eq_right (show ¬j ≤ c by omega), Base.add_zero]
  · rw [next_linear, ← ha]
    refine congrArg _ (funext fun e => ?_)
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]

theorem reg_streams : Reg (System.streams P) := by
  refine reg_of_shifts xorAll (fun b d d' h => ?_) fun d => ?_
  · refine Vector.ext fun i hi => Vector.ext fun t ht => (BitVec.xor_right_inj b[i][t]).1 ?_
    simpa only [xorAll, Vector.getElem_zipWith] using congrArg (·[i][t]) h
  · obtain ⟨r, rfl⟩ := streams_onto d
    exact ⟨fun s => ⟨s.A + r.A, s.b + r.b⟩, shift_inj _ _, fun s => streams_add s r⟩

theorem streamsUniform : StreamsUniform := fun _ =>
  sameLaw_of_reg isUnif_system (((isUnif_bits 128).vec _).vec _) reg_streams

/-! ## Values -/

theorem sum_comm (l : List α) (l' : List β) (f : α → β → L P) :
    (l.map fun a => (l'.map (f a)).sum).sum = (l'.map fun b => (l.map (f · b)).sum).sum := by
  induction l with
  | nil => induction l' with
    | nil => rfl
    | cons b l' ih => rw [List.map_cons, List.sum_cons, ← ih]; exact (L.add_self _).symm
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_map_add, ih]

theorem sum_fold {n : Nat} (l : List (Fin n)) (p : Fin n → Fin n → L P) (x : Fin n → L P) :
    (l.map fun j => (l.map fun c => (if c ≤ j then if c = j then p j j else p j c + p c j else 0) * x c).sum * x j).sum =
      (l.map fun j => x j * (l.map fun c => p j c * x c).sum).sum := by
  have e j c : x j * ((if c ≤ j then if c = j then p j j else p j c + p c j else 0) * x c) =
      (if c ≤ j then x j * (p j c * x c) else 0) + if c < j then x c * (p c j * x j) else 0 := by
    by_cases h : c < j
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h]; grind
    · by_cases h' : c = j
      · subst h'; rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right h]; grind
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]; grind
  simp only [L.mul_comm _ (x _), ← sum_map_mul] at e ⊢
  simp only [e, sum_map_add]
  rw [sum_comm l l fun j c => if c < j then _ else 0]
  simp only [← sum_map_add]
  congr 2; funext j; congr 2; funext c
  by_cases h : c ≤ j
  · rw [ite_eq_left h, ite_eq_right (by omega), L.add_zero]
  · rw [ite_eq_right h, ite_eq_left (by omega), L.zero_add]

theorem solution_eq (w : Vector K 2) (c : Fin P.n) : (solution w)[c] = (up (unpack w)[c] : L P) := by
  simp only [solution, unpack, Fin.getElem_fin, Vector.getElem_ofFn]; rfl

theorem read_streams (s : System P) (i : Nat) (hi : i < P.m) : (read P (s.streams P))[i] =
    ⟨.ofFn fun j => .ofFn fun c => if c ≤ j then if c = j then packed i fun e => s.A[e][j][j] else
      (packed i fun e => s.A[e][j][c]) + packed i fun e => s.A[e][c][j] else 0,
    .ofFn fun c => packed i fun e => s.b[e][c]⟩ := by
  rw [read, Vector.getElem_map]
  refine congr (congrArg Equation.mk ?_) (congrArg _ (funext (next_linear s ⟨i, hi⟩)))
  refine congrArg _ (funext fun j => congrArg _ (funext fun c => ite_congr rfl (fun h => ?_) fun _ => rfl))
  refine (next_triangle s ⟨i, hi⟩ h).trans ?_
  unfold fold; split
  · rfl
  · exact packed_add ..

theorem packedValues : PackedValues := fun P s w => by
  refine Vector.ext fun i hi => ?_
  rw [values, Vector.getElem_map, read_streams, add_dot, packAll, Vector.getElem_ofFn]
  have := sum_fold (P := P) (List.finRange P.n) (fun j c => packed i fun e => s.A[e][j][c]) fun c => up (unpack w)[c]
  have h c := solution_eq (P := P) w c
  generalize solution w = x, unpack w = y at this h
  simp only [Fin.getElem_fin] at this h
  simp only [System.eval, dot, mulVec, Point.dot, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map, Fin.eta, h,
    packed_add, packed_sum, packed_mul, packed_mul', this]

end Selection.Mqom.Uniform
