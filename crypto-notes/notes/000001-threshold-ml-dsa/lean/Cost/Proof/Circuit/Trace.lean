import Cost.Proof.Circuit.Table
/-! # The trace of a circuit: the calls and reads that the pass back builds

trace follows the pass back of lay and lists each call and each read of a table that it builds, with its place and its need.
What is read of the result depends on answers and cells at these needs alone, and the units pay for each of them. -/
noncomputable section
namespace Cost.Circuit
open Classical Common Val Cost.Circuit.Shape
open Data (code)
variable {L : Lent} {a g m : ℕ} {f f' : Option ℕ → Shape → Val → Val} {r r' : Val → Shape → Val → Val} {u : Shape} {z : Laid}

/-- A call with the shapes of its key and answer, or a read of the table T with the shapes of its cells and key, and what
is read there. -/
inductive Spot | call (j : Option ℕ) (t u : Shape) (e : Need) | read (T : Val) (u y : Shape) (e : Need)
/-- The pass back builds nothing for a result that is known or not read. -/
def stop (u : Shape) (d : Need) (l : List Spot) : List Spot := match u.value, d with | some _, _ | _, .none => [] | _, _ => l
section
variable (L a g)
def outOf (c : Code) (t : Shape) : Shape := ((lay L a g c t).map (·.out)).getD t
def needOf (c : Code) (t : Shape) (d : Need) : Need := ((lay L a g c t).map fun z => (z.back d).2).getD .none
def trace : Code → Shape → Need → List Spot
  | .pair c c', t, d => stop (outOf L a g (.pair c c') t) d (trace c t d.fst ++ trace c' t d.snd)
  | .comp c c', t, d => let x := outOf L a g c' t
    stop (outOf L a g (.comp c c') t) d (trace c x d ++ trace c' t (needOf L a g c x d))
  | .ite b c c', t, d => let u := outOf L a g (.ite b c c') t
    stop u d <| match outOf L a g b t with
      | cell w .. => trace b t (.part (w + 1) .none .none) ++ trace c t (u.trim d) ++ trace c' t (u.trim d)
      | known (.num 0) | Shape.table (.num 0) _ => trace c' t d | _ => trace c t d
  | .op o, t, d => match o, t.left, t.right.value with
    | .get, Shape.table T u, none => stop u d [.read T u t.right d] | _, _, _ => []
  | .ask, t, d => let u := outOf L a g .ask t; stop u d [.call none t u d]
  | .keep j, t, d => let u := outOf L a g (.keep j) t; stop u d [.call (some j) t u d]
  | _, _, _ => []
/-- The price that called or wired names for the place. -/
def Spot.price : Spot → ℕ
  | call j t u e => t.whole + L.fee j t u e + g * ((t.size - 1) / 1088 + max 1 (L.squeeze j t u e))
  | read _ u y e => (y.whole + u.reads e + 2 * a) * a
end
variable (f f' r r') in
/-- The answers or cells agree at the place, on what is read there. -/
def Spot.Agree : Spot → Prop
  | call j t _ e => ∀ k, t.Holds k → e.Same (f j t k) (f' j t k) | read T u _ e => ∀ k, e.Same (r T u k) (r' T u k)

theorem out_eq {c : Code} {t : Shape} (h : lay L a g c t = some z) : outOf L a g c t = z.out := by rw [outOf, h]; rfl
theorem laid_stop {k : Need → ℕ × Need} (h : laid u m k = some z) (d : Need) (l : List Spot) :
    (stop u d l = [] ∧ (d = .none ∨ ∃ v, u.value = some v)) ∨ stop u d l = l ∧ z.back d = k d := by
  cases h
  unfold stop
  dsimp only
  cases e : u.value with
  | some v => exact .inl ⟨rfl, .inr ⟨v, rfl⟩⟩
  | none => cases d; exacts [.inl ⟨rfl, .inl rfl⟩, .inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
theorem trace_pair {c c' : Code} {t : Shape} (h : lay L a g (.pair c c') t = some z) (d : Need) :
    trace L a g (.pair c c') t d = stop z.out d (trace L a g c t d.fst ++ trace L a g c' t d.snd) := by rw [trace, out_eq h]
theorem trace_comp {c c' : Code} {t : Shape} {x y : Laid} (h : lay L a g (.comp c c') t = some z) (hx : lay L a g c' t = some x)
    (hy : lay L a g c x.out = some y) (d : Need) :
    trace L a g (.comp c c') t d = stop z.out d (trace L a g c x.out d ++ trace L a g c' t (y.back d).2) := by
  simp only [trace, out_eq h, out_eq hx, needOf, hy]; rfl
theorem trace_call {c : Code} {j : Option ℕ} {t : Shape} (e : c = .ask ∧ j = none ∨ ∃ i, c = .keep i ∧ j = some i)
    (h : lay L a g c t = some z) (d : Need) : called L g j t = some z ∧ trace L a g c t d = stop z.out d [.call j t z.out d] := by
  obtain ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ := e <;> exact ⟨h, by simp only [trace, out_eq h]⟩
theorem trace_op {o : Op} {t : Shape} (d : Need) : (∃ T u, o = .get ∧ t.left = Shape.table T u ∧ t.right.value = none ∧
    (∀ f r v, seen L a g f r (.op o) t v = r T u v.snd) ∧ trace L a g (.op o) t d = stop u d [.read T u t.right d]) ∨
    (∀ f r v, seen L a g f r (.op o) t v = (o.run v.fst v.snd).1) ∧ trace L a g (.op o) t d = [] := by
  unfold seen; split
  · rename_i e e'
    exact .inl ⟨_, _, rfl, e, e', fun _ _ _ => rfl, by rw [trace]; exacts [e, e']⟩
  · rename_i c
    exact .inr ⟨fun _ _ _ => rfl, by rw [trace]; exact c⟩
theorem trace_ite {b c c' : Code} {t : Shape} (h : lay L a g (.ite b c c') t = some z) (d : Need) : ∃ k, lay L a g b t = some k ∧
    ((∃ w p q x y, k.out = cell w p q ∧ lay L a g c t = some x ∧ lay L a g c' t = some y ∧
      laid (x.out.join y.out) (k.pre + x.pre + y.pre + (x.out.join y.out).text + min x.out.text y.out.text) (fun d =>
        ((k.back (.part (w + 1) .none .none)).1 + (x.back ((x.out.join y.out).trim d)).1 + (y.back ((x.out.join y.out).trim d)).1 + w + 1 +
          (x.out.join y.out).reads d, (k.back (.part (w + 1) .none .none)).2.union
          ((x.back ((x.out.join y.out).trim d)).2.union (y.back ((x.out.join y.out).trim d)).2))) = some z ∧
      trace L a g (.ite b c c') t d = stop z.out d (trace L a g b t (.part (w + 1) .none .none) ++ trace L a g c t (z.out.trim d) ++
        trace L a g c' t (z.out.trim d))) ∨
    (∃ y, (∀ u, k.out.Holds u → u = num 0) ∧ lay L a g c' t = some y ∧ laid y.out (k.pre + y.pre) y.back = some z ∧
      trace L a g (.ite b c c') t d = stop z.out d (trace L a g c' t d)) ∨
    ∃ x, (∀ u, k.out.Holds u → u ≠ num 0) ∧ lay L a g c t = some x ∧ laid x.out (k.pre + x.pre) x.back = some z ∧
      trace L a g (.ite b c c') t d = stop z.out d (trace L a g c t d)) := by
  have o := out_eq h
  simp only [lay, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  refine ⟨k, hk, ?_⟩
  simp only [trace, o, out_eq hk]
  split at h <;> simp only [Option.bind_eq_some_iff] at h
  · obtain ⟨x, hx, y, hy, h⟩ := h
    rename_i e
    exact .inl ⟨_, _, _, x, y, e, hx, hy, h, by rw [e]⟩
  · obtain ⟨y, hy, h⟩ := h
    rename_i e
    exact .inr (.inl ⟨y, fun u s => by rw [e] at s; exact s, hy, h, by rw [e]; rfl⟩)
  · obtain ⟨y, hy, h⟩ := h
    rename_i e
    exact .inr (.inl ⟨y, fun u s => by rw [e] at s; exact s.1, hy, h, by rw [e]; rfl⟩)
  · obtain ⟨x, hx, h⟩ := h
    rename_i e₁ e₂ e₃
    refine .inr (.inr ⟨x, ?_, hx, h, ?_⟩)
    · rintro _ s rfl
      cases e : k.out <;> rw [e] at s
      exacts [e₂ (e.trans (congrArg known s.symm)), s, e₁ _ _ _ e, e₃ _ (e.trans (by rw [← s.1]))]
    · split
      exacts [(e₁ _ _ _ ‹_›).elim, (e₂ ‹_›).elim, (e₃ _ ‹_›).elim, rfl]

/-- The units of the pass back pay the price of each place in the trace. -/
theorem trace_paid : ∀ {c : Code} {t : Shape} {z : Laid}, lay L a g c t = some z → ∀ d,
    ((trace L a g c t d).map (Spot.price L a g)).sum ≤ (z.back d).1 := by
  have step {u m k z d l} (h : laid u m k = some z) (p : (l.map (Spot.price L a g)).sum ≤ (k d).1) :
      ((stop z.out d l).map (Spot.price L a g)).sum ≤ (z.back d).1 := by
    rw [(laid_eq h).1]
    obtain ⟨e, -⟩ | ⟨e, e'⟩ := laid_stop h d l <;> rw [e]
    exacts [Nat.zero_le _, e' ▸ p]
  intro c
  induction c with intro t z h d
  | pair c c' ih ih' =>
    obtain ⟨x, y, hx, hy, q⟩ := lay_pair h
    rw [trace_pair h]
    exact step q (by rw [List.map_append, List.sum_append]; exact add_le_add (ih hx _) (ih' hy _))
  | comp c c' ih ih' =>
    obtain ⟨x, y, hx, hy, q⟩ := lay_comp h
    rw [trace_comp h hx hy]
    exact step q (by rw [List.map_append, List.sum_append]; exact add_le_add (ih hy _) (ih' hx _))
  | ite b c c' ib ih ih' =>
    obtain ⟨k, hk, ⟨w, _, _, x, y, -, hx, hy, q, e⟩ | ⟨y, -, hy, q, e⟩ | ⟨x, -, hx, q, e⟩⟩ := trace_ite h d <;> rw [e]
    · refine step q ?_
      have := ib hk (.part (w + 1) .none .none); have := ih hx (z.out.trim d); have := ih' hy (z.out.trim d)
      rw [(laid_eq q).1] at *
      simp only [List.map_append, List.sum_append]; omega
    exacts [step q (ih' hy d), step q (ih hx d)]
  | op o =>
    obtain ⟨T, u, rfl, e, e', -, q⟩ | ⟨-, q⟩ := trace_op (L := L) (a := a) (g := g) (o := o) (t := t) d <;> rw [q]
    · have k := (lay_read h e e').2
      rw [← (laid_eq k).1]
      exact step k (by rw [(laid_eq k).1]; exact (Nat.add_zero _).le)
    · exact Nat.zero_le _
  | ask =>
    obtain ⟨k, e⟩ := trace_call (.inl ⟨rfl, rfl⟩) h d
    obtain ⟨u, -, q⟩ := lay_call k
    rw [e]; exact step q (by rw [(laid_eq q).1]; exact (Nat.add_zero _).le)
  | keep j =>
    obtain ⟨k, e⟩ := trace_call (.inr ⟨j, rfl, rfl⟩) h d
    obtain ⟨u, -, q⟩ := lay_call k
    rw [e]; exact step q (by rw [(laid_eq q).1]; exact (Nat.add_zero _).le)
  | _ => exact Nat.zero_le _

/-- What is read of the result follows from what the circuit reads of its input, and from answers and cells at the places
and needs of the trace. -/
theorem trace_back (F : L.Hold f) (F' : L.Hold f') (C : Reads r) (C' : Reads r') :
    ∀ {c : Code} {t : Shape} {z : Laid} {v v' : Val} {d : Need}, lay L a g c t = some z → t.Holds v → t.Holds v' →
    (∀ s ∈ trace L a g c t d, s.Agree f f' r r') → (z.back d).2.Same v v' → d.Same (seen L a g f r c t v) (seen L a g f' r' c t v') := by
  have step {u m k z d l} {v v' p p' : Val} (h : laid u m k = some z) (o : z.out.Holds p) (o' : z.out.Holds p')
      (N : ∀ s ∈ stop z.out d l, s.Agree f f' r r') (e : (z.back d).2.Same v v')
      (live : (∀ s ∈ l, s.Agree f f' r r') → (k d).2.Same v v' → d.Same p p') : d.Same p p' := by
    rw [(laid_eq h).1] at o o' N
    obtain ⟨-, rfl | ⟨w, q⟩⟩ | ⟨q, q'⟩ := laid_stop h d l
    exacts [trivial, .of_eq ((value_eq q o).trans (value_eq q o').symm), live (q ▸ N) (q' ▸ e)]
  intro c
  induction c with (intro t z v v' d h s s' N e; have o := seen_holds F C h s; have o' := seen_holds F' C' h s')
  | id => exact laid_back (P := fun r => r.2.Same v v') h s s' e id
  | fst => exact laid_back (P := fun r => r.2.Same v v') h (part_holds s).1 (part_holds s').1 e fun p => p.2.1
  | snd => exact laid_back (P := fun r => r.2.Same v v') h (part_holds s).2 (part_holds s').2 e fun p => p.2.2
  | num => exact .refl ..
  | op p =>
    obtain ⟨T, u, rfl, e₁, e₂, q, tr⟩ | ⟨q, -⟩ := trace_op (L := L) (a := a) (g := g) (o := p) (t := t) d
    · obtain ⟨c, h⟩ := lay_read h e₁ e₂
      rw [tr, ← (laid_eq h).1] at N
      refine step h o o' N e fun N p => ?_
      rw [q, q, show v.snd = v'.snd from p.2.2]
      rw [(laid_eq h).1] at N
      exact N _ List.mem_cons_self _
    · obtain ⟨c, ⟨x, y, -, -, h⟩ | h⟩ := lay_op h
      · rw [(laid_eq h).1] at o o'; exact .of_eq (o.trans o'.symm)
      · rw [q, q]
        exact (wired_good h (sides' c s).1 (sides' c s).2 (sides' c s').1 (sides' c s').2).2.2 d v v' rfl rfl rfl rfl e
  | pair c c' ih ih' =>
    obtain ⟨x, y, hx, hy, q⟩ := lay_pair h
    exact step q o o' (trace_pair h d ▸ N) e fun N p => .pair (ih hx s s' (fun _ k => N _ (List.mem_append_left _ k)) p.union.1)
      (ih' hy s s' (fun _ k => N _ (List.mem_append_right _ k)) p.union.2)
  | comp c c' ih ih' =>
    obtain ⟨x, y, hx, hy, q⟩ := lay_comp h
    refine step q o o' (trace_comp h hx hy d ▸ N) e fun N p => ?_
    rw [seen, seen, hx]
    exact ih hy (seen_holds F C hx s) (seen_holds F' C' hx s') (fun _ k => N _ (List.mem_append_left _ k))
      (ih' hx s s' (fun _ k => N _ (List.mem_append_right _ k)) p)
  | ite b c c' ib ih ih' =>
    obtain ⟨k, hk, ⟨w, _, _, x, y, ek, hx, hy, q, tr⟩ | ⟨y, ek, hy, q, tr⟩ | ⟨x, ek, hx, q, tr⟩⟩ := trace_ite h d <;>
      refine step q o o' (tr ▸ N) e fun N p => ?_
    · have same := (ib hk s s' (fun _ k => N _ (List.mem_append_left _ (List.mem_append_left _ k))) p.union.1).zero
        (ek ▸ seen_holds F C hk s) (ek ▸ seen_holds F' C' hk s')
      refine .of_trim o o' ?_
      rw [← (laid_eq q).1] at p
      rw [seen, seen]
      by_cases q : seen L a g f r b t v = num 0
      · rw [if_pos q, if_pos (same.1 q)]; exact ih' hy s s' (fun _ k => N _ (List.mem_append_right _ k)) p.union.2.union.2
      · rw [if_neg q, if_neg (mt same.2 q)]
        exact ih hx s s' (fun _ k => N _ (List.mem_append_left _ (List.mem_append_right _ k))) p.union.2.union.1
    · rw [seen, seen, if_pos (ek _ (seen_holds F C hk s)), if_pos (ek _ (seen_holds F' C' hk s'))]; exact ih' hy s s' N p
    · rw [seen, seen, if_neg (ek _ (seen_holds F C hk s)), if_neg (ek _ (seen_holds F' C' hk s'))]; exact ih hx s s' N p
  | ask =>
    obtain ⟨k, tr⟩ := trace_call (.inl ⟨rfl, rfl⟩) h d
    obtain ⟨u, -, q⟩ := lay_call k
    refine step q o o' (tr ▸ N) e fun N p => ?_
    obtain rfl : v = v' := p
    exact N _ List.mem_cons_self _ s
  | keep j =>
    obtain ⟨k, tr⟩ := trace_call (.inr ⟨j, rfl, rfl⟩) h d
    obtain ⟨u, -, q⟩ := lay_call k
    refine step q o o' (tr ▸ N) e fun N p => ?_
    obtain rfl : v = v' := p
    exact N _ List.mem_cons_self _ s
  | _ => cases h

variable {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ : ℕ}
variable (L R' E ρ) in
/-- Take two runs whose calls are codes, on inputs that agree on what the circuit reads, under true answers that agree at
the calls of the trace, each on its own need. Then their results agree on what is read, and the units pay for the trace. -/
def Traced : Prop := ∀ w w', Truly R' E ρ w → Truly R' E ρ w' → ∀ a g c t z v v' d, lay L a g c t = some z → t.Holds v → t.Holds v' →
  Gives R' E ρ c v (fun _ => True) → Gives R' E ρ c v' (fun _ => True) → (z.back d).2.Same v v' →
  (∀ j t' u e, Spot.call j t' u e ∈ trace L a g c t d → ∀ k, t'.Holds k → (j = none → Codes Q' k) →
    e.Same (w (point j k)) (w' (point j k))) →
  (∃ b m b' m', fixedBy w (run E c v) = some (b, m) ∧ fixedBy w' (run E c v') = some (b', m') ∧ d.Same b b') ∧
    ((trace L a g c t d).map (Spot.price L a g)).sum ≤ (z.back d).1
theorem run_traced (F : L.Fits R' E ρ) (U : L.Full) : Traced L R' E ρ := fun w w' T T' a g c t z v v' d h s s' G G' e N => by
  obtain ⟨H, M⟩ := run_seen F U w T; obtain ⟨H', M'⟩ := run_seen F U w' T'
  obtain ⟨m, q⟩ := M a g c t z v h s G; obtain ⟨m', q'⟩ := M' a g c t z v' h s' G'
  refine ⟨⟨_, m, _, m', q, q', trace_back H H' cells_reads cells_reads h s s' (fun x hx => ?_) e⟩, trace_paid h d⟩
  rcases x with ⟨j, t', u, e⟩ | _
  · intro k p
    unfold placed
    by_cases c : t'.Holds k ∧ (j = none → Codes Q' k)
    · rw [if_pos c, if_pos c]; exact N j t' u e hx k p c.2
    · rw [if_neg c, if_neg c]; exact .refl ..
  · exact fun _ => .refl ..
end Cost.Circuit
