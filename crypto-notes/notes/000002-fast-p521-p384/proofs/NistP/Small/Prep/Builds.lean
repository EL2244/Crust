import NistP.Small.Check.Prep
import NistP.Small.Served.Witness
import NistP.Small.Main
/-! # What prepare_key and prepare_peer take of the assembly (statements), from the theorems on the comb writers -/
namespace NistP.Small.Prep
variable [rt : Routines]
open Isa NistP.Edge.Sym
variable {C : Curve} {D : Dump} {R : C.S} {X : Format C.p}

/-- h k takes the control word and the memory before run k of the writer of comb i to the status and the memory after it.  Given a, b and four times the curve's b in T0, T1
and T3, the first run leaves in T3 whether (a, b) lies on the curve.  If T0 to T3 and the elements pass from run to run, the groups that are read hold the tables,
for a peer at the random scale in T2. -/
def Builds (C : Curve) (X : Format C.p) (D : Dump) (i : ℕ) (h : ℕ → List W → List W) : Prop :=
  ∀ (a b : ℕ) (z : ℕ → List W), a < C.p → b < C.p → number (words (z 0).tail (number9 (slot 17))) = a → number (words (z 0).tail (number9 (slot 18))) = b →
    number (words (z 0).tail (number9 (slot 20))) = (4 * C.b : C.F).val →
    number (words (h 0 (z 0)).tail (number9 (slot 20))) = (offBy C a b).val ∧
    ((∀ k, k + 1 < (D.pieces i).length → ∀ c ∈ cells, (z (k + 1)).getD (1 + c) 0 = (h k (z k)).getD (1 + c) 0) → ∀ P, IsAff P (a : C.F) b →
      let f := number (words (z 0).tail (number9 (slot 19))); (2 ≤ i → 0 < f ∧ f < C.p) → ∃ r, Spread C D.consts (if i = 3 then f else 1) i P r ∧ ∀ j x, (wants D i)[j]? = some x → Shows X (h x.2 (z x.2)).tail [x.1] [r.getD j []])

/-- The functions outside the text give h k and the control word. -/
def Serving (Y : Edge.Outside) (D : Dump) (i : ℕ) (h : ℕ → List W → List W) (control : W) : Prop :=
  (∀ k < (D.pieces i).length, Returns Y (pieceSum k 0) (h k)) ∧ Returns Y (controlSum 0) fun _ => [control]

/-- The words of a call as in Check/Call: the cells st, the control word, the memory. -/
def feed (st : List ℕ) (x : List W) : List W := words x.tail st ++ x
/-- The status and the cells st from the results of g; all else from J. -/
def merged (st : List ℕ) (g J : List W → List W) (x : List W) : List W :=
  (g (feed st x)).getD 0 0 :: (List.range memoryWords).map fun c => if c ∈ st then (g (feed st x)).getD (1 + st.idxOf c) 0 else (J x).getD c 0

/-- As X86.Writes and A64.Writes, with the functions of the calls. -/
def Stepped (Q : List ℕ → (List W → List W) → Prop) (C : Curve) (R : C.S) (X : Format C.p) (D : Dump) (st : List ℕ) (move : Arg → Arg) (i : ℕ) : Prop :=
  ∃ steps : List Step, List.Forall₂ (fun x a => a.want = x.2.map move ∧ ∃ f, Q x.1 f ∧ ∀ z, ∃ σ, a.Leads X (ideal C R) st.length z ((f z).drop 1) σ) (D.pieces i) steps ∧
    ∀ x ι, (∀ g ∈ [0, 1, 2, 3].map fun i => Given.data 0 (number9 (slot i)) (10 + i), g.Holds X ι x) → ∀ a b : ℕ, a < C.p → b < C.p → ι 10 = [a] → ι 11 = [b] → ι 13 = [(4 * C.b : C.F).val] →
      (∀ ys, Ran X (ideal C R) st.length (steps.take 1) x ys → ShowAll X (steps.take 1) ys [[(offBy C a b).val]]) ∧
      ∀ ys P, Ran X (ideal C R) st.length steps x ys → IsAff P (a : C.F) b → Factor C ι i → ∃ r, ShowAll X steps ys r ∧ Spread C D.consts (factorOf C ι i) i P r

def moves (st : Array ℕ) : Arg → Arg → Bool
  | .elem c l, .elem c' l' | .data c l, .data c' l' => c == c' && l'.all (· < st.size) && l'.map (st.getD · 0) == l
  | _, _ => false
def placed (D : Dump) (st : List ℕ) (move : Arg → Arg) (i : ℕ) : Bool :=
  let a := st.toArray
  (wants D i).all (fun x => moves a x.1 (move x.1)) && st.take 40 == List.range' 170 40 && st.all (fun c => 170 ≤ c && c < 210 || 504 ≤ c && c < 7704) &&
    ((D.pieces i).head?.map (·.2) == some [.data 0 (number9 (slot 20))])

omit rt in
theorem tail_getD (x : List W) (c : ℕ) : x.tail.getD c 0 = x.getD (1 + c) 0 := by cases x <;> simp [Nat.add_comm 1]

omit rt in
theorem ran {I S} {y z : ℕ → List W} : ∀ (l : List Step) (s : ℕ) (x : List W), (∀ k (hk : k < l.length), ∃ σ, l[k].Leads X I S (z (s + k)) (y (s + k)) σ) →
    (∀ k, k + 1 < l.length → ∀ j < S, (z (s + (k + 1))).getD j 0 = (y (s + k)).getD j 0) → (0 < l.length → ∀ j < S, (z s).getD j 0 = x.getD j 0) → Ran X I S l x ((List.range' s l.length).map y)
  | [], _, _, _, _, _ => rfl
  | a :: l, s, x, h1, h2, h3 => by
    obtain ⟨σ, F, w, e, r⟩ := h1 0 (by simp)
    refine ⟨y s, _, σ, rfl, ⟨F, w, fun j hj => (e j hj).trans (h3 (by simp) j hj), r⟩, ran l (s + 1) _ (fun k hk => ?_) (fun k hk => ?_) fun hl => h2 0 (by simpa using hl)⟩
    · rw [show s + 1 + k = s + (k + 1) by omega]; exact h1 (k + 1) (by simpa using hk)
    · simpa [Nat.add_assoc, Nat.add_comm 1] using h2 (k + 1) (by simpa using hk)

omit rt in
theorem shown {y : ℕ → List W} : ∀ (l : List Step) (s : ℕ) (r), ShowAll X l ((List.range' s l.length).map y) r → ∀ j x,
    ((l.zipIdx s).flatMap fun a => a.1.want.map (·, a.2))[j]? = some x → Shows X (y x.2) [x.1] [r.getD j []]
  | [], _, _, _, _, _, e => by simp at e
  | a :: l, s, r, ⟨⟨vs, h1, h2⟩, h3⟩, j, x, e => by
    rw [List.zipIdx_cons, List.flatMap_cons] at e
    by_cases lt : j < a.want.length
    · rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, List.getElem?_eq_getElem lt] at e
      cases e
      have lv : j < vs.length := h1.length_eq ▸ lt
      refine ⟨[vs[j]], .cons (h1.get lt lv) .nil, ?_⟩
      have := congrArg (·[j]?) h2
      simp only [List.getElem?_map, List.getElem?_eq_getElem lv, List.getElem?_take, lt, if_true, Option.map_some] at this
      simp [List.getD_eq_getElem?_getD, ← this]
    · rw [List.getElem?_append_right (by simpa using lt), List.length_map] at e
      have := shown l (s + 1) _ h3 _ x e
      rwa [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' (by omega), ← List.getD_eq_getElem?_getD] at this

omit rt in
theorem moves_shows {st : List ℕ} {a a' y m r} (c : moves st.toArray a a') (e : ∀ j < st.length, m.getD (st.getD j 0) 0 = y.getD j 0) (h : Shows X y [a'] r) : Shows X m [a] r := by
  obtain ⟨vs, h, q⟩ := h
  refine ⟨vs, ?_, q⟩
  have w {l l' : List ℕ} (b : l'.all (· < st.toArray.size)) (d : l'.map (st.toArray.getD · 0) = l) : words m l = words y l' := by
    subst d; simp only [words, List.map_map]
    exact List.map_congr_left fun j hj => by simpa using e j (by simpa using List.all_eq_true.1 b j hj)
  cases h with | cons h t => cases t; refine .cons ?_ .nil; cases a <;> cases a' <;> simp only [moves, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at c <;>
    simp only [Arg.Holds] at h ⊢ <;> rwa [w c.1.2 c.2, c.1.1]

theorem Stepped.builds {Q st move i} (s : Stepped Q C R X D st move i) (c : placed D st move i) :
    ∃ g : ℕ → List W → List W, (∀ k (hk : k < (D.pieces i).length), Q (D.pieces i)[k].1 (g k)) ∧
      ∀ h : ℕ → List W → List W, (∀ k x, ∀ j < st.length, (h k x).getD (1 + st.getD j 0) 0 = (g k (feed st x)).getD (1 + j) 0) → Builds C X D i h := by
  obtain ⟨steps, F, sem⟩ := s
  simp only [placed, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at c
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
  have len := F.length_eq
  have : ∀ k, ∃ f, ∀ hk : k < (D.pieces i).length, Q (D.pieces i)[k].1 f ∧ ∀ z, ∃ σ, (steps[k]'(len ▸ hk)).Leads X (ideal C R) st.length z ((f z).drop 1) σ := fun k => by
    by_cases hk : k < (D.pieces i).length
    · obtain ⟨-, f, e⟩ := F.get hk (len ▸ hk); exact ⟨f, fun _ => e⟩
    · exact ⟨id, fun h => absurd h hk⟩
  choose g hg using this
  refine ⟨g, fun k hk => (hg k hk).1, fun h hh a b z ha hb e0 e1 e3 => ?_⟩
  have fd (x : List W) (j) (hj : j < st.length) : (feed st x).getD j 0 = x.getD (1 + st.getD j 0) 0 := by
    rw [feed, List.getD_append _ _ _ _ (by simpa [words] using hj), ← tail_getD]; simp [words, hj]
  have l40 : 40 ≤ st.length := by have := congrArg List.length c2; simp at this; omega
  have low (j) (hj : j < 40) : st.getD j 0 = 170 + j := by
    have := congrArg (·[j]?) c2
    simp only [List.getElem?_take, hj, if_true] at this
    simp [List.getD_eq_getElem?_getD, this, hj]
  have num (x : List W) (k) (hk : k < 4) : words (feed st x) (number9 (slot k)) = words x.tail (number9 (slot (17 + k))) := by
    simp only [words, number9, slot, List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    simp only [Function.comp]
    rw [fd _ _ (by omega), low _ (by omega), tail_getD, show 10 * (17 + k) + j = 170 + (10 * k + j) by omega]
  let ι (n : ℕ) : List ℕ := if n = 10 then [a] else if n = 11 then [b] else if n = 12 then [number (words (z 0).tail (number9 (slot 19)))] else [(4 * C.b : C.F).val]
  obtain ⟨s1, s2⟩ := sem (feed st (z 0)) ι (by
    have g0 := (congrArg number (num (z 0) 0 (by decide))).trans e0
    have g1 := (congrArg number (num (z 0) 1 (by decide))).trans e1
    have g2 := congrArg number (num (z 0) 2 (by decide))
    have g3 := (congrArg number (num (z 0) 3 (by decide))).trans e3
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, Given.Holds, Format.has, if_true, g0, g1, g2, g3]
    exact ⟨rfl, rfl, rfl, rfl, nofun⟩) a b ha hb rfl rfl rfl
  let y (k : ℕ) := (g k (feed st (z k))).drop 1
  have back (k) (j) (hj : j < st.length) : (h k (z k)).tail.getD (st.getD j 0) 0 = (y k).getD j 0 := by rw [tail_getD, hh k _ j hj]; simp [y, List.getD_eq_getElem?_getD, Nat.add_comm 1]
  have same : ((steps.zipIdx 0).flatMap fun a => a.1.want.map (·, a.2)) = (wants D i).map fun x => (move x.1, x.2) := by
    have : ∀ {l : List (List ℕ × List Arg)} {t : List Step} (s), List.Forall₂ (fun x a => a.want = x.2.map move) l t →
        ((t.zipIdx s).flatMap fun a => a.1.want.map (·, a.2)) = ((l.zipIdx s).flatMap fun x => x.1.2.map (·, x.2)).map fun x => (move x.1, x.2) := fun s k => by
      induction k generalizing s with
      | nil => rfl
      | cons e _ ih => simp [List.zipIdx_cons, ih, e, Function.comp_def]
    exact this 0 (F.imp fun _ _ e => e.1)
  refine ⟨?_, fun link P hP hF => ?_⟩
  · obtain ⟨x0, rest, e, w0⟩ : ∃ x0 rest, D.pieces i = x0 :: rest ∧ x0.2 = [.data 0 (number9 (slot 20))] := by
      cases e : D.pieces i <;> simp_all
    have pos : 0 < (D.pieces i).length := by simp [e]
    have m0 := c1 (.data 0 (number9 (slot 20)), 0) (by simp [wants, e, List.zipIdx_cons, w0])
    have t := (hg 0 pos).2 (feed st (z 0))
    have wt := (F.get pos (len ▸ pos)).1
    obtain ⟨a0, tl, rfl⟩ := List.exists_cons_of_length_pos (len ▸ pos : 0 < steps.length)
    obtain ⟨σ, t⟩ := t
    have u := (s1 [y 0] ⟨_, _, σ, rfl, t, rfl⟩).1
    simp only [e, List.get_eq_getElem, List.getElem_cons_zero, w0, List.map_cons, List.map_nil] at wt
    rw [wt] at u
    obtain ⟨_, _ | ⟨v, ⟨⟩⟩, q⟩ := moves_shows m0 (back 0) u
    simp only [Arg.Holds, Format.has, if_true] at v
    simpa [v] using q
  · obtain ⟨r, u, wr⟩ := s2 _ P (ran (z := fun k => feed st (z k)) (y := y) steps 0 _ (fun k hk => by rw [Nat.zero_add]; exact (hg k (len ▸ hk)).2 _) (fun k hk j hj => by
      have m := c3 _ (List.getElem_mem hj)
      rw [Nat.zero_add, Nat.zero_add, fd _ _ hj, link k (len ▸ hk) _ (by
        simp only [cells, List.mem_append, List.mem_range'_1, slot, fieldAt, memoryWords, List.getD_eq_getElem _ _ hj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at m ⊢; omega), ← tail_getD, back k j hj]) fun _ _ _ => rfl) hP fun t => ⟨_, rfl, hF t⟩
    refine ⟨r, wr, fun j x e => moves_shows (c1 x (List.mem_of_getElem? e)) (back x.2) (shown steps 0 r u j (move x.1, x.2) (by rw [same, List.getElem?_map, e]; rfl))⟩

omit rt in
theorem merged_at {st : List ℕ} (nd : st.Nodup) (lt : ∀ c ∈ st, c < memoryWords) (g J x) : ∀ j < st.length, (merged st g J x).getD (1 + st.getD j 0) 0 = (g (feed st x)).getD (1 + j) 0 := fun j hj => by
  have m := List.getElem_mem hj
  rw [merged, List.getD_eq_getElem _ _ hj, Nat.add_comm 1, List.getD_cons_succ, getD_range (lt _ m), if_pos m, nd.idxOf_getElem]

/-- Functions outside that give h k. -/
def outside (n : ℕ) (h : ℕ → List W → List W) (control : W) : Edge.Outside := fun name args m =>
  match args with
  | [.ptr p, .ptr q] => ((List.range n).find? fun k => name == (pieceSum k 0).name).map fun k => (.unset, m.write q (cellsFor (h k (wordsAt m p (1 + memoryWords)))))
  | _ => some (.int control.toNat, m)
def named (n : ℕ) : Bool := (List.range n).all fun k => (List.range n).find? (fun j => (pieceSum k 0).name == (pieceSum j 0).name) == some k

omit rt in
theorem named_all (n : ℕ) : named n = true := List.all_eq_true.2 fun k hk => beq_iff_eq.2 (List.find?_range_eq_some.2
  ⟨by simp, hk, fun j hj => by simpa [pieceSum, toString, Nat.repr_inj] using hj.ne'⟩)

omit rt in
theorem outside_serves {i h control} (n : named (D.pieces i).length) (l : ∀ k x, (h k x).length = 1 + memoryWords) : Serving (outside (D.pieces i).length h control) D i h control := by
  refine ⟨fun k hk m args x I _ => ?_, fun m args x I _ => ?_⟩
  · obtain ⟨p, q, rfl, e, t⟩ := put rfl rfl I
    obtain ⟨a, b, c⟩ := t _ (l k x)
    exact ⟨_, _, by simp only [outside, beq_iff_eq.1 (List.all_eq_true.1 n k (List.mem_range.2 hk)), Option.map_some, e], a, b, _, by simp [pieceSum], c, rfl⟩
  · match args, I with
    | [], _ => exact ⟨_, m, rfl, rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, [], by simp [controlSum, Edge.Val.nat], rfl, _, rfl⟩

end NistP.Small.Prep
