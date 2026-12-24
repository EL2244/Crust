import HashSignerSecurity.SignatureTable
/-! Descent: an accepted signature whose last call gives V at the top leaves the table V at a second preimage, at a hidden chain value, or meets all selected leaves. Any k, V, Z. -/
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits
open ChainSigSet (kL ad)
open WordSigSet (L Lay Sig lo flat pair keyI msgI one tg digit cut slack sumOk win ends run draw adW adF stepI secI flat_inj digit3 digit_gt put_inj put_ok cut_low grind_ok)
variable {c : Cf} {S : WordSigSet.Set} {k : List K → Dg} {V : Addr → Dg} {Z : Sc → L K} {C : List (List K)}
variable (c S k V Z C) in
/-- a call in C meets the public value of the table at T -/
def Met (T : Addr) (M : List (L K)) : Prop := ok S T ∧ M.length = (kids S T).length ∧ enc c T M ∈ C ∧ ¬ hid S V (.inl T) ∧ hit S V T (k (enc c T M))
variable (c S k V Z C) in
def NoIn : Prop := ∀ T M, Met c S k V C T M → M = ms S V Z T
variable (c S k V C) in
def Edge : Prop := ∃ l b i p x, Met c S k V C (.ch l b i p) [x] ∧ dgt S V l b i ≤ p
def lv (a : ℕ) (fb : List Bool) (i : ℕ) : List Bool := (fb.drop (i * a)).take a
theorem flat_app (a b : List (L K)) : flat (a ++ b) = flat a ++ flat b := List.flatMap_append
theorem flat_cut (n) (e : List (L K)) : (flat e).take (3 * n) = flat (e.take n) ∧ (flat e).drop (3 * n) = flat (e.drop n) := by
  by_cases h : n ≤ e.length
  · exact List.append_inj ((List.take_append_drop ..).trans (by rw [← flat_app, List.take_append_drop])) (by simp [flat_len])
  · rw [List.take_of_length_le (by rw [flat_len]; omega), List.drop_of_length_le (by rw [flat_len]; omega), List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]; exact ⟨rfl, rfl⟩
theorem pair_eq (a : K × K) (b x s) : pair (kL c) a b x s = a.1 :: a.2 :: flat (if b then [s, x] else [x, s]) := by cases b <;> rfl
/-- the state after a climb is an address and a pair -/
theorem climb_form {adr} : ∀ ss s bs j w, ss.length < bs.length → ∃ M : List (L K), M.length = 2 ∧
    climb c k adr j w bs (s :: ss) = (adr (j + ss.length + 1) (bs.drop (ss.length + 1))).1 :: (adr (j + ss.length + 1) (bs.drop (ss.length + 1))).2 :: flat M
  | [], s, b :: bs, j, w, _ => ⟨if b then [s, th k w] else [th k w, s], by cases b <;> rfl, by cases bs <;> exact pair_eq ..⟩
  | t :: ss, s, b :: bs, j, w, h => by simpa only [climb, Nat.add_assoc, Nat.add_comm 1, List.length_cons, List.drop_succ_cons] using climb_form ss t bs (j + 1) (pair (kL c) (adr (j + 1) bs) b (th k w) s) (by simpa using h)
theorem climb_desc {adr n} {G : ℕ → List Bool → Addr} (N : NoIn c S k V Z C) (g : ∀ j b, j + 1 + List.length b = n → ok S (G (j + 1) b) ∧ kids S (G (j + 1) b) = duo (G j) b ∧
      (∀ M, enc c (G (j + 1) b) M = (adr (j + 1) b).1 :: (adr (j + 1) b).2 :: flat M) ∧ ∀ o, b ≠ [] → lo o = lo (V (G (j + 1) b)) → ¬ hid S V (.inl (G (j + 1) b)) ∧ hit S V (G (j + 1) b) o) :
    ∀ ss s bs j w, j + bs.length = n → ss.length < bs.length → climbC c k adr j w bs (s :: ss) ⊆ C →
    (climb c k adr j w bs (s :: ss)).drop 2 = flat ((duo (G (j + ss.length)) (bs.drop (ss.length + 1))).map (cv V Z)) → w ∈ C ∧ th k w = lo (V (G j bs))
  | ss, s, b :: bs, j, w, e, l, m, h => by
    have m := List.cons_subset.1 m
    suffices (if b then [s, th k w] else [th k w, s]) = (duo (G j) bs).map (cv V Z) from ⟨m.1, by cases b <;> simp [duo, cv] at this <;> simp [this]⟩
    rw [climb, pair_eq] at h; rw [pair_eq] at m
    cases ss with
    | nil => exact flat_inj (by cases bs <;> exact h)
    | cons t ss =>
      obtain ⟨a, u, v, y⟩ := g j bs (by simp at e; omega)
      have := climb_desc N g ss t bs (j + 1) _ (by simp at e; omega) (by simpa using l) m.2 (by simpa only [Nat.add_assoc, Nat.add_comm 1, List.length_cons, List.drop_succ_cons] using h)
      rw [← v] at this; rw [← u]
      exact N _ _ ⟨a, by rw [u]; cases b <;> rfl, this.1, y _ (by rintro rfl; simp at l) this.2⟩
theorem run_desc {l b i} (N : NoIn c S k V Z C) (E : ¬ Edge c S k V C) (o : ok S (.ch l b i 0)) : ∀ a ≤ 3, ∀ u, runC c k l b (tg i) a u ⊆ C → run (step c k l b · · (tg i)) a u = lo (V (.ch l b i 0)) →
    a ≤ dgt S V l b i ∧ u = cv V Z (xc l b i a)
  | 0, _, _, _, e => ⟨Nat.zero_le _, e⟩
  | p + 1, h, u, m, e => by
    have m := List.cons_subset.1 m; have := run_desc N E o p (by omega) _ m.2 e
    rw [xc, if_pos (by omega)] at this
    have q : Met c S k V C (.ch l b i p) [u] := ⟨⟨o.1, o.2.1, o.2.2.1, by omega⟩, rfl, m.1, fun z => Nat.not_lt.2 this.1 z.1, nofun, this.2⟩
    exact ⟨Nat.lt_of_not_le fun z => E ⟨_, _, _, _, _, q, z⟩, (List.cons.inj (N _ _ q)).1⟩
variable (S) in
/-- the pair that layer n - 1 signs (n = 0: the pair under the key) -/
def pk (n : ℕ) (b : List Bool) : List Ce := if n = S.hs.length then [.inl (.fk b false), .inl (.fk b true)] else duo (.nd n (S.hs.getD n 0 - 1)) b
variable (F : Fit S)
include F
theorem shape_step {y : Lay K} {r : List (Lay K)} {bs : List Bool} (e : (y :: r).map (·.path.length) = (S.hs.take (y :: r).length).reverse) (f : bs.length = (S.hs.take (y :: r).length).sum) :
    r.length < S.hs.length ∧ bs.length = nl S r.length ∧ r.map (·.path.length) = (S.hs.take r.length).reverse ∧ (bs.drop y.path.length).length = (S.hs.take r.length).sum ∧
    ∃ s ss, y.path = s :: ss ∧ ss.length < bs.length ∧ S.hs.getD r.length 0 = ss.length + 1 := by
  have n : r.length < S.hs.length := by have := congrArg List.length e; simp at this; omega
  have f1 := f; have h := F.h _ n
  rw [List.length_cons, List.take_add_one, List.getElem?_eq_getElem n] at e f1
  simp only [Option.toList, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.cons.injEq, List.sum_append, List.sum_cons, List.sum_nil] at e f1
  rw [show S.hs.getD r.length 0 = y.path.length by simp [n, e.1]] at h ⊢
  refine ⟨n, f, e.2, by simp; omega, ?_⟩
  cases p : y.path with
  | nil => simp [p] at h
  | cons s ss => exact ⟨_, _, rfl, by simp [p] at e; omega, rfl⟩
theorem top_form {n} {b : List Bool} (h : S.hs.getD 0 0 = n + 1) (f : b.length = 0) : adW c 0 (n + 1) b = hd c (top S) ∧ kids S (top S) = pk S 0 b := by
  obtain rfl := List.length_eq_zero_iff.1 f
  rw [top, pk, if_neg (by simpa [eq_comm] using F.ne), h]; exact ⟨rfl, rfl⟩
attribute [local irreducible] sumOk WordSigSet.grind in
theorem walk_desc {ak} : ∀ ys bs (a : K × K) (M : List (L K)), M.length = 2 → ys.map (·.path.length) = (S.hs.take ys.length).reverse → ys.all (·.vs.length == S.v) → (ys.map (·.ctr)).all (· &&& 0xffffffff == 0) →
    bs.length = (S.hs.take ys.length).sum → (ys = [] → a = hd c (top S) ∧ kids S (top S) = pk S 0 bs) → walkC c k S.v S.d ys bs (a.1 :: a.2 :: flat M) ⊆ C → walk c k S.v S.d ys bs (a.1 :: a.2 :: flat M) = some ak →
    (∃ M, M.length = (kids S (top S)).length ∧ enc c (top S) M ∈ C ∧ k (enc c (top S) M) = ak) ∧ (ak = V (top S) → NoIn c S k V Z C → ¬ Edge c S k V C → M = (pk S ys.length bs).map (cv V Z))
  | [], bs, a, M, n, _, _, _, _, t, m, e => by
    obtain ⟨rfl, t'⟩ := t rfl
    have l : M.length = (kids S (top S)).length := by rw [n, t', pk]; split <;> rfl
    have q : enc c (top S) M ∈ C ∧ k (enc c (top S) M) = ak := by rw [enc, show tl (top S) = [] from rfl, List.append_nil]; exact ⟨m (.head _), Option.some.inj e⟩
    exact ⟨⟨M, l, q⟩, fun z N _ => t' ▸ N _ _ ⟨ok_top F, l, q.1, id, fun _ => q.2.trans z, congrArg lo (q.2.trans z)⟩⟩
  | y :: r, bs, a, M, n, e, v, s, f, _, m, w => by
    obtain ⟨l, f, e1, f1, s0, ss, p, q, h⟩ := shape_step F e f
    simp only [walkC, walk, Option.ite_none_right_eq_some, List.cons_subset, List.append_subset, List.all_cons, List.map_cons, Bool.and_eq_true, p] at m w v s f1
    generalize hm : msg c k S.v S.d r.length bs (a.1 :: a.2 :: flat M) y.ctr = μ at m w
    generalize he : ends (step c k r.length bs) μ y.vs = ε at m w
    have ln : ε.length = S.v := by rw [← he, ← beq_iff_eq.1 v.1]; simp [ends]
    obtain ⟨M1, n1, u⟩ := climb_form (c := c) (k := k) (adr := adW c r.length) ss s0 bs 0 (two c k r.length bs ε) q
    have ih := walk_desc r _ _ M1 n1 e1 v.2 s.2 f1 (by rintro rfl; rw [Nat.zero_add]; exact top_form F h f1) (u ▸ m.2.2.2.2) (u ▸ w.2)
    refine ⟨ih.1, fun z N E => ?_⟩
    have ih := ih.2 z N E; rw [pk, if_neg (by omega), h] at ih
    have ov := F.v
    have t := climb_desc (G := .nd r.length) (n := bs.length) N (fun j b g => ⟨⟨l, by omega⟩, rfl, fun _ => by simp [enc, hd, tl], fun o x y => ⟨id, fun z => (x (Addr.nd.inj z).2.2).elim, y⟩⟩) ss s0 bs 0 _ (by omega) q m.2.2.2.1 (by rw [u, ih, Nat.zero_add]; rfl)
    have e2 : two c k r.length bs ε = enc c (.nd r.length 0 bs) (th k (one (kL c) r.length bs ε) :: ε.drop 39) := by simp only [two, enc, tl, List.append_nil, (flat_cut 39 ε).2]; rfl
    have e3 : one (kL c) r.length bs ε = enc c (.lf r.length bs) (ε.take 39) := by simp only [one, enc, tl, List.append_nil, (flat_cut 39 ε).1]; rfl
    rw [e2] at t
    have t := List.cons.inj (N (.nd ..) _ ⟨⟨l, by omega⟩, by simp [kids, endsA, ln], t.1, id, fun z => by simp [(Addr.nd.inj z).2.2] at q, t.2⟩)
    rw [e3] at t m
    have t0 := N (.lf ..) _ ⟨⟨l, f⟩, by simp [kids, endsA, ln], m.2.2.1, id, nofun, t.1⟩
    have t : ε = (endsA S r.length bs).map (cv V Z) := by rw [← List.take_append_drop 39 ε, t0, t.2, ms, kids, ← List.map_append, List.take_append_drop]
    have le : (List.range S.v).any (fun i => dgt S V r.length bs i < digit μ i) = false := List.any_eq_false.2 fun i x => by
      have x := List.mem_range.1 x; have x1 : i < y.vs.length := by rw [beq_iff_eq.1 v.1]; exact x
      have := (run_desc N E (i := i) ⟨l, f, x, by omega⟩ _ (digit3 μ i) y.vs[i] (fun _ z => m.2.1 (List.mem_flatMap.2 ⟨(y.vs[i], i), by simp [List.mem_zipIdx_iff_getElem?], z⟩))
        (by simpa [ends, endsA, x, x1, cv] using congrArg (·[i]?) (he.trans t))).1
      simpa using this
    have lw : WordSigSet.Low (S.v - 65 + 1) μ := hm ▸ (put_ok (by omega) (cut_low ..) _ _).1
    refine N (.dg r.length bs y.ctr) M ⟨⟨l, f, s.1⟩, by rw [n, kids]; split <;> rfl, by simpa [enc, tl, hd, msgI] using m.1, id, ?_⟩
    rw [dgt] at le
    cases g : gs S V r.length bs with
    | none =>
      have p0 : WordSigSet.tot Leaf.Z = 0 := by decide
      rw [g] at le; have := digit_gt (y0 := Leaf.Z) ov.1 lw w.1 (by omega) le; have := F.d
      have s := w.1; rw [‹μ = _›] at s; simp only [sumOk, p0, beq_iff_eq] at s; omega
    | some t0 =>
      have g1 := (grind_ok g).1; simp only [sumOk, Bool.and_eq_true, beq_iff_eq] at g1; rw [g] at le
      refine ⟨t0, g, .trans ?_ (put_inj (cut_low ..) (cut_low ..) (hm.trans (digit_gt ov.1 lw w.1 (Nat.le_of_eq g1.1) le)))⟩
      simp only [enc, tl, List.append_nil]; rfl
theorem trees_desc {ib} (o : List.length ib = S.hs.sum) : ∀ (l : List (L K × List (L K))) n i fb, l.map (·.2.length) = .replicate n S.a → n * S.a ≤ fb.length → i + n ≤ S.k → treesC c k S.a ib i fb l ⊆ C →
    ∃ Ms : List (List (L K)), Ms.map List.length = .replicate n 2 ∧ trees c k S.a ib i fb l = Ms.map flat ∧ (NoIn c S k V Z C →
      Ms.flatten = ((List.range' i n).map fun i => (duo (.fn ib i (S.a - 1)) []).map (cv V Z)).flatten → ∀ t < n, ∃ x, Met c S k V C (.fn ib (i + t) 0 (lv S.a fb t)) [x])
  | [], 0, _, _, _, _, _, _ => ⟨[], rfl, rfl, fun _ _ => nofun⟩
  | (x, []) :: l, n + 1, _, _, s, _, _, _ => by have := F.a; have : 0 = S.a := (List.cons.inj s).1; omega
  | (x, s0 :: ss) :: l, n + 1, i, fb, s, h, g, m => by
    have s := List.cons.inj s; have s1 : ss.length + 1 = S.a := s.1; rw [Nat.succ_mul] at h
    have p : (fb.take S.a).length = S.a := by simp; omega
    have m := List.append_subset.1 m
    obtain ⟨Ms, a, b, ih⟩ := trees_desc o l n (i + 1) (fb.drop S.a) s.2 (by simp; omega) (by omega) m.2
    obtain ⟨M, n1, u⟩ := climb_form (c := c) (k := k) (adr := adF c ib i) ss s0 (fb.take S.a) 0 (secI c ib i (fb.take S.a) x) (by omega)
    refine ⟨M :: Ms, by rw [List.map_cons, a, n1]; rfl, by rw [trees, b, u]; rfl, fun N e t z => ?_⟩
    have e := List.append_inj e n1
    cases t with
    | succ t => simpa only [lv, List.drop_drop, Nat.succ_mul, Nat.add_assoc, Nat.add_comm 1, Nat.add_comm S.a] using ih N e.2 t (by omega)
    | zero =>
      have t := climb_desc (G := .fn ib i) (n := S.a) N (fun j b g => ⟨⟨o, by omega, by omega⟩, rfl, fun _ => by simp [enc, hd, tl], fun o _ y => ⟨id, nofun, y⟩⟩) ss s0 _ 0 _ (by omega) (by omega) m.1
        (by rw [u, e.1, List.drop_of_length_le (l := fb.take S.a) (by omega), Nat.zero_add, ← s1]; rfl)
      rw [show lv S.a fb 0 = fb.take S.a by simp [lv]]
      exact ⟨x, ⟨o, by omega, by omega⟩, rfl, t.1, id, nofun, t.2⟩
theorem draw_len (y) : (draw S y).1.length = S.hs.sum ∧ (draw S y).2.length = 256 := ⟨by have := F.ix; simp [draw, ChainSigSet.bitsOf]; omega, by simp [draw, ChainSigSet.bitsOf]⟩
theorem descent {ak y g} (h : ver c k S ak y g) (m : verC c k S y g ⊆ C) : (g.r.d &&& 0xffffffff == 0) ∧ zero S y ∧
    (∃ M, M.length = (kids S (top S)).length ∧ enc c (top S) M ∈ C ∧ k (enc c (top S) M) = ak) ∧
    (ak = V (top S) → NoIn c S k V Z C → ¬ Edge c S k V C → ∀ i < S.k, ∃ x, Met c S k V C (.fn (draw S y).1 i 0 (lv S.a (draw S y).2 i)) [x]) := by
  simp only [ver, Sig.shape, Sig.ctrs, List.all_cons, Bool.and_eq_true, verC, List.cons_subset, List.append_subset] at h m
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, c0, s4⟩, z0⟩, e⟩ := h
  have s2 := beq_iff_eq.1 s2; have f := draw_len F y; have := F.fb
  have n : g.lays.length = S.hs.length := by simpa using congrArg List.length s2
  obtain ⟨Ms, a, b, t⟩ := trees_desc (V := V) (Z := Z) F f.1 _ _ 0 _ (beq_iff_eq.1 s1) (by omega) (by omega) m.1
  have w := walk_desc (V := V) (Z := Z) F _ _ (0, 0) [_, _] rfl (by rw [n, List.take_length, s2]) s3 s4 (by rw [n, List.take_length, f.1])
    (fun e => (F.ne (List.length_eq_zero_iff.1 (by rw [← n, e]; rfl))).elim) m.2.2.2 (beq_iff_eq.1 e)
  simp only [Nat.zero_add] at t
  refine ⟨c0, z0, w.1, fun z N E => t N ?_⟩
  have w := w.2 z N E; rw [pk, if_pos n] at w; have w := List.cons.inj w
  have q : ∀ (r : Bool) (u : List (List (L K))), keyI (kL c) (draw S y).1 r.toNat (u.map flat) = enc c (.fk (draw S y).1 r) u.flatten := fun r u => by
    simp only [keyI, enc, tl, hd, List.append_nil, flat, List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_map]; rfl
  rw [b, ← List.map_take, ← List.map_drop] at m w
  have l : Ms.map List.length = (prsA S (draw S y).1).map List.length := by simp [a, prsA, duo, Function.comp_def]
  have w0 := N (.fk _ false) _ ⟨f.1, by simp only [kids, Bool.false_eq_true, ite_false, List.length_flatten, List.map_take, l], q false _ ▸ m.2.1, id, nofun, q false _ ▸ w.1⟩
  have w1 := N (.fk _ true) _ ⟨f.1, by simp only [kids, ite_true, List.length_flatten, List.map_drop, l], q true _ ▸ m.2.2.1, id, nofun, q true _ ▸ (List.cons.inj w.2).1⟩
  rw [← List.take_append_drop 13 Ms, List.flatten_append, w0, w1, ms, ms, ← List.map_append]
  simp only [kids, ite_true, Bool.false_eq_true, ite_false, ← List.flatten_append, List.take_append_drop, List.map_flatten, prsA, List.map_map, List.range_eq_range']; rfl
end QuantumVerifier
#print axioms QuantumVerifier.descent
