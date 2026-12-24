import NistP.GoSmall.Asm.Double
/-! # steps384 and steps521 -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Trace Trace.Trios SmallBase
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {env : Env} {p : Program} {m : ℕ} {K : Kind} {table : Trie Fn} {c : String} {width : ℕ} {range : ℕ → List (ℤ × ℤ)}

/-- The state of a step, with the y of the column before. -/
def turnAt (u : Turn (ZMod m)) (y : ZMod m) : Known m :=
  [(.plane 0 16, 17, u.z), (.plane 0 10, 17, u.e), (.plane 0 12, 17, u.X), (.plane 0 15, 17, u.w - y * u.e), (.plane 0 13, 17, u.b), (.plane 0 17, 17, (u.b - u.X) * (u.b - u.X))]
def rounds (K : Kind) (turn : ℕ) (backs : List ℕ) (l : Known m) : ℕ → Known m
  | 0 => l
  | i + 1 => next (K.stepsRound turn backs i) (fun _ => 17) (fun f => formula (f - K.fns)) (rounds K turn backs l i)

theorem stepsHead_eval (w : W) (a x y n : ℕ) : (total Kind.stepsHead).fn 0 [w, .ofNat 64 a, .ofNat 64 x, .ofNat 64 y, .ofNat 64 n] =
    [w, w + .ofNat 64 (8 * (192 + a)), w + .ofNat 64 (8 * (192 + x + n)), w + .ofNat 64 (8 * (192 + y + n)), .ofNat 64 n] := by
  have e (i) : w + .ofNat 64 (8 * (192 + i)) = w + .ofNat 64 1536 + Op.eval .shl (.ofNat 64 i) 3 0 := by rw [shl3, plus, Nat.mul_add]
  rw [Nat.add_assoc 192 x, Nat.add_assoc 192 y, e, e, e, BitVec.ofNat_add x, BitVec.ofNat_add y]
  simp only [total, Kind.stepsHead, Kind.o, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.foldl, List.map, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
  simp; exact ⟨rfl, rfl, rfl⟩

theorem rounds_known {turn backs} (u : Turn (ZMod m)) (a v y : ZMod m) (i) (hi : i < 6) : ∀ x ∈ (K.stepsRound turn backs i).pieces,
    x.ins.map (fun e => ((rounds K turn backs (turnAt u a ++ [(.plane 1 0, 16, v), (.plane 2 0, 16, y)]) i).lookup e).map (·.1)) = (classes (x.fn - K.fns)).map some := by
  interval_cases i <;> simp only [Kind.stepsRound, Kind.products, Kind.stepping, List.getD_cons_succ, List.getD_cons_zero, List.zipIdx, List.map, List.forall_mem_cons, Nat.add_assoc, Nat.add_sub_cancel_left] <;>
    exact ⟨rfl, rfl, rfl, nofun⟩

theorem steps_next {turn backs} (u : Turn (ZMod m)) (a x v y : ZMod m) (h : u.b = x * u.z) :
    ∀ e ∈ turnAt ((ring m).turn u a (x, y) v) y, e ∈ rounds K turn backs (turnAt u a ++ [(.plane 1 0, 16, v), (.plane 2 0, 16, y)]) 6 := by
  simp only [rounds, Kind.stepsRound, Kind.products, Kind.stepping, List.getD_cons_succ, List.getD_cons_zero, List.zipIdx, List.map, Nat.add_assoc, Nat.add_sub_cancel_left, next]
  let Y := u.w - a * u.e
  let hh := (u.b - u.X) * (u.b - u.X)
  let d := (u.b - u.X) * Y
  let r := y * u.e - Y
  let q := 2 * d * hh
  let E := r ^ 2 - 4 * ((u.b + 2 * u.X) * hh)
  let k := r * E + 2 * q
  let e := u.e * E * E ^ 2
  let X := u.b * E ^ 2 + 4 * (k * d)
  let b := v * u.z * E ^ 2
  show ∀ t ∈ _, t ∈ [(El.plane 0 15, 17, 2 * ((2 * ((k + 2 * q) * Y) + E ^ 2) * k) - y * e), (.plane 0 16, 17, u.z * E ^ 2), (.plane 0 17, 17, (b - X) ^ 2),
    (.plane 0 12, 17, X), (.plane 0 13, 17, b), (.plane 0 14, 17, _), (.plane 0 9, 17, _), (.plane 0 10, 17, e)] ++ _
  have put {l r : Known m} (i : ℕ) {a c v w} (e : l[i]? = some (a, c, v)) (q : w = v) : (a, c, w) ∈ l ++ r := List.mem_append_left _ (q ▸ List.mem_of_getElem? e)
  simp only [turnAt, List.forall_mem_cons]
  refine ⟨put 1 rfl ?_, put 7 rfl ?_, put 3 rfl ?_, put 0 rfl ?_, put 4 rfl ?_, put 2 rfl ?_, nofun⟩ <;> simp only [Ops.turn, Ops.dbl, ring, X, b, e, k, E, q, r, d, hh, Y, h] <;> ring

theorem addends_far {i w} (L9 : K.limbs ≤ 9) (h : 36 ≤ i) : (K.addends w).all fun r => !r.2.2 || i < r.1 || r.2.1 ≤ i := List.all_eq_true.2 fun r hr => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
  have := List.mem_range.1 hk; simp; omega

theorem steps_ok (hl : Loaded env p) (hF : Inlines (meaning table) table) {label entry turn backs} (lab : p.labels.lookup label = some entry) (L9 : K.limbs ≤ 9)
    (h : ∀ S ∈ K.stepsAt entry turn backs, S.Passes p table) (M : ∀ i < 26, Maps (vector c K.limbs width range) m ((meaning table).fn (K.fns + i)) (classes i) 17 (formula i))
    (Z : (vector c K.limbs width range).Holds m 21 (.replicate K.limbs 0) 0) : Performs env p label (abi K.sve) (vector c K.limbs width range) m "steps" := by
  set V := vector c K.limbs width range with hV
  have h0 := h _ (.head _)
  have hr (i) (hi : i < 6) := h (K.stepsRound turn backs i) (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hi))))
  have h4 := h (K.stepsAgain turn backs) (.tail _ (List.mem_append_right _ (.head _)))
  have h5 := h (K.stepsBack backs) (.tail _ (List.mem_append_right _ (.tail _ (.head _))))
  let a (g : Shown) := g.args.getD 0 0
  let xs (g : Shown) := g.args.getD 1 0
  let ys (g : Shown) := g.args.getD 2 0
  let n (g : Shown) := g.args.getD 3 0
  let z (g : Shown) (r : ℕ) := g.at V.size fun | 0 => 192 + a g | 1 => 191 + xs g + r | _ => 192 + ys g + r
  let C := Called env p (abi K.sve) V "steps" entry
  have task {g x} (k : C g x) : g.args = [a g, xs g, ys g, n g] ∧ steps K.limbs (a g) (xs g) (ys g) (n g) = some x.2 := by
    have := k.task
    obtain ⟨_, _, _, l⟩ := g
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> first | exact ⟨rfl, this⟩ | cases this
  have facts {g x} (k : C g x) : (1 ≤ n g ∧ 1 ≤ xs g ∧ a g + 24 ≤ 668 ∧ xs g + n g ≤ 668 ∧ ys g + n g ≤ 668 ∧ (a g + 24 ≤ xs g - 1 ∨ xs g - 1 + (n g + 1) ≤ a g) ∧ (a g + 24 ≤ ys g ∨ ys g + n g ≤ a g)) ∧
      (∀ i, 36 ≤ i → i < 186 → i ∈ x.2.written) ∧ (∀ k < K.limbs, ∀ j < 24, 192 + 680 * k + (a g + j) ∈ x.2.written) ∧ (∀ k < K.limbs, ∀ j < 3, 4 * k + j ∈ x.2.written) ∧
      (∀ i ∈ x.2.written, i < 186 ∨ ∃ k < K.limbs, ∃ j < 24, i = 192 + 680 * k + (a g + j)) ∧
      (∀ k < K.limbs, ∀ j ≤ n g, 192 + 680 * k + (xs g - 1 + j) ∈ x.2.sources) ∧ ∀ k < K.limbs, ∀ j < n g, 192 + 680 * k + (ys g + j) ∈ x.2.sources := by
    obtain ⟨b, e⟩ := Option.ite_none_right_eq_some.1 (task k).2
    cases e' : x.2; rw [e'] at e; cases e
    simp only [Trios.apart, Bool.or_eq_true, decide_eq_true_eq] at b
    have src {y : Trace.Src} {l more i} (hy : y ∈ l) (hi : i ∈ y.cells) : i ∈ ((chained (.ahead (n g)) l ([16, 10, 12, 15, 13, 17].map fun i => el K.limbs (a g + i) 17) ++ more).flatMap (·.2.srcs)).flatMap (·.cells) :=
      List.mem_flatMap.2 ⟨y, List.mem_flatMap.2 ⟨_, List.mem_append_left _ (.head _), hy⟩, hi⟩
    refine ⟨b, fun i u v => List.mem_append_left _ (List.mem_append_left _ (spills_mem u v)), fun k hk j hj => ?_, fun k hk j hj => ?_, fun i hi => ?_,
      fun k hk j hj => src (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hj))))) (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩),
      fun k hk j hj => src (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hj))) (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)⟩
    · by_cases q : j ∈ [16, 10, 12, 15, 13, 17]
      · exact List.mem_append_right _ (chained_mem (cl := 17) (List.mem_map_of_mem q) hk)
      · refine List.mem_append_left _ (List.mem_append_right _ (lost_mem (List.mem_map_of_mem ?_) hk))
        revert q; interval_cases j <;> decide
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem (a := j) ?_)), List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩)
      interval_cases j <;> decide
    · have e {j cl} (hj : j < 24) (h : i ∈ (el K.limbs (a g + j) cl).cells) : i < 186 ∨ ∃ k < K.limbs, ∃ j < 24, i = 192 + 680 * k + (a g + j) := by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h; exact .inr ⟨k, List.mem_range.1 hk, j, hj, rfl⟩
      simp only [Task.written, List.mem_append, List.mem_flatMap, lost, chained, List.mem_map, addend] at hi
      rcases hi with (hi | ⟨_, ⟨j, hj, rfl⟩, hi⟩) | ⟨_, ⟨y, hy, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, rfl⟩, hi⟩
      · exact .inl (List.mem_range'_1.1 hi).2
      · exact e (by revert hj; simp; omega) hi
      · obtain ⟨j, hj, q⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hy)
        exact e (j := j) (by revert hj; simp; omega) (q ▸ hi)
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
        have := List.mem_range.1 hk; simp at hj; exact .inl (by omega)
  have sz : 190 + 680 * K.limbs ≤ V.size := by simp only [hV, vector]; omega
  let S0 := K.seg 0 default
  let Left (g : Shown) (x : State × Task) (Q : (ℕ → ZMod m) → (ℕ → ZMod m) → Turn (ZMod m) → Prop) (r : ℕ) := ∀ (X Y : ℕ → ZMod m) (q : Turn (ZMod m)),
    (∀ j ≤ n g, V.Holds m 16 ((el K.limbs (xs g - 1 + j) 16).cells.map (word x.1.mem g.w)) (X j)) → (∀ j < n g, V.Holds m 16 ((el K.limbs (ys g + j) 16).cells.map (word x.1.mem g.w)) (Y j)) →
    q.b = X (n g) * q.z → Has V S0 (z g 0) x.1 (turnAt q (Y (n g))) → ∃ u, Chain.steps (ring m) X Y (n g) q = Chain.steps (ring m) X Y r u ∧ u.b = X r * u.z ∧ Q X Y u
  let State' (g : Shown) (s : State) (r : ℕ) (_ Y : ℕ → ZMod m) (u : Turn (ZMod m)) := Has V S0 (z g 0) s (turnAt u (Y r))
  let Turning (g : Shown) (x : State × Task) (s : State) (r : ℕ) := C g x ∧ Mid env p K.sve V g x s ∧ s.rip = env.sym (.code turn) ∧
    [4, 5, 6, 7].map (fun i => s.reg (A64.xLoc i)) = [g.w + .ofNat 64 (8 * (192 + a g)), g.w + .ofNat 64 (8 * (192 + xs g + r)), g.w + .ofNat 64 (8 * (192 + ys g + r)), .ofNat 64 r] ∧ Left g x (State' g s r) r
  let Parked (g : Shown) (s : State) (r : ℕ) := (∀ e ∈ Kind.parked, (z g r).Is env [] e.2 ((z g r).get s e.1)) ∧ word s.mem g.w 183 = .ofNat 64 (r + 1)
  let In (g : Shown) (x : State × Task) (s : State) (r i : ℕ) := r < n g ∧ C g x ∧ Mid env p K.sve V g x s ∧ s.rip = env.sym (.code (backs.getD i 0)) ∧ Parked g s r ∧
    (i = 5 → ∀ k < K.limbs, word s.mem g.w (4 * k + 1) = 0 ∧ word s.mem g.w (4 * k + 2) = 0) ∧
    Left g x (fun X Y u => Has V S0 (z g r) s (rounds K turn backs (turnAt u (Y (r + 1)) ++ [(.plane 1 0, 16, X r), (.plane 2 0, 16, Y r)]) (i + 1))) (r + 1)
  have wins (i) (hi : i < 6) (v) (hv : v ∈ (K.stepsRound turn backs i).wins) : v.lo < v.hi ∧ (v.b = 0 ∧ v.hi ≤ 24 ∨ v = ⟨1, 0, 1, false⟩ ∨ v = ⟨2, 0, 1, false⟩) := by
    have : (K.stepsRound turn backs i).wins.all fun v => v.lo < v.hi && (v.b == 0 && v.hi ≤ 24 || (v == ⟨1, 0, 1, false⟩ || v == ⟨2, 0, 1, false⟩)) := by interval_cases i <;> rfl
    simpa using List.all_eq_true.1 this v hv
  have roundFits {g x i r} (k : C g x) (hi : i < 6) (hr : r < n g) : (K.stepsRound turn backs i).Fits (z g r).o 190 V.size := by
    have := (facts k).1
    refine ⟨sz, fun r hr => (List.mem_append.1 hr).elim (aside_fits · (by split <;> decide)) fun h => ?_, fun v hv => ?_, fun v hv w v' hv' e => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      have := List.mem_range.1 hk; dsimp only; omega
    · show _ ∧ _ ≤ 190 + 680 ∧ _
      obtain ⟨u, ⟨b, t⟩ | rfl | rfl⟩ := wins i hi v hv
      · rw [b]; simp only [z, Shown.at]; omega
      all_goals simp only [z, Shown.at]; omega
    · obtain ⟨u, ⟨b, t⟩ | rfl | rfl⟩ := wins i hi v hv <;> try cases w
      obtain ⟨u', ⟨b', t'⟩ | rfl | rfl⟩ := wins i hi v' hv'
      exacts [absurd (b.trans b'.symm) e, by simp only [z, Shown.at, b]; omega, by simp only [z, Shown.at, b]; omega]
  have roundSees {g x i r st j} (k : C g x) (hi : i < 6) (hr : r < n g) (v : (K.stepsRound turn backs i).Sees (z g r).o st j) : j ∈ x.2.written ∨ st = false ∧ (j ∈ x.2.sources ∨ j = 186) := by
    obtain ⟨f0, f1, f2, f3, -, f5, f6⟩ := facts k
    rcases v with ⟨r, hr, w, u, v⟩ | ⟨v, hv, w, k, hk, u, t⟩
    · rcases List.mem_append.1 hr with hr | hr
      · exact (aside_sees hr (by split <;> decide) w u v).imp (fun c => f1 j c.1 c.2) fun c => ⟨c.1, .inr c.2⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
        have := f3 k (List.mem_range.1 hk) (j - 4 * k) (by dsimp only at u v; omega)
        exact .inl (by rwa [show 4 * k + (j - 4 * k) = j by dsimp only at u; omega] at this)
    · obtain ⟨-, ⟨b, q⟩ | rfl | rfl⟩ := wins i hi v hv
      · rw [b] at u t; change 192 + a g + 680 * k + _ ≤ _ at u; change _ < 192 + a g + 680 * k + _ at t
        have := f2 k hk (j - (192 + a g + 680 * k)) (by omega)
        exact .inl (by rwa [show 192 + 680 * k + (a g + (j - (192 + a g + 680 * k))) = j by omega] at this)
      · change 191 + xs g + r + 680 * k + 0 ≤ _ at u; change _ < 191 + xs g + r + 680 * k + 1 at t
        exact .inr ⟨by simpa using w, .inl (by have := f5 k hk r hr.le; rwa [show 192 + 680 * k + (xs g - 1 + r) = j by omega] at this)⟩
      · change 192 + ys g + r + 680 * k + 0 ≤ _ at u; change _ < 192 + ys g + r + 680 * k + 1 at t
        exact .inr ⟨by simpa using w, .inl (by have := f6 k hk r hr; rwa [show 192 + 680 * k + (ys g + r) = j by omega] at this)⟩
  have near {x : State × Task} {st j} (v : j ∈ x.2.written ∨ st = false ∧ (j ∈ x.2.sources ∨ j = 186)) : x.2.Near j ∨ st = false ∧ j = 186 :=
    v.elim (.inl ∘ .inl) fun c => c.2.elim (fun c => .inl (.inr (.inl c))) fun d => .inr ⟨c.1, d⟩
  have wr {g x i r j} (k : C g x) (hi : i < 6) (hr : r < n g) (v : (K.stepsRound turn backs i).Sees (z g r).o true j) : j ∈ x.2.written := (roundSees k hi hr v).resolve_right (by simp)
  have far {i j} (hi : i < 6) (a : 180 ≤ j) (b : j < 184 ∧ 0 < i ∨ j = 186) : (K.stepsRound turn backs i).flats.all fun r => !r.2.2 || j < r.1 || r.2.1 ≤ j := by
    refine List.all_append.trans (Bool.and_eq_true_iff.2 ⟨?_, addends_far L9 (by omega)⟩)
    simp only [Kind.aside, List.all_cons, List.all_nil]; split <;> simp <;> omega
  have maps (i) (hi : i < 6) : ∀ x ∈ (K.stepsRound turn backs i).pieces, Maps V m ((meaning table).fn x.fn) (classes (x.fn - K.fns)) 17 (formula (x.fn - K.fns)) := fun x hx => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have : l.2 < 3 := by have := (List.mem_zipIdx hl).2.1; interval_cases i <;> simpa [Kind.stepping] using this
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; exact M _ (by omega)
  have zeros {g r s s'} (A : (K.stepsRound turn backs 5).After env (meaning table) (z g r) s s') (k) (hk : k < K.limbs) : word s'.mem g.w (4 * k + 1) = 0 ∧ word s'.mem g.w (4 * k + 2) = 0 :=
    ⟨A.left (word1 (4 * k + 1), .c 0) (.tail _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, .head _⟩)), A.left (word1 (4 * k + 2), .c 0) (.tail _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, .tail _ (.head _)⟩))⟩
  have parked {S : Seg} {g x r s s'} (d : Mid env p K.sve V g x s) (f : S.Fits (z g r).o 190 V.size) (A : S.After env (meaning table) (z g r) s s')
      (v : ∀ j, 180 ≤ j → j < 184 → S.flats.all fun r => !r.2.2 || j < r.1 || r.2.1 ≤ j) (k : Parked g s r) : Parked g s' r := by
    have e (j a b) := flat_spared (z := z g r) d.ok f A (i := j) (by omega) (v j a b)
    simp only [Parked, Kind.parked, List.forall_mem_cons] at k ⊢
    rw [e 180 (by decide) (by decide), e 181 (by decide) (by decide), e 182 (by decide) (by decide)]
    exact ⟨⟨k.1.1, k.1.2.1, k.1.2.2.1, nofun⟩, (e 183 (by decide) (by decide)).trans k.2⟩
  have old {g x s} (k : C g x) (d : Mid env p K.sve V g x s) {i cl} (hi : i < 668) (o : i < a g ∨ a g + 24 ≤ i) : (el K.limbs i cl).cells.map (word s.mem g.w) = (el K.limbs i cl).cells.map (word x.1.mem g.w) := by
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
    have hq := List.mem_range.1 hq; have := (facts k).1
    have ok := k.entry.ok.1
    simp only [abi, Abi.sp, if_true, k.sp, List.length_map] at ok
    refine d.mem.word ok (fun i hi => ?_) (show _ < V.size by omega) fun c => ?_
    · obtain u | ⟨_, _, _, _, rfl⟩ := (facts k).2.2.2.2.1 i hi <;> show _ < V.size <;> omega
    · obtain u | ⟨_, _, _, _, u⟩ := (facts k).2.2.2.2.1 _ c <;> omega
  have round {ι} (π : ι → Shown) (r : ι → ℕ) (i) (hi : i + 1 < 6) : Walk env (fun g => Seen env p (abi K.sve) (π g)) (fun g x s => In (π g) x s (r g) i) fun g x s => In (π g) x s (r g) (i + 1) := by
    refine (hr _ hi).walk hl hF (fun g => z (π g) (r g)) (fun _ => []) 190 ?_ ?_
    · rintro g x s ⟨t, k, d, rip, pk, -⟩
      refine ⟨⟨d.ok, d.aligned, rfl, Nat.le_add_left 1 _⟩, roundFits k hi t, rip, ?_, rfl, nofun, fun e h => touches h fun _ _ v => near (roundSees k hi t v)⟩
      exact List.forall_mem_cons.2 ⟨d.space.trans (BitVec.add_zero _).symm, List.forall_mem_cons.2 ⟨d.flag, pk.1⟩⟩
    · rintro g x s s' ⟨t, k, d, rip, pk, -, l⟩ A
      have f := roundFits k hi t
      refine ⟨t, k, d.next f A rfl (fun _ h => h) (.head _) (far hi (by decide) (.inr rfl)) fun _ => wr k hi t, A.rip, parked d f A (fun j a b => far hi a (.inl ⟨b, by omega⟩)) pk,
        fun e => zeros (e ▸ A), fun X Y q a b c e => (l X Y q a b c e).imp fun u hu => ⟨hu.1, hu.2.1, ?_⟩⟩
      exact Has.next (S := K.stepsRound turn backs (i + 1)) (cls := fun f => classes (f - K.fns)) hu.2.2 d.ok f A rfl (maps _ hi) (rounds_known _ _ _ _ _ hi)
  have body {ι} (π : ι → Shown) (r : ι → ℕ) : Walk env (fun g => Seen env p (abi K.sve) (π g)) (fun g x s => r g < n (π g) ∧ Turning (π g) x s (r g + 1)) fun g x s => In (π g) x s (r g) 5 := by
    refine Walk.trans (Q := fun g x s => In (π g) x s (r g) 0) ((hr 0 (by decide)).walk hl hF (fun g => z (π g) (r g)) (fun _ => []) 190 ?_ ?_)
      ((round π r 0 (by decide)).trans ((round π r 1 (by decide)).trans ((round π r 2 (by decide)).trans ((round π r 3 (by decide)).trans (round π r 4 (by decide))))))
    · rintro g x s ⟨t, k, d, rip, o, -⟩
      have := (facts k).1
      simp only [List.map, List.cons.injEq] at o
      refine ⟨⟨d.ok, d.aligned, rfl, Nat.le_add_left 1 _⟩, roundFits k (by decide) t, rip, ?_, rfl, nofun, fun e h => touches h fun _ _ v => near (roundSees k (by decide) t v)⟩
      simp only [Kind.stepsRound, if_true, List.forall_mem_cons]
      refine ⟨d.space.trans (BitVec.add_zero _).symm, d.flag, o.1.trans (BitVec.add_zero _).symm, o.2.1.trans (.trans ?_ (plus _ _ 16).symm), o.2.2.1.trans (.trans ?_ (plus _ _ 8).symm), nofun⟩ <;>
        exact congrArg (_ + BitVec.ofNat 64 ·) (by simp only [z, Shown.at]; omega)
    · rintro g x s s' ⟨t, k, d, rip, o, l⟩ A
      have f := roundFits k (i := 0) (by decide) t
      have := (facts k).1
      simp only [List.map, List.cons.injEq] at o
      refine ⟨t, k, d.next f A rfl (fun _ h => h) (.head _) (far (by decide) (by decide) (.inr rfl)) fun _ => wr k (by decide) t, A.rip,
        ⟨fun e he => ?_, (A.left (word1 183, .inp 0) (.tail _ (.head _))).trans o.2.2.2.1⟩, nofun, fun X Y q a b c e => (l X Y q a b c e).imp fun u hu => ⟨hu.1, hu.2.1, ?_⟩⟩
      · have := A.left e (.tail _ (.tail _ he))
        simp only [Kind.parked, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact this
      · refine Has.next (S := K.stepsRound turn backs 0) (cls := fun f => classes (f - K.fns)) (List.forall_mem_append.2 ⟨fun y hy => ?_, ?_⟩) d.ok f A rfl (maps _ (by decide)) (rounds_known _ _ _ _ 0 (by decide))
        · have := hu.2.2 y hy
          simp only [turnAt, List.mem_cons, List.not_mem_nil, or_false] at hy
          rwa [show ((K.stepsRound turn backs 0).places y.1).map ((z (π g) (r g)).get s) = (S0.places y.1).map ((z (π g) 0).get s) from ?_]
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (places_el (cl := 17) rfl (Nat.add_assoc ..)).trans (places_el (S := S0) (z := z (π g) 0) rfl (Nat.add_assoc ..)).symm
        · simp only [List.forall_mem_cons]
          rw [places_el (i := xs (π g) - 1 + r g) (cl := 16) rfl (by simp only [z, Shown.at]; omega), places_el (i := ys (π g) + r g) (cl := 16) rfl (by simp only [z, Shown.at]; omega)]
          have u1 := a _ t.le; have u2 := b _ t
          rw [← old k d (by omega) (by omega)] at u1 u2
          exact ⟨u1, u2, nofun⟩
  have turned {S : Seg} {g x r s s'} (k : C g x) (d : Mid env p K.sve V g x s) (f : S.Fits (z g r).o 190 V.size) (A : S.After env (meaning table) (z g r) s s') (w : S.wins = [])
      (l : Left g x (fun X Y u => Has V S0 (z g r) s (rounds K turn backs (turnAt u (Y (r + 1)) ++ [(.plane 1 0, 16, X r), (.plane 2 0, 16, Y r)]) 6)) (r + 1)) : Left g x (State' g s' r) r := fun X Y q a' b c e => by
    obtain ⟨u, u1, u2, u3⟩ := l X Y q a' b c e
    refine ⟨(ring m).turn u (Y (r + 1)) (X (r + 1), Y r) (X r), u1, rfl, fun y hy => ?_⟩
    have := u3 y (steps_next u _ _ _ _ u2 y hy)
    have b := (facts k).1
    rwa [show (S0.places y.1).map ((z g 0).get s') = (S0.places y.1).map ((z g r).get s) from ?_]
    simp only [turnAt, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Seg.places, List.map_map] <;> refine List.map_congr_left fun j hj => word_spared (z := z g r) d.ok f A ?_ ?_
    all_goals have : j < K.limbs := List.mem_range.1 hj
    all_goals first | (show 192 + a g + (680 * j + _) < V.size; omega) | (rintro (⟨r, hr, -, -, v⟩ | ⟨v, hv, -⟩); (have := f.2.1 r hr; change 192 + a g + _ < _ at v; omega); rw [w] at hv; cases hv)
  have againSees {g x r st i} (k : C g x) (v : (K.stepsAgain turn backs).Sees (z g r).o st i) : i ∈ x.2.written := by
    rcases v with ⟨_, _ | ⟨_, ⟨⟩⟩, -, u, v⟩ | ⟨v, ⟨⟩, -⟩
    exact (facts k).2.1 i (by dsimp only at u; omega) (by dsimp only at v; omega)
  have againFits (g r) : (K.stepsAgain turn backs).Fits (z g r).o 190 V.size := ⟨sz, by rintro _ (_ | ⟨_, ⟨⟩⟩); decide, nofun, nofun⟩
  have backIn {g r st i} (v : (K.stepsBack backs).Sees (z g r).o st i) : st = false ∧ 180 ≤ i ∧ i < 184 ∨ ∃ k < K.limbs, i = 4 * k := by
    rcases v with ⟨_, _ | ⟨_, h⟩, w, u, v⟩ | ⟨v, ⟨⟩, -⟩
    · exact .inl ⟨by simpa using w, u, v⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      exact .inr ⟨k, List.mem_range.1 hk, by dsimp only at u v; omega⟩
  have backSees {g x r st i} (k : C g x) (v : (K.stepsBack backs).Sees (z g r).o st i) : i ∈ x.2.written :=
    (backIn v).elim (fun c => (facts k).2.1 i (by omega) (by omega)) fun ⟨j, hj, e⟩ => e ▸ (facts k).2.2.2.1 j hj 0 (by decide)
  have backFits (g r) : (K.stepsBack backs).Fits (z g r).o 190 V.size := ⟨sz, by
    rintro _ (_ | ⟨_, h⟩); decide
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    have := List.mem_range.1 hk; dsimp only; omega, nofun, nofun⟩
  refine performs_of rfl lab (((head hl hF h0 sz (fun g x k => by rw [(task k).1]; rfl) ⟨rfl, rfl, rfl, rfl⟩).mono (fun _ _ _ k => k) ?_).trans
    (Walk.trans (Walk.loop (I := fun t g x s => Turning g x s (n g - t)) (fun g => n g - 1)
      (Walk.trans (Q := fun g x s => g.2 < n g.1 - 1 ∧ In g.1 x s (n g.1 - g.2 - 1) 5) ?_ (h4.walk hl hF (fun g => z g.1 (n g.1 - g.2 - 1)) (fun g => [.ofNat 64 (n g.1 - g.2)]) 190 ?_ ?_)))
      (((body (fun g => g) fun _ => 0).mono ?_ fun _ _ _ k => k).trans (h5.walk hl hF (z · 0) (fun g => [.ofNat 64 1, g.lr]) 190 ?_ ?_))))
  · rintro g x s ⟨k, d, rip, o, e⟩
    rw [(task k).1] at o
    simp only [List.map, stepsHead_eval, List.cons.injEq] at o
    refine ⟨k, d, rip, by simp only [List.map, o, Nat.sub_zero], fun X Y q _ _ b u => ⟨q, rfl, b, fun y hy => ?_⟩⟩
    have b := (facts k).1
    rw [show (S0.places y.1).map ((z g 0).get s) = (S0.places y.1).map ((z g 0).get x.1) from ?_]; exact u y hy
    simp only [turnAt, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Seg.places, List.map_map] <;> refine List.map_congr_left fun j hj => e _ ?_
    all_goals have : j < K.limbs := List.mem_range.1 hj
    all_goals show 192 + a g + (680 * j + _) < V.size; omega
  · obtain ⟨T, b⟩ := body (ι := Shown × ℕ) (·.1) fun g => n g.1 - g.2 - 1
    exact ⟨T, fun g x s u k => (b g x s u (by have := k.1; beta_reduce; rw [show n g.1 - g.2 - 1 + 1 = n g.1 - g.2 by omega]; exact ⟨by omega, k.2⟩)).imp fun _ h => h.imp fun _ h => ⟨h.1, ⟨k.1, h.2.1⟩, h.2.2⟩⟩
  · rintro g x s ⟨t, -, k, d, rip, pk, -⟩
    have := (facts k).1
    refine ⟨⟨d.ok, d.aligned, rfl, Nat.le_add_left 1 _⟩, againFits _ _, rip, List.forall_mem_cons.2 ⟨d.space.trans (BitVec.add_zero _).symm, pk.1⟩, congrArg ([·]) (pk.2.trans (by congr 1; omega)), ?_,
      fun e h => touches h fun _ _ v => .inl (.inl (againSees k v))⟩
    rw [show (K.stepsAgain turn backs).control = Kind.more from rfl, more_eval (by omega) (by omega)]; rintro _ (_ | ⟨_, ⟨⟩⟩); decide
  · rintro g x s s' ⟨t, -, k, d, rip, pk, -, l⟩ A
    have := (facts k).1
    have o : [s'.reg (A64.xLoc 7)] = ((total Kind.more).fn 0 [word s.mem g.1.w 183]).take 1 := A.outs
    rw [pk.2, more_eval (by omega) (by omega)] at o
    have l4 : s'.reg (A64.xLoc 4) = _ + 0 := A.left (Arm.x 4, .ptr 2 0) (.tail _ (.head _))
    have l5 : s'.reg (A64.xLoc 5) = _ + .ofNat 64 8 := A.left (Arm.x 5, .ptr 3 8) (.tail _ (.tail _ (.head _)))
    have l6 : s'.reg (A64.xLoc 6) = _ + 0 := A.left (Arm.x 6, .ptr 4 0) (.tail _ (.tail _ (.tail _ (.head _))))
    refine ⟨k, d.next (againFits _ _) A rfl (fun _ h => h) (.head _) rfl fun _ => againSees k, A.rip, ?_, turned k d (againFits _ _) A rfl l⟩
    simp only [List.map, l4, l5, l6, (List.cons.inj o).1, plus, z, Shown.at, List.cons.injEq]
    exact ⟨BitVec.add_zero _, by congr 2; omega, BitVec.add_zero _, rfl, trivial⟩
  · rintro g x s k
    have := (facts k.1).1
    rw [show n g - (n g - 1) = 0 + 1 by omega] at k
    exact ⟨this.1, k⟩
  · rintro g x s ⟨-, k, d, rip, pk, -⟩
    refine ⟨⟨d.ok, d.aligned, rfl, Nat.le_add_left 1 _⟩, backFits _ _, rip, ?_, congrArg₂ ([·, ·]) pk.2 d.lr, ?_, fun e h => touches h fun _ _ v => .inl (.inl (backSees k v))⟩
    · rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩); exacts [d.space.trans (BitVec.add_zero _).symm, d.sp]
    · rw [show (K.stepsBack backs).control = Kind.done from rfl, done_eval]; rintro _ (_ | ⟨_, ⟨⟩⟩); decide
  · rintro g x s s' ⟨-, k, d, rip, pk, zs, l⟩ A
    obtain ⟨b1, b2⟩ := d.back ⟨k.sp, k.lr⟩ A (fun _ => backSees k) ⟨rfl, rfl, ⟨_, _, rfl⟩, fun _ h => List.mem_append_left _ h⟩
    refine ⟨b1, fun known t ht ν src eq y hy => ?_, b2⟩
    rw [(task k).1] at ht
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 (show steps K.limbs (a g) (xs g) (ys g) (n g) = some t from ht)
    cases e
    rcases List.mem_append.1 hy with hy | hy; swap
    · obtain ⟨_, hq, rfl⟩ := List.mem_map.1 hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
      have : ((List.range K.limbs).map (4 * · + j)).map (word s'.mem g.w) = .replicate K.limbs 0 := List.eq_replicate_iff.2 ⟨by simp, fun w hw => by
        simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hw
        obtain ⟨i, hi, rfl⟩ := hw
        have keep (j) (a : 0 < j) (b : j < 3) := word_spared (z := z g 0) (i := 4 * i + j) d.ok (backFits _ _) A (show _ < V.size by omega) fun v => (backIn v).elim (fun c => nomatch c.1) fun ⟨_, _, c⟩ => by omega
        rcases (by simpa using hj : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        exacts [A.left (word1 (4 * i), .c 0) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hi))), (keep 1 (by decide) (by decide)).trans (zs rfl i hi).1, (keep 2 (by decide) (by decide)).trans (zs rfl i hi).2]⟩
      simpa only [this, Elem.value, List.map_nil, List.sum_nil, sub_zero] using Z
    have pe (s : State) (j cl) := places_el (S := S0) (z := z g 0) (s := s) (b := 0) (j := j) (i := a g + j) (cl := cl) rfl (Nat.add_assoc ..)
    let e (j) := el K.limbs (a g + j) 17
    generalize hL : [16, 10, 12, 15, 13, 17].map (fun i => el K.limbs (a g + i) 17) ++ (List.range (n g + 1)).map (fun j => el K.limbs (xs g - 1 + j) 16) ++ (List.range (n g)).map (fun j => el K.limbs (ys g + j) 16) = ins at *
    replace src (y) (hy : y ∈ ins) := src y (List.mem_flatMap.2 ⟨_, List.mem_append_left _ (.head _), hy⟩)
    replace eq := eq _ _ _ _ (List.mem_append_left _ (.head _))
    have gx (j) (hj : j ≤ n g) : (ins.map ν).getD (6 + j) 0 = ν (el K.limbs (xs g - 1 + j) 16) := by
      rw [← hL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]; simp [Nat.lt_succ_of_le hj]
    have gy (j) (hj : j < n g) : (ins.map ν).getD (7 + n g + j) 0 = ν (el K.limbs (ys g + j) 16) := by
      rw [← hL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_right (by simp; omega)]; simp [show 7 + n g + j - (n g + 1 + 1 + 1 + 1 + 1 + 1 + 1) = j by omega, hj]
    have gn : (ins.map ν).getD (7 + n g + n g) 0 = 0 := by rw [← hL, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    have g6 : ∀ j < 6, (ins.map ν).getD j 0 = ν (e ([16, 10, 12, 15, 13, 17].getD j 0)) := fun j hj => by rw [← hL]; interval_cases j <;> rfl
    simp only [Chain.run, List.forall_mem_cons] at eq
    obtain ⟨u, u1, -, u3⟩ := turned k d (backFits _ _) A rfl l (fun j => (ins.map ν).getD (6 + j) 0) (fun j => (ins.map ν).getD (7 + n g + j) 0)
      ⟨(ins.map ν).getD 0 0, (ins.map ν).getD 1 0, (ins.map ν).getD 2 0, (ins.map ν).getD 3 0, (ins.map ν).getD 4 0⟩
      (fun j hj => gx j hj ▸ src _ (hL ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hj))))))
      (fun j hj => gy j hj ▸ src _ (hL ▸ List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hj)))) eq.1 (by
        have s (j) (hj : j ∈ [16, 10, 12, 15, 13, 17]) := src (e j) (hL ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hj)))
        have e5 : _ = (_ - _) * (_ - _) := eq.2.1
        simp only [Has, turnAt, List.forall_mem_cons, pe _ _ 17, gn, zero_mul, sub_zero]
        exact ⟨g6 0 (by decide) ▸ s 16 (by decide), g6 1 (by decide) ▸ s 10 (by decide), g6 2 (by decide) ▸ s 12 (by decide), g6 3 (by decide) ▸ s 15 (by decide), g6 4 (by decide) ▸ s 13 (by decide),
          e5 ▸ g6 5 (by decide) ▸ s 17 (by decide), nofun⟩)
    simp only [State', Has, turnAt, List.forall_mem_cons, pe _ _ 17] at u3
    replace u1 : Chain.steps (ring m) (fun j => (ins.map ν).getD (6 + j) (ring m).zero) (fun j => (ins.map ν).getD (7 + n g + j) (ring m).zero) (n g)
      ⟨(ins.map ν).getD 0 (ring m).zero, (ins.map ν).getD 1 (ring m).zero, (ins.map ν).getD 2 (ring m).zero, (ins.map ν).getD 3 (ring m).zero, (ins.map ν).getD 4 (ring m).zero⟩ = u := u1
    simp only [chained, List.map, List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Elem.value, Chain.run, u1, List.getD_cons_zero, List.getD_cons_succ]
    exacts [u3.1, u3.2.1, u3.2.2.1, u3.2.2.2.1, u3.2.2.2.2.1, u3.2.2.2.2.2.1]

end NistP.GoSmall.Asm.Arm
