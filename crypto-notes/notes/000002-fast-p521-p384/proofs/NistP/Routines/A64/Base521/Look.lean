import NistP.Routines.A64.Base521.Entries
/-!
# P-521, AArch64, `[k]G`: the table lookups

For each set a first function finds sixteen indices and signs, a byte each, and a second one reads the table.  That one does for each column
what one small function does on its two bytes.
-/
set_option exponentiation.threshold 600
namespace NistP.Routines.A64.Base521
open Isa Isa.Sym NistP.Word Isa.Word NistP.Arith NistP.Arith.Net NistP.Sched NistP.Link NistP.Cores.P521Comb

def byteAt (w j : Nat) : Stmt := .cat [⟨.n (w + j / 8), 8 * (j % 8), 8⟩]
def byteOf (x : List W) (w j : Nat) : W := catEval (x.getD · 0) [⟨.n (w + j / 8), 8 * (j % 8), 8⟩]

/-- Function 0 on the bytes of each column. -/
def spread : Fn := ⟨4, (List.range 16).flatMap fun j => [byteAt 0 j, byteAt 2 j, .app 0 [.n (4 + 20 * j), .n (5 + 20 * j)] 18], (List.range 16).flatMap fun j => nodes (6 + 20 * j) 18⟩

theorem spread_eval (F : Calls) (x : List W) {j} (hj : j < 16) : (List.range' (18 * j) 18).map ((spread.eval F x).getD · 0) = Net.pad 18 (F.fn 0 [byteOf x 0 j, byteOf x 2 j]) := by
  have hs := spread.nodes_sat F x (by decide +kernel)
  have hin : ∀ k, k < 4 → _ := spread.nodes_in F x
  rw [Fn.eval]
  generalize spread.nodes F.fn x = σ at hs hin
  have blocks : ∀ {l : List Nat} {k : Nat}, Sat F σ k (l.flatMap fun j => [byteAt 0 j, byteAt 2 j, .app 0 [.n (4 + 20 * j), .n (5 + 20 * j)] 18]) → ∀ i (hi : i < l.length),
      (byteAt 0 l[i]).Sat F σ (k + 20 * i) ∧ (byteAt 2 l[i]).Sat F σ (k + 20 * i + 1) ∧ (Stmt.app 0 [.n (4 + 20 * l[i]), .n (5 + 20 * l[i])] 18).Sat F σ (k + 20 * i + 2) := fun {l} => by
    induction l with
    | nil => exact fun _ _ h => nomatch h
    | cons a r ih =>
      rintro k ⟨h1, h2, h3, h⟩ (_ | i) hi
      · exact ⟨h1, h2, h3⟩
      · have := ih h i (by simpa using hi)
        rwa [show k + Stmt.width _ + Stmt.width _ + Stmt.width _ + 20 * i = k + 20 * (i + 1) from by show k + 1 + 1 + 18 + 20 * i = _; omega] at this
  obtain ⟨a, b, c⟩ := blocks (k := 4) hs j (by simpa using hj)
  rw [List.getElem_range] at a b c
  have byte (w) (hw : w + j / 8 < 4) : catEval σ [⟨.n (w + j / 8), 8 * (j % 8), 8⟩] = byteOf x w j := by simp only [byteOf, catEval, catNat, Atom.eval, hin _ hw]
  simp only [byteAt, Stmt.Sat, byte 0 (by omega), byte 2 (by omega)] at a b
  simp only [Stmt.Sat, List.map_cons, List.map_nil, Atom.eval, a, show 5 + 20 * j = 4 + 20 * j + 1 by omega, b] at c
  rw [← nodes_eval c]
  refine List.ext_getElem (by simp [nodes]) fun i h1 _ => ?_
  have hi : i < 18 := by simpa using h1
  have : (spread.outs)[18 * j + i]? = some (.n (6 + 20 * j + i)) := (by decide +kernel : ∀ j < 16, ∀ i < 18, (spread.outs)[18 * j + i]? = some (.n (6 + 20 * j + i))) j hj i hi
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getD_eq_getElem?_getD, List.getElem?_map, this, nodes, Option.map_some, Option.getD_some, Atom.eval]
  congr 1; omega

/-- The words are the canonical limbs of entry `i`, negated if `neg`. -/
def isEntry (L : List (Int × Int)) (neg : Bool) (i : Nat) (ws : List W) : Bool :=
  L.length ≤ i || canon (ws.take 9) && canon (ws.drop 9) && val58 (ws.take 9) == (L.getD i (0, 0)).1 && val58 (ws.drop 9) == if neg then 2 ^ 521 - 1 - (L.getD i (0, 0)).2 else (L.getD i (0, 0)).2

def signOf (neg : Bool) : W := if neg then 255 else 0

def backOk (b : Fn) (L : List (Int × Int)) (neg : Bool) : Bool :=
  (normAt false .nil 0 b 1 [[⟨.n 0, 0, 8⟩], whole (.c (signOf neg))]).any fun g => g.outs.length == 18 && Lanes.constAll g [⟨0, 0, 8⟩] (List.range 18) (isEntry L neg)

def spreadOk (f b : Fn) : Bool := callsBelow 0 f.body && callsBelow 0 b.body && f.nIn == 4 && sameAt true (Trie.nil.set 0 b) 1 f spread (deadOf f) (deadOf spread) 4 (idArgs 4)

/-- The function with the two bytes of column `j` as its results. -/
def bytes (a : Fn) (j : Nat) : Fn := ⟨12, [.app 0 (nodes 0 12) 4, .cat [⟨.n (12 + j / 8), 8 * (j % 8), 8⟩], .cat [⟨.n (14 + j / 8), 8 * (j % 8), 8⟩]], [.n 16, .n 17]⟩

def index (n v : Nat) : Nat := if v.testBit n then v % 2 ^ n else 2 ^ n - 1 - v % 2 ^ n

def frontOk (τ : Bool) (a : Fn) (j : Nat) (l : Look) : Bool :=
  callsBelow 0 a.body && l.low.length ≤ 8 && (l.low ++ [l.top]).all isLow && ((flatten (Trie.nil.set 0 a) 1 (bytes a j)).bind (atMask τ)).any fun g =>
    Lanes.constAll g ((l.low ++ [l.top]).map selBits) [0, 1] fun v ws => ws == [.ofNat 64 (index l.low.length v), signOf (v.testBit l.low.length == τ)]

theorem only {F : Calls} {b : Fn} (hb : callsBelow 0 b.body = true) : Inlines ⟨fun _ => b.eval F, F.pre⟩ (Trie.nil.set 0 b) := fun k f e x => by
  simp only [Trie.get_set] at e
  split at e
  · cases e; exact (eval_congr hb nofun x).1
  · simp at e

theorem column_sound (F : Calls) {τ a f b L j l} (ha : frontOk τ a j l = true) (hf : spreadOk f b = true) (hb : ∀ neg, backOk b L neg = true) (hj : j < 16)
    (hL : L.length = 2 ^ l.low.length) {x : Nat} {z : List W} (hz : z.length = 11) (hd : LowSigns x z) :
    isSigned τ L l.low.length (teeth x (l.low ++ [l.top])) ((List.range' (18 * j) 18).map ((f.eval F (Net.pad 4 (a.eval F (z ++ [maskOf τ])))).getD · 0)) = true := by
  simp only [frontOk, spreadOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true] at ha hf
  obtain ⟨⟨⟨a0, n8⟩, low⟩, g, hg, c⟩ := ha
  obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 hg
  let A : Calls := ⟨fun _ => a.eval F, F.pre⟩
  have c := Lanes.constAll_sound (F := A) c z
  rw [atMask_sound A e2 hz, flatten_sound (only a0) e1, cat_low hd low] at c
  generalize teeth x (l.low ++ [l.top]) = v at c
  generalize hy : z ++ [maskOf τ] = y at c ⊢
  have ly : y.length = 12 := by simp [← hy, hz]
  have two : (bytes a j).eval A y = [byteOf (Net.pad 4 (a.eval F y)) 0 j, byteOf (Net.pad 4 (a.eval F y)) 2 j] := by
    have hs := (bytes a j).nodes_sat A y ((by decide +kernel : ∀ j < 16, wfBody 12 (bytes spread j).body = true) j hj)
    have h0 := nodes_eval (σ := (bytes a j).nodes A.fn y) (s := 0) (n := 12) (y := y) fun k hk => by rw [Nat.zero_add]; exact (bytes a j).nodes_in A y k hk
    rw [Fn.eval]
    generalize (bytes a j).nodes A.fn y = σ at hs h0
    obtain ⟨h1, h2, h3, -⟩ := hs
    simp only [Stmt.Sat, h0, bytes, Stmt.width] at h1 h2 h3
    rw [show Net.pad 12 y = y from List.ext_getElem (by simp [Net.pad, ly]) fun i _ h => by simp [Net.pad, List.getD_eq_getElem?_getD, h]] at h1
    have p (w) (hw : w + j / 8 < 4) : catEval σ [⟨.n (12 + w + j / 8), 8 * (j % 8), 8⟩] = byteOf (Net.pad 4 (a.eval F y)) w j := by
      simp only [byteOf, catEval, catNat, Atom.eval, ← pad_getD hw, Nat.add_assoc, h1 _ hw]; rfl
    exact congrArg₂ (fun u v => [u, v]) (h2.trans (p 0 (by omega))) (h3.trans (p 2 (by omega)))
  rw [two] at c
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, beq_iff_eq, List.cons.injEq, and_true] at c
  let B : Calls := ⟨fun _ => b.eval F, F.pre⟩
  have s := sameAt_sound (only (F := F) hf.1.1.2) hf.2 (Net.pad 4 (a.eval F y))
  have i1 := eval_idArgs B spread (Net.pad 4 (a.eval F y))
  have i2 := eval_idArgs B f (Net.pad 4 (a.eval F y))
  rw [hf.1.2] at i2
  replace s := ((eval_congr (F := F) (G := B) hf.1.1.1 nofun _).1.trans i2.symm).trans (s.trans i1)
  rw [s, spread_eval _ _ hj, c.1, c.2]
  have lt : index l.low.length v < 2 ^ l.low.length := by have := Nat.mod_lt v (Nat.two_pow_pos l.low.length); unfold index; split <;> omega
  have le : 2 ^ l.low.length ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) n8
  obtain ⟨g, hg, h⟩ := (Option.any_eq_true ..).1 (hb (v.testBit l.low.length == τ))
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have d := Lanes.constAll_sound (F := F) h.2 [.ofNat 64 (index l.low.length v)]
  have m : (index l.low.length v) % 2 ^ 64 % 2 ^ 8 = index l.low.length v := by omega
  rw [normAt_sound (Inlines.nil F) hg] at d
  simp only [List.map_cons, List.map_nil, Arg.val, catEval_whole, Atom.eval, catEval, catNat, Bits.slice, List.getD_cons_zero, BitVec.toNat_ofNat, Nat.shiftRight_zero, m, Nat.mul_zero, Nat.add_zero] at d
  simp only [isEntry, hL, Nat.not_le.2 lt, decide_false, Bool.false_or] at d
  simp only [isSigned, index] at d ⊢
  revert d
  cases v.testBit l.low.length <;> cases τ <;> exact id

/-- Set and column of the look-ups, the highest column first. -/
def order : List (Nat × Nat) := (15, 0) :: (15, 3) :: (List.range 15).reverse.flatMap fun j => (List.range 4).map (j, ·)

/-- For set s, function 2s + 1 and then function 2s + 2. -/
def selectFn : Fn := ⟨12, (List.range 4).flatMap fun s => [.app (2 * s + 1) (nodes 0 12) 4, .app (2 * s + 2) (nodes (12 + 292 * s) 4) 288], order.flatMap fun e => nodes (16 + 292 * e.2 + 18 * e.1) 18⟩

theorem select_eval (F : Calls) {y : List W} (ly : y.length = 12) {e j s} (he : order[e]? = some (j, s)) :
    (List.range' (18 * e) 18).map ((selectFn.eval F y).getD · 0) = (List.range' (18 * j) 18).map ((F.fn (2 * s + 2) (Net.pad 4 (F.fn (2 * s + 1) y))).getD · 0) := by
  have hs := selectFn.nodes_sat F y (by decide +kernel)
  have h0 := nodes_eval (σ := selectFn.nodes F.fn y) (s := 0) (n := 12) (y := y) fun k hk => by rw [Nat.zero_add]; exact selectFn.nodes_in F y k hk
  rw [show Net.pad 12 y = y from List.ext_getElem (by simp [Net.pad, ly]) fun i _ h => by simp [Net.pad, List.getD_eq_getElem?_getD, h]] at h0
  rw [Fn.eval]
  generalize selectFn.nodes F.fn y = σ at hs h0
  have le : e < 62 := (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨hj, hs4, at'⟩ : j < 16 ∧ s < 4 ∧ ∀ i < 18, selectFn.outs[18 * e + i]? = some (.n (16 + 292 * s + (18 * j + i))) := by
    have := (by decide +kernel : ∀ e < 62, order[e]?.all fun x => x.1 < 16 ∧ x.2 < 4 ∧ ∀ i < 18, selectFn.outs[18 * e + i]? = some (.n (16 + 292 * x.2 + (18 * x.1 + i)))) e le
    simpa [he] using this
  have two : (Stmt.app (2 * s + 1) (nodes 0 12) 4).Sat F σ (12 + 292 * s) ∧ (Stmt.app (2 * s + 2) (nodes (12 + 292 * s) 4) 288).Sat F σ (16 + 292 * s) := by
    obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, -⟩ := hs
    interval_cases s; exacts [⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩]
  simp only [Stmt.Sat, h0] at two
  rw [nodes_eval two.1] at two
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  have hi : i < 18 := by simpa using h1
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getD_eq_getElem?_getD, List.getElem?_map, at' i hi, Option.map_some, Option.getD_some, Atom.eval]
  rw [two.2 _ (by omega), List.getD_eq_getElem?_getD]

def frontsOk (τ : Bool) (fronts : List Fn) (tables : List Sched.Table) (L : List (List (Int × Int))) (looks : List Look) : Bool :=
  looks.length == 62 && (looks.zip order).all fun x => tables.idxOf x.1.tbl == x.2.2 && x.2.2 < tables.length && x.2.1 < 16 && x.2.2 < 4 && x.1.base == [(1, 0)] && x.1.low.length == x.1.tbl.low.length &&
    (L.getD x.2.2 []).length == 2 ^ x.1.low.length && frontOk τ (fronts.getD x.2.2 spread) x.2.1 x.1

theorem select_sound {F : Calls} {fronts reads backs : List Fn} {tables L looks} (hL : areCombs P521.toParams {} (P521.gx, P521.gy) tables L = true)
    (h1 : ∀ s < 4, F.fn (2 * s + 1) = (fronts.getD s spread).eval F) (h2 : ∀ s < 4, F.fn (2 * s + 2) = (reads.getD s spread).eval F) (hf : ∀ τ, frontsOk τ fronts tables L looks = true)
    (hs : ∀ s < 4, spreadOk (reads.getD s spread) (backs.getD s spread) = true) (hb : ∀ s < 4, ∀ neg, backOk (backs.getD s spread) (L.getD s []) neg = true)
    (τ x z) (hz : z.length = 11) (hd : LowSigns x z) (e l) (he : looks[e]? = some l) : Found τ x l ((List.range' (18 * e) 18).map ((selectFn.eval F (z ++ [maskOf τ])).getD · 0)) := by
  have hf := hf τ
  simp only [frontsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hf
  have le : e < order.length := by have := (List.getElem?_eq_some_iff.1 he).1; rw [hf.1] at this; rwa [show order.length = 62 by decide +kernel]
  obtain ⟨⟨j, s⟩, ho⟩ : ∃ o, order[e]? = some o := ⟨_, List.getElem?_eq_getElem le⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩, g⟩, i⟩, k⟩ := hf.2 (l, j, s) (List.mem_of_getElem? (i := e) (List.getElem?_zip_eq_some.2 ⟨he, ho⟩))
  dsimp only at a b c d f g i k
  rw [select_eval F (by simp [hz]) ho, h1 _ d, h2 _ d]
  have := column_sound F k (hs _ d) (hb _ d) c i hz hd
  subst a
  exact signed_sound hL b f g this

/-- Not trusted: what the function does for its first column. -/
def backOf (f : Fn) : Fn := ((normAt true .nil 0 (f.pick (List.range 18)) 2 [[⟨.n 0, 0, 8⟩], whole (.c 0), [⟨.n 1, 0, 8⟩], whole (.c 0)]).bind (flatten .nil 0)).getD f

end NistP.Routines.A64.Base521
