import NistP.Cores.P521A64.Pick
import NistP.Routines.A64.Times521.Model
/-! # P-521, AArch64: from the scalar and the table to the rows of the windows -/
namespace NistP.Routines.A64.Times521
open Isa NistP.Arith NistP.Arith.Net NistP.Word NistP.Cores NistP.Cores.P521Comb NistP.Cores.P384Adx NistP.Models.P521Adx
open NistP.Cores.P521A64 (casesOk casesOk_sound entryOf digitBits digitCases twiceAt twice_at back backOk lo_zero fe_val digitOf indexOf digit_cases bit_toNat two_calls three node_at)

set_option exponentiation.threshold 600

/-- The look-up (function `s`).  Inputs: eleven words of the odd number, its mask, 32 entries. -/
def argFn (s : Nat) : Fn := ⟨588, [.app s (nodes 12 576 ++ nodes 0 10 ++ [.n 11]) 1740], nodes 588 1740⟩

/-- The odd number (function `o`), then the look-up (function `w`).  Inputs: the scalar, 32 entries. -/
def pickFn (o w : Nat) : Fn := ⟨585, [.app o (nodes 0 9) 11, .app w (nodes 585 9 ++ [.n 595, .n 595, .n 594] ++ nodes 9 576) 1740], nodes 596 1740⟩

def markOf (i v : Nat) : W := if !(v % 64).testBit 5 ^^ turned (decide (64 ≤ v)) i then -1 else 0
def rowFn (i v : Nat) : Fn := ⟨588, [], nodes (12 + 18 * entryOf (v % 64)) 18 ++ [.c (markOf i v), .c (markOf i v)]⟩
def rowOuts (i : Nat) : List Nat := List.range' (18 * i) 18 ++ [1566 + i, 1653 + i]

/-- Not trusted: the results of window `i`, and the node whose five low bits choose the entry. -/
def window (f : Fn) (i : Nat) : Fn × Nat :=
  let g := (flatten .nil 0 (f.pick (rowOuts i))).getD f
  let j := (g.body.findSome? fun | .sel (.n j) _ => some j | _ => none).getD 0
  (g, match g.body[j - 588]? with | some (.cat [⟨.n d, _, _⟩]) => d | _ => 0)

/-- Not trusted: from the twelve words to the number of the entry and the mask. -/
def front (f : Fn) (i : Nat) : Fn :=
  let (g, d) := window f i
  (normAt false .nil 0 ⟨588, g.body ++ [.cat [⟨.n d, 0, 5⟩]], [.n (588 + g.body.length), g.outs.getLastD (.c 0)]⟩ 12 (idArgs 12 ++ .replicate 576 (Sym.whole (.c 0)))).getD f

/-- Not trusted: from the number of the entry (input 0) to the entry. -/
def entryFn (f : Fn) : Fn :=
  let (g, d) := window f 40
  (flatten .nil 0 ⟨588, g.body.set (d - 588) (.cat [⟨.n 0, 0, 64⟩]), g.outs.take 18⟩).getD f

def both : Fn := ⟨588, [.app 0 (nodes 0 12) 2, .app 1 (.n 588 :: nodes 1 587) 18], nodes 590 18 ++ [.n 589, .n 589]⟩

def frontOk (g b a : Fn) (i : Nat) : Bool :=
  callsBelow 0 a.body && sameFn ((Sym.Trie.nil.set 0 a).set 1 b) 1 (g.pick (rowOuts i)) both &&
    casesOk a [0, 1] (digitBits i) digitCases fun v => ⟨12, [], [.c (.ofNat 64 (entryOf (v % 64))), .c (markOf i v)]⟩

/-- Each window finds a number and a mask; one function takes the entry. -/
def looksSplit (g b : Fn) (a : List Fn) : Bool := callsBelow 0 g.body && backOk b && allBelow (fun i => frontOk g b (a.getD i b) i) 87

theorem split_sound {F g b a i} (hg : callsBelow 0 g.body = true) (hb : backOk b = true) (h : frontOk g b a i = true) (HI : i < 87) (y : List W) (c : bitsVal y (digitBits i) ∈ digitCases) :
    (rowOuts i).map ((g.eval F y).getD · 0) = (rowFn i (bitsVal y (digitBits i))).eval F y := by
  simp only [backOk, frontOk, Bool.and_eq_true] at hb h
  let G : Calls := ⟨fun k => if k = 0 then a.eval F else b.eval F, F.pre⟩
  have leaf {f : Fn} (l : callsBelow 0 f.body = true) (x) : f.eval F x = f.eval G x := (eval_congr l nofun x).1
  have inl : Inlines G ((Sym.Trie.nil.set 0 a).set 1 b) := fun k f e x => by
    simp only [Sym.Trie.get_set] at e
    split at e
    · cases e; subst_vars; exact leaf hb.1 x
    · split at e
      · cases e; subst_vars; exact leaf h.1.1 x
      · simp at e
  have s := sameFn_sound inl h.1.2 y
  rw [Word.pick_eval, ← leaf hg] at s
  rw [s]
  have hs := both.nodes_sat G y (by decide +kernel)
  have hin : ∀ k, k < 588 → _ := both.nodes_in G y
  rw [Fn.eval]
  generalize both.nodes G.fn y = σ at hs hin
  generalize hv : bitsVal y (digitBits i) = v at c
  have he : entryOf (v % 64) < 32 := by unfold entryOf; split <;> omega
  set x := (nodes 0 12).map (·.eval σ) with hx
  have xv : bitsVal x (digitBits i) = v := by
    rw [← hv]
    have g (k) (hk : k < 12) : x.getD k 0 = y.getD k 0 := by rw [← hin k (by omega)]; simp [hx, nodes, List.getD_eq_getElem?_getD, hk, Atom.eval]
    by_cases hi : i < 87
    · simp only [bitsVal, digitBits, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, catNat, Bits.slice, Atom.eval]
      rw [g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega), g 11 (by omega)]
    · exact absurd HI hi
  have f1 := casesOk_sound (F := F) h.2 x (xv ▸ c)
  rw [xv] at f1
  have n0 : σ 588 = .ofNat 64 (entryOf (v % 64)) := (hs.1 0 (by decide)).trans (List.cons.inj f1).1
  have n1 : σ 589 = markOf i v := (hs.1 1 (by decide)).trans (List.cons.inj (List.cons.inj f1).2).1
  set z := (Atom.n 588 :: nodes 1 587).map (·.eval σ) with hz
  have zv : bitsVal z [⟨0, 0, 64⟩] = entryOf (v % 64) := by
    simp only [bitsVal, hz, List.map_cons, List.map_nil, catNat, Bits.slice, Atom.eval, List.getD_cons_zero, n0, BitVec.toNat_ofNat]; omega
  have f2 := casesOk_sound (F := F) hb.2 z (zv ▸ List.mem_range.2 he)
  rw [zv, Word.pick_eval, twice_at F he] at f2
  rw [Fn.eval, rowFn]
  simp only [both, List.map_append, List.map_cons, List.map_nil, Atom.eval, n1]
  refine congrArg₂ (· ++ ·) ?_ rfl
  refine List.ext_getElem (by simp [nodes]) fun j h1 _ => ?_
  have hj : j < 18 := by simpa [nodes] using h1
  have e := congrArg (·[j]?) f2
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at e
  simp only [nodes, List.map_map, List.getElem_map, List.getElem_range', Function.comp, Atom.eval, Nat.one_mul]
  rw [Fn.nodes_in F _ y _ (by show _ < 588; omega), ← hin _ (by omega)]
  refine (hs.2.1 j hj).trans (e.trans ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj])]
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, hz]
  rw [show 12 + 18 * entryOf (v % 64) + j = (11 + 18 * entryOf (v % 64) + j) + 1 by omega, List.map_cons, List.getD_cons_succ]
  simp [nodes, List.getD_eq_getElem?_getD, show 11 + 18 * entryOf (v % 64) + j < 587 by omega, Atom.eval, Nat.add_comm 1]

/-- What both checks show. -/
def Looks (f : Fn) : Prop := ∀ F y, ∀ i < 87, bitsVal y (digitBits i) ∈ digitCases → (rowOuts i).map ((f.eval F y).getD · 0) = (rowFn i (bitsVal y (digitBits i))).eval F y

theorem Looks.split {f g b a} (hg : flattenBytes f = some g) (h : looksSplit g b a = true) : Looks f := fun F y i hi c => by
  simp only [looksSplit, Bool.and_eq_true] at h
  rw [← flattenBytes_sound hg]; exact split_sound h.1.1 h.1.2 (allBelow_spec h.2 i hi) hi y c

def tight (u : Nat) : Int := if u = 5 ∨ u = 13 then 2 ^ 57 + 127 else 2 ^ 58 + 127

/-- The slots of the limbs of the two coordinates in an entry. -/
def place (c : Nat) : List Nat := if c = 0 then [6, 0, 1, 7, 2, 3, 16, 4, 5] else [14, 8, 9, 15, 10, 11, 17, 12, 13]

def coord (b c : Nat) : Fe := (place c).zipIdx.map fun e => (b + e.1, 2 ^ (58 * e.2))

def rowWords (b n : Nat) : Ranges := (List.range (18 * n)).map fun j => (b + j, ⟨0, tight (j % 18)⟩)

def rowElems (b n : Nat) : List Fe := (List.range (2 * n)).map fun e => coord (b + 18 * (e / 2)) (e % 2)

def pickIn : Side where
  words := rowWords 9 32
  sums := [(limbs 64 0 9, ⟨1, params521.n - 1⟩)]
  elems := limbs 64 0 9 :: rowElems 9 32

def pickOut : Side where
  words := rowWords 0 87 ++ (List.range 174).map fun i => (1566 + i, ⟨-1, 0⟩)
  sums := (List.range 87).map fun i => ([(1566 + i, 1), (1653 + i, -1)], ⟨0, 0⟩)
  elems := rowElems 0 87 ++ (List.range 87).map fun i => [(1566 + i, -1)]

def coordVal (y : List W) (b c : Nat) : Int := ((place c).zipIdx.map fun e => 2 ^ (58 * e.2) * ((y.getD (b + e.1) 0).toNat : Int)).sum

theorem place_lt (c : Nat) : ∀ e ∈ (place c).zipIdx, e.1 < 18 := by unfold place; split <;> decide

theorem coord_val {rs : Ranges} {n} (h : ∀ j < n, (rs.get j).lo = 0) (y : List W) {b : Nat} (c : Nat) (hb : b + 18 ≤ n) (hn : n < 10000) :
    Fe.val rs y (coord b c) = coordVal y b c := by
  have one (j) (hj : j < n) : rs.int y j = (y.getD j 0).toNat := by rw [Ranges.int_lt _ _ (by simp only [vbase]; omega), h j hj, dec0]
  have : ∀ l : List (Nat × Nat), (∀ e ∈ l, e.1 < 18) → Fe.val rs y (l.map fun e => (b + e.1, 2 ^ (58 * e.2))) = (l.map fun e => 2 ^ (58 * e.2) * ((y.getD (b + e.1) 0).toNat : Int)).sum := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons e r ih => intro k; rw [List.map_cons, Fe.val, ih fun t ht => k t (List.mem_cons_of_mem _ ht), one _ (by have := k e List.mem_cons_self; omega)]; rfl
  exact this _ (place_lt c)

theorem look_words {f : Fn} (h : Looks f) (F : Calls) {x : Nat} {τ : Bool} {y : List W} (hx : Signs x (pad 9 y))
    (hτ : y.getD 11 0 = if τ then -1 else 0) {i : Nat} (hi : i < 87) :
    let s := x.testBit (6 * i + 5)
    let j := Sched.index x s (mulLook i).low
    (∀ u < 18, (f.eval F y).getD (18 * i + u) 0 = y.getD (12 + 18 * j + u) 0) ∧
      ∀ k ∈ [1566, 1653], (f.eval F y).getD (k + i) 0 = if !s ^^ turned τ i then -1 else 0 := by
  intro s j
  have b : ∀ t < 6, ((y.getD ((6 * i + t + 1) / 64) 0).toNat >>> ((6 * i + t + 1) % 64)) % 2 ^ 1 = (x.testBit (6 * i + t)).toNat := fun t ht => by
    rw [bit_toNat, hx, ← pad_getD (by omega)]
  have m : ((y.getD 11 0).toNat >>> 0) % 2 ^ 8 = if τ then 255 else 0 := by rw [hτ]; cases τ <;> decide
  obtain ⟨c1, c2, c3, c4⟩ := digit_cases (fun t => x.testBit (6 * i + t)) τ
  have hv : bitsVal y (digitBits i) = digitOf (fun t => x.testBit (6 * i + t)) τ := by
    simp only [bitsVal, digitBits, digitOf, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      catNat, Bits.slice, Atom.eval, b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide), b 4 (by decide), b 5 (by decide), m]
    simp only [pow_one, Nat.mul_zero, Nat.add_zero]
  have := h F y i hi (hv ▸ c1)
  rw [hv, rowFn, markOf, c2, c3, c4, show indexOf (fun t => x.testBit (6 * i + t)) = j from rfl] at this
  have jl : j < 32 := (Models.P521Adx.index_lt x s (mulLook i).low).trans_eq (by simp [mulLook])
  generalize f.eval F y = z at this
  have hin := fun k hk => Fn.nodes_in F ⟨588, [], nodes (12 + 18 * j) 18 ++ [.c (if !s ^^ turned τ i then -1 else 0), .c (if !s ^^ turned τ i then -1 else 0)]⟩ y k hk
  rw [Fn.eval, rowOuts, List.map_append, List.map_append] at this
  obtain ⟨e1, e2⟩ := List.append_inj this (by simp [nodes])
  refine ⟨fun u hu => ?_, by simpa [Atom.eval] using e2⟩
  have := congrArg (·[u]?) e1
  simp only [nodes, List.getElem?_map, List.getElem?_range' hu, Option.map_some, Atom.eval, Option.some.injEq, Nat.one_mul] at this
  rw [this]; exact hin _ (by show _ < 588; omega)

theorem mem_rowWords {b n j : Nat} (h : j < 18 * n) : (b + j, (⟨0, tight (j % 18)⟩ : Rng)) ∈ rowWords b n :=
  List.mem_map.2 ⟨j, List.mem_range.2 h, rfl⟩

theorem pick_eval (F : Calls) {o w : Nat} (wf : wfBody 585 (pickFn o w).body = true) (x : List W) : ∃ y, (∀ j < 9, y.getD j 0 = (F.fn o (pad 9 x)).getD j 0) ∧
    y.getD 11 0 = (F.fn o (pad 9 x)).getD 9 0 ∧ (∀ j < 576, y.getD (12 + j) 0 = x.getD (9 + j) 0) ∧
    (pickFn o w).eval F x = pad 1740 (F.fn w y) := by
  have hs := (pickFn o w).nodes_sat F x wf
  have hin : ∀ j, j < 585 → _ := (pickFn o w).nodes_in F x
  have ev : (pickFn o w).eval F x = (nodes 596 1740).map (·.eval ((pickFn o w).nodes F.fn x)) := by
    rw [Fn.eval, show (pickFn o w).outs = nodes 596 1740 by dsimp only [pickFn]]
  rw [ev]
  generalize (pickFn o w).nodes F.fn x = σ at hs hin
  obtain ⟨h1, h2⟩ := two_calls (i := 585) hs
  have h0 : (nodes 0 9).map (·.eval σ) = pad 9 x := nodes_eval fun j hj => (congrArg σ (Nat.zero_add j)).trans (hin j (hj.trans (by decide)))
  rw [h0] at h1
  have one := node_at σ
  rw [List.map_append, List.map_append, show 585 + 11 = 596 from rfl] at h2
  obtain ⟨t1, t2, t3⟩ := three ((nodes 585 9).map (·.eval σ)) ((nodes 9 576).map (·.eval σ)) (σ 595) (σ 595) (σ 594)
    (by rw [List.length_map, nodes, List.length_map, List.length_range'])
  refine ⟨(nodes 585 9).map (·.eval σ) ++ [σ 595, σ 595, σ 594] ++ (nodes 9 576).map (·.eval σ), fun j hj => ?_, ?_, fun j hj => ?_, ?_⟩
  · rw [t1 j hj, one _ _ _ hj, h1 j (hj.trans (by decide))]
  · rw [t2, ← h1 9 (by decide)]
  · rw [t3, one _ _ _ hj, hin _ (Nat.add_lt_add_left hj 9)]
  · have := nodes_eval h2
    simpa only [List.map_cons, List.map_nil, Atom.eval] using this

theorem in_words : pickIn.words = rowWords 9 32 := by dsimp only [pickIn]

theorem pick_meets {F : Calls} {o w : Nat} {f : Fn} (wf : wfBody 585 (pickFn o w).body = true) (ho : OddOk 522 (F.fn o)) (hw : ∀ y, F.fn w y = f.eval F y) (h : Looks f) :
    Meets P521.p pickIn pickOut ((pickFn o w).eval F)
      fun a b => (0 < (a.getD 0 0).val ∧ (a.getD 0 0).val < P521.n) ∧ Pick a b := by
  intro x hx
  have li : pickIn.words.all (·.2.lo == 0) = true := by kernel_decide
  have lo : ∀ j < 1566, (pickOut.words.get j).lo = 0 := by kernel_decide
  have li' : ∀ j < 585, (pickIn.words.get j).lo = 0 := by kernel_decide
  have gi : ∀ j < 576, (pickIn.words.get (9 + j)).hi = tight (j % 18) := by kernel_decide
  have go : (∀ j < 1566, (pickOut.words.get j).hi = tight (j % 18)) ∧ ∀ i < 174, pickOut.words.get (1566 + i) = ⟨-1, 0⟩ := by kernel_decide
  have sv : Fe.val pickIn.words x (limbs 64 0 9) = wordsVal (pad 9 x) := by
    rw [← P521Comb.scalar_val, fe_val li x (by decide), fe_val (rs := []) rfl x (by decide)]
  have hk := hx.2.1 _ (List.mem_singleton.2 rfl)
  change (1 : ℤ) ≤ Fe.val _ x (limbs 64 0 9) ∧ Fe.val _ x (limbs 64 0 9) ≤ (P521.n : ℤ) - 1 at hk
  rw [sv] at hk
  have ha : ((pickIn.res P521.p x).getD 0 0).val = wordsVal (pad 9 x) := by
    change (((Fe.val _ x (limbs 64 0 9) : ℤ) : ZMod P521.p)).val = _
    rw [sv, Int.cast_natCast, ZMod.val_natCast_of_lt (by have := P521.n_lt_p; omega)]
  obtain ⟨e1, e2⟩ := ho x (by omega)
  obtain ⟨y, y1, y2, y3, e⟩ := pick_eval F wf x
  rw [e, hw]
  simp only [Pick, ha]
  generalize makeOdd P521.n (wordsVal (pad 9 x)) = K at e1 e2
  have hp : pad 9 y = pad 9 (F.fn o (pad 9 x)) := List.map_congr_left fun j hj => y1 j (List.mem_range.1 hj)
  have key := fun i (hi : i < 87) => look_words h F (x := signBits 522 K.1) (τ := K.2) (y := y)
    (signs_of_val (by rw [hp, e1]; rfl)) (y2.trans e2) hi
  generalize f.eval F y = z at key
  generalize signBits 522 K.1 = s at key
  have jl : ∀ i, Sched.index s (s.testBit (6 * i + 5)) (mulLook i).low < 32 := fun i =>
    (Models.P521Adx.index_lt _ _ (mulLook i).low).trans_eq (by simp [mulLook])
  have row : ∀ i < 87, ∀ u < 18, (pad 1740 z).getD (18 * i + u) 0 =
      x.getD (9 + 18 * Sched.index s (s.testBit (6 * i + 5)) (mulLook i).low + u) 0 := fun i hi u hu => by
    have := jl i
    rw [← pad_getD (by omega), (key i hi).1 u hu, Nat.add_assoc, y3 _ (by omega), Nat.add_assoc]
  have byte : ∀ i < 87, ∀ k ∈ [1566, 1653], pickOut.words.int (pad 1740 z) (k + i) = if !s.testBit (6 * i + 5) ^^ turned K.2 i then -1 else 0 := fun i hi k hk => by
    have g : pickOut.words.get (k + i) = ⟨-1, 0⟩ := by
      rcases List.mem_pair.1 hk with rfl | rfl; exacts [go.2 i (by omega), (by rw [show 1653 + i = 1566 + (87 + i) by omega]; exact go.2 _ (by omega))]
    have l : k + i < 1740 := by rcases List.mem_pair.1 hk with rfl | rfl <;> omega
    rw [Ranges.int_lt _ _ (by simp only [vbase]; omega), g, ← pad_getD l, (key i hi).2 k hk]; split <;> decide
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_, nofun, nofun⟩, ⟨by omega, by omega⟩, fun i hi => ?_⟩
  · have ht : t ∈ rowWords 0 87 ++ (List.range 174).map fun i => (1566 + i, (⟨-1, 0⟩ : Rng)) := ht
    rw [rowWords] at ht
    rcases List.mem_append.1 ht with ht | ht <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht <;> rw [List.mem_range] at hj
    · have := jl (j / 18)
      have h1 := hx.1 _ (in_words ▸ mem_rowWords (b := 9) (n := 32)
        (j := 18 * Sched.index s (s.testBit (6 * (j / 18) + 5)) (mulLook (j / 18)).low + j % 18) (by omega))
      simp only [Nat.zero_add] at h1 ⊢
      rw [lo_zero li _ (by simp only [vbase]; omega), gi _ (by omega), Nat.mul_add_mod_self_left, Nat.mod_mod, ← Nat.add_assoc,
        ← row _ (by omega) _ (by omega), Nat.div_add_mod] at h1
      rwa [Ranges.int_lt _ _ (by simp only [vbase]; omega), lo j hj, dec0, go.1 j hj]
    · dsimp only
      rw [go.2 j hj]
      by_cases c : j < 87
      · rw [byte j c 1566 (by simp)]; split <;> decide
      · rw [show 1566 + j = 1653 + (j - 87) by omega, byte _ (by omega) 1653 (by simp)]; split <;> decide
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
    simp only [Fe.val, byte j (List.mem_range.1 hj) 1566 (by simp), byte j (List.mem_range.1 hj) 1653 (by simp)]
    split <;> decide
  · have := jl i
    have eo : ∀ c < 2, (pickOut.res P521.p (pad 1740 z)).getD (2 * i + c) 0 = (coordVal (pad 1740 z) (18 * i) c : ℤ) := fun c hc => by
      have : pickOut.elems[2 * i + c]? = some (coord (18 * i) c) := by
        simp [pickOut, rowElems, List.getElem?_append_left, show 2 * i + c < 174 by omega, show (2 * i + c) / 2 = i by omega, show (2 * i + c) % 2 = c by omega]
      simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, this, Option.map_some, Option.getD_some]
      rw [coord_val lo _ _ (by omega) (by decide)]
    have ei : ∀ j < 32, ∀ c < 2, (pickIn.res P521.p x).getD (1 + (2 * j + c)) 0 = (coordVal x (9 + 18 * j) c : ℤ) := fun j hj c hc => by
      have : pickIn.elems[1 + (2 * j + c)]? = some (coord (9 + 18 * j) c) := by
        simp [pickIn, rowElems, Nat.add_comm 1, show 2 * j + c < 64 by omega, show (2 * j + c) / 2 = j by omega, show (2 * j + c) % 2 = c by omega]
      simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, this, Option.map_some, Option.getD_some]
      rw [coord_val li' _ _ (by omega) (by decide)]
    have same : ∀ c, coordVal (pad 1740 z) (18 * i) c = coordVal x (9 + 18 * Sched.index s (s.testBit (6 * i + 5)) (mulLook i).low) c := fun c =>
      congrArg List.sum (List.map_congr_left fun t ht => by rw [row i hi _ (place_lt c t ht)])
    refine ⟨?_, ?_, ?_⟩
    · have a := eo 0 (by decide)
      have b := ei _ this 0 (by decide)
      rw [Nat.add_zero] at a b
      rw [a, b, same]
    · have a := eo 1 (by decide)
      have b := ei _ this 1 (by decide)
      rw [Nat.add_comm (2 * i)] at a
      rw [show ∀ j, 1 + (2 * j + 1) = 2 + 2 * j from fun j => by omega] at b
      rw [a, b, same]
    · have : pickOut.elems[174 + i]? = some [(1566 + i, -1)] := by simp [pickOut, rowElems, List.getElem?_append_right, hi]
      simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, this, Option.map_some, Option.getD_some, Fe.val, byte i hi 1566 (by simp)]
      split <;> simp

theorem odd_ok {f : Fn} (h : P521A64.oddIs 522 (f.pick (List.range 11 ++ [10])) = true) (F : Calls) : OddOk 522 (f.eval F) := fun x hx => by
  have := P521A64.odd_ok h F x hx
  rw [Word.pick_eval] at this
  generalize f.eval F (pad 9 x) = y at this ⊢
  exact this

/-- Not trusted: the function `g` with the calls of `o` and `s` as one call of `p`. -/
def joined (g : Fn) (o s p : Nat) : Fn := Id.run do
  let mut (ρ, body, k, scalar) : Array Atom × Array Stmt × Nat × List Atom := ((List.range g.nIn).toArray.map .n, #[], g.nIn, [])
  for st in g.body do
    let r := fun (a : Atom) => match a with | .n i => ρ.getD i a | a => a
    let .app f args n := st | continue
    if f = o then (scalar, ρ) := (args.map r, ρ ++ Array.replicate n (.c 0)); continue
    body := body.push (if f = s then .app p (scalar ++ (args.take 576).map r) n else .app f (args.map r) n)
    (ρ, k) := (ρ ++ (nodes k n).toArray, k + n)
  pure ⟨g.nIn, body.toList, g.outs.map fun a => match a with | .n i => ρ.getD i a | a => a⟩

end NistP.Routines.A64.Times521
