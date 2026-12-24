import NistP.Cores.P521AdxBase.GatherSound
import NistP.Cores.Common.Spec
import NistP.Models.P521Adx.Defs
/-! # From the scalar to the entries of a comb -/
set_option exponentiation.threshold 600
namespace NistP.Cores.P521Comb
open Isa NistP.Word NistP.Arith NistP.Arith.Net NistP.Link NistP.Models.P521Adx

def nodes (s n : Nat) : List Atom := (List.range' s n).map .n

/-- The statements of `g` between its first and its last one, with the arguments of the last one as results. -/
def middle (g : Fn) : Fn :=
  let ρ := nodes 0 9 ++ nodes 0 10 ++ nodes 9 (bodyWidth g.body.tail.dropLast)
  ⟨9, g.body.tail.dropLast.map (·.rename ρ), (g.body.getLastD default).atoms.map (·.rename ρ)⟩

def site (g : Fn) : Site := ⟨1, nodes 9 9 ++ nodes 19 (bodyWidth g.body.tail.dropLast)⟩

/-- `g` calls `o` for the odd scalar and its sign, forms the digits, and calls `t` for the `n` entries. -/
def isPick (g : Fn) (o t n : Nat) : Bool :=
  wfBody g.nIn g.body && g.nIn == 9 && (middle g).occurs g (site g) && (site g).ins (middle g) == nodes 9 9 &&
    g.body == .app o (nodes 0 9) 10 :: (g.body.tail.dropLast ++ [.app t ((site g).outs (middle g)) (18 * n)]) &&
    g.outs == .n 18 :: nodes (19 + bodyWidth g.body.tail.dropLast) (18 * n)

theorem nodes_eval {σ : Nat → W} {s n : Nat} {y : List W} (h : ∀ j, j < n → σ (s + j) = y.getD j 0) :
    (nodes s n).map (·.eval σ) = pad n y := by
  simp only [nodes, pad, List.map_map, List.range'_eq_map_range]
  exact List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

theorem isPick_eval (F : Calls) {g o t n} (h : isPick g o t n = true) (x : List W) :
    g.eval F x = (F.fn o (pad 9 x)).getD 9 0 :: pad (18 * n) (F.fn t ((middle g).eval F (pad 9 (F.fn o (pad 9 x))))) := by
  simp only [isPick, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hw, h9⟩, hm⟩, hi⟩, hb⟩, ho⟩ := h
  have hs := g.nodes_sat F x hw
  have h2 := Fn.occurs_sound hm hs
  rw [hb, h9] at hs
  obtain ⟨h1, h3⟩ := hs
  have h3 := (sat_append h3).2.1
  have h0 := nodes_eval (σ := g.nodes F.fn x) (s := 0) (n := 9) (y := x) fun j hj => by
    rw [Nat.zero_add]; exact g.nodes_in F x j (by omega)
  simp only [Stmt.Sat, h0] at h1
  rw [hi, nodes_eval (s := 9) (n := 9) fun j hj => h1 j (by omega)] at h2
  simp only [Stmt.Sat, h2, Stmt.width] at h3
  rw [Fn.eval, ho, ← h1 9 (by omega), ← nodes_eval h3]; rfl

def pickRng (j : Nat) : Rng := if j = 0 then ⟨-1, 0⟩ else if j % 9 = 0 then ⟨0, 2 ^ 57 - 1⟩ else ⟨0, 2 ^ 58 - 1⟩

/-- A mask, then `n` pairs of canonical coordinates. -/
def pickOut (n : Nat) : Side where
  words := (List.range (1 + 18 * n)).map fun j => (j, pickRng j)
  sums := []
  elems := [(0, -1)] :: (List.range (2 * n)).map fun i => limbs 58 (1 + 9 * i) 9

theorem lookup_range (r : Nat → Rng) {j : Nat} : ∀ {l : List Nat}, j ∈ l → (l.map fun i => (i, r i)).lookup j = some (r j)
  | i :: l, h => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases e : j = i
    · simp [e]
    · have : (j == i) = false := by simpa using e
      rw [this]; exact lookup_range r (by simpa [e] using h)

theorem pick_get {n j : Nat} (h : j < 1 + 18 * n) : (pickOut n).words.get j = pickRng j := by
  simp [Ranges.get, pickOut, lookup_range pickRng (List.mem_range.2 h)]

theorem dec0 (w : W) : dec 0 w = w.toNat := by unfold dec; have := w.isLt; omega

theorem limbs_val {n i : Nat} (hn : n < 1000) (h : i < 2 * n) (y : List W) :
    Fe.val (pickOut n).words y (limbs 58 (1 + 9 * i) 9) = val58 ((List.range' (1 + 9 * i) 9).map (y.getD · 0)) := by
  have e : ∀ j, j < 9 → (pickOut n).words.int y (1 + 9 * i + j) = (y.getD (1 + 9 * i + j) 0).toNat := fun j hj => by
    rw [Ranges.int_lt _ _ (by unfold vbase; omega), pick_get (by omega), ← dec0]
    congr 1
    unfold pickRng; split
    · omega
    · split <;> rfl
  have : Fe.val (pickOut n).words y (limbs 58 (1 + 9 * i) 9) =
      Fe.val (pickOut n).words y ((List.range 9).map fun j => (1 + 9 * i + j, 2 ^ (58 * j))) := rfl
  rw [this, List.range'_eq_map_range]
  generalize 1 + 9 * i = s at e
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    Fe.val, val58, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega),
    e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega), e 8 (by omega)]
  ring

theorem scalar_val (y : List W) : Fe.val [] y (limbs 64 0 9) = wordsVal (pad 9 y) := by
  simp only [limbs, pad, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    Fe.val, wordsVal, Ranges.int, vword, vext, vbase, Nat.reducePow, Nat.reduceLT, ite_true, Ranges.get, List.lookup_nil, Option.getD_none, Rng.full, dec0, Nat.zero_add]
  push_cast; ring

/-- The odd one of `k` and `n - k` with bit `digits` set, and the mask that tells which. -/
def OddOk (digits : Nat) (f : List W → List W) : Prop :=
  ∀ x, wordsVal (pad 9 x) < P521.n → wordsVal (pad 9 (f (pad 9 x))) = (makeOdd P521.n (wordsVal (pad 9 x))).1 + 2 ^ digits ∧
    (f (pad 9 x)).getD 9 0 = if (makeOdd P521.n (wordsVal (pad 9 x))).2 then -1 else 0

theorem canon_le {ws : List W} (h : canon ws = true) {j : Nat} (hj : j < 9) :
    (ws.getD j 0).toNat < if j = 8 then 2 ^ 57 else 2 ^ 58 := by
  simp only [canon, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  split
  · subst j; exact h.2
  · refine h.1.2 _ (List.mem_take_iff_getElem.2 ⟨j, by omega, ?_⟩)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem pick_meets {F : Calls} {o t digits m : Nat} {g ft : Fn} {looks tables L ds}
    (hn : List.length looks < 1000) (hw : isPick g o t looks.length = true) (ho : OddOk digits (F.fn o))
    (hs : ∀ x y, y.length = 9 → Signs x y → Teeth x ((middle g).eval F y) looks ds) (ht : ∀ x, F.fn t x = ft.eval F x)
    (h2 : ∀ r, r < m → looksOk ft tables L looks ds m r = true) (hm : 0 < m)
    (hL : areCombs P521.toParams {} (P521.gx, P521.gy) tables L = true) :
    Meets P521.p (baseIn P521.n fmt521) (pickOut looks.length) (g.eval F)
      fun a b => (0 < (a.getD 0 0).val ∧ (a.getD 0 0).val < P521.n) ∧ PickComb digits looks a b := by
  intro x hx
  have hk := hx.2.1 _ (List.mem_singleton.2 rfl)
  change (1 : ℤ) ≤ Fe.val [] x (limbs 64 0 9) ∧ Fe.val [] x (limbs 64 0 9) ≤ (P521.n : ℤ) - 1 at hk
  rw [scalar_val] at hk
  have ha : (((baseIn P521.n fmt521).res P521.p x).getD 0 0).val = wordsVal (pad 9 x) := by
    change (((Fe.val [] x (limbs 64 0 9) : ℤ) : ZMod P521.p)).val = _
    rw [scalar_val, Int.cast_natCast, ZMod.val_natCast_of_lt (by have := P521.n_lt_p; omega)]
  obtain ⟨e1, e2⟩ := ho x (by omega)
  rw [isPick_eval F hw]
  generalize hK : makeOdd P521.n (wordsVal (pad 9 x)) = K at e1 e2
  have hsg : Signs (signBits digits K.1) (pad 9 (F.fn o (pad 9 x))) := signs_of_val (by rw [e1]; rfl)
  have h1 := hs _ _ (by simp [pad]) hsg
  generalize pad 9 (F.fn o (pad 9 x)) = y at h1
  rw [e2, ht]
  have key := fun e l (he : looks[e]? = some l) =>
    looksOk_sound F h2 hm hL he h1
  generalize ft.eval F ((middle g).eval F y) = z at key
  have hz : ∀ (w : W) j, j < 18 * looks.length → (w :: pad (18 * looks.length) z).getD (1 + j) 0 = z.getD j 0 := fun w j hj => by
    rw [Nat.add_comm, List.getD_cons_succ, ← pad_getD hj]
  have half : ∀ (w : W) e c, e < looks.length → c < 2 →
      (List.range' (1 + 9 * (2 * e + c)) 9).map ((w :: pad (18 * looks.length) z).getD · 0) =
        (((List.range' (18 * e) 18).map (z.getD · 0)).drop (9 * c)).take 9 := fun w e c he hc => by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.length_map, List.length_range'] at h1
    simp only [List.getElem_map, List.getElem_range', List.getElem_take, List.getElem_drop, Nat.one_mul]
    rw [show 1 + 9 * (2 * e + c) + j = 1 + (18 * e + (9 * c + j)) by omega, hz _ _ (by omega)]
  have d9 : ∀ e, (((List.range' (18 * e) 18).map (z.getD · 0)).drop 9).take 9 = ((List.range' (18 * e) 18).map (z.getD · 0)).drop 9 :=
    fun e => List.take_of_length_le (by simp)
  refine ⟨⟨fun e he => ?_, by simp [pickOut], by simp [pickOut], by simp [pickOut]⟩, ⟨by omega, by omega⟩, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    have hj := List.mem_range.1 hj
    rw [Ranges.int_lt _ _ (by unfold vbase; omega), pick_get hj]
    by_cases h0 : j = 0
    · subst h0; simp only [List.getD_cons_zero]; cases K.2 <;> decide
    · obtain ⟨i, rfl⟩ : ∃ i, j = 1 + i := ⟨j - 1, by omega⟩
      have hlt : i / 18 < looks.length := by omega
      obtain ⟨c1, c2, -⟩ := key _ _ (List.getElem?_eq_getElem hlt)
      have hb : (z.getD i 0).toNat < if i % 9 = 8 then 2 ^ 57 else 2 ^ 58 := by
        by_cases hc : i % 18 < 9
        · have := canon_le c1 hc
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hc, ite_true, List.getElem?_map,
            List.getElem?_range' (show i % 18 < 18 by omega), Option.map_some, Option.getD_some] at this ⊢
          rwa [show 18 * (i / 18) + 1 * (i % 18) = i by omega, show i % 18 = i % 9 by omega] at this
        · have := canon_le c2 (show i % 9 < 9 by omega)
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map,
            List.getElem?_range' (show 9 + i % 9 < 18 by omega), Option.map_some, Option.getD_some] at this ⊢
          rwa [show 18 * (i / 18) + 1 * (9 + i % 9) = i by omega] at this
      rw [hz _ _ (by omega)]
      simp only [pickRng, h0, ite_false]
      split <;> split at hb <;> simp only [dec0] <;> omega
  · simp only [PickComb, ha, hK]
    have el : ∀ (w : W) i, i < 2 * looks.length → ((pickOut looks.length).res P521.p (w :: pad (18 * looks.length) z)).getD (1 + i) 0 =
        ((val58 ((List.range' (1 + 9 * i) 9).map ((w :: pad (18 * looks.length) z).getD · 0)) : ℤ) : P521.F) := fun w i hi => by
      rw [← limbs_val hn hi, Nat.add_comm]
      simp [Side.res, Side.vals, pickOut, List.getD_eq_getElem?_getD, hi]
    refine ⟨?_, fun e l he => ?_⟩
    · change (((Fe.val (pickOut looks.length).words _ [(0, -1)] : ℤ)) : P521.F) = _
      rw [Fe.val, Fe.val, Ranges.int_lt _ _ (by decide), pick_get (by omega), List.getD_cons_zero]
      cases K.2
      · rw [show dec (pickRng 0).lo _ = 0 by decide]; simp
      · rw [show dec (pickRng 0).lo _ = -1 by decide]; simp
    · have hlt := (List.getElem?_eq_some_iff.1 he).1
      have := (key e l he).2.2
      rw [show 2 + 2 * e = 1 + (2 * e + 1) by omega, el _ _ (by omega), el _ _ (by omega), half _ e 1 hlt (by omega), d9]
      have h0 := fun w => half w e 0 hlt (by omega)
      simp only [Nat.add_zero, Nat.mul_zero, List.drop_zero] at h0
      rw [h0]; exact this

end NistP.Cores.P521Comb
