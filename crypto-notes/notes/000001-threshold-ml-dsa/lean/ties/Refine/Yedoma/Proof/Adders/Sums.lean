import Refine.Yedoma.Statement.AddersValues
import Refine.Yedoma.Proof.Clear
/-! # Sums and products in the clear -/
namespace Refine.Yedoma.Proof
open _root_.ExactSeeds.Lines (Bit)
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u : V.World} {n k N : ℕ}

/-- At a price of at most k, x gives a member on n lanes that holds f, and that is a vector if p holds. -/
def Yields (V : Reading σ W S) (k : ℕ) (u : V.World) (n : ℕ) (x : Does σ (Member W)) (f : ℕ → Bit) (p : Prop) : Prop :=
  V.Gives k u x fun a u' => V.Fits u' n [a] ∧ V.Each u' n (fun l => V.value a l = f l) ∧ (p → IsVector a)
/-- The same units serve for shorter vectors. -/
theorem _root_.Refine.Yedoma.Units.mono (C : Units G V N) (h : n ≤ N) : Units G V n :=
  { C with
    keep := fun u l a m x => C.keep u l a m (x.trans h)
    keepTop := fun u l a m x => C.keepTop u l a m (x.trans h)
    dot := fun u a b z m m' k x y h1 h2 h3 h4 h5 => C.dot u a b z m m' k x y h1 h2 h3 h4
      (h5.trans (Nat.mul_le_mul_left _ (by unfold unit; omega)))
    «open» := fun u a m x => C.open u a m (x.trans h) }

theorem mem_live {x : List (Member W)} {w : W} : w ∈ Gates.live x ↔ .Is w ∈ x := by
  simp only [Gates.live, List.mem_filterMap]
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨a, ha, e⟩
  cases a <;> simp at e
  exact e ▸ ha
theorem live_le (x : List (Member W)) : (Gates.live x).length ≤ x.length := List.length_filterMap_le ..
theorem live_ones_le (x : List (Member W)) : (Gates.live x).length + Gates.ones x ≤ x.length := by
  induction x with
  | nil => exact le_rfl
  | cons a x ih => cases a <;> simp [Gates.live, Gates.ones] at ih ⊢ <;> omega
theorem live_cons_is (w : W) (x : List (Member W)) : Gates.live (.Is w :: x) = w :: Gates.live x := rfl
theorem live_is (w : W) : IsVector (.Is w : Member W) := ⟨w, rfl⟩
theorem value_constant (b : Bool) (l : ℕ) : V.value (constant b) l = b.toNat := by cases b <;> simp [constant]
theorem fits_constant (b : Bool) : V.Fits u n [constant b] := by cases b <;> simp [constant]
theorem parity (m : ℕ) : (m : Bit) = (decide (m % 2 = 1)).toNat := by
  rw [← ZMod.natCast_mod m 2]
  rcases Nat.mod_two_eq_zero_or_one m with e | e <;> simp [e]
/-- The sum of the values is that of the vectors plus the count of ones. -/
theorem sum_values (x : List (Member W)) (l : ℕ) :
    (x.map (V.value · l)).sum = ((Gates.live x).map (V.val · l)).sum + (Gates.ones x : Bit) := by
  induction x with
  | nil => simp [Gates.live, Gates.ones]
  | cons a x ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases a
    · simp [Gates.live, Gates.ones]
    · simp [Gates.live, Gates.ones]; ring
    · simp [Gates.live, Gates.ones]; ring

section Wires
variable (C : Chain G V) (zeros : ∀ u, V.Gives k u (G.zeros n) fun w u' => V.Is u' w n 0)
  (flip : ∀ u a, V.Has u a n → V.Gives k u (G.not a) fun w u' => V.Is u' w n (1 + V.val a))
include C zeros flip
/-- Constants become vectors, where zeros and not have the price k. -/
theorem wire_gives {a : Member W} (ha : V.Fits u n [a]) : V.Gives (2 * k) u (G.wire n a) fun w u' => V.Is u' w n (V.value a) := by
  cases a with
  | Is w => exact C.pure ⟨by simpa using ha, fun _ _ _ => rfl⟩
  | Zero => exact (zeros u).more (by omega)
  | One =>
    refine C.bind (zeros u) (by omega) fun z u' _ hz => ((flip u' z hz.1).more (by omega)).imp fun w u'' hl hw => ⟨hw.1, fun a l m => ?_⟩
    rw [hw.2 a l m, Pi.add_apply, hz.2 (hl.agrees a) l m]
    simp
theorem wires_gives {x : List (Member W)} (hx : V.Fits u n x) :
    V.Gives (2 * k * x.length) u (G.wires x n) fun ws u' => ws.length = x.length ∧ ∀ i (h : i < ws.length), V.Is u' ws[i] n (V.value x[i]!) := by
  rw [Nat.mul_comm]
  refine C.mapM (fun i w u' => V.Is u' w n (V.value x[i]!)) (fun i b u u' k hl h => hl.is h) fun i h u' hl => ?_
  have : x[i]! = x[i] := by simp [h]
  rw [this]
  exact wire_gives C zeros flip ((hl.fits hx).one (List.getElem_mem h))
end Wires

section Free
variable (C : Units G V N)
include C

theorem wire_holds (hn : n < lanes) {a : Member W} (ha : V.Fits u n [a]) :
    V.Gives 2 u (G.wire n a) fun w u' => V.Is u' w n (V.value a) :=
  wire_gives C.toChain (C.zeros · n hn) (C.not · · n) ha
theorem wires_holds (hn : n < lanes) {x : List (Member W)} (hx : V.Fits u n x) :
    V.Gives (2 * x.length) u (G.wires x n) fun ws u' => ws.length = x.length ∧ ∀ i (h : i < ws.length), V.Is u' ws[i] n (V.value x[i]!) :=
  wires_gives C.toChain (C.zeros · n hn) (C.not · · n) hx

theorem sum_holds {x : List (Member W)} (hx : V.Fits u n x) :
    Yields V (x.length - 1) u n (G.sum x) (fun l => (x.map (V.value · l)).sum) (∃ c ∈ x, IsVector c) := by
  have val := sum_values (V := V) x
  have len := live_ones_le x
  have has : ∀ w ∈ Gates.live x, V.Has u w n := fun w h => hx w (mem_live.1 h)
  have some : (∃ c ∈ x, IsVector c) → Gates.live x ≠ [] := by
    rintro ⟨_, h, w, rfl⟩
    exact List.ne_nil_of_mem (mem_live.2 h)
  unfold Yields Gates.sum
  generalize Gates.live x = q at *
  rcases q with _ | ⟨w, rest⟩
  · refine C.pure ⟨fits_constant _, fun _ l _ => ?_, fun h => (some h rfl).elim⟩
    beta_reduce
    rw [val, value_constant, parity (Gates.ones x)]
    simp
  · have fold := C.foldlM (f := G.xor) (l := rest) (a := w) (k := 1)
      (fun i a u' => V.Is u' a n fun l => ((w :: rest.take i).map (V.val · l)).sum) ⟨has w (by simp), fun _ _ _ => by simp⟩
      fun i h a u' hl ha => (C.xor u' a rest[i] n ha.1 (hl.has (has _ (by simp)))).imp fun b u'' hl' hb => ⟨hb.1, fun g l m => by
        rw [hb.2 g l m, Pi.add_apply, ha.2 (hl'.agrees g) l m, List.take_succ_eq_append_getElem h]
        simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil, List.sum_nil, add_zero, add_assoc]⟩
    simp only [List.length_cons] at len
    refine C.bind fold (by omega) fun a u' _ ha => ?_
    rw [List.take_length] at ha
    by_cases p : Gates.ones x % 2 = 1
    · rw [if_pos p]
      refine (C.map ((C.not u' a n ha.1).imp fun b u'' hl hb => ⟨by simpa using hb.1, fun g l m => ?_, fun _ => live_is b⟩)).more (by omega)
      beta_reduce
      rw [val, parity, Reading.value_is, hb.2 g l m, Pi.add_apply, ha.2 (hl.agrees g) l m]
      simp [p, add_comm]
    · rw [if_neg p]
      refine C.pure ⟨by simpa using ha.1, fun g l m => ?_, fun _ => live_is a⟩
      beta_reduce
      rw [val, parity, Reading.value_is, ha.2 g l m]
      simp [p]

theorem no_holds {a : Member W} (ha : V.Fits u n [a]) : Yields V 1 u n (G.no a) (fun l => 1 + V.value a l) (IsVector a) :=
  (sum_holds C (x := [a, .One]) (Reading.fits_cons.2 ⟨ha, by simp⟩)).imp fun b u' _ h =>
    ⟨h.1, h.2.1.mono fun l _ e => by rw [e]; simp [add_comm], fun p => h.2.2 ⟨a, by simp, p⟩⟩
end Free

/-- The linear parts and the products of vectors among some pairs. -/
def linearPart (p : List (Member W × Member W)) : List (Member W) :=
  p.filterMap fun | (.One, b) => some b | (.Is x, .One) => some (.Is x) | _ => none
def productPart (p : List (Member W × Member W)) : List (W × W) := p.filterMap fun | (.Is x, .Is y) => some (x, y) | _ => none
theorem place_eq (p : List (Member W × Member W)) (x : List (Member W)) : G.place p x = G.sum (x ++ linearPart p) >>= fun a =>
    if productPart p = [] then pure a else match a with
      | .Is w => .Is <$> G.keep (productPart p) (some w)
      | .Zero => .Is <$> G.keep (productPart p) none
      | .One => .Is <$> (G.keep (productPart p) none >>= G.not) := by
  unfold Gates.place
  congr 1
theorem parts_le (p : List (Member W × Member W)) : (linearPart p).length + (productPart p).length ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons y p ih =>
    obtain ⟨a, b⟩ := y
    cases a <;> cases b <;> simp [linearPart, productPart] at ih ⊢ <;> omega
theorem parts_values (p : List (Member W × Member W)) (l : ℕ) : (p.map fun y => V.value y.1 l * V.value y.2 l).sum =
    ((linearPart p).map (V.value · l)).sum + ((productPart p).map fun y => V.val y.1 l * V.val y.2 l).sum := by
  induction p with
  | nil => simp [linearPart, productPart]
  | cons y p ih =>
    rw [List.map_cons, List.sum_cons, ih]
    obtain ⟨a, b⟩ := y
    cases a <;> cases b <;> simp [linearPart, productPart] <;> ring
theorem mem_linearPart {p : List (Member W × Member W)} {a} (h : a ∈ linearPart p) : a ∈ p.map (·.1) ∨ a ∈ p.map (·.2) := by
  obtain ⟨⟨b, c⟩, m, e⟩ := List.mem_filterMap.1 h
  cases b <;> cases c <;> simp at e <;> subst e <;> first | exact .inr (List.mem_map.2 ⟨_, m, rfl⟩) | exact .inl (List.mem_map.2 ⟨_, m, rfl⟩)
theorem mem_productPart {p : List (Member W × Member W)} {y : W × W} : y ∈ productPart p ↔ (.Is y.1, .Is y.2) ∈ p := by
  refine ⟨fun h => ?_, fun h => List.mem_filterMap.2 ⟨_, h, rfl⟩⟩
  obtain ⟨⟨b, c⟩, m, e⟩ := List.mem_filterMap.1 h
  cases b <;> cases c <;> simp at e
  subst e; exact m

section Products
variable (C : Units G V n)
include C
theorem place_holds {p : List (Member W × Member W)} {x : List (Member W)} (hp : p.length < 256) (h1 : V.Fits u n (p.map (·.1)))
    (h2 : V.Fits u n (p.map (·.2))) (hx : V.Fits u n x) :
    Yields V (x.length + 16 * p.length + 18) u n (G.place p x)
      (fun l => (p.map fun y => V.value y.1 l * V.value y.2 l).sum + (x.map (V.value · l)).sum)
      ((∃ y ∈ p, IsVector y.1 ∧ IsVector y.2) ∨ ∃ c ∈ x, IsVector c) := by
  have l1 := parts_le p
  have fit : V.Fits u n (x ++ linearPart p) :=
    Reading.fits_append.2 ⟨hx, fun w h => (mem_linearPart h).elim (h1 w) (h2 w)⟩
  unfold Yields
  rw [place_eq]
  refine C.bind (sum_holds C fit) (by simp; omega) fun a u' hl ⟨ha, va, la⟩ => ?_
  have room : 16 * (productPart p).length + 18 ≤ x.length + 16 * p.length + 18 - ((x ++ linearPart p).length - 1) := by simp; omega
  by_cases q : productPart p = []
  · rw [if_pos q]
    refine C.pure ⟨ha, va.mono fun l _ e => ?_, ?_⟩
    · beta_reduce at e ⊢
      rw [e, parts_values, q]; simp [add_comm]
    · rintro (⟨⟨_, _⟩, m, ⟨b, rfl⟩, c, rfl⟩ | ⟨c, m, h⟩)
      · exact absurd q (List.ne_nil_of_mem (mem_productPart (y := (b, c)).2 m))
      · exact la ⟨c, by simp [m], h⟩
  · rw [if_neg q]
    have formed (o : Option W) (ho : ∀ w ∈ o, V.Has u' w n) : V.Formed u' (productPart p) o n :=
      ⟨q, by omega, fun y m => ⟨hl.has (h1 _ (List.mem_map.2 ⟨_, mem_productPart.1 m, rfl⟩)),
        hl.has (h2 _ (List.mem_map.2 ⟨_, mem_productPart.1 m, rfl⟩))⟩, ho⟩
    cases a with
    | Is w =>
      refine (C.map ((C.keep u' _ _ n le_rfl (formed (some w) (by simpa using ha))).imp fun b u'' hl' hb =>
        ⟨by simpa using hb.1, fun g l m => ?_, fun _ => live_is b⟩)).more (by omega)
      have := va (hl'.agrees g) l m
      beta_reduce at this ⊢
      rw [Reading.value_is] at this
      rw [Reading.value_is, hb.2 g l m, parts_values]
      simp [formAt, this]; ring
    | Zero =>
      refine (C.map ((C.keep u' _ _ n le_rfl (formed none (by simp))).imp fun b u'' hl' hb =>
        ⟨by simpa using hb.1, fun g l m => ?_, fun _ => live_is b⟩)).more (by omega)
      have := va (hl'.agrees g) l m
      simp only [Reading.value_zero, List.map_append, List.sum_append] at this
      beta_reduce
      rw [Reading.value_is, hb.2 g l m, parts_values]
      simp only [formAt, Option.elim]
      linear_combination this
    | One =>
      refine (C.map (k := 16 * (productPart p).length + 18) (C.bind (C.keep u' _ _ n le_rfl (formed none (by simp))) (by omega) fun b u'' hl' hb =>
        ((C.not u'' b n hb.1).more (by omega)).imp fun c u₃ hl₃ hc => ⟨by simpa using hc.1, fun g l m => ?_, fun _ => live_is c⟩)).more room
      have := va (hl'.agrees (hl₃.agrees g)) l m
      simp only [Reading.value_one, List.map_append, List.sum_append] at this
      beta_reduce
      rw [Reading.value_is, hc.2 g l m, Pi.add_apply, hb.2 (hl₃.agrees g) l m, parts_values]
      simp only [formAt, Option.elim, Pi.one_apply]
      linear_combination this

theorem mul_holds {a b : Member W} (ha : V.Fits u n [a]) (hb : V.Fits u n [b]) :
    Yields V 34 u n (G.mul a b) (fun l => V.value a l * V.value b l) (IsVector a ∧ IsVector b) :=
  (place_holds C (p := [(a, b)]) (x := []) (by simp) ha hb (by simp)).imp fun c u' _ h =>
    ⟨h.1, h.2.1.mono fun l _ e => by simpa using e, fun p => h.2.2 (.inl ⟨(a, b), by simp, p⟩)⟩
end Products

section Firsts
variable (C : Chain G V)
include C
theorem readyOf_holds {a : Member W} (ha : V.Fits u n [a]) {s : σ} (hs : V.Holds s u) : ∃ r, G.readyOf a s = some (r, s) := by
  cases a with
  | Is w =>
    obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 (C.count s u w n hs (by simpa using ha)).2.2
    exact ⟨r, by simp [Gates.readyOf, e]⟩
  | Zero => exact ⟨0, rfl⟩
  | One => exact ⟨0, rfl⟩

/-- first takes one member out of a list that is not empty, and changes nothing. -/
theorem first_holds {x : List (Member W)} (hx : V.Fits u n x) (ne : x ≠ []) :
    V.Gives k u (G.first x) fun y u' => u' = u ∧ (y.1 :: y.2).Perm x := by
  have pos := List.length_pos_iff.2 ne
  refine C.read fun s hs => ?_
  have fold (l : List ℕ) (hl : ∀ j ∈ l, j < x.length) (i : ℕ) (hi : i < x.length) : ∃ j < x.length, l.foldlM (m := Does σ) (fun i k => do
      pure (if (← G.readyOf x[k]!) < (← G.readyOf x[i]!) then k else i)) i s = some (j, s) := by
    induction l generalizing i with
    | nil => exact ⟨i, hi, rfl⟩
    | cons a l ih =>
      obtain ⟨r, e⟩ := readyOf_holds C (hx.get a) hs
      obtain ⟨r', e'⟩ := readyOf_holds C (hx.get i) hs
      obtain ⟨j, hj, run⟩ := ih (fun j m => hl j (by simp [m])) (if r < r' then a else i) (by split; exacts [hl a (by simp), hi])
      exact ⟨j, hj, run_foldlM_cons.2 ⟨_, s, run_bind.2 ⟨r, s, e, run_bind.2 ⟨r', s, e', rfl⟩⟩, run⟩⟩
  obtain ⟨j, hj, run⟩ := fold (List.range' 1 (x.length - 1)) (fun j m => by simp at m; omega) 0 pos
  exact ⟨(x[j], x.eraseIdx j), run_bind.2 ⟨j, s, run, run_bind.2 ⟨x[j], s, by simp [hj], rfl⟩⟩, rfl, List.getElem_cons_eraseIdx_perm hj⟩

theorem next_holds {x : List (Member W)} (hx : V.Fits u n x) (c : Member W) :
    V.Gives k u (G.next x c) fun y u' => u' = u ∧ if x = [] then y = (c, []) else (y.1 :: y.2).Perm x := by
  unfold Gates.next
  by_cases h : x = []
  · rw [if_pos h]; exact C.pure ⟨rfl, by simp [h]⟩
  · rw [if_neg h]; exact (first_holds C hx h).imp fun y u' _ p => ⟨p.1, by rw [if_neg h]; exact p.2⟩
end Firsts

variable (C : Units G V n)
include C
theorem every_holds {x : List (Member W)} (hx : V.Fits u n x) :
    Yields V (34 * x.length) u n (G.every x) (fun l => (x.map (V.value · l)).prod) (x ≠ [] ∧ ∀ c ∈ x, IsVector c) := by
  unfold Yields Gates.every
  have fold := C.foldlM (u := u) (k := 34) (l := List.range (x.length - 1)) (a := x)
    (f := fun l _ => do
      let (a, l) ← G.first l
      let (b, l) ← G.first l
      pure (l ++ [← G.mul a b]))
    (fun i y u' => y.length = x.length - i ∧ V.Fits u' n y ∧ (V.Each u' n fun l => (y.map (V.value · l)).prod = (x.map (V.value · l)).prod) ∧
      ((∀ c ∈ x, IsVector c) → ∀ c ∈ y, IsVector c)) ⟨rfl, hx, fun _ _ _ => rfl, id⟩ (by
      rintro i hi y u' - ⟨len, fit, val, liv⟩
      simp only [List.length_range] at hi
      refine C.bind (first_holds C.toChain (k := 0) fit (List.ne_nil_of_length_pos (by omega))) (by omega) ?_
      rintro ⟨a, y₁⟩ _ - ⟨rfl, p₁⟩
      have len₁ := p₁.length_eq
      have fit₁ : V.Fits _ n (a :: y₁) := fit.sub fun c m => p₁.subset m
      simp only [List.length_cons] at len₁
      refine C.bind (first_holds C.toChain (k := 0) (Reading.fits_cons.1 fit₁).2 (List.ne_nil_of_length_pos (by omega))) (by omega) ?_
      rintro ⟨b, y₂⟩ _ - ⟨rfl, p₂⟩
      have len₂ := p₂.length_eq
      have fit₂ : V.Fits _ n (b :: y₂) := (Reading.fits_cons.1 fit₁).2.sub fun c m => p₂.subset m
      simp only [List.length_cons] at len₂
      refine C.bind (mul_holds C (Reading.fits_cons.1 fit₁).1 (Reading.fits_cons.1 fit₂).1) (by omega) fun c u'' hl ⟨hc, vc, lc⟩ =>
        C.pure ⟨by simp; omega, Reading.fits_append.2 ⟨hl.fits (Reading.fits_cons.1 fit₂).2, hc⟩, fun g l m => ?_, fun all d md => ?_⟩
      · beta_reduce
        rw [← val (hl.agrees g) l m, ← (p₁.map _).prod_eq, List.map_cons, List.prod_cons, ← (p₂.map _).prod_eq]
        simp [vc g l m]; ring
      · rcases List.mem_append.1 md with md | md
        · exact liv all d (p₁.subset (List.mem_cons_of_mem _ (p₂.subset (List.mem_cons_of_mem _ md))))
        · rw [List.mem_singleton.1 md]
          exact lc ⟨liv all a (p₁.subset (by simp)), liv all b (p₁.subset (List.mem_cons_of_mem _ (p₂.subset (by simp))))⟩)
  refine C.bind fold (by simp; omega) fun y u' _ ⟨len, fit, val, liv⟩ => C.pure ?_
  simp only [List.length_range] at len
  match y, len, fit, val, liv with
  | [], len, _, val, _ =>
    refine ⟨by simp, val.mono fun l _ e => by simpa using e, fun h => ?_⟩
    have := List.length_pos_iff.2 h.1
    simp at len; omega
  | [a], _, fit, val, liv => exact ⟨fit, val.mono fun l _ e => by simpa using e, fun h => liv h.2 a (by simp)⟩
  | _ :: _ :: _, len, _, _, _ => simp at len; omega

theorem equal_holds {x : List (Member W)} (hx : V.Fits u n x) :
    Yields V (36 * x.length) u n (G.equal x) (fun l => ((x.zip x.tail).map fun y => 1 + V.value y.1 l + V.value y.2 l).prod)
      (2 ≤ x.length ∧ ∀ c ∈ x, IsVector c) := by
  unfold Yields Gates.equal
  have len : (x.zip x.tail).length = x.length - 1 := by simp
  have mem : ∀ y ∈ x.zip x.tail, y.1 ∈ x ∧ y.2 ∈ x := fun y m => ⟨(List.of_mem_zip m).1, List.mem_of_mem_tail (List.of_mem_zip m).2⟩
  generalize x.zip x.tail = z at *
  have map := C.mapM (u := u) (k := 2) (l := z) (g := fun y => G.sum [y.1, y.2, .One])
    (fun i a u' => ∀ h : i < z.length, V.Fits u' n [a] ∧ (V.Each u' n fun l => V.value a l = 1 + V.value z[i].1 l + V.value z[i].2 l) ∧
      (IsVector z[i].1 → IsVector a)) (fun i a u u' k hl h hi => ⟨hl.fits (h hi).1, hl.each (h hi).2.1, (h hi).2.2⟩) fun i h u' hl =>
      ((sum_holds C (x := [z[i].1, z[i].2, .One]) ((Reading.fits_cons.2 ⟨(hl.fits hx).one (mem _ (List.getElem_mem h)).1,
        Reading.fits_cons.2 ⟨(hl.fits hx).one (mem _ (List.getElem_mem h)).2, by simp⟩⟩))).more (k' := 2) (by simp)).imp fun a u'' _ p _ =>
          ⟨p.1, p.2.1.mono fun l _ e => by rw [e]; simp; ring, fun q => p.2.2 ⟨_, by simp, q⟩⟩
  refine C.bind map (by omega) fun m u' _ ⟨lm, hm⟩ => ?_
  have fit : V.Fits u' n m := fun w h => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
    exact (hm i hi (by omega)).1 w (by simp [e])
  refine (every_holds C fit).mono (by omega) fun a u'' hl ⟨ha, va, la⟩ => ⟨⟨ha, fun g l hlt => ?_, fun ⟨two, all⟩ => la ⟨?_, fun c h => ?_⟩⟩, rfl⟩
  · beta_reduce
    rw [va g l hlt]
    beta_reduce
    congr 1
    refine List.ext_getElem (by simp [lm]) fun i h₁ h₂ => ?_
    simp only [List.length_map] at h₁ h₂
    simpa using (hm i h₁ h₂).2.1 (hl.agrees g) l hlt
  · exact List.ne_nil_of_length_pos (by omega)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exact (hm i hi (by omega)).2.2 (all _ (mem _ (List.getElem_mem _)).1)

end Refine.Yedoma.Proof
