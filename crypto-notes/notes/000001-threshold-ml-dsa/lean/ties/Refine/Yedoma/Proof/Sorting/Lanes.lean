import Refine.Yedoma.Proof.Sorting.Within
/-! # The steps of the sorting that work lane by lane -/
noncomputable section
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std yedoma
open _root_.ExactSeeds.Sorter (Row Bit upto above fill count ones trim)
open _root_.ExactSeeds.Proof
/-- The row of the count N. -/
abbrev just := Sorter.«only»
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u : V.World} {n L : ℕ}

theorem sums_holds (hC : Units G V L) {l : List (Member W)} (h : V.Fits u n l) :
    V.Gives (4 * l.length) u (G.sums l) fun r u' => r.length = l.length ∧ V.Fits u' n r ∧
      V.Each u' n fun x => ∀ k < l.length, row V r x k = upto (row V l x) k := by
  refine hC.map (((hC.foldlM (k := 2) (fun i (a : List (Member W) × Member W) u' => a.1.length = i ∧ V.Fits u' n a.1 ∧ V.Fits u' n [a.2] ∧
    V.Each u' n fun x => V.value a.2 x = ∑ k ∈ Finset.range i, row V l x k ∧ ∀ k < i, row V a.1 x k = upto (row V l x) k)
    ⟨rfl, by simp, by simp, fun _ _ _ => by simp⟩ ?_).more (by omega)).imp fun a _ _ h => ⟨h.1, h.2.1, h.2.2.2.mono fun _ _ e => e.2⟩)
  rintro i hi a u1 l1 ⟨e, a1, a2, a3⟩
  refine hC.bind (sum2 hC a2 ((l1.fits h).one (List.getElem_mem hi))) le_rfl ?_
  rintro b u2 l2 ⟨b1, b2⟩
  refine hC.pure ⟨by simp [e], Reading.fits_append.2 ⟨l2.fits a1, b1⟩, b1, fun ag x hx => ?_⟩
  obtain ⟨c1, c2⟩ := a3 (l2.agrees ag) x hx
  have s : V.value b x = ∑ k ∈ Finset.range (i + 1), row V l x k := by
    rw [b2 ag x hx, Finset.sum_range_succ, ← c1]; simp [row, hi]
  refine ⟨s, fun k hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
  · rw [← c2 k c]; simp [row, List.getElem?_append_left (e ▸ c)]
  · rw [upto, ← s]; simp [row, ← e]

theorem more_holds (hC : Units G V L) {l : List (Member W)} (h : V.Fits u n l) :
    V.Gives (4 * l.length) u (G.more l) fun r u' => r.length = l.length - 1 ∧ V.Fits u' n r ∧
      V.Each u' n fun x => ∀ k < l.length - 1, row V r x k = above (l.length - 1) (row V l x) k := by
  refine ((more_many hC h).more (by omega)).imp fun r u' _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono fun x _ e k hk => ?_⟩
  rw [row_eq, e, more_get _ (by simpa using hk), vals_length]
  exact congrArg (above _ · k) (funext fun j => (row_eq l x j).symm)

theorem fill_holds (hC : Units G V L) {l : List (Member W)} {ν : Member W} (h : V.Fits u n (ν :: l)) (hl : 1 ≤ l.length) :
    V.Gives (2 * l.length + 2) u (G.fill ν l) fun r u' => r.length = l.length ∧ V.Fits u' n r ∧
      V.Each u' n fun x => row V r x = fill (V.value ν x) l.length (row V l x) := by
  obtain ⟨hν, h⟩ := Reading.fits_cons.1 h
  refine ((fill_many hC h hν).more (by omega)).imp fun r u' _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono fun x _ e => funext fun k => ?_⟩
  rw [row_eq, e, fill_get _ (by simpa using hl), vals_length]
  exact congrArg (fill _ _ · k) (funext fun j => (row_eq l x j).symm)

theorem blocks_holds (hC : Units G V n) {flags : W} {cap : ℕ} (h : V.Has u flags (8 * n)) (hcap : cap ≤ 8) :
    V.Gives 1700 u (G.blocks flags n cap) fun r u' => r.length = cap + 1 ∧ V.Fits u' n r ∧
      V.Each u' n fun x => row V r x = count cap fun t => V.val flags (t * n + x) := by
  refine hC.bind (cuts_holds hC h le_rfl) (by omega) ?_
  rintro c u1 l1 ⟨c0, c1, c2⟩
  refine hC.bind (add_units hC u1 [c] 4 .Joined 8 (by omega) (by simpa using ⟨c0.le, c1⟩) nofun) (by omega) ?_
  rintro ⟨d, up⟩ u2 l2 ⟨d0, d1, -, -, -, d2⟩
  refine hC.bind (fold_sim hC (n := n) (k := 34) (l := List.range' 1 8) (vals V) (fun i a u' => a.length = i + 1 ∧ V.Fits u' n a)
    (fun x e r => e ++ [(vals V d x).getD r.log2 0 * e.getD (r - 2 ^ r.log2) 0]) ⟨rfl, by simp⟩ ?_) (by simp) ?_
  · rintro i hi a u3 l3 ⟨a0, a1⟩
    refine hC.bind (mul_one' hC ((l3.fits d1).get _) (a1.get _)) le_rfl ?_
    rintro b u4 l4 ⟨b1, b2⟩
    exact hC.pure ⟨⟨by simp [a0], Reading.fits_append.2 ⟨l4.fits a1, b1⟩⟩, b2.mono fun x _ e => by
      simp only [vals_append, vals_cons, vals_nil, e, value_get]⟩
  rintro e u3 l3 ⟨⟨e0, e1⟩, e2⟩
  have e0 : e.length = 9 := e0
  refine hC.bind (hot_many hC e1 (by omega)) (by simp [e0]) ?_
  rintro r u4 l4 ⟨r0, r1, r2⟩
  refine hC.pure ⟨by simp; omega, r1.sub fun _ => List.mem_of_mem_take, fun ag x hx => funext fun k => ?_⟩
  have a3 := l4.agrees ag
  have a2 := l3.agrees a3
  have s : V.weight c x = ones (fun t => V.val flags (t * n + x)) 8 := by
    rw [← Sorter.ones_congr fun t ht => c2 (l2.agrees a2) x hx t ht, funext (row_eq c x), ones_get, List.take_of_length_le (by simp [c0])]
    simp [Reading.weight, vals, Function.comp_def]
  have le := Sorter.ones_le (fun t => V.val flags (t * n + x)) 8
  have d0 : d.length = 4 := d0
  obtain ⟨d₀, d₁, d₂, d₃, rfl⟩ : ∃ a b c e, d = [a, b, c, e] := by
    match d, d0 with | [a, b, c, e], _ => exact ⟨a, b, c, e, rfl⟩
  have num := (d2 a2 x hx).1
  simp only [Reading.number, Reading.total, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, s] at num
  have num : Nat.ofDigits 2 [(V.value d₀ x).val, (V.value d₁ x).val, (V.value d₂ x).val, (V.value d₃ x).val] =
      ones (fun t => V.val flags (t * n + x)) 8 := by rw [num]; simp [Reading.weight]; omega
  have f := forms_unit (V.value d₀ x) (V.value d₁ x) (V.value d₂ x) (V.value d₃ x) (num ▸ le)
  have g : vals V r x = unitP 9 (ones (fun t => V.val flags (t * n + x)) 8) := by
    rw [r2 ag x hx]; beta_reduce; rw [e2 a3 x hx, ← num, ← f]; rfl
  rw [row_eq, vals_take, g, (block _).2, List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs with c1 c2 c2
  · rw [← List.getD_eq_getElem?_getD, unit_get, if_pos ⟨c2.1, by omega⟩]
  · rw [← List.getD_eq_getElem?_getD, unit_get, if_neg (by omega)]
  · omega
  · rfl

theorem within_holds (hC : Units G V n) {f ρ : List (Member W)} {ν : Member W} (h : V.Fits u n (ν :: f ++ ρ)) (hf : f.length = 8)
    (hρ : ρ.length = 7 ∨ ρ.length = 8) :
    V.Gives 3100 u (G.within f ρ ν) fun r u' => r.length = 8 ∧ V.Fits u' n r ∧ V.Each u' n fun x =>
      (∀ a < 8, row V f x a = 1 → ones (row V f x) a < ρ.length → row V ρ x = just (ones (row V f x) a) → V.value ν x = 1 →
        row V r x = just a) ∧ (row V ρ x = 0 → V.value ν x = 0 → row V r x = 0) := by
  obtain ⟨hν, h⟩ := Reading.fits_cons.1 h
  obtain ⟨h1, h2⟩ := Reading.fits_append.1 h
  refine ((within_many hC h1 h2 hν (by omega))).imp fun r u' _ ⟨r0, r1, r2⟩ =>
    ⟨r0, r1, r2.mono fun x _ e => ⟨fun a ha fa lt eρ eν => funext fun k => ?_, fun eρ eν => funext fun k => ?_⟩⟩
  · rw [funext (row_eq f x), ones_get] at lt eρ
    rw [row_eq] at fa
    have eρ' : vals V ρ x = unitP ρ.length (((vals V f x).take a).map (·.val)).sum := by
      refine List.ext_getElem (by simp [unitP]) fun i c c' => ?_
      have := congrFun eρ i
      rw [row_eq, List.getD_eq_getElem _ _ c] at this
      simp [this, unitP, just, Sorter.«only»]
    have hl : (vals V f x).length = 8 := by simpa using hf
    rw [row_eq, e]; beta_reduce; rw [eρ', eν]
    generalize vals V f x = y at hl fa lt
    match y, hl with
    | [y0, y1, y2, y3, y4, y5, y6, y7], _ =>
      rw [within_unit hρ _ _ _ _ _ _ _ _ ha fa lt, unit_get, just, Sorter.«only»]
      split_ifs <;> first | rfl | omega
  · have eρ' : vals V ρ x = List.replicate ρ.length 0 := by
      refine List.ext_getElem (by simp) fun i c c' => ?_
      have := congrFun eρ i
      rw [row_eq, List.getD_eq_getElem _ _ c] at this
      simp [this]
    rw [row_eq, e]; beta_reduce; rw [eρ', eν, within_zero hρ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

/-- A payload of members in lane x, as eleven bits. -/
noncomputable def pay (V : Reading σ W S) (kind : profile.Kind) (l : List (Member W)) (x : ℕ) : Row := fun i =>
  open Classical in if kind = .Low ∨ i < 9 then row V l x i else if i = 10 then row V l x 9 else 0

theorem trim_holds (hC : Units G V n) {kind : profile.Kind} {l : List (Member W)} {ν ok : Member W} (h : V.Fits u n (ν :: ok :: l))
    (hl : l.length = payloadSize kind) :
    V.Gives 512 u (G.trim kind l ν ok) fun r u' => V.Fits u' n [r.1, r.2] ∧ V.Each u' n fun x =>
      (V.value r.1 x, V.value r.2 x) = trim (V.value ok x) (V.value ν x) (pay V kind l x) := by
  obtain ⟨hν, h⟩ := Reading.fits_cons.1 h
  obtain ⟨hok, h⟩ := Reading.fits_cons.1 h
  refine hC.bind (map_sim hC (n := n) (k := 2) (l := List.range' 2 7) (fun i x => 1 + row V l x i)
    fun t _ u' j la => no_one hC ((la.fits h).get t)) (by simp) ?_
  rintro p u1 l1 ⟨p0, p1, p2⟩
  have p0 : p.length = 7 := p0
  refine hC.bind (every_one hC (l := ok :: p) (Reading.fits_cons.2 ⟨l1.fits hok, p1⟩)) (by simp [p0]) ?_
  rintro zero u2 l2 ⟨z1, z2⟩
  have m2 := hC.next l1 l2
  refine hC.bind (mul_one' hC ((m2.fits h).get 0) ((m2.fits h).get 1)) (by simp [p0]) ?_
  rintro pair u3 l3 ⟨q1, q2⟩
  refine hC.bind (no_one hC q1) (by simp [p0]) ?_
  rintro under u4 l4 ⟨w1, w2⟩
  have m4 := hC.next (hC.next m2 l3) l4
  refine hC.bind (sum_one hC (l := [.One, l[0]!, l[1]!, pair]) (Reading.fits_cons.2 ⟨by simp, Reading.fits_cons.2 ⟨(m4.fits h).get 0,
    Reading.fits_cons.2 ⟨(m4.fits h).get 1, l4.fits q1⟩⟩⟩)) (by simp [p0]) ?_
  rintro neither u5 l5 ⟨e1, e2⟩
  refine hC.bind (mul_one' hC (((hC.next m4 l5).fits h).get (l.length - 1)) (l5.fits w1)) (by simp [p0]) ?_
  rintro lowest u6 l6 ⟨s1, s2⟩
  refine hC.bind (mul_one' hC ((hC.next (hC.next (hC.next l3 l4) l5) l6).fits z1) s1) (by simp [p0]) ?_
  rintro cut u7 l7 ⟨c1, c2⟩
  have m7 := hC.next (hC.next (hC.next m4 l5) l6) l7
  have z7 := hC.next (hC.next (hC.next (hC.next l3 l4) l5) l6) l7
  have lone : One 68 u7 n (open Classical in if kind = .Low then do G.mul zero (← G.mul l[9]! neither) else pure .Zero)
      fun x => V.value zero x * (pay V kind l x 9 * V.value neither x) := by
    split
    · next c =>
      refine hC.bind (mul_one' hC ((m7.fits h).get 9) ((hC.next l6 l7).fits e1)) (by simp) ?_
      rintro b u8 l8 ⟨b1, b2⟩
      exact (mul_one' hC ((hC.next z7 l8).fits z1) b1).imp fun _ _ l9 h =>
        ⟨h.1, (h.2.and (l9.each b2)).mono fun x _ e => by simp only [e.1, e.2, pay, c, true_or, if_true, row]⟩
    · next c => exact hC.pure ⟨by simp, fun _ x _ => by simp [pay, c]⟩
  have jp {α β : Type} (c : Prop) [Decidable c] (a : Does σ α) (b : α → Does σ β) (d : Does σ β) (f : β → Does σ (Member W × Member W)) :
      (if c then a >>= fun y => b y >>= f else d >>= f) = (if c then a >>= b else d) >>= f := by split <;> simp
  dsimp only
  rw [jp]
  refine hC.bind lone (by simp [p0]) ?_
  rintro lone u8 l8 ⟨o1, o2⟩
  refine hC.bind (sum_one hC (l := [ν, cut, lone]) (Reading.fits_cons.2 ⟨(hC.next m7 l8).fits hν,
    Reading.fits_cons.2 ⟨l8.fits c1, o1⟩⟩)) (by simp [p0]) ?_
  rintro live u9 l9 ⟨v1, v2⟩
  refine hC.pure ⟨Reading.fits_cons.2 ⟨v1, l9.fits o1⟩, fun ag x hx => ?_⟩
  have a8 := l9.agrees ag
  have a7 := l8.agrees a8
  have a6 := l7.agrees a7
  have a5 := l6.agrees a6
  have a4 := l5.agrees a5
  have a3 := l4.agrees a4
  have a2 := l3.agrees a3
  have side : V.value l[l.length - 1]! x = pay V kind l x 10 := by
    by_cases c : kind = .Low <;> simp [pay, c, hl, payloadSize, row]
  have low : ∀ i < 9, row V l x i = pay V kind l x i := fun i hi => by simp [pay, hi]
  have zv : V.value zero x = V.value ok x * ∏ i ∈ Finset.Ico 2 9, (1 + pay V kind l x i) := by
    simp only [z2 a2 x hx, vals_cons, p2 (l2.agrees a2) x hx, List.prod_cons]
    simp [List.range', Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, low, mul_assoc]
  have l0 : V.value l[0]! x = pay V kind l x 0 := low 0 (by omega)
  have l1 : V.value l[1]! x = pay V kind l x 1 := low 1 (by omega)
  simp only [v2 ag x hx, o2 a8 x hx, c2 a7 x hx, s2 a6 x hx, e2 a5 x hx, w2 a4 x hx, q2 a3 x hx, vals_cons, vals_nil, List.sum_cons,
    List.sum_nil, side, l0, l1, zv, trim, Reading.value_one, Prod.mk.injEq]
  constructor <;> ring

theorem tables_holds (hC : Units G V n) {digits : List W} {live : W} (hl : digits.length = 11) (h : ∀ w ∈ live :: digits, V.Has u w n) :
    V.Gives 5700 u (G.tables digits live) fun r u' => r.1.length = 34 ∧ r.2.length = 32 ∧ (∀ w ∈ r.1 ++ r.2, V.Has u' w n) ∧
      V.Each u' n fun l => (∀ h < 34, V.digit r.1 l h = ExactSeeds.Lines.tableA (V.val live l) (V.digit digits l) h) ∧
        ∀ k < 32, V.digit r.2 l k = ExactSeeds.Lines.tableB (V.digit digits l) k := by
  refine small hC (h live (by simp)) fun hn => ?_
  have hd : V.Fits u n (digits.map .Is) := fun w hw => h w (by simp at hw; simp [hw])
  have hv : V.Fits u n [.Is live] := by simpa using h live (by simp)
  have oh {u' : V.World} {x : List (Member W)} {a} (hx : V.Fits u' n x) (ha : V.Fits u' n [a]) := onehot_holds hC hx ha
  have ws {u' : V.World} {x : List (Member W)} (hx : V.Fits u' n x) := wires_holds hC hn hx
  refine hC.bind (hC.lanesOf (k := 0) (h live (by simp))) (by omega) ?_
  rintro _ _ - ⟨rfl, rfl⟩
  have n1 : ((digits.map gates.Bit.Is).take 5).length = 5 := by simp [hl]
  have n2 : (((digits.map gates.Bit.Is).take 10).drop 5).length = 5 := by simp [hl]
  refine hC.bind (oh (hd.sub fun _ => List.mem_of_mem_take (i := 5)) (a := .One) (by simp)) (by simp only [n1]; omega) ?_
  rintro low u1 l1 ⟨a0, a1, a2⟩
  refine hC.bind (oh ((l1.fits hd).sub fun _ c => List.mem_of_mem_take (i := 10) (List.mem_of_mem_drop (i := 5) c)) (l1.fits hv))
    (by simp only [n1, n2]; omega) ?_
  rintro high u2 l2 ⟨b0, b1, b2⟩
  simp only [n1, n2] at a0 a2 b0 b2 ⊢
  have m2 := hC.next l1 l2
  refine hC.bind (mul_one' hC (m2.fits hv) ((m2.fits hd).get 10)) (by omega) ?_
  rintro top u3 l3 ⟨t1, t2⟩
  refine hC.bind (mul_one' hC t1 (((hC.next m2 l3).fits hd).get 5)) (by omega) ?_
  rintro odd u4 l4 ⟨o1, o2⟩
  refine hC.bind (sum2 hC (l4.fits t1) o1) (by omega) ?_
  rintro even u5 l5 ⟨e1, e2⟩
  have m5 := hC.next (hC.next l3 l4) l5
  refine hC.bind (sum2 hC ((m5.fits b1).get 0) e1) (by omega) ?_
  rintro p u6 l6 ⟨p1, p2⟩
  refine hC.bind (sum2 hC (((hC.next m5 l6).fits b1).get 1) ((hC.next l5 l6).fits o1)) (by omega) ?_
  rintro q u7 l7 ⟨q1, q2⟩
  have m7 := hC.next l6 l7
  have n3 : (p :: q :: high.drop 2 ++ [even, odd]).length = 34 := by simp [b0]
  refine hC.bind (ws (x := p :: q :: high.drop 2 ++ [even, odd]) (Reading.fits_append.2 ⟨Reading.fits_cons.2 ⟨l7.fits p1,
    Reading.fits_cons.2 ⟨q1, ((hC.next m5 m7).fits b1).sub fun _ => List.mem_of_mem_drop⟩⟩,
    Reading.fits_cons.2 ⟨m7.fits e1, (hC.next l5 m7).fits o1⟩⟩)) (by simp only [n3]; omega) ?_
  rintro A u8 l8 ⟨A0, A1⟩
  have m8 := hC.next (hC.next (hC.next l2 m5) m7) l8
  refine hC.bind (ws (m8.fits a1)) (by simp only [n3, a0]; omega) ?_
  rintro B u9 l9 ⟨B0, B1⟩
  rw [n3] at A0
  refine hC.pure ⟨A0, by simpa [a0] using B0, fun w hw => ?_, fun ag x hx => ?_⟩
  · rcases List.mem_append.1 hw with c | c <;> obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem c
    exacts [l9.has (A1 i hi).1, (B1 i hi).1]
  have a8 := l9.agrees ag
  have a7 := l8.agrees a8
  have a6 := l7.agrees a7
  have a5 := l6.agrees a6
  have a4 := l5.agrees a5
  have a3 := l4.agrees a4
  have a2' := l3.agrees a3
  have dv : ∀ i < 11, V.value (digits.map gates.Bit.Is)[i]! x = V.digit digits x i := fun i hi => by
    simp [Reading.digit, show i < digits.length by omega]
  have factor (k i : ℕ) (y : Bit) : (if k.testBit i then y else 1 + y) = 1 + y + ExactSeeds.Lines.bit k i := by
    have : ExactSeeds.Lines.bit k i = if k.testBit i then 1 else 0 := by
      rw [ExactSeeds.Lines.bit, Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with c | c <;> simp [c]
    rw [this]; split_ifs
    · rw [add_right_comm, Sorter.add_self, zero_add]
    · rw [add_zero]
  have hi : ∀ k < 32, V.value high[k]! x = V.val live x * ExactSeeds.Lines.hot 5 (fun i => V.digit digits x (5 + i)) k := by
    intro k hk
    rw [b2 a2' x hx k hk, ExactSeeds.Lines.hot]
    refine congrArg _ (Finset.prod_congr rfl fun i c => ?_)
    have c := Finset.mem_range.1 c
    rw [factor, ← dv (5 + i) (by omega)]
    simp [show 5 + i < 10 by omega]
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have : V.digit A x k = V.value (p :: q :: high.drop 2 ++ [even, odd])[k]! x := by
      rw [← (A1 k (by omega)).2 a8 x hx]; simp [Reading.digit, show k < A.length by omega]
    rw [this, ExactSeeds.Lines.tableA]
    have tv := t2 a3 x hx
    have ov := o2 a4 x hx
    have ev := e2 a5 x hx
    simp only [dv 10 (by omega), dv 5 (by omega), Reading.value_is] at tv ov ev
    split_ifs with c0 c1 c2 c3
    · subst c0
      simpa only [List.cons_append, List.getElem!_cons_zero, hi 0 (by omega), ev, ov, tv, add_assoc] using p2 a6 x hx
    · subst c1
      simpa only [List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ, hi 1 (by omega), ov, tv] using q2 a7 x hx
    · beta_reduce; rw [← hi k c2]
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have c : k + 2 < high.length := by omega
      simp [List.getElem?_append_left, b0, show k < 30 by omega, add_comm 2, List.getElem?_eq_getElem c]
    · subst c3
      rw [← tv] at *
      rw [← ov, ← ev]; simp [b0]
    · obtain rfl : k = 33 := by omega
      rw [← tv, ← ov]; simp [b0]
  · have : V.digit B x k = V.value low[k]! x := by
      rw [← (B1 k (by omega)).2 ag x hx]; simp [Reading.digit, show k < B.length by omega]
    rw [this, a2 (m8.agrees a8) x hx k hk, ExactSeeds.Lines.tableB, ExactSeeds.Lines.hot, Reading.value_one, one_mul]
    refine Finset.prod_congr rfl fun i c => ?_
    have c := Finset.mem_range.1 c
    rw [factor, ← dv i (by omega)]
    simp [c]
end Refine.Yedoma.Proof.Sorting
