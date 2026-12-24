import Refine.Frazil.Proof.Tables.Levers.Lanes
/-! # The counter of deep places -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Result Rust frazil
open frazil.tables (Value)
open _root_.MoulinCores.Circuits (Bit)

/-- The number of places before place i that δ marks. -/
def before (δ : ℕ → Bool) (i : ℕ) : ℕ := (List.range i).countP δ
theorem before_le (δ : ℕ → Bool) (i : ℕ) : before δ i ≤ i := by simpa [before] using List.countP_le_length (p := δ) (l := List.range i)
theorem before_succ (δ : ℕ → Bool) (i : ℕ) : before δ (i + 1) = before δ i + if δ i then 1 else 0 := by
  simp [before, List.range_succ, List.countP_cons]
/-- Whether place i is marked and j marked places stand before it. -/
noncomputable def turn (δ : ℕ → Bool) (i j : ℕ) : Bit := bit (δ i = true) * bit (before δ i = j)
theorem count_step (δ : ℕ → Bool) (i j : ℕ) : (if j < i + 1 then bit (before δ i = j) + turn δ i j else 0) +
    (if j = 0 then 0 else turn δ i (j - 1)) = bit (before δ (i + 1) = j) := by
  have := before_le δ i
  rw [before_succ, turn, turn]
  cases δ i
  · simp only [Bool.false_eq_true, bit_False, zero_mul, add_zero, ite_self, if_false]
    split
    exacts [rfl, (bit_neg (by omega)).symm]
  · simp only [bit_True, one_mul, twice, ite_self, zero_add, if_true]
    split
    exacts [(bit_neg (by omega)).symm, bit_congr (by omega)]

variable {C B S D : Type} {all : C → D → Bit → Prop} {o : Wide (StateT C Result) B S} {H : ℕ → C → B → Bit → Prop}
  {Sh : ℕ → C → S → Bit → Prop} {g : ℕ} (W : Wired all o H Sh) (J : Joins all o g H) (δ : ℕ → Bool) {c : C}
include W J

theorem counted_tr {zero n d : B} {i : ℕ} (hz : H 0 c zero 0) (hn : ∀ j < min (i + 1) 5, H j c n (bit (before δ i = j)))
    (hd : ∀ j < min (i + 1) 5, H j c d (turn δ i j)) :
    Wt all (counted o g zero n d i) c fun c' r => ∀ j < min (i + 2) 5, H j c' r (bit (before δ (i + 1) = j)) := by
  unfold counted
  refine (W.add c n d false).bind fun c1 stay u1 p1 => ?_
  have stays (j) (hj : j < min (i + 1) 5) : H j c1 stay (bit (before δ i = j) + turn δ i j) := by simpa using p1 j _ _ (hn j hj) (hd j hj)
  have rest (c2 : C) (low : B) (u2 : Le all c1 c2)
      (q : ∀ j < min (i + 2) 5, H j c2 low (if j < i + 1 then bit (before δ i = j) + turn δ i j else 0)) :
      Wt all (o.join [(zero, 0, g), (d, 0, g * min (i + 1) 4)] >>= fun high => o.sum [low, high] false) c2
        fun c' r => ∀ j < min (i + 2) 5, H j c' r (bit (before δ (i + 1) = j)) := by
    refine (J.two c2 zero d 1 (min (i + 1) 4) (by omega) (by omega) (by simp)).bind fun c3 high u3 p3 => ?_
    refine (W.add c3 low high false).mono fun c4 r _ p4 j hj => ?_
    rw [← count_step]
    suffices e : H j c3 high (if j = 0 then 0 else turn δ i (j - 1)) by
      simpa only [Bool.false_eq_true, bit_False, add_zero] using p4 j _ _ (W.up j u3 _ _ (q j hj)) e
    split
    · subst j; exact p3.1 0 one_pos _ (W.up 0 (u1.trans u2) _ _ hz)
    · have := p3.2 (j - 1) (by omega) _ (W.up _ (u1.trans u2) _ _ (hd _ (by omega)))
      rwa [show 1 + (j - 1) = j by omega] at this
  dsimp only
  split
  · refine Tr.bind ((J.two c1 stay zero (i + 1) 1 (by omega) (by omega) (by simp)).mono fun c2 low _ p j hj => ?_) rest
    split
    · exact p.1 j ‹_› _ (stays j (by omega))
    · rw [show j = i + 1 + 0 by omega]; exact p.2 0 one_pos _ (W.up 0 u1 _ _ hz)
  · exact Tr.bind (.ret fun j hj => by rw [if_pos (by omega)]; exact stays j (by omega)) rest

variable [Inhabited B]
variable (H) in
/-- d holds the turns of the first n places. -/
def Turns (c : C) (d : List B) (n : ℕ) : Prop := d.length = n ∧ ∀ i < n, ∀ j < min (i + 1) 5, H j c d[i]! (turn δ i j)
omit J in
theorem Turns.up {c' : C} {d n} (h : Turns H δ c d n) (u : Le all c c') : Turns H δ c' d n :=
  ⟨h.1, fun i hi j hj => W.up j u _ _ (h.2 i hi j hj)⟩

theorem counter_tr {deep : B} (h : ∀ i < 64, H i c deep (bit (δ i = true))) :
    Wt all (counter o g deep) c fun c' r => H 0 c' r.2 0 ∧ Turns H δ c' r.1 64 := by
  unfold counter
  refine (J.each c 1 (fun _ => (deep, 0)) (by omega) (by simp) (by simp)).bind fun c1 x u1 p1 => ?_
  have hx := p1 0 one_pos _ (h 0 (by omega))
  refine (W.add c1 x x false).bind fun c2 zero u2 p2 => (W.add c2 x x true).bind fun c3 one u3 p3 => ?_
  have hz : H 0 c2 zero 0 := by simpa [twice] using p2 0 _ _ hx hx
  have h1 : H 0 c3 one 1 := by simpa [twice] using p3 0 _ _ (W.up 0 u2 _ _ hx) (W.up 0 u2 _ _ hx)
  have d0 : Turns H δ c3 [x] 1 := ⟨rfl, fun i hi j hj => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simpa [turn, before] using W.up 0 (u2.trans u3) _ _ hx⟩
  refine (counted_tr W J δ (W.up 0 u3 _ _ hz) (fun j hj => by obtain rfl : j = 0 := by omega
                                                              simpa [before] using h1) (d0.2 0 one_pos)).bind fun c4 n u4 p4 => ?_
  refine (Tr.fold _ (fun i c' (s : List B × B) => Turns H δ c' s.1 i ∧ ∀ j < min (i + 1) 5, H j c' s.2 (bit (before δ i = j))) 63 1 c4 _
    ⟨d0.up W δ u4, p4⟩ fun i c5 s i1 i2 u5 p5 => ?_).bind fun c5 r u5 p5 => .ret ⟨W.up 0 (u3.trans (u4.trans u5)) _ _ hz, p5.1⟩
  refine (J.each c5 (min (i + 1) 5) (fun _ => (deep, i)) (by omega) (fun _ _ => by dsimp only; omega) (by simp)).bind fun c6 y u6 p6 => ?_
  refine (W.mul c6 y s.2).bind fun c7 d u7 p7 => .map ?_
  have hd (j) (hj : j < min (i + 1) 5) : H j c7 d (turn δ i j) :=
    p7 j _ _ (p6 j hj _ (W.up i (u1.trans (u2.trans (u3.trans (u4.trans u5)))) _ _ (h i (by omega)))) (W.up j u6 _ _ (p5.2 j hj))
  refine (counted_tr W J δ (W.up 0 (u3.trans (u4.trans (u5.trans (u6.trans u7)))) _ _ hz)
    (fun j hj => W.up j (u6.trans u7) _ _ (p5.2 j hj)) hd).mono fun c8 n' u8 p8 => ⟨⟨by simp [p5.1.1], fun k hk j hj => ?_⟩, p8⟩
  rw [snoc_get _ _ _ (by have := p5.1.1; omega), p5.1.1]
  split
  · subst k; exact W.up j u8 _ _ (hd j hj)
  · exact W.up j (u6.trans (u7.trans u8)) _ _ (p5.1.2 k (by omega) j hj)

omit W in
theorem takes_tr {d : List B} {zero : B} {j : ℕ} (hj : j < 5) (hz : H 0 c zero 0) (h : Turns H δ c d 64) :
    Wt all (takes o g d zero j) c fun c' r => ∀ i < 64, H i c' r (turn δ i j) := by
  refine (J.each c 64 (fun i => if i < j then (zero, 0) else (d[i]!, j)) le_rfl (fun i _ => by split <;> dsimp only <;> omega)
    (List.map_congr_left fun i _ => by split <;> rfl)).mono fun c' r _ p i hi => p i hi _ ?_
  split
  · have := before_le δ i
    rwa [turn, bit_neg (p := before δ i = j) (by omega), mul_zero]
  · exact h.2 i hi j (by omega)

omit W [Inhabited B] in
theorem lent_tr {x : Value B} {v : Bit} {j : ℕ} (hj : j < 5) (h : VH (H j) c x v) :
    Wt all (lent o g j x) c fun c' r => ∀ i < 64, VH (H i) c' r v := by
  cases x with
  | Fixed b => exact .ret fun _ _ => h
  | Bits x => exact .map ((J.each c 64 (fun _ => (x, j)) le_rfl (fun _ _ => by dsimp only; omega) (by simp)).mono fun _ _ _ p i hi => p i hi _ h)

end Refine.Frazil.Tables.Proof
