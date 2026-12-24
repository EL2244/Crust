import MoulinUnaided.Proof.Names.Eval
open Moulin MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Proof.Names
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout Shared.Games
open MoulinUnaided.Layout.Trail (nil takes shows)
variable {Ω ι : Type} {Z : States Ω} {V : View} {pre : Set Ω} {ω : Ω}

def Bit (x : Fp) : Prop := x * x = x
theorem Bit.cases {x : Fp} (h : Bit x) : x = 0 ∨ x = 1 := by
  by_cases h0 : x = 0
  exacts [.inl h0, .inr (mul_left_cancel₀ h0 (h.trans (mul_one x).symm))]
theorem Bit.mul {x y : Fp} (hx : Bit x) (hy : Bit y) : Bit (x * y) := by
  unfold Bit at *; linear_combination y * y * hx + x * hy
def sN (s : ι → Sign) : Set Key := .range fun i => .inl (.sign (s i))
def sT (s : ι → Sign) : Set (Sign ⊕ Lab) := .range fun i => .inl (s i)
theorem plays_signs [Fintype ι] (s : ι → Sign) (hs : Injective s) (hu : ∀ i, (s i).Uses V.k) (hq : V.Squares) :
    Plays Z V pre (signs ι) (sN s) (sT s) (V.sign ∘ s) (.signs V s) := by
  simp only [Trail.signs, all_cons, all_nil]
  refine ((plays_fresh (fun i => .inl (.sign (s i))) fun i j e => hs (by simpa using e)).bind (T' := sT s) (R' := ∅)
    ((plays_mul (fun i => prod (.sign (s i))) fun ω _ i => φ_sign Z (hu i) ω).then ?_) (Set.disjoint_empty _)).mono
    (Set.union_empty _).le (Set.empty_union _)
  exact (plays_tell (T := sT s) (x := fun i => prod (.sign (s i))) (V.sq ∘ s) fun _ => Set.forall_mem_range).last
    (.need (fun i => (hq _ (hu i)).2) (plays_pure _))
theorem plays_bits [Fintype ι] (s : ι → Sign) (hs : Injective s) (hu : ∀ i, (s i).Uses V.k) (hq : V.Squares) :
    Plays Z V pre (bits ι) (sN s) (sT s) (V.bit ∘ s) (.signs V s) := (plays_signs s hs hu hq).map _
theorem sign_sq {s : Sign} (hu : s.Uses V.k) (hq : V.Squares) (h : Holds Z V ω (.inl s)) :
    Z.φ V.k ω (V.sign s) * Z.φ V.k ω (V.sign s) = 1 := by
  have e : V.sq s = _ := Eq.trans h (φ_sign Z hu ω)
  have h0 := (hq s hu).2
  have h1 := (root_spec (Z.φ V.k ω (atom (.cell (.sign s))))).2
  rw [View.sign, map_smul, smul_eq_mul]
  rw [← e] at h1
  have h2 : root (V.sq s) ≠ 0 := fun h => h0 (by rw [← h1, h, zero_mul])
  field_simp
  rw [sq, sq, h1, e]
theorem bit_bit {s : Sign} (hu : s.Uses V.k) (hq : V.Squares) (h : Holds Z V ω (.inl s)) : Bit (Z.φ V.k ω (V.bit s)) := by
  have := sign_sq hu hq h
  rw [View.bit, map_smul, map_add, φ_one, smul_eq_mul, Bit]
  have h2 := two_ne
  field_simp
  linear_combination this
theorem shows_blind {β : Blind} (hu : β.Uses V.k) : V.Shows (.tie (.blind β)) := by
  refine ⟨hu, ?_, fun _ _ h => by rcases h with ⟨h, -⟩ | ⟨_, h⟩ <;> cases h⟩
  rcases β with _ | ⟨c, r, j, s⟩ | _ | _
  · exact nofun
  · rcases c with _ | (_ | _) | _ <;> simp [Mask.round, Cmp.at]
  · simp only [Mask.round]; split_ifs <;> exact nofun
  · exact nofun
theorem square_eq (hω : ω ∈ Aux Z V) {β : Blind} (hu : β.Uses V.k) :
    Z.φ V.k ω (V.square β) = Z.φ V.k ω (V.blinded β) * Z.φ V.k ω (V.blinded β) := by
  have e : Z.φ V.k ω (V.blinded β) = _ := tied_eq (m := .blind β) hω (shows_blind hu)
  have e' := φ_blind Z hu ω
  simp only [View.square, map_add, map_smul, φ_one, smul_eq_mul, e, e']
  ring
theorem both_eq (hω : ω ∈ Aux Z V) {β : Blind} (hu : β.Uses V.k) {x y : Lin} (e : V.blinded β = x + y)
    (hx : Bit (Z.φ V.k ω x)) (hy : Bit (Z.φ V.k ω y)) : Z.φ V.k ω (V.both β x y) = Z.φ V.k ω x * Z.φ V.k ω y := by
  rw [View.both, map_smul, map_sub, map_sub, square_eq hω hu, e, map_add, smul_eq_mul]
  have h2 := two_ne
  unfold Bit at hx hy
  field_simp
  linear_combination hx + hy
def numS (n : NumId) (p : Fin n.g × Fin 2) : Sign := .bit n p.1 p.2
theorem num_bit {n : NumId} (hu : n.Uses V.k) (hq : V.Squares) (h : ω ∈ Tr Z V (sT (numS n))) (p) :
    Bit (Z.φ V.k ω ((V.num n).bit p)) := bit_bit (s := numS n p) hu hq (h _ ⟨p, rfl⟩)
theorem num_pair (hω : ω ∈ Aux Z V) {n : NumId} (hu : n.Uses V.k) (hq : V.Squares) (h : ω ∈ Tr Z V (sT (numS n))) (i) :
    Z.φ V.k ω ((V.num n).pair i) = Z.φ V.k ω ((V.num n).bit (i, 1)) * Z.φ V.k ω ((V.num n).bit (i, 0)) :=
  both_eq hω (β := .pair n i) hu rfl (num_bit hu hq h (i, 1)) (num_bit hu hq h (i, 0))
theorem plays_num (hp : pre ⊆ Aux Z V) (n : NumId) (hu : n.Uses V.k) (hq : V.Squares) :
    Plays Z V pre (num n.g) (sN (numS n)) (sT (numS n)) (V.num n) (.num V n) :=
  .of (by rfl) <| (plays_bits (numS n) (fun p p' e => by cases p; cases p'; cases e; rfl) (fun _ => hu) hq).last
    ((plays_mul (V.num n).pair fun _ hω i => num_pair (hp (Set.inter_subset_left hω)) hu hq (Set.inter_subset_right hω) i).then (plays_pure _))

def Seg (φ : Lin →ₗ[Fp] Fp) (x : Lin × Lin) : Prop := Bit (φ x.1) ∧ Bit (φ x.2) ∧ φ x.1 * φ x.2 = 0
def Sound {g : ℕ} (φ : Lin →ₗ[Fp] Fp) (x : Box.Num g Lin) : Prop :=
  (∀ p, Bit (φ (x.bit p))) ∧ ∀ i, φ (x.pair i) = φ (x.bit (i, 1)) * φ (x.bit (i, 0))
theorem seg_segment {g : ℕ} {φ : Lin →ₗ[Fp] Fp} (h1 : φ 1 = 1) {x : Box.Num g Lin} (h : Sound φ x) (k : ℕ) (i) :
    Seg φ (x.segment k i) := by
  unfold Num.segment Seg Bit
  generalize Fin.ofNat 4 (k / 4 ^ i.val) = c
  have hw := h.2 i
  rcases (h.1 (i, 1)).cases with hu | hu <;> rcases (h.1 (i, 0)).cases with hv | hv <;> rw [hu, hv] at hw <;>
    fin_cases c <;> simp [sum_filter, Fin.sum_univ_four, h1, hu, hv, hw]
theorem round_length (c r) : ∀ j l, (V.round c r j l).length = (l.length + 1) / 2
  | _, [] => rfl
  | _, [_] => by simp [View.round]
  | j, x :: y :: l => by rw [View.round, List.length_cons, round_length c r (j + 1) l]; simp; omega
theorem segs_length (c : Cmp) : ∀ r ≤ 5, (V.segs c r).length = c.len r
  | 0, _ => by cases c <;> simp [View.segs, View.start, Cmp.len]
  | r + 1, h => by
    rw [View.segs, round_length, segs_length c r (by omega)]
    have : r < 5 := h
    cases c <;> simp only [Cmp.len, Cmp.g] <;> interval_cases r <;> rfl
theorem len_le (c : Cmp) (r : ℕ) : c.len r ≤ 23 := by
  have : c.g ≤ 23 := by cases c <;> simp [Cmp.g]
  have h : 0 < 2 ^ r := by positivity
  rw [Cmp.len, Nat.div_le_iff_le_mul_add_pred h]
  omega
theorem round_both (hω : ω ∈ Aux Z V) {c : Cmp} (hc : c.Uses V.k) (r : Fin 5) {j : ℕ} {x y l}
    (e : (V.segs c r).drop (2 * j) = x :: y :: l) (hx : Seg (Z.φ V.k ω) x) (hy : Seg (Z.φ V.k ω) y) :
    Z.φ V.k ω (V.both (.round c r (.ofNat 12 j) 0) x.2 y.1) = Z.φ V.k ω x.2 * Z.φ V.k ω y.1 ∧
      (l ≠ [] → Z.φ V.k ω (V.both (.round c r (.ofNat 12 j) 1) x.2 y.2) = Z.φ V.k ω x.2 * Z.φ V.k ω y.2) := by
  have hl := congrArg List.length e
  rw [List.length_drop, segs_length c r (by omega), List.length_cons, List.length_cons] at hl
  have h23 := len_le c r
  have hj : (Fin.ofNat 12 j).val = j := Nat.mod_eq_of_lt (by omega)
  have e0 : (V.segs c r).getD (2 * j) 0 = x := by
    rw [List.getD_eq_getElem?_getD, ← Nat.add_zero (2 * j), ← List.getElem?_drop, e]; rfl
  have e1 : (V.segs c r).getD (2 * j + 1) 0 = y := by rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, e]; rfl
  refine ⟨both_eq hω (β := .round c r (.ofNat 12 j) 0) ⟨hc, by rw [hj]; simp; omega⟩ ?_ hx.2.1 hy.1,
    fun h => both_eq hω (β := .round c r (.ofNat 12 j) 1) ⟨hc, ?_⟩ ?_ hx.2.1 hy.2.1⟩
  · simp only [View.blinded, hj, e0, e1, if_true]
  · have := List.length_pos_iff.2 h; rw [hj]; simp; omega
  · simp only [View.blinded, hj, e0, e1, one_ne_zero, if_false]
theorem drop_next {γ : Type} {L : List γ} {j : ℕ} {x y l} (e : L.drop (2 * j) = x :: y :: l) : L.drop (2 * (j + 1)) = l := by
  rw [mul_add, ← List.drop_drop, e]; rfl
theorem seg_round (hω : ω ∈ Aux Z V) {c : Cmp} (hc : c.Uses V.k) (r : Fin 5) : ∀ j l, (V.segs c r).drop (2 * j) = l →
    (∀ x ∈ l, Seg (Z.φ V.k ω) x) → ∀ x ∈ V.round c r j l, Seg (Z.φ V.k ω) x
  | _, [], _, h => h
  | _, [_], _, h => h
  | j, x :: y :: l, e, h => by
    have hx := h x (by simp); have hy := h y (by simp)
    obtain ⟨p0, p1⟩ := round_both hω hc r e hx hy
    rw [View.round, List.forall_mem_cons]
    refine ⟨?_, seg_round hω hc r (j + 1) l (drop_next e) fun z hz => h z (by simp [hz])⟩
    obtain ⟨a1, a2, a3⟩ := hx; obtain ⟨b1, b2, b3⟩ := hy
    unfold Seg Bit at *
    by_cases hl : l = []
    · simp only [if_pos hl, map_add, p0, map_zero, mul_zero, and_true]
      linear_combination a1 + 2 * Z.φ V.k ω y.1 * a3 + Z.φ V.k ω y.1 * Z.φ V.k ω y.1 * a2 + Z.φ V.k ω x.2 * b1
    · simp only [if_neg hl, map_add, p0, p1 hl]
      refine ⟨?_, Bit.mul a2 b2, ?_⟩
      · linear_combination a1 + 2 * Z.φ V.k ω y.1 * a3 + Z.φ V.k ω y.1 * Z.φ V.k ω y.1 * a2 + Z.φ V.k ω x.2 * b1
      · linear_combination Z.φ V.k ω y.2 * a3 + Z.φ V.k ω x.2 * Z.φ V.k ω x.2 * b3
theorem segs_succ (c : Cmp) (r : Fin 5) : V.segs c (r + 1) = V.round c r 0 (V.segs c r) := by
  rw [View.segs, show Fin.ofNat 5 r.val = r from Fin.ext (Nat.mod_eq_of_lt r.2)]
theorem seg_segs (hω : ω ∈ Aux Z V) {c : Cmp} (hc : c.Uses V.k) (h : ∀ x ∈ V.start c, Seg (Z.φ V.k ω) x) :
    ∀ r ≤ 5, ∀ x ∈ V.segs c r, Seg (Z.φ V.k ω) x
  | 0, _ => h
  | r + 1, hr => segs_succ (V := V) c ⟨r, hr⟩ ▸ seg_round hω hc ⟨r, hr⟩ 0 _ rfl (seg_segs hω hc h r (by omega))
theorem plays_joined (hp : pre ⊆ Aux Z V) {c : Cmp} (hc : c.Uses V.k) (r : Fin 5) : ∀ j l, (V.segs c r).drop (2 * j) = l →
    (∀ ω ∈ pre, ∀ x ∈ l, Seg (Z.φ V.k ω) x) → Plays Z V pre (joined l) ∅ ∅ (V.round c r j l) (.joined V c r j l)
  | _, [], _, _ => plays_pure _
  | _, [_], _, _ => plays_pure _
  | j, x :: y :: l, e, h => by
    have key ω hω := round_both (hp hω) hc r e (h ω hω x (by simp)) (h ω hω y (by simp))
    have ih := plays_joined hp hc r (j + 1) l (drop_next e) fun ω hω z hz => h ω hω z (by simp [hz])
    rw [joined, View.round, Trail.joined]
    simp only [all_cons, all_nil, app_nil]
    refine (plays_mulOne _ fun ω hω => (key ω hω).1).then ?_
    by_cases hl : l = []
    · simp only [if_pos hl]; exact (plays_pure _).then (ih.map _)
    · simp only [if_neg hl]; exact (plays_mulOne _ fun ω hω => (key ω hω).2 hl).then (ih.map _)
theorem plays_less (hp : pre ⊆ Aux Z V) {c : Cmp} (hc : c.Uses V.k) (h : ∀ ω ∈ pre, ∀ x ∈ V.start c, Seg (Z.φ V.k ω) x) :
    Plays Z V pre (rounds 5 (V.start c)) ∅ ∅ (V.less c) (.less V c) := by
  have step (r : Fin 5) := segs_succ (V := V) c r ▸ plays_joined hp hc r 0 _ rfl fun ω hω =>
    seg_segs (hp hω) hc (h ω hω) r (by omega)
  exact .of (by simp only [Trail.less, Trail.loop, List.ofFn_succ, List.ofFn_zero, all_cons, all_nil]; rfl) <|
    (step 0).then ((step 1).then ((step 2).then ((step 3).then ((step 4).then (plays_pure _)))))
theorem seg_start {g : ℕ} {x : Box.Num g Lin} (h : Sound (Z.φ V.k ω) x) (k : ℕ) :
    ∀ y ∈ (List.finRange g).reverse.map (x.segment k), Seg (Z.φ V.k ω) y := fun _ hy => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact seg_segment (φ_one Z ω) h k i
theorem sound_num (hω : ω ∈ Aux Z V) {n : NumId} (hu : n.Uses V.k) (hq : V.Squares) (h : ω ∈ Tr Z V (sT (numS n))) :
    Sound (Z.φ V.k ω) (V.num n) := ⟨num_bit hu hq h, num_pair hω hu hq h⟩
def candT (c : Cand) : Set (Sign ⊕ Lab) := sT (numS (.cand c)) ∪ {.inr (.good c)}
theorem plays_candidate (hp : pre ⊆ Aux Z V) (c : Cand) (hu : c.Uses V.k) (hq : V.Squares) :
    Plays Z V pre candidate (sN (numS (.cand c))) (candT c) (if V.sh (.good c) = 1 then some (V.num (.cand c)) else none)
      (.candidate V c) :=
  .of (by rfl) <| ((plays_num hp (.cand c) hu hq).bind ((plays_less (c := .good c) (fun _ h => hp h.1) hu fun _ hω =>
    seg_start (sound_num (n := .cand c) (hp hω.1) hu hq hω.2) _).then ((plays_tellOne (V := V) (.good c)).last (by exact plays_pure _)))
    (Set.disjoint_empty _)).mono (Set.union_empty _).le rfl
end MoulinUnaided.Proof.Names
