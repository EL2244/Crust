import InheritanceInduction
import OrderClauses
import MonomialTestRouting
/-! The page's encoding of an element meets the hypotheses of the induction, and the conclusions of the
order and routing lemmas are the premises that the induction uses. -/
namespace InheritedNames.Encoding

/-- The field modulus of the page. -/
abbrev q : ℕ := 4^18 - 347

/-- Window `l` (16 bits) of an element, window 0 the most significant. -/
def window (x : Fin (2^256)) (l : ℕ) : ℕ := (x : ℕ) / 2^(16*(15-l)) % 2^16

/-- Cell `c` of the encoding: flag at 80, shifted hex digit at 5l+4, shifted octal digits at 5l+i. -/
def cell (x : Fin (2^256)) (c : ℕ) : ZMod q :=
  if c = 80 then 1
  else if c % 5 = 4 then ((window x (c / 5) / 4096 : ℕ) : ZMod q) - 8
  else ((window x (c / 5) / 8 ^ (c % 5) % 8 : ℕ) : ZMod q) - 4

/-- The page's encoding of an element as 81 cells. -/
def enc (x : Fin (2^256)) : Fin 81 → ZMod q := fun c => cell x c.val

/-- The flag cell. -/
def fl : (Fin 81 → ZMod q) →+ ZMod q where
  toFun v := v 80
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The linear read-back of window `l`. -/
def read (l : Fin 16) (v : Fin 81 → ZMod q) : ZMod q :=
  4096 * v ⟨5 * (l : ℕ) + 4, by have := l.isLt; omega⟩
    + ∑ i : Fin 4, 8 ^ (i : ℕ) * v ⟨5 * (l : ℕ) + (i : ℕ), by have := l.isLt; have := i.isLt; omega⟩
    + 35108 * v 80

lemma cell_hex (x : Fin (2^256)) (l : ℕ) (hl : l < 16) :
    cell x (5*l+4) = ((window x l / 4096 : ℕ) : ZMod q) - 8 := by
  have h1 : 5*l+4 ≠ 80 := by omega
  have h2 : (5*l+4) % 5 = 4 := by omega
  have h3 : (5*l+4) / 5 = l := by omega
  unfold cell
  rw [if_neg h1, if_pos h2, h3]

lemma cell_oct (x : Fin (2^256)) (l i : ℕ) (hl : l < 16) (hi : i < 4) :
    cell x (5*l+i) = ((window x l / 8^i % 8 : ℕ) : ZMod q) - 4 := by
  have h1 : 5*l+i ≠ 80 := by omega
  have h2 : ¬ ((5*l+i) % 5 = 4) := by omega
  have h3 : (5*l+i) % 5 = i := by omega
  have h4 : (5*l+i) / 5 = l := by omega
  unfold cell
  rw [if_neg h1, if_neg h2, h3, h4]

lemma cell_flag (x : Fin (2^256)) : cell x 80 = 1 := by
  unfold cell
  rw [if_pos rfl]

lemma cast_id (w A B0 B1 B2 B3 : ℕ) (h : w = 4096*A + B0 + 8*B1 + 64*B2 + 512*B3) :
    4096 * ((A : ZMod q) - 8) + (8^0 * ((B0 : ZMod q) - 4) + 8^1 * ((B1 : ZMod q) - 4)
      + 8^2 * ((B2 : ZMod q) - 4) + 8^3 * ((B3 : ZMod q) - 4)) + 35108 * 1 = (w : ZMod q) := by
  subst h
  push_cast
  ring

/-- Reading window `l` of an encoded element gives that window. -/
theorem window_read (l : Fin 16) (x : Fin (2^256)) : read l (enc x) = (window x l : ZMod q) := by
  have hl := l.isLt
  unfold read
  rw [Fin.sum_univ_four]
  show 4096 * cell x (5*(l:ℕ)+4) + (8^0 * cell x (5*(l:ℕ)+0) + 8^1 * cell x (5*(l:ℕ)+1)
    + 8^2 * cell x (5*(l:ℕ)+2) + 8^3 * cell x (5*(l:ℕ)+3)) + 35108 * cell x 80 = _
  rw [cell_hex x l hl, cell_oct x l 0 hl (by norm_num), cell_oct x l 1 hl (by norm_num),
    cell_oct x l 2 hl (by norm_num), cell_oct x l 3 hl (by norm_num), cell_flag]
  have hnat : window x l = 4096 * (window x l / 4096) + window x l / 8^0 % 8
      + 8 * (window x l / 8^1 % 8) + 64 * (window x l / 8^2 % 8) + 512 * (window x l / 8^3 % 8) := by
    generalize window x l = w
    rw [show (8:ℕ)^0 = 1 from rfl, show (8:ℕ)^1 = 8 from rfl, show (8:ℕ)^2 = 64 from rfl,
      show (8:ℕ)^3 = 512 from rfl]
    omega
  exact cast_id (window x l) (window x l / 4096) (window x l / 8^0 % 8) (window x l / 8^1 % 8)
    (window x l / 8^2 % 8) (window x l / 8^3 % 8) hnat

/-- A pad reads as zero. -/
theorem read_zero (l : Fin 16) : read l 0 = 0 := by
  simp [read]

/-- The flag of an encoded element is 1. -/
theorem fl_enc (x : Fin (2^256)) : fl (enc x) = 1 := by
  show cell x 80 = 1
  exact cell_flag x

/-- The field has 1 ≠ 0. -/
theorem one_ne : (1 : ZMod q) ≠ 0 := by
  haveI : Fact (1 < q) := ⟨by norm_num [q]⟩
  exact one_ne_zero

lemma window_lt (x : Fin (2^256)) (l : ℕ) : window x l < q := by
  have h1 : window x l < 2^16 := by
    unfold window
    exact Nat.mod_lt _ (by norm_num)
  have h2 : (2:ℕ)^16 < q := by norm_num [q]
  exact lt_trans h1 h2

/-- Numbers agreeing in their first k base-B digits agree mod B^k. -/
theorem digits_eq (B k a b : ℕ) (h : ∀ j < k, a / B^j % B = b / B^j % B) : a % B^k = b % B^k := by
  induction k with
  | zero => rw [pow_zero, Nat.mod_one, Nat.mod_one]
  | succ k ih =>
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

/-- The encoding is injective. -/
theorem enc_injective : Function.Injective enc := by
  intro x y h
  have hw : ∀ l : Fin 16, window x l = window y l := by
    intro l
    have e := window_read l x
    rw [h, window_read] at e
    have := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (window_lt y l),
      Nat.mod_eq_of_lt (window_lt x l)] at this
    exact this.symm
  have hd : ∀ j < 16, (x : ℕ) / (2^16)^j % 2^16 = (y : ℕ) / (2^16)^j % 2^16 := by
    intro j hj
    have := hw ⟨15 - j, by omega⟩
    change (x : ℕ) / 2^(16*(15-(15-j))) % 2^16 = (y : ℕ) / 2^(16*(15-(15-j))) % 2^16 at this
    rwa [Nat.sub_sub_self (by omega : j ≤ 15), pow_mul] at this
  have hx : (x : ℕ) < (2^16)^16 := by rw [← pow_mul]; exact x.isLt
  have hy : (y : ℕ) < (2^16)^16 := by rw [← pow_mul]; exact y.isLt
  have := digits_eq (2^16) 16 x y hd
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact Fin.ext this

/-- The induction at the page's encoding: every record is true, or a link of the run gives a kernel vector. -/
theorem inherit_page {n : ℕ} {G : Type} [AddCommGroup G] {A : (ℕ → Fin 81 → ZMod q) →+ G}
    (links : List ((ℕ → Fin 81 → ZMod q) × List (Fin (2^256))))
    {r : NameInheritance.Rec (Fin (2^256)) (Fin 81 → ZMod q) G}
    (h : NameInheritance.Acc enc n A (NameInheritance.Linked links) fl 1 r) :
    NameInheritance.Inv enc n A r ∨ ∃ p ∈ links, NameInheritance.Clash enc n A p.1 p.2 :=
  NameInheritance.inherit_or_clash enc_injective one_ne fl_enc links h

/-- The routing lemma's selection is the induction's selection. -/
theorem sel_eq {V : Type} [AddCommGroup V] (σ : ℕ → Bool) (O : ℕ → V) (n : ℕ) :
    MonomialRouting.sel σ O n = NameInheritance.sel σ O n := rfl

lemma window_lt16 (x : Fin (2^256)) (l : ℕ) : window x l < 65536 := by
  unfold window
  have h : (2:ℕ)^16 = 65536 := by norm_num
  rw [h]
  exact Nat.mod_lt _ (by norm_num)

lemma window_ok (x : Fin (2^256)) :
    ∀ l, 0 ≤ (window x l : ℤ) ∧ (window x l : ℤ) < 65536 := by
  intro l
  have := window_lt16 x l
  exact ⟨Int.natCast_nonneg _, by omega⟩

/-- The pad as a slot. -/
def padSlot : SortedOrderClause.Slot :=
  ⟨0, fun _ => 0, Or.inr ⟨rfl, fun _ => rfl⟩⟩

/-- An element as a slot: flag 1 and its 16 windows. -/
def elemSlot (x : Fin (2^256)) : SortedOrderClause.Slot :=
  ⟨1, fun l => (window x l : ℤ), Or.inl ⟨rfl, window_ok x⟩⟩

/-- A position as a slot of the order clause: `none` is the pad, `some x` has flag 1 and the windows of x. -/
def slotOf : Option (Fin (2^256)) → SortedOrderClause.Slot
  | none => padSlot
  | some x => elemSlot x

lemma val_window (x : Fin (2^256)) (k : ℕ) (hk : k ≤ 16) :
    SortedOrderClause.val (fun l => (window x l : ℤ)) k = (((x : ℕ) / 2^(16*(16-k)) : ℕ) : ℤ) := by
  induction k with
  | zero =>
    have h0 : (x : ℕ) / 2^(16*(16-0)) = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_eq x.isLt (by norm_num))
    rw [h0]; rfl
  | succ k ih =>
    rw [show 16 - (k+1) = 15 - k by omega]
    have e1 : 16*(16-k) = 16*(15-k) + 16 := by omega
    have ih' := ih (by omega)
    rw [e1, pow_add, ← Nat.div_div_eq_div_mul] at ih'
    show SortedOrderClause.val (fun l => (window x l : ℤ)) k * 65536 + (window x k : ℤ) = _
    rw [ih']
    unfold window
    generalize (x : ℕ) / 2^(16*(15-k)) = y
    rw [show (2:ℕ)^16 = 65536 by norm_num]
    have h : y / 65536 * 65536 + y % 65536 = y := by omega
    have h2 := congrArg (fun m : ℕ => (m : ℤ)) h
    omega

/-- The 16 windows of an element, read most significant first, give the element back. -/
theorem val_slotOf (x : Fin (2^256)) :
    SortedOrderClause.val (slotOf (some x)).w 16 = ((x : ℕ) : ℤ) := by
  have h := val_window x 16 le_rfl
  rw [show 16 - 16 = 0 from rfl, mul_zero, pow_zero, Nat.div_one] at h
  exact h

/-- The conclusion of the order clause on every pair of neighbors gives the induction's premise OrdOK. -/
theorem ordOK_of_good (st : Bool) (O : ℕ → Fin 81 → ZMod q)
    (h : ∀ t (a b : Option (Fin (2^256))), O t = a.elim 0 enc → O (t+1) = b.elim 0 enc →
      SortedOrderClause.Good st (slotOf a) (slotOf b)) :
    NameInheritance.OrdOK enc st O := by
  intro hex
  refine ⟨fun t ht => ?_, fun t x y hx hy => ?_⟩
  · rcases hex (t+1) with h0 | ⟨y, hy⟩
    · exact h0
    · have g := (h t none (some y) ht hy).1 rfl
      exact absurd (g : (1:ℤ) = 0) one_ne_zero
  · obtain ⟨-, g⟩ := h t (some x) (some y) hx hy
    have g' := g rfl
    rw [val_slotOf, val_slotOf] at g'
    refine ⟨Fin.le_iff_val_le_val.mpr (Nat.cast_le.mp g'.1), fun hs => ?_⟩
    exact Fin.lt_iff_val_lt_val.mpr (Nat.cast_lt.mp (g'.2 hs))

end InheritedNames.Encoding

#print axioms InheritedNames.Encoding.window_read
#print axioms InheritedNames.Encoding.read_zero
#print axioms InheritedNames.Encoding.fl_enc
#print axioms InheritedNames.Encoding.one_ne
#print axioms InheritedNames.Encoding.enc_injective
#print axioms InheritedNames.Encoding.digits_eq
#print axioms InheritedNames.Encoding.inherit_page
#print axioms InheritedNames.Encoding.sel_eq
#print axioms InheritedNames.Encoding.val_slotOf
#print axioms InheritedNames.Encoding.ordOK_of_good
