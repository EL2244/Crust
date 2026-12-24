import Faest.Spec.Levels
import Faest.Main
/-! From numerical hypotheses to a number, for any scheme with these reductions. -/
namespace Faest.Levels
open Prog hiding pure bind
open Ctx

theorem nn {n : Nat} : (0 : Rat) ≤ n := Rat.natCast_nonneg
theorem cast {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ b := Rat.natCast_le_natCast.2 h
theorem two (n : Nat) : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
theorem add {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
theorem mul {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := Rat.mul_le_mul_of_nonneg_left h hc
theorem div {a b c : Rat} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := div_le_div_right' (Rat.le_of_lt hc) h

theorem div2 {a b c d : Rat} (ha : 0 ≤ a) (h : a ≤ b) (hd : 0 < d) (h' : d ≤ c) : a / c ≤ b / d := by
  have hc : 0 < c := by grind
  have x : c * c⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have y : d * d⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have u := Rat.le_of_lt (Rat.inv_pos.2 hc)
  have v := Rat.le_of_lt (Rat.inv_pos.2 hd)
  have e := mul (Rat.mul_nonneg u v) h'
  rw [Rat.mul_assoc, Rat.mul_comm _ d, y, Rat.mul_comm _ c, ← Rat.mul_assoc, x, Rat.mul_one, Rat.one_mul] at e
  exact Rat.le_trans (mul ha e) (Rat.mul_le_mul_of_nonneg_right h v)

theorem sum_le {f : Nat → Rat} {a : Rat} {n : Nat} (h : ∀ i < n, f i ≤ a) : sumTo n f ≤ n * a := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have := h n (by omega)
    rw [sumTo_succ, Rat.natCast_add]; grind

variable (C : Ctx)

/-- The three shapes of bound, with `r` for all that is not hiding. -/
def gen (B : Prog C.TreeSig Bool) (n : Nat) (r : Rat) : Hiding → Rat
  | .tree => C.advTree (Hiding.eta .tree) B + (1 + Hiding.eta .tree) * r
  | .mu => (1 + Hiding.eta .mu) ^ C.nh * (r + sumTo C.nh fun l => C.advMU (Hiding.eta .mu) (C.muAdv B l))
  | .prp => ((1 + Hiding.eta .prp) ^ (C.P.tau * n) * C.renyi n) ^ C.nh * (r + sumTo C.nh fun l => sumTo (C.P.tau * n) fun J =>
      C.advPRP (Hiding.eta .prp) (C.prpAdv (C.muAdv B l) J))

def shape (n : Nat) (a r : Rat) : Hiding → Rat
  | .tree => a + (1 + 1 / 2 ^ 10) * r
  | .mu => (1 + 1 / 2 ^ 10) ^ C.nh * (r + C.nh * a)
  | .prp => C.renyi n ^ C.nh * (r + C.nh * ((C.P.tau * n : Nat) * a))

def hid (V : Values) (t n : Nat) : Hiding → Rat
  | .tree => V.tree t n
  | .mu => V.mu (C.work t n)
  | .prp => V.prp (C.work t n)

variable {C}

theorem renyi_nn {n} (h : C.P.tau * n * C.muBlocks ^ 2 < 2 ^ 128) : 0 ≤ C.renyi n := by
  have := div (two 128) (cast (Nat.le_of_lt h))
  rw [show ((2 ^ 128 : Nat) : Rat) / 2 ^ 128 = 1 by decide +kernel] at this
  exact rat_div_nn (by decide) (by grind)

theorem gen_le {V m t B n r r' a} (h : C.HidingLe V m t B) (hn : n ≤ 2 ^ 64) (h1 : B.AtMost C.isTree n)
    (h2 : B.AtMost C.isWideTree 0) (h3 : ∀ l, C.MuBounded (C.muAdv B l) n C.muBlocks)
    (hs : C.P.tau * n * C.muBlocks ^ 2 < 2 ^ 128) (ha : hid C V t n m ≤ a) (hr : r ≤ r') :
    gen C B n r m ≤ shape C n a r' m := by
  have h := h n hn
  cases m
  · exact add (Rat.le_trans (h h1 h2) ha) (mul (by decide +kernel) hr)
  · exact mul (Rat.pow_nonneg (by decide +kernel)) (add hr (sum_le fun l hl => Rat.le_trans (h l hl (h3 l)) ha))
  · have one (k : Nat) : (1 + Hiding.eta .prp) ^ k = 1 := by
      show (1 + 0 : Rat) ^ k = 1
      induction k with
      | zero => exact Rat.pow_zero _
      | succ k ih => rw [Rat.pow_succ, ih]; decide +kernel
    simp only [gen, shape, one, Rat.one_mul]
    exact mul (Rat.pow_nonneg (renyi_nn hs)) (add hr (sum_le fun l hl => sum_le fun J _ => Rat.le_trans (h l hl (h3 l) J) ha))

theorem work_le {t t' n n'} (h : t ≤ t') (h' : n ≤ n') : C.work t n ≤ C.work t' n' :=
  Nat.add_le_add h (Nat.mul_le_mul_right _ (by omega))

theorem hid_le {t t' n m} (h : t ≤ t') : hid C C.ideal t n m ≤ hid C C.ideal t' n m := by
  have w := cast (work_le (C := C) h (Nat.le_refl n))
  cases m
  · exact div (two _) (mul (by decide +kernel) (add (add (mul (by decide +kernel) (cast (by omega))) Rat.le_refl) Rat.le_refl))
  · exact div (two _) (add (add (mul (by decide +kernel) w) Rat.le_refl) Rat.le_refl)
  · exact div (two _) w

theorem inj_le {p p'} (h : p ≤ p') : C.ideal.inj p ≤ C.ideal.inj p' := by
  refine mul (by decide +kernel) (add (div (Rat.mul_pos (Rat.mul_pos (by decide) (two _)) (two _)) ?_) Rat.le_refl)
  simpa only [Rat.natCast_mul] using cast (Nat.mul_le_mul (Nat.mul_le_mul_left (nblk (2 * C.P.lam)) h) h)

theorem spr_le {p p' n} (h : p ≤ p') : C.ideal.spr p n ≤ C.ideal.spr p' n :=
  div (two _) (add Rat.le_refl (div (two _) (cast (by omega))))

theorem ow_le {p p' : Nat} (h : p ≤ p') (hp : C.P.em = true → 2 * (p' : Rat) < 3 / 4 * 2 ^ C.P.lam) :
    C.ideal.ow p ≤ C.ideal.ow p' := by
  have h := cast h
  have z := @nn p
  have N := two C.P.lam
  simp only [ideal]
  split
  · exact add (div (by grind) h) (div_le_div_right' nn h)
  · replace hp := hp (by simpa using ‹¬(!C.P.em) = true›)
    rw [ite_eq_left hp, ite_eq_left (show 2 * (p : Rat) < 3 / 4 * 2 ^ C.P.lam by grind)]
    generalize (2 : Rat) ^ C.P.lam = M at *
    have a : 5 * (p : Rat) / (3 * (M - p)) ≤ 5 * p' / (3 * (M - p')) := div2 (by grind) (by grind) (by grind) (by grind)
    have b : (p : Rat) / (3 / 4 * M - 2 * p) ≤ p' / (3 / 4 * M - 2 * p') := div2 z h (by grind) (by grind)
    have c : (p : Rat) / (M - p) ≤ p' / (M - p') := div2 z h (by grind) (by grind)
    refine add ?_ c
    clear c; grind

/-- Keys tested by the inverters. -/
def keys (C : Ctx) (Q n : Nat) : Nat := 1 + Q + 7 * (Q + C.P.nmult * (n + 1))

/-- The values of A0, A3 and A4. -/
def rest (C : Ctx) (V : Values) (strong : Bool) (t Q n : Nat) : Rat :=
  V.ow (C.work t n + keys C Q n) + (if C.P.em then V.inj (C.work t n) else 0) + if strong then V.spr (C.work t n) n else 0

def side (C : Ctx) (Q n : Nat) : Prop :=
  C.P.tau * n * C.muBlocks ^ 2 < 2 ^ 128 ∧ (C.P.em = true → 2 * ((C.work Q n + keys C Q n : Nat) : Rat) < 3 / 4 * 2 ^ C.P.lam)

instance (C Q n) : Decidable (side C Q n) := by unfold side; infer_instance

theorem rest_le {S} {strong Q Q' n n' tested I B D} (hQ : Q ≤ Q') (hn : n ≤ n') (h64 : n' ≤ 2 ^ 64) (hs : side C Q' n')
    (ho : C.OwLe (S := S) C.ideal (C.work Q n) tested I) (hb : C.BindingLe C.ideal strong Q n B D)
    (h1 : ∀ pk, (tested pk).Always (·.length ≤ keys C Q' n')) (h2 : D.AtMost C.isSprNew n') :
    C.advOW I + (if C.P.em then C.advInj B else 0) + (if strong then C.advSPR D else 0) ≤ rest C C.ideal strong Q' Q' n' := by
  have w := work_le (C := C) hQ hn
  refine add (add (Rat.le_trans (ho _ h1) (ow_le (by omega) hs.2)) ?_) ?_
  · split
    · exact Rat.le_trans (hb.1 ‹_›) (inj_le w)
    · exact Rat.le_refl
  · split
    · exact Rat.le_trans (hb.2 ‹_› _ h64 h2) (spr_le (work_le hQ (Nat.le_refl _)))
    · exact Rat.le_refl

def num (C : Ctx) (strong : Bool) (stat : Nat → Nat → Rat) (m : Hiding) (Q n : Nat) : Rat :=
  shape C n (hid C C.ideal Q n m) (rest C C.ideal strong Q Q n + stat Q n) m

/-- The largest `Q < 2^256` with `Q^100 ≤ 2^e`. -/
def root (e : Nat) : Nat := (List.range 256).foldr (fun i r => if (r + 2 ^ i) ^ 100 ≤ 2 ^ e then r + 2 ^ i else r) 0

def check (s : ParamSet) (C : Ctx) (f : Hiding → Nat → Nat → Rat) : Prop :=
  (∀ c ∈ columns.zip s.levels, c.1.2 ≤ 64 ∧
    (2 ^ c.2.1 < (root c.2.1 + 1) ^ 100 ∧ side C (root c.2.1) (2 ^ c.1.2) ∧ f c.1.1 (root c.2.1) (2 ^ c.1.2) ≤ 1 / 2) ∧
    (2 ^ c.2.2 < (root c.2.2 + 1) ^ 100 ∧ side C (root c.2.2) (2 ^ c.1.2) ∧ f c.1.1 (root c.2.2) (2 ^ c.1.2) ≤ 99 / 100)) ∧
  side C (2 ^ 64) (2 ^ 64) ∧ f .tree (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ s.floor.1 ∧ f .mu (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ s.floor.2

instance (s C f) : Decidable (check s C f) := by unfold check; infer_instance

theorem levels {s generic Q n adv f} (hc : check s C f)
    (h : ∀ m Q' n', Q ≤ Q' → n ≤ n' → n' ≤ 2 ^ 64 → side C Q' n' → generic m → adv ≤ f m Q' n') : s.Levels generic Q n adv := by
  have r {e R : Nat} (h : Q ^ 100 ≤ 2 ^ e) (h' : 2 ^ e < (R + 1) ^ 100) : Q ≤ R :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (a := Q) (b := R + 1) (n := 100) (by decide)).1 (Nat.lt_of_le_of_lt h h'))
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨fun c hm hn g => ?_, fun hQ hn => ⟨fun g => Rat.le_trans (h .tree (2 ^ 64) (2 ^ 64) hQ hn (Nat.le_refl _) h2 g) h3,
    fun g => Rat.le_trans (h .mu (2 ^ 64) (2 ^ 64) hQ hn (Nat.le_refl _) h2 g) h4⟩⟩
  obtain ⟨l, a, b⟩ := h1 c hm
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) l
  refine ⟨fun hQ => Rat.le_trans (h _ _ _ (r hQ a.1) hn l a.2.1 g) a.2.2, fun hQ => ?_⟩
  have := h _ _ _ (r hQ b.1) hn l b.2.1 g
  have := b.2.2
  grind

def T0 (P : Params) : Tables P :=
  ⟨fun _ => 0, 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, .replicate _ 0⟩

end Faest.Levels
