import Model.PF2.Defs
import Model.PF.Prod
import Model.Skel.Literal
/-! Shifts of uniform laws, and the zero of ν. -/
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat

theorem prodF_shift {J Ev : Type} [DecidableEq J] (k : J → Dist Ev) (e₀ : J → Ev) (u : List J) (f : J → Ev → Ev)
    (h : ∀ j ∈ u, Eqv (k j) ((k j).map (f j))) (G : (J → Ev) → Rat) :
    (prodF k e₀ u).E G = (prodF k e₀ u).E fun e => G fun j => if j ∈ u then f j (e j) else e₀ j := by
  rw [prodF_congr e₀ h G, prodF_base _ e₀ (fun j => f j (e₀ j)), prodF_map k f e₀ u]

theorem unifP_massL : unifP.mass = 1 := PF.unifNat_mass (by decide)
theorem cast_val (a : FP) : ((a.val : Nat) : FP) = a := Sig.ZP.ofNat_val a
theorem unifP_shift (c : FP) : Eqv unifP (unifP.map fun x : Nat => ((x : FP) + c).val) := fun g => by
  have a := PF.unifNat_Zp P fun y => g (y + c).val
  have b := PF.unifT_shift P c fun y => g y.val
  have d := PF.unifNat_Zp P fun y => g y.val
  rw [E_map]
  have e : unifP = unifNat P := rfl
  rw [e]
  refine Eq.trans (E_congr_supp fun x hx => ?_) (d.trans (b.symm.trans a.symm))
  have := PF.unifNat_supp hx
  show g x = g (x % P)
  rw [Nat.mod_eq_of_lt this]
theorem draws_shift (n : Nat) (c : Nat → FP) (F : (Nat → FP) → Rat) (hF : ∀ x y, (∀ e, e < n → x e = y e) → F x = F y) :
    (draws unifP 0 n).E (fun x => F fun e => (x e : FP)) = (draws unifP 0 n).E fun x => F fun e => (x e : FP) + c e := by
  unfold draws
  rw [prodF_shift _ _ _ (fun j (x : Nat) => ((x : FP) + c j).val) fun j _ => unifP_shift (c j)]
  refine E_congr _ fun x => hF _ _ fun e he => ?_
  simp only [List.mem_range, he, if_true, cast_val]
theorem getD_tab {α : Type} (n : Nat) (f : Nat → α) (z : α) {e : Nat} (h : e < n) : (tab n f).getD e z = f e := by
  simp [tab, List.getD, h]
theorem tab_ext {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) : tab n f = tab n g := by
  unfold tab; exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem key10_shift (c : Nat → FP) : Eqv key10 (key10.map fun x => tab 10 fun e => x.getD e 0 + c e) := fun g => by
  unfold key10
  simp only [E_map]
  rw [draws_shift 10 c (fun x => g (tab 10 x)) fun x y h => congrArg g (tab_ext h)]
  exact E_congr _ fun x => congrArg g (tab_ext fun e he => by rw [getD_tab _ _ _ he])
theorem key10_massG : key10.mass = 1 := (PF.mass_map _ _).trans (PF.draws_mass unifP_massL _ _)
theorem fun_shift {ι : Type} [FinT ι] (c : ι → FP) (G : (ι → FP) → Rat) :
    (unifT (ι → FP)).E (fun x => G fun i => x i + c i) = (unifT (ι → FP)).E G :=
  PF.unifT_inj (fun x i => x i + c i) (fun a b e => funext fun i => by have := congrFun e i; grind) G
theorem fun2_shift {ι κ : Type} [FinT ι] [FinT κ] (c : ι → κ → FP) (G : (ι → κ → FP) → Rat) :
    (unifT (ι → κ → FP)).E (fun x => G fun i j => x i j + c i j) = (unifT (ι → κ → FP)).E G :=
  PF.unifT_inj (fun x i j => x i j + c i j)
    (fun a b e => funext fun i => funext fun j => by have := congrFun (congrFun e i) j; grind) G

theorem small_ne (n : Nat) (h0 : 0 < n) (h : n < 16291530649) : (n : FP) ≠ 0 := fun e => by
  have : n % 16291530649 = 0 := congrArg (fun x : FP => x.val) e
  omega
theorem int_zero (n : Int) (h0 : -20 < n) (h1 : n < 20) : (n : FP) = 0 ↔ n = 0 := by
  refine ⟨fun e => Classical.byContradiction fun c => ?_, fun e => by rw [e]; exact Ring.intCast_zero⟩
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact small_ne m (by omega) (by omega) (by rw [← Ring.intCast_natCast]; exact e)
  · rw [Ring.intCast_neg, Ring.intCast_natCast] at e
    exact small_ne m (by omega) (by omega) (by grind)
/-- The other challenge of the same place. -/
def mateG (g : Nat) : Nat := if g % 2 = 0 then g + 1 else g - 1
/-- All earlier places gave no outcome, and the place of g chose the challenge g. -/
def Opens6 (bs : List FP) (g : Nat) : Prop :=
  (∀ j, j < g / 2 → bs.getD (2 * j) 0 = bs.getD (2 * j + 1) 0) ∧ bs.getD g 0 = 1 ∧ bs.getD (mateG g) 0 = 0
theorem bit_int (bs : List FP) (hb : ∀ b ∈ bs, b = 0 ∨ b = 1) : ∃ c : Nat → Int, ∀ i, (c i = 0 ∨ c i = 1) ∧ bs.getD i 0 = (c i : FP) := by
  refine ⟨fun i => if bs.getD i 0 = 0 then 0 else 1, fun i => ?_⟩
  by_cases h : bs.getD i 0 = 0
  · simp only [if_pos h]; exact ⟨.inl trivial, h.trans Ring.intCast_zero.symm⟩
  · simp only [if_neg h]
    refine ⟨.inr trivial, Eq.trans ?_ Ring.intCast_one.symm⟩
    rw [List.getD_eq_getElem?_getD] at h ⊢
    cases e : bs[i]? with
    | none => rw [e] at h; exact absurd rfl h
    | some x => rw [e] at h; exact (hb x (List.mem_of_getElem? e)).resolve_left h
theorem cast_eq {x y : Int} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) : (x : FP) = (y : FP) ↔ x = y := by
  have := int_zero (x - y) (by omega) (by omega)
  rw [Ring.intCast_sub] at this
  exact ⟨fun e => by have := this.1 (by grind); omega, fun e => by rw [e]⟩
def nuI (c : Nat → Int) (g : Nat) : Int :=
  1 + (if 2 ≤ g then 3 * (c 0 - c 1) else 0) + (if 4 ≤ g then 9 * (c 2 - c 3) else 0) + (c (mateG g) - c g)
theorem nu_cast (bs : List FP) (c : Nat → Int) (h : ∀ i, bs.getD i 0 = (c i : FP)) (g : Nat) (hg : g < 6) :
    1 + nuOf bs g = (nuI c g : FP) := by
  have c1 : ((1 : Int) : FP) = 1 := Ring.intCast_one
  have c0 : ((0 : Int) : FP) = 0 := Ring.intCast_zero
  have c3 : ((3 : Int) : FP) = 3 := by rw [show (3 : Int) = 1 + 1 + 1 from rfl, Ring.intCast_add, Ring.intCast_add, c1]; grind
  have c9 : ((9 : Int) : FP) = 9 := by rw [show (9 : Int) = 3 * 3 from rfl, Ring.intCast_mul, c3]; grind
  have hg' : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
  unfold nuOf nuI bOf mateG
  rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [h, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, List.range_succ,
      List.range_zero, List.nil_append, List.cons_append, MM.lsum_cons, MM.lsum_nil, if_true, if_false, ite_true, ite_false, Nat.le_refl,
      Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul, c0, c1, c3, c9] <;> grind
theorem nu_opens (bs : List FP) (hb : ∀ b ∈ bs, b = 0 ∨ b = 1) (g : Nat) (hg : g < 6) : 1 + nuOf bs g = 0 ↔ Opens6 bs g := by
  obtain ⟨c, hc⟩ := bit_int bs hb
  have b := fun i => (hc i).1
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5
  have e : Opens6 bs g ↔ (∀ j, j < g / 2 → c (2 * j) = c (2 * j + 1)) ∧ c g = 1 ∧ c (mateG g) = 0 := by
    unfold Opens6
    simp only [fun i => (hc i).2]
    rw [← Ring.intCast_one (α := FP), ← Ring.intCast_zero (α := FP), cast_eq (b _) (.inr rfl), cast_eq (b _) (.inl rfl)]
    exact and_congr (forall_congr' fun j => imp_congr_right fun _ => cast_eq (b _) (b _)) Iff.rfl
  have e' : (∀ j, j < g / 2 → c (2 * j) = c (2 * j + 1)) ↔ ((2 ≤ g → c 0 = c 1) ∧ (4 ≤ g → c 2 = c 3)) :=
    ⟨fun h => ⟨fun _ => h 0 (by omega), fun _ => h 1 (by omega)⟩, fun h j hj => by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact h.1 (by omega)
      · exact h.2 (by omega)⟩
  have hg' : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
  rw [nu_cast bs c (fun i => (hc i).2) g hg, e, e', int_zero _ (by rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [nuI, mateG] <;> omega)
    (by rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [nuI, mateG] <;> omega)]
  rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [nuI, mateG] <;> omega
theorem opens_unique {bs : List FP} {g g' : Nat} (h : Opens6 bs g) (h' : Opens6 bs g') : g = g' := by
  have n1 : (1 : FP) ≠ 0 := small_ne 1 (by omega) (by omega)
  have key : ∀ {a b : Nat}, Opens6 bs a → Opens6 bs b → ¬ a / 2 < b / 2 := fun {a b} ha hb lt => by
    have x := hb.1 _ lt
    have y := ha.2.1; have z := ha.2.2
    unfold mateG at z
    split at z
    · rw [show 2 * (a / 2) = a by omega, y, z] at x; exact n1 x
    · rw [show 2 * (a / 2) + 1 = a by omega, show 2 * (a / 2) = a - 1 by omega, y, z] at x; exact n1 x.symm
  have a := key h h'; have b := key h' h
  refine Classical.byContradiction fun ne => ?_
  have e : mateG g = g' := by unfold mateG; split <;> omega
  exact n1 (h'.2.1.symm.trans (e ▸ h.2.2))
theorem firstChalIx_iff (bs : List FP) (hb : ∀ b ∈ bs, b = 0 ∨ b = 1) (g : Nat) : firstChalIx bs = some g ↔ g < 6 ∧ Opens6 bs g := by
  unfold firstChalIx
  constructor
  · intro h
    have m := List.mem_range.1 (List.mem_of_find?_eq_some h)
    have x := List.find?_some h
    exact ⟨m, (nu_opens bs hb g m).1 (_root_.of_decide_eq_true x)⟩
  · intro ⟨m, o⟩
    cases e : (List.range 6).find? fun g => decide (1 + nuOf bs g = 0) with
    | none => exact absurd (decide_eq_true ((nu_opens bs hb g m).2 o)) (List.find?_eq_none.1 e g (List.mem_range.2 m))
    | some g' =>
      have m' := List.mem_range.1 (List.mem_of_find?_eq_some e)
      have x := List.find?_some e
      rw [opens_unique o ((nu_opens bs hb g' m').1 (_root_.of_decide_eq_true x))]
theorem nu_zero (bs : List FP) (_ : bs.length ≤ 6) (hb : ∀ b ∈ bs, b = 0 ∨ b = 1) (j : Nat) (hj : j < 6) :
    1 + nuOf bs j = 0 ↔ firstChalIx bs = some j := by
  rw [nu_opens bs hb j hj, firstChalIx_iff bs hb]; exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩

end E2E.PF2
