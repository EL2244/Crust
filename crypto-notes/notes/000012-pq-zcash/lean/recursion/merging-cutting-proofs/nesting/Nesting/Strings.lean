import Extraction.NodeChecksLinear
import Extraction.Merkle
/-! Sponges on lists of blocks, Merkle trees, and tests on halves of one-block strings. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TapeTheorems.Nesting
open NodeRounds
variable {B K Rt Cp : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]

/-- The sponge: each block is added to the rate, and p is applied. -/
def absorb (p : St B K Rt Cp → St B K Rt Cp) (s : St B K Rt Cp) (l : List (Rt → B)) : St B K Rt Cp :=
  l.foldl (fun s b => p ((b, 0) + s)) s
theorem absorb_chain (p : St B K Rt Cp → St B K Rt Cp) : ∀ (n : ℕ) (u : Fin (n + 1) → St B K Rt Cp) (b : Fin (n + 1) → Rt → B) s,
    u 0 = (b 0, 0) + s → (∀ j : Fin n, u j.succ = (b j.succ, 0) + p (u j.castSucc)) → p (u (Fin.last n)) = absorb p s (List.ofFn b)
  | 0, u, b, s, h, _ => by rw [show Fin.last 0 = 0 from rfl, h]; rfl
  | n + 1, u, b, s, h, g => by
    rw [List.ofFn_succ, absorb, List.foldl_cons, ← h]
    exact absorb_chain p n (fun j => u j.succ) _ _ (g 0) fun j => g j.succ
/-- Data at the places pl, constants elsewhere. -/
theorem placed {D Z : Type} (pl : D ↪ Z) (cs f : Z → B) :
    (∀ z : {z // z ∉ Set.range pl}, f z = cs z) ↔ f = Function.extend pl (f ∘ pl) cs := by
  refine ⟨fun h => funext fun z => ?_, fun h z => h ▸ Function.extend_apply' _ _ _ z.2⟩
  by_cases m : z ∈ Set.range pl
  · obtain ⟨d, rfl⟩ := m; rw [pl.injective.extend_apply]; rfl
  · rw [Function.extend_apply' _ _ _ m]; exact h ⟨z, m⟩
theorem extend_comp {D Z : Type} (pl : D ↪ Z) (d : D → B) (cs : Z → B) : Function.extend pl d cs ∘ pl = d :=
  funext fun x => pl.injective.extend_apply _ _ x

section tree
variable {Str Hash : Type} (h : Str → Hash) (node : Hash × Hash → Str)
theorem climb_eq : ∀ (n : ℕ) (x : Fin (n + 1) → Hash) (y : Fin n → Hash) (a : ℕ),
    (∀ l : Fin n, x l.succ = h (node (kids (a / 2 ^ (l : ℕ)) (x l.castSucc) (y l)))) → climb h node (x 0) a (List.ofFn y) = x (Fin.last n)
  | 0, _, _, _, _ => rfl
  | n + 1, x, y, a, g => by
    have := g 0
    rw [Fin.val_zero, pow_zero, Nat.div_one] at this
    rw [List.ofFn_succ, climb, show x 0 = x (Fin.castSucc 0) from rfl, ← this]
    exact climb_eq n (fun l => x l.succ) _ _ fun l => (g l.succ).trans (by
      rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]; rfl)
/-- The values met on the way up. -/
def rise (x : Hash) (a : ℕ) (y : ℕ → Hash) : ℕ → Hash
  | 0 => x
  | l + 1 => h (node (kids (a / 2 ^ l) (rise x a y l) (y l)))
/-- The tree over the leaves f: node i of level l. -/
def tree (f : ℕ → Hash) : ℕ → ℕ → Hash
  | 0, i => f i
  | l + 1, i => h (node (tree f l (2 * i), tree f l (2 * i + 1)))
def sib (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1
theorem climb_tree (f : ℕ → Hash) (n a : ℕ) :
    climb h node (f a) a (List.ofFn fun l : Fin n => tree h node f l (sib (a / 2 ^ (l : ℕ)))) = tree h node f n (a / 2 ^ n) := by
  have := climb_eq h node n (fun l => tree h node f l (a / 2 ^ (l : ℕ))) (fun l => tree h node f l (sib (a / 2 ^ (l : ℕ)))) a fun l => by
    simp only [Fin.val_succ, Fin.val_castSucc, tree, pow_succ, ← Nat.div_div_eq_div_mul, kids, sib]
    generalize a / 2 ^ (l : ℕ) = i
    split_ifs with e
    · rw [show 2 * (i / 2) = i by omega]
    · rw [show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) = i - 1 by omega]
  simpa [tree] using this
end tree

variable {J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2]
  [Fintype E] {S : Sys F2 B K J I A1 A2 T2 E σ Q} {H G Ca Bf Ve C1 C2 : Type} [Fintype Rt] [Fintype Cp] [Fintype H] [Fintype G]
  [Fintype Ca] [Fintype Bf] [Fintype Ve] [Fintype C1] [Fintype C2] (p : St B K Rt Cp → St B K Rt Cp)
/-- Further conditions C2, of kinds (a) and (d). -/
def more (C2 : Type) (sh : Shape S Ca Bf Ve C1) : Shape S Ca Bf Ve (C1 ⊕ C2) := ⟨sh.prev, sh.x0, Sum.elim sh.ub 0, sh.vb⟩
def moreC (cf : Coef S Rt H Ca Bf Ve C1) (a : C2 → Aff K Ca Rt H) : Coef S Rt H Ca Bf Ve (C1 ⊕ C2) :=
  ⟨Sum.elim cf.ca a, cf.γ, cf.va, Sum.elim cf.g 0⟩
theorem test_more (hw) (sh : Shape S Ca Bf Ve C1) (cf) (a : C2 → Aff K Ca Rt H) (bl st sel) (y : C2 → K) :
    Test p hw (more C2 sh) (moreC cf a) bl st sel (Sum.elim 0 y) ↔
      Test p hw sh cf bl st sel 0 ∧ ∀ e, aff p hw bl st sel (a e) = y e := by
  rw [Test, Sum.forall]
  exact and_congr Iff.rfl (by simp [more, moreC])
def noC : Coef S Rt H Ca Bf Ve C1 := ⟨0, 0, 0, 0⟩
theorem test_none (hw) (sh : Shape S Ca Bf Ve C1) (bl st sel) : Test (H := H) p hw sh noC bl st sel 0 := fun e => by
  simp [noC, aff, bits]

variable (κ : Module.Basis G B K) (two : Bool × H × G ↪ Rt)
/-- An element of K on |G| symbols. -/
noncomputable def el {R : Type} [Field R] [Algebra B R] (κ : Module.Basis G B R) (d : G → B) : R := ∑ u, κ u * algebraMap B R (d u)
theorem el_eq {R : Type} [Field R] [Algebra B R] (κ : Module.Basis G B R) (d : G → B) : el κ d = κ.equivFun.symm d := by
  simp [el, Algebra.smul_def, mul_comm]
theorem el_repr {R : Type} [Field R] [Algebra B R] (κ : Module.Basis G B R) (x : R) : el κ (κ.repr x) = x :=
  (el_eq κ _).trans (κ.equivFun.symm_apply_apply x)
/-- Pack h of a hash value. -/
noncomputable def pk (v : H × G → B) (h : H) : K := el κ fun u => v (h, u)
theorem pk_inj {v w : H × G → B} (e : ∀ h, pk κ v h = pk κ w h) : v = w := funext fun z =>
  congrFun (κ.equivFun.symm.injective ((el_eq κ _).symm.trans ((e z.1).trans (el_eq κ _)))) z.2
/-- The weights of kind (d): pack h of the sum of the two halves. -/
noncomputable def hw (h : H) (x : Rt) : K := ∑ b, ∑ u, (Pi.single (two (b, h, u)) (κ u) : Rt → K) x
/-- A hash value in a condition: symbols or constants, plus, for one call, its free bit times the sum of its halves. -/
abbrev Tm (B Ca Rt H G : Type) := (H × G → (Ca × Bool × Rt) ⊕ B) × Option Ca
variable (bl : Ca → Rt → B) (st : Ca → St B K Rt Cp) (sel : Ca → F2)
noncomputable def val (t : Tm B Ca Rt H G) (j : H × G) : B := (t.1 j).elim (sym p bl st) id +
  t.2.elim 0 fun x => algebraMap F2 B (sel x) * ((st x).1 (two (false, j)) + (st x).1 (two (true, j)))
noncomputable def tmA (t : Tm B Ca Rt H G) (h : H) : Aff K Ca Rt H :=
  (∑ u, (t.1 (h, u)).elim (Pi.single · (κ u)) 0, t.2.elim 0 fun x => Pi.single (x, h) 1,
    ∑ u, (t.1 (h, u)).elim 0 fun b => κ u * algebraMap B K b)
theorem aff_tm (t : Tm B Ca Rt H G) (h : H) : aff p (hw κ two) bl st sel (tmA κ t h) = pk κ (val p two bl st sel t) h := by
  have a : ∀ s : Rt → B, ∑ x, hw κ two h x * algebraMap B K (s x) =
      ∑ u, κ u * algebraMap B K (s (two (false, h, u)) + s (two (true, h, u))) := fun s => by
    simp only [hw, sum_mul]
    rw [sum_comm, sum_congr rfl fun _ _ => sum_comm]
    simp [Pi.single_apply, mul_add, sum_add_distrib, add_comm]
  have b : ∑ v, (tmA κ t h).1 v * algebraMap B K (sym p bl st v) + (tmA κ t h).2.2 =
      ∑ u, κ u * algebraMap B K ((t.1 (h, u)).elim (sym p bl st) id) := by
    simp only [tmA, Finset.sum_apply, sum_mul]
    rw [sum_comm, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by cases t.1 (h, u) <;> simp [Pi.single_apply]
  rw [aff, add_right_comm, b]
  simp only [pk, el, val, map_add, mul_add, sum_add_distrib]
  congr 1
  obtain ⟨t, _ | x⟩ := t
  · simp [tmA]
  · simp only [tmA, Option.elim_some, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, a]
    simp only [mul_sum, map_add, map_mul, ← IsScalarTower.algebraMap_apply]
    exact sum_congr rfl fun _ _ => by ring
theorem aff_sub (hw) (a b : Aff K Ca Rt H) : aff p hw bl st sel (a - b) = aff p hw bl st sel a - aff p hw bl st sel b := by
  simp only [aff, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, sum_sub_distrib]; ring
/-- A test on one-block calls ι x with tags tg x: conditions t = t', or t = the port. -/
structure Small (B Ca Rt H G X Ce : Type) where
  ι : X → Ca
  tg : X → Rt → B
  cond : Ce → Tm B Ca Rt H G × Option (Tm B Ca Rt H G)
abbrev SmallC (X Ce : Type) := (Ce × H) ⊕ (X × {r // r ∉ Set.range two})
variable {X Ce : Type} (T : Small B Ca Rt H G X Ce)
noncomputable def Small.a : SmallC two X Ce → Aff K Ca Rt H := Sum.elim
  (fun z => tmA κ (T.cond z.1).1 z.2 - (T.cond z.1).2.elim 0 (tmA κ · z.2))
  fun z => (Pi.single (T.ι z.1, false, z.2.1) 1, 0, -algebraMap B K (T.tg z.1 z.2))
/-- The pack of the port that stands on the right of a condition. -/
def Small.u : SmallC two X Ce → Option H := Sum.elim (fun z => (T.cond z.1).2.elim (some z.2) fun _ => none) fun _ => none
theorem Small.iff (y : H × G → B) : (∀ e, aff p (hw κ two) bl st sel (T.a κ two e) = (T.u two e).elim 0 (pk κ y)) ↔
    (∀ e, val p two bl st sel (T.cond e).1 = (T.cond e).2.elim y (val p two bl st sel)) ∧
    ∀ x, bl (T.ι x) = Function.extend two (bl (T.ι x) ∘ two) (T.tg x) := by
  rw [Sum.forall, Prod.forall, Prod.forall]
  refine and_congr (forall_congr' fun e => ?_) (forall_congr' fun x => Iff.trans (forall_congr' fun r => ?_) (placed two _ _))
  · simp only [Small.a, Small.u, Sum.elim_inl, aff_sub, aff_tm]
    cases (T.cond e).2 with
    | none => simpa [aff] using ⟨pk_inj κ, fun h _ => by rw [h]⟩
    | some t => simpa [aff_tm, sub_eq_zero] using ⟨pk_inj κ, fun h _ => by rw [h]⟩
  · simp [Small.a, Small.u, aff, Pi.single_apply, sym, add_neg_eq_zero]
end TapeTheorems.Nesting
