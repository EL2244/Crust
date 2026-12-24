import NistP.Models.P521Avx2.Base
import NistP.Models.Link.Stage
import NistP.Spec.CombThm
/-!
# P-521 in lanes of AVX2: the stages of `[k]G` that read the scalar and the tables
-/
namespace NistP.Models.P521Avx2
open NistP.Link NistP.Sched

/-- Bit `q` of the number whose 64-bit words are `a`. -/
def bitOf (a : List P521.F) (q : Nat) : Bool := (a.getD (q / 64) 0).val.testBit (q % 64)

/-- Words below `2 ^ 64` as one number, the lowest first. -/
def wordsVal (a : List P521.F) : Nat := a.foldr (fun w r => w.val + 2 ^ 64 * r) 0

theorem testBit_wordsVal : ∀ {a : List P521.F}, (∀ w ∈ a, w.val < 2 ^ 64) → ∀ q, (wordsVal a).testBit q = bitOf a q
  | [], _, q => by simp [wordsVal, bitOf]
  | w :: a, h, q => by
    rw [show wordsVal (w :: a) = 2 ^ 64 * wordsVal a + w.val from Nat.add_comm _ _,
      Nat.testBit_two_pow_mul_add _ (h w (List.mem_cons_self ..))]
    split
    · rw [bitOf, Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [testBit_wordsVal fun u hu => h u (List.mem_cons_of_mem _ hu), bitOf, bitOf,
        show q / 64 = (q - 64) / 64 + 1 by omega, show (q - 64) % 64 = q % 64 by omega]; rfl

theorem bitOf_of_val {b : List P521.F} {x : Nat} (h : ∀ w ∈ b, w.val < 2 ^ 64) (e : wordsVal b = x) (p : Nat) :
    bitOf b p = (Sel.bit p).eval x := by rw [← testBit_wordsVal h, e]; rfl

/-- The element is the scalar. -/
def scalar (k : Nat) : Entry P521 := { id := 60, pred := fun _ _ a => a = [(k : P521.F)] }

/-- Bit `p < 576` of the words is the sign `sel p` of the recoded scalar `x`. -/
def signWords (sel : Nat → Sel) (x : Nat) : Entry P521 :=
  { id := 61, pred := fun _ _ a => ∀ p < 576, bitOf a p = (sel p).eval x }

def scalarFact : Pat := { rep := 60, args := [.var 0] }

/-- From the scalar to nine words of signs. -/
def signsSpec : Link.Spec where
  nArg := 1
  nOut := 9
  abs := true
  pre := [scalarFact]
  post := [{ rep := 61, args := vars 1 9 }]

variable {I : Interp P521.Point P521.F}

theorem signsSpec_sound {sel : Nat → Sel} {k x : Nat} {R : List P521.F → List P521.F → Prop}
    (hR : ∀ b, b.length = 9 → R [(k : P521.F)] b → ∀ p < 576, bitOf b p = (sel p).eval x)
    (h0 : Has I (scalar k) := by rfl) (h1 : Has I (signWords sel x) := by rfl) : signsSpec.Sound I x R := by
  intro a g b P y ha hg hb _ _ hab pre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl : s = k := by simpa [scalar, scalarFact, Expr.eval] using h0.elim (pre _ (List.mem_singleton_self _)) rfl rfl
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain rfl := List.mem_singleton.1 hf
  refine h1.intro rfl (l' := b) ?_ (hR b hb hab)
  have hb : b.length = 9 := hb
  refine List.ext_getElem (by simp [vars, hb]) fun i _ h => ?_
  simp [vars, Expr.eval, Nat.add_comm 1, h]

/-- The table lookup in table `t` at the given bit positions, the top tooth last. -/
def lookAt (tables : List Table) (sel : Nat → Sel) (e : Nat × List Nat) : Look :=
  ⟨tables.getD e.1 default, [(1, 0)], sel (e.2.getLastD 0), e.2.dropLast.map sel⟩

/-- Nine words of signs to `(-x, -y)` of the point of each table lookup. -/
def lookups (tables : List Table) (sel : Nat → Sel) (looks : List (Nat × List Nat)) : Stored where
  nArg := 9
  pre := [{ rep := 61, args := vars 0 9 }]
  looks := looks.map (lookAt tables sel)
  outs := (List.range (2 * looks.length)).map fun i => [(-1, i)]

/-- What the table-lookup stage does with the stored pairs `ls`; `no` numbers the entries. -/
def LookRel (no : Bool → List Bool → Nat) (ls : List (List (Nat × Nat))) (looks : List (Nat × List Nat))
    (a b : List P521.F) : Prop :=
  ∀ j t pl, looks[j]? = some (t, pl) →
    let top := (pl.map (bitOf a)).getLastD false
    let e := (ls.getD t []).getD (no top (pl.map (bitOf a)).dropLast) (0, 0)
    b.getD (2 * j) 0 = ((-(e.1 : Int) : Int) : P521.F) ∧
      b.getD (2 * j + 1) 0 = ((if top then -(e.2 : Int) else e.2 : Int) : P521.F)

def looksOk (tables : List Table) (looks : List (Nat × List Nat)) : Bool :=
  looks.all fun e => e.1 < tables.length && e.2 != [] && e.2.all (· < 576) &&
    e.2.dropLast.length == (tables.getD e.1 default).low.length

/-- The stored pairs are the affine coordinates of the multiples of `H` that the tables name. -/
def Holds (tables : List Table) (H : P521.Point) (ls : List (List (Nat × Nat))) : Prop :=
  ∀ t < tables.length, ∀ i < 2 ^ (tables.getD t default).low.length,
    IsAff ((tables.getD t default).entry i • H) (((ls.getD t []).getD i (0, 0)).1 : P521.F)
      (((ls.getD t []).getD i (0, 0)).2 : P521.F)

/-- STATUS: Tables that pass `isTables` hold the named multiples of a point `H` with `D H = G`. -/
theorem holds_of_isTables {tables : List Table} {D : Int} {A : Nat × Nat} {ls : List (List (Nat × Nat))}
    (h : params521.isTables tables D A ls = true) : ∃ H, D • H = P521.G ∧ Holds tables H ls := by
  obtain ⟨H, T, -, hD, hT, -, h⟩ := Curve.isTables_sound (C := P521) (S := ⟨tables, [], 0⟩) h
  refine ⟨H, hD, fun t ht i hi => ?_⟩
  obtain ⟨h1, h2⟩ := h t ht
  have hi' : i < (ls.getD t []).length := h1 ▸ hi
  have := h2 i hi'
  rw [hT t ht i hi, List.getElem?_eq_getElem hi'] at this
  rw [List.getD_eq_getElem _ _ hi']
  exact Curve.isAff_of_toExec this

/-- STATUS: The rule of the table-lookup stage of the combs. -/
theorem lookups_sound {tables : List Table} {sel : Nat → Sel} {looks : List (Nat × List Nat)} {x : Nat}
    {H : P521.Point} {ls : List (List (Nat × Nat))} (ok : looksOk tables looks = true) (hT : Holds tables H ls)
    {R : List P521.F → List P521.F → Prop} {no : Bool → List Bool → Nat} (hno : ∀ s l, no s l = place s l)
    (hR : ∀ a b, R a b → LookRel no ls looks a b)
    (h1 : Has I (signWords sel x) := by rfl) (h0 : Has I (E.eq P521) := by rfl) (h3 : Has I (E.tag P521) := by rfl)
    (hj : Has I (E.jac P521) := by rfl) (h7 : Has I (E.base P521 H) := by rfl) :
    (lookups tables sel looks).spec.Sound I x R := by
  refine Spec.Sound.imp (R := fun a b => b.length = 2 * looks.length ∧ R a b)
    (Stored.sound P521 I x _ H (fun a b P ha hab pre => ?_) h0 h3 hj h7)
    fun a b _ hb h => ⟨by simpa [Stored.spec, lookups] using hb, h⟩
  have ha : a.length = 9 := ha
  have hs : ∀ p < 576, bitOf a p = (sel p).eval x := by
    refine h1.elim (pre _ (List.mem_singleton_self _)) rfl (l' := a) ?_
    refine List.ext_getElem (by simp [vars, ha]) fun i _ h => ?_
    simp [vars, Expr.eval, h]
  obtain ⟨hb, hab⟩ := hab
  have hneg : ∀ i, (b.map (- ·)).getD i 0 = -b.getD i 0 := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases b[i]? <;> simp
  refine ⟨b.map (- ·), by simp [lookups, hb], fun j l hj => ?_, ?_⟩
  · simp only [lookups, List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨⟨t, pl⟩, he, rfl⟩ := hj
    have hok := List.all_eq_true.1 ok _ (List.mem_of_getElem? he)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, bne_iff_ne] at hok
    obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hok
    obtain ⟨e1, e2⟩ := hR a b hab j t pl he
    obtain ⟨low, top, rfl⟩ := List.eq_nil_or_concat pl |>.resolve_left o2
    have hm : (low.concat top).map (bitOf a) = ((low.map sel).map (Sel.eval x)).concat ((sel top).eval x) := by
      rw [List.map_congr_left fun p hp => hs p (o3 p hp)]; simp
    rw [hm] at e1 e2
    simp only [List.concat_eq_append, List.getLastD_concat, List.dropLast_concat, hno, place_eq] at e1 e2 o4
    have := hT t o1 (index x ((sel top).eval x) (low.map sel)) (by rw [← o4, ← List.length_map sel]; exact Link.index_lt ..)
    simp only [hneg, e1, e2, Look.val, lookAt, Lin.eval, List.getD_cons_zero, one_smul, add_zero,
      List.concat_eq_append, List.getLastD_concat, List.dropLast_concat]
    cases ht : (sel top).eval x <;> rw [ht] at this
    · simpa using this.neg
    · simpa using this
  · refine List.ext_getElem (by simp [lookups, hb]) fun i h _ => ?_
    simp [lookups, linE, Expr.eval, h]

/-- The method of a comb whose stages `s` and `l` make the signs and read the tables. -/
def Comb.code (c : Comb) (sel : Nat → Sel) (looks : List (Nat × List Nat)) (s l : Nat)
    (steps : List Arith.Net.FStep) (res : List Arith.Net.Lin) (progs : List (Nat × Slp)) : Code :=
  { steps := steps, res := res, progs := progs, init := [scalarFact]
    extra := [.real s signsSpec, .real l (lookups c.tables sel looks).spec] }

/-- P-521, avx2, fixed base, with the stages for the signs and the table lookups: if the checker accepts the steps, the
stored pairs pass `isTables`, the program stages run their programs, stage `s` gives words with the signs of the recoded
scalar and stage `l` the stored pairs that they select, then the relation that the steps define takes `1 ≤ k < n` to
Jacobian coordinates of `k G` with `Z ≠ 0`. -/
theorem Comb.rel (c : Comb) {sel looks s l steps res progs} (h : c.check (c.code sel looks s l steps res progs) = true)
    (ok : looksOk c.tables looks = true) {A ls} (hT : params521.isTables c.tables c.D A ls = true) {R : Rel}
    (hp : ∀ e ∈ progs, ∀ a b, R e.1 a b → e.2.eval a = b) {k : Nat} (h0 : 1 ≤ k) (hk : k < P521.n)
    (hs : ∀ b, b.length = 9 → R s [(k : P521.F)] b → ∀ p < 576, bitOf b p = (sel p).eval (k + offset c.digits))
    {no} (hno : ∀ s l, no s l = place s l) (hl : ∀ a b, R l a b → LookRel no ls looks a b) {b : List P521.F}
    (hR : Arith.Net.Rel R steps res [(k : P521.F)] b) : uncurry 3 (Rep.jac (k • P521.G)) b := by
  obtain ⟨H, hH, hT⟩ := holds_of_isTables hT
  obtain ⟨v, hv0, hv, rfl⟩ := hR
  refine c.sound _ h hH h0 hk (more := [scalar k, signWords sel (k + offset c.digits)])
    ⟨hp, List.forall_iff_forall_mem.1 ⟨signsSpec_sound hs, lookups_sound ok hT hno hl⟩⟩ hv fun f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  exact hv0.symm

end NistP.Models.P521Avx2
