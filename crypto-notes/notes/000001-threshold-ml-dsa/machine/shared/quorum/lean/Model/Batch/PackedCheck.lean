import Model.Batch.PackedUse
import Model.Grid
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM

variable {E : Type} [Field E]

theorem lsum_block (a len n : Nat) (h : a + len ≤ n) (f : Nat → E) (t : Nat → E) :
    lsum (List.range n) (fun k => f k * if a ≤ k ∧ k < a + len then t (k - a) else 0)
      = lsum (List.range len) fun p => f (a + p) * t p := by
  rw [lsum_range_split h, lsum_range_split (show a ≤ a + len by omega), Nat.add_sub_cancel_left]
  rw [lsum_eq_zero (l := List.range a) fun k hk => by
      rw [if_neg (by have := List.mem_range.1 hk; omega)]; grind]
  rw [lsum_eq_zero (l := List.range (n - (a + len))) fun k _ => by rw [if_neg (by omega)]; grind]
  rw [lsum_congr (l := List.range len) (g := fun p => f (a + p) * t p) fun k hk => by
      rw [if_pos (by have := List.mem_range.1 hk; omega), Nat.add_sub_cancel_left]]
  grind

theorem lsum_range_mul (U c : Nat) (f : Nat → E) :
    lsum (List.range (c * U)) f = lsum (List.range U) fun u => lsum (List.range c) fun r => f (c * u + r) := by
  induction U with
  | zero => rfl
  | succ U ih =>
    rw [lsum_range_succ, ← ih, lsum_range_split (show c * U ≤ c * (U + 1) by rw [Nat.mul_succ]; omega),
      show c * (U + 1) - c * U = c by rw [Nat.mul_succ]; omega]

theorem div_mod_unit {c r : Nat} (u : Nat) (hr : r < c) : (c * u + r) / c = u ∧ (c * u + r) % c = r := by
  constructor
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- The log of a packed batch, in the order of specs/moulin-majority-bytes.md, section 7.4. Relation k < n1 has the number k + 1, the
products prods k (left and right factor) and the term lin k, the linear term, less the result if the relation is masked. The b = c U mixed
relations start after number n4, the b nonce relations after nA, and the J relations of round 11 after
nB = n1 - J. The second list has n2 relations with the results up. Both lie in M2 columns of M1 entries, by their segments. -/
structure Log (E : Type) where
  κ : Nat
  c : Nat
  U : Nat
  lg : Nat
  c0 : E
  sl : Nat → E
  n1 : Nat
  n4 : Nat
  nA : Nat
  nB : Nat
  J : Nat
  n2 : Nat
  prods : Nat → List ((E → E) × (E → E))
  lin : Nat → E → E
  mixed : Nat → E → E
  nc : Nat → Nat → E → E
  td : Nat → Nat → E → E
  prods' : Nat → List ((E → E) × (E → E))
  up : Nat → E → E
  M1 : Nat
  M2 : Nat
  seg : List (Nat × Nat)
  seg' : List (Nat × Nat)

namespace Log
variable (L : Log E)

structure Ok : Prop where
  slot : ∀ h, h < L.κ → ∀ h', h' < L.κ → L.sl h = L.sl h' → h = h'
  cover : 2 ^ L.lg ≤ L.c * L.κ
  b4 : L.n4 + L.c * L.U ≤ L.n1
  bA : L.nA + L.c * L.U ≤ L.n1
  bB : L.nB + L.J ≤ L.n1

def ip (v : List ((E → E) × (E → E))) (x : E) : E := lsum v fun p => p.1 x * p.2 x

def resUnit (u : Nat) (e : Nat) : E := L.mixed (L.c * u + e % L.c) (L.sl (e / L.c))

def tgt (k g : Nat) : E :=
  (if L.n4 ≤ k ∧ k < L.n4 + L.c * L.U then mix L.lg L.c0 (L.resUnit ((k - L.n4) / L.c)) (L.c * g + (k - L.n4) % L.c) else 0)
  + (if L.nA ≤ k ∧ k < L.nA + L.c * L.U then L.nc (k - L.nA) g 0 else 0)
  + (if L.nB ≤ k ∧ k < L.nB + L.J then L.td (k - L.nB) g 0 else 0)

def err (k g : Nat) : E := ip (L.prods k) (L.sl g) + L.lin k (L.sl g) - L.tgt k g
def err' (t : Nat) : E := ip (L.prods' t) 0 - L.up t 0

/-- specs/moulin-majority-bytes.md, section 7.5: for Υ put γ^r ς^(h+1) at entry ch + r, replace the first 256 entries by H^-1 of them,
and divide entry ch + r by ς^(h+1). Υ_r has degree below κ and this entry in slot h. -/
def upsEnt (γ ς : E) (r g : Nat) : E :=
  mix L.lg L.c0 (fun e => γ ^ (e % L.c) * ς ^ (e / L.c + 1)) (L.c * g + r) * (ς ^ (g + 1))⁻¹
def ups (γ ς : E) (r : Nat) : E → E := interp L.sl (List.range L.κ) (L.upsEnt γ ς r)

/-- specs/moulin-majority-bytes.md, section 7.5: the first part lists all products in order, with the weight on the first factor.
Then the pair (sum γ^ι lin_ι, 1) of the linear terms. Then, for r < c, the pair (-γ^(n4+1) sum_u γ^(cu) mixed_(cu+r), Υ_r(i)). -/
def row1 (γ ς : E) : List ((E → E) × (E → E)) :=
  ((List.range L.n1).flatMap fun k => (L.prods k).map fun p => (fun x => γ ^ (k + 1) * p.1 x, p.2))
  ++ [(fun x => lsum (List.range L.n1) fun k => γ ^ (k + 1) * L.lin k x, fun _ => 1)]
  ++ (List.range L.c).map fun r =>
      (fun x => -γ ^ (L.n4 + 1) * lsum (List.range L.U) fun u => γ ^ (L.c * u) * L.mixed (L.c * u + r) x, L.ups γ ς r)

/-- The second part: relation t = 1, 2, ... of the second list weighs γ^(n1 + t). -/
def row2 (γ : E) : List ((E → E) × (E → E)) :=
  (List.range L.n2).flatMap fun t => (L.prods' t).map fun p => (fun x => γ ^ (L.n1 + (t + 1)) * p.1 x, p.2)

/-- A product with the weight of its column, after o relations of another list; an empty place is zero. -/
def wgt (γ : E) (o : Nat) (c : Option (Nat × (E → E) × (E → E))) : (E → E) × (E → E) :=
  c.elim (fun _ => 0, fun _ => 0) fun p => (fun x => γ ^ (o + p.1 + 1) * p.2.1 x, p.2.2)
/-- The last column of the first list: the pair of the linear terms, then the c pairs of the mixed relations. -/
def tail (γ ς : E) (j : Nat) : (E → E) × (E → E) :=
  if j = 0 then (fun x => lsum (List.range L.n1) fun k => γ ^ (k + 1) * L.lin k x, fun _ => 1)
  else if j ≤ L.c then
    (fun x => -γ ^ (L.n4 + 1 - j) * lsum (List.range L.U) fun u => γ ^ (L.c * u) * L.mixed (L.c * u + (j - 1)) x, L.ups γ ς (j - 1))
  else (fun _ => 0, fun _ => 0)
def at1 (γ ς : E) (t : Nat) : (E → E) × (E → E) :=
  if t % L.M2 + 1 = L.M2 then L.tail γ ς (t / L.M2) else wgt γ 0 (Grid.place L.M1 L.M2 L.seg L.prods t)
/-- The two lists of the check, which take the place of row1 and row2: place M2 j + e holds entry j of column e. -/
def first (γ ς : E) : List ((E → E) × (E → E)) := (List.range (L.M2 * L.M1)).map (L.at1 γ ς)
def second (γ : E) : List ((E → E) × (E → E)) :=
  (List.range (L.M2 * L.M1)).map fun t => wgt γ L.n1 (Grid.place L.M1 L.M2 L.seg' L.prods' t)

/-- z = sum_t γ^(n1+t+1) u'_t + sum_h ς^(h+1) (γ^nA sum_p γ^(p+1) nc_(p,h) + γ^nB sum_j γ^(j+1) td_(j,h)). -/
def target (γ ς : E) (x : E) : E :=
  lsum (List.range L.n2) (fun t => γ ^ (L.n1 + (t + 1)) * L.up t x)
  + lsum (List.range L.κ) fun g => ς ^ (g + 1) *
      (γ ^ L.nA * lsum (List.range (L.c * L.U)) (fun p => γ ^ (p + 1) * L.nc p g x)
        + γ ^ L.nB * lsum (List.range L.J) fun j => γ ^ (j + 1) * L.td j g x)

theorem ip_append (v w : List ((E → E) × (E → E))) (x : E) : ip (v ++ w) x = ip v x + ip w x := lsum_append _ _ _

theorem ip_weighed (n : Nat) (w : Nat → E) (pr : Nat → List ((E → E) × (E → E))) (x : E) :
    ip ((List.range n).flatMap fun k => (pr k).map fun p => (fun x => w k * p.1 x, p.2)) x
      = lsum (List.range n) fun k => w k * ip (pr k) x := by
  unfold ip
  rw [lsum_flatMap]
  refine lsum_congr fun k _ => ?_
  rw [lsum_map, ← lsum_mul_left]
  exact lsum_congr fun p _ => by grind

variable {L}

theorem ups_slot (h : L.Ok) (γ ς : E) (r : Nat) {g : Nat} (hg : g < L.κ) : L.ups γ ς r (L.sl g) = L.upsEnt γ ς r g :=
  interp_pt (Distinct.of_inj List.nodup_range fun a ha b hb => h.slot a (List.mem_range.1 ha) b (List.mem_range.1 hb)) _
    (List.mem_range.2 hg)

theorem ups_sum (h : L.Ok) (γ : E) {ς : E} (hς : ς ≠ 0) (u : Nat) :
    lsum (List.range L.κ) (fun g => ς ^ (g + 1) * lsum (List.range L.c) fun r =>
        L.mixed (L.c * u + r) (L.sl g) * L.ups γ ς r (L.sl g))
      = lsum (List.range L.κ) fun g => lsum (List.range L.c) fun r =>
          γ ^ r * ς ^ (g + 1) * mix L.lg L.c0 (L.resUnit u) (L.c * g + r) := by
  have e := mix_adjoint h.cover L.c0 (fun e => γ ^ (e % L.c) * ς ^ (e / L.c + 1)) (L.resUnit u)
  rw [lsum_range_mul, lsum_range_mul] at e
  refine Eq.trans ?_ (Eq.trans e.symm ?_)
  · refine lsum_congr fun g hg => ?_
    rw [← lsum_mul_left]
    refine lsum_congr fun r hr => ?_
    obtain ⟨e1, e2⟩ := div_mod_unit g (List.mem_range.1 hr)
    have hp : ς ^ (g + 1) ≠ 0 := by
      rw [← List.length_replicate (n := g + 1) (a := ()), ← lprod_const]
      exact lprod_ne_zero fun _ _ => hς
    have := Field.mul_inv_cancel hp
    rw [ups_slot h γ ς r (List.mem_range.1 hg)]
    simp only [upsEnt, resUnit, e1, e2]
    grind
  · refine lsum_congr fun g _ => lsum_congr fun r hr => ?_
    obtain ⟨e1, e2⟩ := div_mod_unit g (List.mem_range.1 hr)
    simp only [e1, e2]

theorem weighed (h : L.Ok) (γ : E) {ς : E} (hς : ς ≠ 0) :
    lsum (List.range L.κ) (fun g => ς ^ (g + 1) * ip (L.row1 γ ς) (L.sl g)) + ip (L.row2 γ) 0 - L.target γ ς 0
      = lsum (List.range L.n1) (fun k => γ ^ (k + 1) * lsum (List.range L.κ) fun g => ς ^ (g + 1) * L.err k g)
        + lsum (List.range L.n2) fun t => γ ^ (L.n1 + (t + 1)) * L.err' t := by
  have s2 : ip (L.row2 γ) 0 - lsum (List.range L.n2) (fun t => γ ^ (L.n1 + (t + 1)) * L.up t 0)
      = lsum (List.range L.n2) fun t => γ ^ (L.n1 + (t + 1)) * L.err' t := by
    unfold row2
    rw [ip_weighed, ← lsum_sub]
    exact lsum_congr fun t _ => by unfold err'; grind
  have t1 : ∀ g, lsum (List.range L.n1) (fun k => γ ^ (k + 1) * L.tgt k g)
      = γ ^ (L.n4 + 1) * lsum (List.range L.U) (fun u => γ ^ (L.c * u) * lsum (List.range L.c) fun r =>
            γ ^ r * mix L.lg L.c0 (L.resUnit u) (L.c * g + r))
        + γ ^ L.nA * lsum (List.range (L.c * L.U)) (fun p => γ ^ (p + 1) * L.nc p g 0)
        + γ ^ L.nB * lsum (List.range L.J) fun j => γ ^ (j + 1) * L.td j g 0 := fun g => by
    have a1 := lsum_block L.n4 (L.c * L.U) L.n1 h.b4 (fun k => γ ^ (k + 1))
      fun p => mix L.lg L.c0 (L.resUnit (p / L.c)) (L.c * g + p % L.c)
    have a2 := lsum_block L.nA (L.c * L.U) L.n1 h.bA (fun k => γ ^ (k + 1)) fun p => L.nc p g 0
    have a3 := lsum_block L.nB L.J L.n1 h.bB (fun k => γ ^ (k + 1)) fun p => L.td p g 0
    have b1 : lsum (List.range (L.c * L.U)) (fun p => γ ^ (L.n4 + p + 1) *
          mix L.lg L.c0 (L.resUnit (p / L.c)) (L.c * g + p % L.c))
        = γ ^ (L.n4 + 1) * lsum (List.range L.U) fun u => γ ^ (L.c * u) * lsum (List.range L.c) fun r =>
            γ ^ r * mix L.lg L.c0 (L.resUnit u) (L.c * g + r) := by
      rw [lsum_range_mul, ← lsum_mul_left]
      refine lsum_congr fun u _ => ?_
      rw [← lsum_mul_left, ← lsum_mul_left]
      refine lsum_congr fun r hr => ?_
      obtain ⟨e1, e2⟩ := div_mod_unit u (List.mem_range.1 hr)
      rw [e1, e2, show L.n4 + (L.c * u + r) + 1 = (L.n4 + 1) + (L.c * u + r) by omega, Semiring.pow_add,
        Semiring.pow_add γ (L.c * u)]
      grind
    have b2 : ∀ (a n : Nat) (t : Nat → E), lsum (List.range n) (fun p => γ ^ (a + p + 1) * t p)
        = γ ^ a * lsum (List.range n) fun p => γ ^ (p + 1) * t p := fun a n t => by
      rw [← lsum_mul_left]
      exact lsum_congr fun p _ => by rw [Nat.add_assoc, Semiring.pow_add]; grind
    rw [← b1, ← b2, ← b2, ← a1, ← a2, ← a3, ← lsum_add, ← lsum_add]
    exact lsum_congr fun k _ => by unfold tgt; grind
  have f1 : ∀ g, ip (L.row1 γ ς) (L.sl g)
      = lsum (List.range L.n1) (fun k => γ ^ (k + 1) * (ip (L.prods k) (L.sl g) + L.lin k (L.sl g)))
        - γ ^ (L.n4 + 1) * lsum (List.range L.U) fun u => γ ^ (L.c * u) * lsum (List.range L.c) fun r =>
            L.mixed (L.c * u + r) (L.sl g) * L.ups γ ς r (L.sl g) := fun g => by
    unfold row1
    rw [ip_append, ip_append, ip_weighed]
    have c1 : ip ((List.range L.c).map fun r => ((fun x => -γ ^ (L.n4 + 1) * lsum (List.range L.U) fun u =>
          γ ^ (L.c * u) * L.mixed (L.c * u + r) x), L.ups γ ς r)) (L.sl g)
        = -γ ^ (L.n4 + 1) * lsum (List.range L.U) fun u => γ ^ (L.c * u) * lsum (List.range L.c) fun r =>
            L.mixed (L.c * u + r) (L.sl g) * L.ups γ ς r (L.sl g) := by
      unfold ip
      rw [lsum_map, lsum_congr (g := fun r => lsum (List.range L.U) fun u => -γ ^ (L.n4 + 1) * (γ ^ (L.c * u) *
          (L.mixed (L.c * u + r) (L.sl g) * L.ups γ ς r (L.sl g)))) fun r _ => by
        simp only
        rw [← lsum_mul_left, ← lsum_mul_right]
        exact lsum_congr fun u _ => by grind, lsum_comm, ← lsum_mul_left]
      exact lsum_congr fun u _ => by rw [lsum_mul_left, lsum_mul_left]
    rw [c1, lsum_congr (l := List.range L.n1) (f := fun k => γ ^ (k + 1) * (ip (L.prods k) (L.sl g) + L.lin k (L.sl g)))
      (g := fun k => γ ^ (k + 1) * ip (L.prods k) (L.sl g) + γ ^ (k + 1) * L.lin k (L.sl g)) fun k _ => by grind, lsum_add]
    simp only [ip, lsum_cons, lsum_nil]
    grind
  have u1 : lsum (List.range L.κ) (fun g => ς ^ (g + 1) * lsum (List.range L.U) fun u => γ ^ (L.c * u) *
        lsum (List.range L.c) fun r => L.mixed (L.c * u + r) (L.sl g) * L.ups γ ς r (L.sl g))
      = lsum (List.range L.κ) fun g => ς ^ (g + 1) * lsum (List.range L.U) fun u => γ ^ (L.c * u) *
        lsum (List.range L.c) fun r => γ ^ r * mix L.lg L.c0 (L.resUnit u) (L.c * g + r) := by
    have sw : ∀ q : Nat → Nat → E, lsum (List.range L.κ) (fun g => ς ^ (g + 1) * lsum (List.range L.U) fun u =>
          γ ^ (L.c * u) * q g u)
        = lsum (List.range L.U) fun u => γ ^ (L.c * u) * lsum (List.range L.κ) fun g => ς ^ (g + 1) * q g u := fun q => by
      rw [lsum_congr (g := fun g => lsum (List.range L.U) fun u => γ ^ (L.c * u) * (ς ^ (g + 1) * q g u)) fun g _ => by
        rw [← lsum_mul_left]; exact lsum_congr fun u _ => by grind, lsum_comm]
      exact lsum_congr fun u _ => lsum_mul_left _ _ _
    rw [sw, sw]
    refine lsum_congr fun u _ => ?_
    rw [ups_sum h γ hς u]
    congr 1
    refine lsum_congr fun g _ => ?_
    rw [← lsum_mul_left]
    exact lsum_congr fun r _ => by grind
  have r1 : lsum (List.range L.n1) (fun k => γ ^ (k + 1) * lsum (List.range L.κ) fun g => ς ^ (g + 1) * L.err k g)
      = lsum (List.range L.κ) fun g => ς ^ (g + 1) *
          (lsum (List.range L.n1) (fun k => γ ^ (k + 1) * (ip (L.prods k) (L.sl g) + L.lin k (L.sl g)))
            - lsum (List.range L.n1) fun k => γ ^ (k + 1) * L.tgt k g) := by
    rw [lsum_congr (g := fun k => lsum (List.range L.κ) fun g => ς ^ (g + 1) * (γ ^ (k + 1) * L.err k g)) fun k _ => by
      rw [← lsum_mul_left]; exact lsum_congr fun g _ => by grind, lsum_comm]
    refine lsum_congr fun g _ => ?_
    rw [← lsum_sub, ← lsum_mul_left]
    exact lsum_congr fun k _ => by unfold err; grind
  rw [r1, ← s2]
  unfold target
  have fin : ∀ (A B C D1 D2 : Nat → E), lsum (List.range L.κ) (fun g => ς ^ (g + 1) * B g)
        = lsum (List.range L.κ) (fun g => ς ^ (g + 1) * C g) →
      lsum (List.range L.κ) (fun g => ς ^ (g + 1) * (A g - γ ^ (L.n4 + 1) * B g))
        - lsum (List.range L.κ) (fun g => ς ^ (g + 1) * (D1 g + D2 g))
      = lsum (List.range L.κ) fun g => ς ^ (g + 1) * (A g - (γ ^ (L.n4 + 1) * C g + D1 g + D2 g)) := fun A B C D1 D2 e => by
    have x1 := lsum_mul_left (List.range L.κ) (γ ^ (L.n4 + 1)) fun g => ς ^ (g + 1) * B g
    have x2 := lsum_mul_left (List.range L.κ) (γ ^ (L.n4 + 1)) fun g => ς ^ (g + 1) * C g
    rw [e, ← x2] at x1
    have x3 := lsum_sub (List.range L.κ) (fun g => γ ^ (L.n4 + 1) * (ς ^ (g + 1) * B g))
      fun g => γ ^ (L.n4 + 1) * (ς ^ (g + 1) * C g)
    have x4 := lsum_add (List.range L.κ) (fun g => ς ^ (g + 1) * (A g - γ ^ (L.n4 + 1) * B g) - ς ^ (g + 1) * (D1 g + D2 g))
      fun g => γ ^ (L.n4 + 1) * (ς ^ (g + 1) * B g) - γ ^ (L.n4 + 1) * (ς ^ (g + 1) * C g)
    rw [← lsum_sub, lsum_congr (l := List.range L.κ)
      (f := fun g => ς ^ (g + 1) * (A g - (γ ^ (L.n4 + 1) * C g + D1 g + D2 g)))
      (g := fun g => (ς ^ (g + 1) * (A g - γ ^ (L.n4 + 1) * B g) - ς ^ (g + 1) * (D1 g + D2 g))
        + (γ ^ (L.n4 + 1) * (ς ^ (g + 1) * B g) - γ ^ (L.n4 + 1) * (ς ^ (g + 1) * C g))) fun g _ => by grind, x4, x3, x1]
    grind
  have := fin (fun g => lsum (List.range L.n1) fun k => γ ^ (k + 1) * (ip (L.prods k) (L.sl g) + L.lin k (L.sl g))) _ _
    (fun g => γ ^ L.nA * lsum (List.range (L.c * L.U)) fun p => γ ^ (p + 1) * L.nc p g 0)
    (fun g => γ ^ L.nB * lsum (List.range L.J) fun j => γ ^ (j + 1) * L.td j g 0) u1
  simp only [f1, t1]
  grind

end Log

theorem seq_bound {α β : Type} [FinT α] [FinT β] {p : α × β → Prop} (bad : α → Prop) {a d N : Nat}
    (h1 : PrLe bad a N) (h2 : ∀ x, ¬ bad x → PrLe (fun y => p (x, y)) d N) : PrLe p (a + d) N := by
  classical
  unfold PrLe at *
  rw [cnt_prod, card_prod, ← nsum_mul]
  have e : nsum (fun x => cnt (fun y => p (x, y)) * N)
      ≤ nsum fun x => (if bad x then 1 else 0) * (N * card β) + d * card β := nsum_mono fun x => by
    by_cases hb : bad x
    · have := Nat.mul_le_mul_right N (cnt_le_card fun y => p (x, y))
      rw [if_pos hb, Nat.one_mul, Nat.mul_comm N]; omega
    · have := h2 x hb
      rw [if_neg hb]; omega
  rw [nsum_add, nsum_mul (fun x => if bad x then 1 else 0), ← cnt_eq_nsum, nsum_const, ← Nat.mul_assoc] at e
  have := Nat.mul_le_mul_right (card β) h1
  rw [Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm d (card α)]
  omega

theorem prLe_of_cnt {α : Type} [FinT α] {p : α → Prop} {d : Nat} (h : cnt p ≤ d) : PrLe p d (card α) :=
  Nat.mul_le_mul_right _ h

theorem prLe_fst {α β : Type} [FinT α] [FinT β] {p : α → Prop} {a N : Nat} (h : PrLe p a N) :
    PrLe (fun x : α × β => p x.1) a N :=
  seq_bound (d := 0) p h fun x hx => by unfold PrLe; rw [cnt_eq_zero fun _ => hx]; omega

theorem PrLe.le {α : Type} [FinT α] {p : α → Prop} {a a' N : Nat} (h : PrLe p a N) (ha : a ≤ a') : PrLe p a' N :=
  Nat.le_trans h (Nat.mul_le_mul_right _ ha)

theorem Log.err_count [FinT E] (L : Log E)
    (hf : (∃ k, k < L.n1 ∧ ∃ g, g < L.κ ∧ L.err k g ≠ 0) ∨ ∃ t, t < L.n2 ∧ L.err' t ≠ 0) :
    PrLe (fun c : E × E =>
      lsum (List.range L.n1) (fun k => c.2 ^ (k + 1) * lsum (List.range L.κ) fun g => c.1 ^ (g + 1) * L.err k g)
        + lsum (List.range L.n2) (fun t => c.2 ^ (L.n1 + (t + 1)) * L.err' t) = 0) (L.κ + (L.n1 + L.n2)) (card E) := by
  let e : E → Nat → E := fun ς k =>
    if k < L.n1 then lsum (List.range L.κ) fun g => ς ^ (g + 1) * L.err k g else L.err' (k - L.n1)
  have key : ∀ ς, (∃ k, k < L.n1 + L.n2 ∧ e ς k ≠ 0) → PrLe (fun γ : E =>
      lsum (List.range L.n1) (fun k => γ ^ (k + 1) * lsum (List.range L.κ) fun g => ς ^ (g + 1) * L.err k g)
        + lsum (List.range L.n2) (fun t => γ ^ (L.n1 + (t + 1)) * L.err' t) = 0) (L.n1 + L.n2) (card E) := fun ς hk => by
    refine prLe_of_cnt (Nat.le_trans (cnt_mono fun γ hγ => ?_) (cnt_comb_le _ 0 (e ς) hk))
    rw [lsum_range_split (Nat.le_add_right L.n1 L.n2), Nat.add_sub_cancel_left]
    rw [lsum_congr (l := List.range L.n1) (g := fun k => γ ^ (k + 1) * lsum (List.range L.κ) fun g => ς ^ (g + 1) * L.err k g)
      fun k hk => by simp only [e, if_pos (List.mem_range.1 hk)]]
    rw [lsum_congr (l := List.range L.n2) (g := fun t => γ ^ (L.n1 + (t + 1)) * L.err' t) fun t _ => by
      simp only [e, if_neg (show ¬ L.n1 + t < L.n1 by omega), Nat.add_sub_cancel_left, Nat.add_assoc]]
    grind
  rcases hf with ⟨k, hk, hg⟩ | ⟨t, ht, hne⟩
  · refine seq_bound (fun ς => 0 + lsum (List.range L.κ) (fun g => ς ^ (g + 1) * L.err k g) = 0)
      (prLe_of_cnt (cnt_comb_le _ 0 _ hg)) fun ς hς => key ς ⟨k, by omega, ?_⟩
    simp only [e, if_pos hk]; grind
  · refine seq_bound (fun _ => False) (by unfold PrLe; rw [cnt_false]; omega) fun ς _ => key ς ⟨L.n1 + t, by omega, ?_⟩
    simp only [e, if_neg (show ¬ L.n1 + t < L.n1 by omega), Nat.add_sub_cancel_left]; exact hne

/-- Sizes and points of the folds: e1 j for j < 2 M1 - 1, of which the first M1 carry the pieces, and e2 j for j ≤ 2 M2. -/
structure Fold (E : Type) where
  M1 : Nat
  M2 : Nat
  e1 : Nat → E
  e2 : Nat → E

namespace Fold
variable (Φ : Fold E)

structure Ok : Prop where
  p1 : 1 ≤ Φ.M1
  p2 : 1 ≤ Φ.M2
  d1 : Distinct Φ.e1 (List.range (2 * Φ.M1 - 1))
  d2 : Distinct Φ.e2 (List.range (2 * Φ.M2 + 1))

/-- Entry e of the vector polynomial whose value at e1 j is piece j (entries j M2 to (j + 1) M2 - 1). -/
def f1 (a : Nat → E) (x : E) (e : Nat) : E := interp Φ.e1 (List.range Φ.M1) (fun j => a (Φ.M2 * j + e)) x
/-- The polynomial with a0 at the point e2 0 and entry j at the point e2 j. -/
def f2 (a0 : E) (a : Nat → E) (x : E) : E :=
  interp Φ.e2 (List.range (Φ.M2 + 1)) (fun j => if j = 0 then a0 else a (j - 1)) x
def H1 (n : Nat) (w : Nat → E) (X Y : Nat → Nat → E) (x : E) : E :=
  lsum (List.range n) fun s => w s * lsum (List.range Φ.M2) fun e => Φ.f1 (X s) x e * Φ.f1 (Y s) x e
def H2 (n : Nat) (w x0 y0 : Nat → E) (X Y : Nat → Nat → E) (γ1 x : E) : E :=
  lsum (List.range n) fun s => w s * (Φ.f2 (x0 s) (Φ.f1 (X s) γ1) x * Φ.f2 (y0 s) (Φ.f1 (Y s) γ1) x)
/-- Set [H(ζ^0)] = [z] - sum_{j ≥ 1} γ^j [H(ζ^2j)], and interpolate from the 2 M1 - 1 values. -/
def z1 (γ z : E) (v : Nat → E) (γ1 : E) : E := interp Φ.e1 (List.range (2 * Φ.M1 - 1))
  (fun j => if j = 0 then z - lsum (List.range (Φ.M1 - 1)) (fun i => γ ^ (i + 1) * v (i + 1)) else v j) γ1
/-- Sets [H(1)] = [z] - sum_{j=2}^{M2} [H(j)], and interpolates from the 2 M2 + 1 values. -/
def z2 (z : E) (v : Nat → E) (γ2 : E) : E := interp Φ.e2 (List.range (2 * Φ.M2 + 1))
  (fun j => if j = 1 then z - lsum (List.range (Φ.M2 - 1)) (fun i => v (i + 2)) else v j) γ2
def claim (γ : E) (n : Nat) (w : Nat → E) (X Y : Nat → Nat → E) : E :=
  lsum (List.range n) fun s => w s * lsum (List.range Φ.M1) fun j =>
    γ ^ j * lsum (List.range Φ.M2) fun e => X s (Φ.M2 * j + e) * Y s (Φ.M2 * j + e)

variable {Φ}

theorem range_sub {a b : Nat} (h : a ≤ b) : List.range a ⊆ List.range b :=
  fun _ hx => List.mem_range.2 (Nat.lt_of_lt_of_le (List.mem_range.1 hx) h)

theorem H1_isPoly (h : Φ.Ok) (n : Nat) (w : Nat → E) (X Y : Nat → Nat → E) : IsPoly (2 * Φ.M1 - 1) (Φ.H1 n w X Y) := by
  have hp := h.p1
  refine IsPoly.lsum fun s _ => IsPoly.smul _ (IsPoly.lsum fun e _ => ?_)
  have a : ∀ v : Nat → E, IsPoly (Φ.M1 - 1 + 1) (interp Φ.e1 (List.range Φ.M1) v) := fun v =>
    (interp_isPoly List.nodup_range v).mono (by rw [List.length_range]; omega)
  exact ((a _).mul (a _)).mono (by omega)

theorem H2_isPoly (n : Nat) (w x0 y0 : Nat → E) (X Y : Nat → Nat → E) (γ1 : E) :
    IsPoly (2 * Φ.M2 + 1) (Φ.H2 n w x0 y0 X Y γ1) := by
  refine IsPoly.lsum fun s _ => IsPoly.smul _ ?_
  have a : ∀ v : Nat → E, IsPoly (Φ.M2 + 1) (interp Φ.e2 (List.range (Φ.M2 + 1)) v) := fun v =>
    (interp_isPoly List.nodup_range v).mono (by rw [List.length_range]; omega)
  exact ((a _).mul (a _)).mono (by omega)

theorem H1_sum (h : Φ.Ok) (γ : E) (n : Nat) (w : Nat → E) (X Y : Nat → Nat → E) :
    lsum (List.range Φ.M1) (fun j => γ ^ j * Φ.H1 n w X Y (Φ.e1 j)) = Φ.claim γ n w X Y := by
  have hp := h.p1
  have d := h.d1.subset List.nodup_range (range_sub (show Φ.M1 ≤ 2 * Φ.M1 - 1 by omega))
  unfold H1 claim
  refine (lsum_congr fun j _ => (lsum_mul_left _ (γ ^ j) _).symm).trans ?_
  rw [lsum_comm]
  refine lsum_congr fun s _ => ?_
  rw [← lsum_mul_left]
  refine lsum_congr fun j hj => ?_
  rw [lsum_congr (g := fun e => X s (Φ.M2 * j + e) * Y s (Φ.M2 * j + e)) fun e _ => by unfold f1; rw [interp_pt d _ hj, interp_pt d _ hj]]
  grind

theorem H2_sum (h : Φ.Ok) (n : Nat) (w x0 y0 : Nat → E) (X Y : Nat → Nat → E) (γ1 : E) :
    lsum (List.range Φ.M2) (fun j => Φ.H2 n w x0 y0 X Y γ1 (Φ.e2 (j + 1))) = Φ.H1 n w X Y γ1 := by
  have d := h.d2.subset List.nodup_range (range_sub (show Φ.M2 + 1 ≤ 2 * Φ.M2 + 1 by omega))
  unfold H1 H2
  rw [lsum_comm]
  refine lsum_congr fun s _ => ?_
  rw [lsum_mul_left]
  congr 1
  refine lsum_congr fun j hj => ?_
  have hj' : j + 1 ∈ List.range (Φ.M2 + 1) := List.mem_range.2 (by have := List.mem_range.1 hj; omega)
  unfold f2
  rw [interp_pt d _ hj', interp_pt d _ hj']
  simp

theorem step_count [FinT E] {e : Nat → E} {d : Nat} (hd : Distinct e (List.range (d + 1))) {H : E → E}
    (hH : IsPoly (d + 1) H) (v : Nat → E) (hv : ¬ ∀ j, j < d + 1 → v j = H (e j)) :
    cnt (fun γ => interp e (List.range (d + 1)) v γ = H γ) ≤ d := by
  have hp : IsPoly (d + 1) fun γ => interp e (List.range (d + 1)) v γ - H γ :=
    ((interp_isPoly List.nodup_range v).mono (by rw [List.length_range]; omega)).sub hH
  refine Nat.le_trans (cnt_mono fun γ hγ => ?_) (hp.cnt_roots_le ?_)
  · grind
  · refine Classical.byContradiction fun hn => hv fun j hj => ?_
    have := interp_pt hd v (List.mem_range.2 hj)
    have h2 : ¬ interp e (List.range (d + 1)) v (e j) - H (e j) ≠ 0 := fun h => hn ⟨_, h⟩
    grind

theorem z1_count [FinT E] (h : Φ.Ok) (n : Nat) (w : Nat → E) (X Y : Nat → Nat → E) {γ z : E} (hz : z ≠ Φ.claim γ n w X Y)
    (v : Nat → E) : cnt (fun γ1 => Φ.z1 γ z v γ1 = Φ.H1 n w X Y γ1) ≤ 2 * Φ.M1 - 2 := by
  have hp := h.p1
  have e : 2 * Φ.M1 - 1 = 2 * Φ.M1 - 2 + 1 := by omega
  unfold z1
  rw [e]
  refine step_count (e ▸ h.d1) (e ▸ H1_isPoly h n w X Y) _ fun hv => hz ?_
  rw [← H1_sum h, show Φ.M1 = Φ.M1 - 1 + 1 by omega, lsum_range_succ', ← hv 0 (by omega),
    lsum_congr (f := fun k => γ ^ (k + 1) * Φ.H1 n w X Y (Φ.e1 (k + 1))) (g := fun i => γ ^ (i + 1) * v (i + 1)) fun i hi => by
      rw [← hv (i + 1) (by have := List.mem_range.1 hi; omega), if_neg (by omega)]]
  simp only [if_true]; grind

theorem z2_count [FinT E] (h : Φ.Ok) (n : Nat) (w x0 y0 : Nat → E) (X Y : Nat → Nat → E) (γ1 : E) {z : E}
    (hz : z ≠ Φ.H1 n w X Y γ1) (v : Nat → E) :
    cnt (fun γ2 => Φ.z2 z v γ2 = Φ.H2 n w x0 y0 X Y γ1 γ2) ≤ 2 * Φ.M2 := by
  have hp := h.p2
  refine step_count h.d2 (H2_isPoly n w x0 y0 X Y γ1) _ fun hv => hz ?_
  rw [← H2_sum h n w x0 y0, show Φ.M2 = Φ.M2 - 1 + 1 by omega, lsum_range_succ', ← hv (0 + 1) (by omega),
    lsum_congr (f := fun k => Φ.H2 n w x0 y0 X Y γ1 (Φ.e2 (k + 1 + 1))) (g := fun i => v (i + 2)) fun i hi => by
      rw [← hv (i + 1 + 1) (by have := List.mem_range.1 hi; omega), if_neg (by omega)]]
  simp only [Nat.zero_add, if_true]; grind

theorem z1_true (h : Φ.Ok) {γ : E} (n : Nat) (w : Nat → E) (X Y : Nat → Nat → E) (v : Nat → E)
    (hv : ∀ j, 1 ≤ j → j < 2 * Φ.M1 - 1 → v j = Φ.H1 n w X Y (Φ.e1 j)) (γ1 : E) :
    Φ.z1 γ (Φ.claim γ n w X Y) v γ1 = Φ.H1 n w X Y γ1 := by
  have hp := h.p1
  unfold z1
  rw [← interp_poly h.d1 (H1_isPoly h n w X Y) (by rw [List.length_range]; omega) γ1]
  refine interp_congr (fun j hj => ?_) γ1
  split
  · rename_i e
    rw [e, ← H1_sum h, show Φ.M1 = Φ.M1 - 1 + 1 by omega, lsum_range_succ', Nat.add_sub_cancel,
      lsum_congr (f := fun i => γ ^ (i + 1) * v (i + 1)) fun i hi =>
        congrArg (γ ^ (i + 1) * ·) (hv (i + 1) (by omega) (by have := List.mem_range.1 hi; omega))]
    grind
  · exact hv j (by omega) (List.mem_range.1 hj)

theorem z2_true (h : Φ.Ok) (n : Nat) (w x0 y0 : Nat → E) (X Y : Nat → Nat → E) (γ1 : E) (v : Nat → E)
    (hv : ∀ j, j ≠ 1 → j < 2 * Φ.M2 + 1 → v j = Φ.H2 n w x0 y0 X Y γ1 (Φ.e2 j)) (γ2 : E) :
    Φ.z2 (Φ.H1 n w X Y γ1) v γ2 = Φ.H2 n w x0 y0 X Y γ1 γ2 := by
  have hp := h.p2
  unfold z2
  rw [← interp_poly h.d2 (H2_isPoly n w x0 y0 X Y γ1) (by rw [List.length_range]; omega) γ2]
  refine interp_congr (fun j hj => ?_) γ2
  split
  · rename_i e
    rw [e, ← H2_sum h n w x0 y0, show Φ.M2 = Φ.M2 - 1 + 1 by omega, lsum_range_succ', Nat.add_sub_cancel,
      lsum_congr (f := fun i => v (i + 2)) fun i hi => hv (i + 2) (by omega) (by have := List.mem_range.1 hi; omega)]
    grind
  · rename_i e
    exact hv j e (List.mem_range.1 hj)

theorem f2_mask (h : Φ.Ok) {γ2 : E} (hγ : ∀ j, 1 ≤ j → j ≤ Φ.M2 → γ2 ≠ Φ.e2 j) :
    ∃ l0 : E, l0 ≠ 0 ∧ ∀ a0 a, Φ.f2 a0 a γ2 = l0 * a0 + Φ.f2 0 a γ2 := by
  refine ⟨lag Φ.e2 (List.range (Φ.M2 + 1)) 0 γ2, lprod_ne_zero fun j hj => ?_, fun a0 a => ?_⟩
  · have h1 := List.mem_range.1 (List.mem_filter.1 hj).1
    have h2 : j ≠ 0 := by simpa using (List.mem_filter.1 hj).2
    have h3 := hγ j (by omega) (by omega)
    have h4 : Φ.e2 0 - Φ.e2 j ≠ 0 := fun e => h2 (h.d2.inj j (List.mem_range.2 (by omega)) 0
      (List.mem_range.2 (by omega)) (by grind))
    have h5 := Field.mul_inv_cancel h4
    have h6 := Field.zero_ne_one (α := E)
    intro e
    have h7 : γ2 - Φ.e2 j ≠ 0 := by grind
    have h8 := Field.mul_inv_cancel h7
    grind
  · unfold f2 interp
    rw [lsum_range_succ', lsum_range_succ']
    simp only [if_true, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, if_false]
    grind

end Fold
end MM.Packed
