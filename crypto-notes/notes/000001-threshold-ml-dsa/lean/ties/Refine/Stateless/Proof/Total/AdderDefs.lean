import Refine.Stateless.Proof.StartPlan
/-! # The shapes that the adder keeps from call to call -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

/-! ## The plans -/

/-- b, κ, the digits and the nodes. -/
abbrev PD := ℕ × ℕ × List ℕ × List (List ℕ)
namespace PD
variable (D : PD)
def low : ℕ := D.1
def top : ℕ := D.2.1
def nd : ℕ := D.2.2.1.length
def nn : ℕ := D.2.2.2.length
def digit (d : ℕ) : ℕ := D.2.2.1[d]!
def kids (k : ℕ) : List ℕ := D.2.2.2[k]!
def latStep (ex : List ℕ) (k l i : ℕ) : ℕ :=
  if D.nd ≤ (D.kids k)[i]! ∧ l < ex[(D.kids k)[i]! - D.nd]! then ex[(D.kids k)[i]! - D.nd]! else l
def exStep (ex : List ℕ) (k : ℕ) : List ℕ := ex.set k ((List.range' 0 (D.kids k).length).foldl (D.latStep ex k) 0 + 1)
/-- The exchange of each node. -/
def exs : List ℕ := (List.range' 0 D.nn).foldl D.exStep (List.replicate D.nn 0)
/-- The count of exchanges. -/
def E : ℕ := D.exs[D.nn - 1]! + 1
def needIn (k : ℕ) (need : List Bool) (i : ℕ) : List Bool := need.set (D.kids k)[i]! (decide (0 < i) || need[D.nd + k]!)
def needStep (need : List Bool) (s : ℕ) : List Bool :=
  (List.range' 0 (D.kids (D.nn - 1 - s)).length).foldl (D.needIn (D.nn - 1 - s)) need
/-- Whether each digit or node needs its P. -/
def needs : List Bool := (List.range' 0 D.nn).foldl D.needStep (List.replicate (D.nd + D.nn) false)
def place (d : ℕ) : ℕ := (D.2.2.1.take d).sum
/-- The openings of node k. -/
def opens (k : ℕ) : List (ℕ × Bool) := (List.range ((D.kids k).length - 1)).map (·, false) ++
  ((List.range (D.kids k).length).filter fun i => decide (0 < i) || D.needs[D.nd + k]!).map (·, true)
/-- The openings of exchange e at the nodes below k, and the count of these nodes. -/
def off (e k : ℕ) : ℕ := ((List.range k).map fun j => if D.exs[j]! = e then (D.opens j).length else 0).sum
def cnt (e k : ℕ) : ℕ := ((List.range k).map fun j => if D.exs[j]! = e then 1 else 0).sum
def upTo (e : ℕ) : ℕ := (List.range D.nn).countP (D.exs[·]! ≤ e)
/-- A bound on the wires of G of a digit or node. -/
def cap (c : ℕ) : ℕ := if c < D.nd then 7 else if (D.kids (c - D.nd))[(D.kids (c - D.nd)).length - 1]! < D.nd then 21 else 35
def Done (e c : ℕ) : Prop := c < D.nd ∨ D.exs[c - D.nd]! ≤ e
instance (e c : ℕ) : Decidable (D.Done e c) := by unfold Done; infer_instance
/-- The openings that product i of a node multiplies. -/
def sel (i : ℕ) (x : ℕ × Bool) : Bool := (x.1 = i && !x.2) || (decide (i < x.1) && x.2)
structure Good : Prop where
  sizes : D.nd ≤ 6 ∧ 1 ≤ D.nn ∧ D.nn ≤ 5 ∧ D.low + D.top ≤ 20 ∧ 2 ≤ D.top ∧ D.top ≤ 4 ∧ D.E ≤ 6 ∧
    D.exs.length = D.nn ∧ D.needs.length = D.nd + D.nn
  digits : ∀ d < D.nd, 1 ≤ D.digit d ∧ D.digit d ≤ 3 ∧ D.place d + D.digit d ≤ D.low
  kids : ∀ k < D.nn, 2 ≤ (D.kids k).length ∧ (D.kids k).length ≤ 3 ∧ 1 ≤ D.exs[k]! ∧ D.exs[k]! < D.E ∧
    (∀ c ∈ D.kids k, c < D.nd + k ∧ D.Done (D.exs[k]! - 1) c) ∧
    D.cap (D.kids k)[(D.kids k).length - 1]! + 14 ≤ D.cap (D.nd + k)
  opens : ∀ k < D.nn, (D.opens k).length ≤ 4 ∧
    (∀ x ∈ D.opens k, x.1 < (D.kids k).length ∧ (x.2 = true → (D.kids k)[x.1]! < D.nd ∨ D.needs[(D.kids k)[x.1]!]! = true)) ∧
    (∀ i < (D.kids k).length - 1, (D.opens k).countP (sel i) ≤ 3) ∧ (D.opens k).countP (·.2) ≤ 3
  upTo : D.upTo 0 = 0 ∧ ∀ e ≤ 6, D.upTo e ≤ 5 ∧ (1 ≤ e → D.upTo e = D.upTo (e - 1) + D.cnt e D.nn)
end PD
theorem good (w : ℕ) : PD.Good (planData w) := by
  unfold planData; split_ifs <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem PD.cap_le (D : PD) (c : ℕ) : 7 ≤ D.cap c ∧ D.cap c ≤ 35 := by unfold PD.cap; split_ifs <;> omega

/-! ## Planes, wires and relations -/

deriving instance Inhabited for adder.Rel, adder.Lin, adder.Wire
abbrev Words := alloc.vec.Vec U64
/-- The role holds half h. -/
def Has (ρ : adder.Role) (h : ℕ) : Prop := match ρ with
  | .Dealer => True | .First => h = 0 | .Second => h = 1
instance (ρ : adder.Role) (h : ℕ) : Decidable (Has ρ h) := by cases ρ <;> unfold Has <;> infer_instance
def All (W : ℕ) (l : List Words) : Prop := ∀ v ∈ l, v.val.length = W
def Halves (ρ : adder.Role) (W : ℕ) (x : Std.Array Words 2#usize) : Prop := ∀ h < 2, Has ρ h → (x.val[h]!).val.length = W
def Under (m : ℕ) (l : List Usize) : Prop := ∀ x ∈ l, x.val < m
/-- At most n relations and n products in all, on planes of W words. -/
def RelOk (W n : ℕ) (r : adder.Rel) : Prop := r.products.val.length ≤ n ∧ r.linear.val.length ≤ n ∧
  r.factors.val.length ≤ n ∧ (nats r.products.val).sum ≤ n ∧ All W r.factors.val ∧ All W r.linear.val
abbrev Table := Std.Array (Std.Array adder.Rel 2#usize) 3#usize
def Rels (W : ℕ) (f : ℕ → ℕ → ℕ) (t : Table) : Prop := ∀ i < 3, ∀ j < 2, RelOk W (f i j) ((t.val[i]!).val[j]!)
def Live (s : mldsa.keccak.Stream) : Prop := ∃ f i, Mldsa.Gives s f i
/-- The streams run, and the wires, the products and the queues fit the count n. -/
structure Loose (a : adder.Adder) (n : ℕ) : Prop where
  words : a.words.val ≤ 1536
  streams : Live a.stream_a ∧ Live a.stream_b
  wires : 0 < a.wires.val.length ∧ a.wires.val.length ≤ n ∧ ∀ w ∈ a.wires.val, Halves a.role a.words.val w.half
  products : a.products.val.length ≤ n ∧ ∀ x ∈ a.products.val, x.2.val < a.wires.val.length
  out : a.out.val.length ≤ 1536 * n
  inbox : a.at.val ≤ a.inbox.val.length ∧ a.inbox.val.length ≤ 2 ^ 62
def Fit (a : adder.Adder) (n : ℕ) : Prop := Loose a n ∧ Rels a.words.val (fun _ _ => n) a.rel
/-- The fields that dealing leaves alone. -/
structure Still where
  (plan : adder.Plan) (role : adder.Role) (words : Usize) (index_a index_b r : alloc.vec.Vec Words)
  (a : alloc.vec.Vec Usize) (mono : alloc.vec.Vec (alloc.vec.Vec Usize)) (pre : alloc.vec.Vec Usize)
  (g p : alloc.vec.Vec adder.Lin) (pending : alloc.vec.Vec (adder.Lin × Usize × Words))
  (opened : alloc.vec.Vec (alloc.vec.Vec (Words × Usize))) (carry : Usize) (tops eta : alloc.vec.Vec Usize)
  (top_open : alloc.vec.Vec Words)
def still (a : adder.Adder) : Still := ⟨a.plan, a.role, a.words, a.index_a, a.index_b, a.r, a.a, a.mono, a.pre, a.g, a.p,
  a.pending, a.opened, a.carry_mask, a.top_products, a.eta, a.top_open⟩
def Core (a a' : adder.Adder) : Prop := still a' = still a ∧ a.wires.val.length ≤ a'.wires.val.length
/-- A linear value on at most L of the first m wires, with its planes at an evaluator. -/
def LinOk (ρ : adder.Role) (W m L : ℕ) (x : adder.Lin) : Prop := x.wires.val.length ≤ L ∧ x.coefs.val.length ≤ L ∧
  Under m x.wires.val ∧
  (ρ ≠ .Dealer → x.coefs.val.length = x.wires.val.length ∧ All W x.coefs.val ∧ x.constant.val.length = W)

/-! ## Stages -/

structure Base (S : Still) (w : ℕ) : Prop where
  plan : IsPlan S.plan w
  ia : Has S.role 0 → Planes S.index_a.val (PD.low (planData w) + PD.top (planData w)) S.words.val
  ib : Has S.role 1 → Planes S.index_b.val (PD.low (planData w) + PD.top (planData w)) S.words.val
  r : S.role ≠ .Dealer → Planes S.r.val (PD.low (planData w) + PD.top (planData w)) S.words.val
  top_open : All S.words.val S.top_open.val
/-- After round 0 and e exchanges, with m wires. -/
structure Built (S : Still) (D : PD) (m e : ℕ) : Prop where
  a : S.a.val.length = D.low + D.top ∧ Under m S.a.val
  pre : S.pre.val.length = D.top ∧ Under m S.pre.val
  lens : S.g.val.length = D.nd + D.nn ∧ S.p.val.length = D.nd + D.nn
  lins : ∀ c < D.nd + D.nn, D.Done e c → LinOk S.role S.words.val m (D.cap c) S.g.val[c]! ∧
    (c < D.nd ∨ D.needs[c]! = true → LinOk S.role S.words.val m 7 S.p.val[c]!)
def Pending (S : Still) (m c L : ℕ) : Prop := S.pending.val.length = c ∧ ∀ x ∈ S.pending.val, x.2.1.val < m ∧
  LinOk S.role S.words.val m L x.1 ∧ (S.role ≠ .Dealer → x.2.2.val.length = S.words.val)
def Tops (S : Still) (D : PD) (m : ℕ) : Prop := S.tops.val.length = D.top ∧ Under m S.tops.val
def Carried (S : Still) : Prop := 0 < S.opened.val.length ∧ (S.role ≠ .Dealer →
  let l := S.opened.val[S.opened.val.length - 1]!; 0 < l.val.length ∧ (l.val[0]!).1.val.length = S.words.val)
/-- New; after round 0 and e exchanges; after the openings of exchange e; after its products; after the top; after the other's top. -/
inductive Stage | fresh | heard (e : ℕ) | opened (e : ℕ) | dealt (e : ℕ) | topped | last
def budget (D : PD) : Stage → ℕ
  | .fresh => 1
  | .heard e => if e = D.E then 2469 else 111 + 456 * D.upTo e
  | .opened e => if e = D.E then 2427 else 111 + 456 * D.upTo (e - 1) + 144 * D.cnt e D.nn
  | .dealt e => if e = D.E then 2433 else 111 + 456 * D.upTo (e - 1) + 228 * D.cnt e D.nn
  | .topped => 2485
  | .last => 2501
def Reaches (S : Still) (D : PD) (m : ℕ) : Stage → Prop
  | .fresh => S.a.val = [] ∧ S.mono.val = [] ∧ S.g.val = [] ∧ S.p.val = [] ∧ S.opened.val = []
  | .heard e => e ≤ D.E ∧ Built S D m e ∧ S.opened.val.length ≤ e ∧ (e = D.E → S.carry.val < m ∧ Tops S D m ∧ Carried S)
  | .opened e => 1 ≤ e ∧ e ≤ D.E ∧ Built S D m (e - 1) ∧ S.opened.val.length < e ∧
      Pending S m (if e = D.E then 1 else D.off e D.nn) 35 ∧ (e = D.E → S.carry.val < m)
  | .dealt e => 1 ≤ e ∧ e ≤ D.E ∧ Built S D m (e - 1) ∧ S.opened.val.length < e ∧
      Pending S m (if e = D.E then 1 else D.off e D.nn) 35 ∧ (e = D.E → S.carry.val < m ∧ Tops S D m)
  | .topped => Pending S m D.top 3 ∧ S.eta.val.length = D.top ∧ Under m S.eta.val
  | .last => S.eta.val.length = D.top ∧ Under m S.eta.val
/-- **The invariant**: the adder of plan w at a stage. -/
def At (a : adder.Adder) (w : ℕ) (st : Stage) : Prop := Base (still a) w ∧ Fit a (budget (planData w) st) ∧
  Reaches (still a) (planData w) a.wires.val.length st
/-- The plan, the role and the count of words stay. -/
def Same (a a' : adder.Adder) : Prop := a'.plan = a.plan ∧ a'.role = a.role ∧ a'.words = a.words
/-- The stream of a key returns on short inputs. -/
def Keyed [nunatak_stateless.Ext] : Prop := ∀ k (p x : Slice U8), p.val.length ≤ 64 → x.val.length ≤ 64 →
  oracle.prf k p x ⦃ s => Live s ⦄

end Refine.Stateless.Total
