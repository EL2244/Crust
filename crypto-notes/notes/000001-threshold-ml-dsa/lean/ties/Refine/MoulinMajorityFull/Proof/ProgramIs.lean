import Refine.MoulinMajorityFull.Proof.FieldRead
import Refine.MoulinMajorityFull.Proof.ProgramModel
import Rust.MoulinMajorityFull.Types.Program
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority

def wv (w : program.Wires) : Wv := ⟨w.at.val, w.len.val, w.step.val, if w.listed.val = 0 then 0 else 1⟩
def top (c : program.Program) (j : ℕ) : ℕ := ((c.bounds.val[j]?).map fun a => (a.val.getD 1 0#u32).val).getD 0
def IsW (c : program.Program) (w : program.Wires) (v : Wv) : Prop :=
  v = wv w ∧ (w.listed.val ≠ 0 → 0 < w.len.val → w.listed.val ≤ c.bounds.val.length ∧
    w.at.val + w.len.val ≤ c.lists.val.length ∧ ∀ i < w.len.val, (c.lists.val.getD (w.at.val + i) 0#u32).val ≤ top c (w.listed.val - 1))
def Ext (c c' : program.Program) : Prop := c.lists.val <+: c'.lists.val ∧ c.bounds.val <+: c'.bounds.val ∧
  c.claims.val <+: c'.claims.val ∧ ((∀ r ∈ c.claims.val, 0 < r.len.val) → ∀ r ∈ c'.claims.val, 0 < r.len.val)
def IsBy (b : program.By) : By → Prop
  | .num s => b.first.val = 2 ^ 32 - 1 ∧ FpOk b.scale ∧ fpOf b.scale = s
  | .shown f => b.first.val = f ∧ f < 2 ^ 31 ∧ b.scale.val = 1
  | .kept s f => b.first.val = 2 ^ 31 + f ∧ f + 1 < 2 ^ 31 ∧ FpOk b.scale ∧ fpOf b.scale = s
def mapOf : program.Mapping → Mapping
  | .Slots => .slots | .Coefficients => .coefficients | .Mixer => .mixer | .OneHot => .oneHot
def dealtKind : program.Dealt → Bool | .Plain => false | .Kept => true
def termOf (t : program.Term) : ℕ × Fp := (t.1.val, fpOf t.2)
def cw (lists : List ℕ) (r : program.Claims) : List (List (ℕ × ℕ) × Option ℕ × Bool) :=
  (List.range r.len.val).map fun k =>
    ((List.range r.per.val).map fun j => ((wv r.x).get lists (r.per.val * k + j), (wv r.y).get lists (r.per.val * k + j)),
      if r.v.len.val = 0 then none else some ((wv r.v).get lists k), decide (r.less.val = 1))
def CW.shape (x : CW) : List (ℕ × ℕ) × Option ℕ × Bool := (x.pairs, x.add, x.less)

def nodeTerms (c : program.Program) (n : program.Node) : List program.Term :=
  (c.terms.val.drop n.first.val).take n.count.val
def nodeInputs (c : program.Program) (n : program.Node) : List (program.Wires × program.By) :=
  (c.inputs.val.drop n.first.val).take n.count.val
def NodeIs (c : program.Program) (m : Prog) (n : program.Node) : Prop :=
  0 < n.len.val ∧ m.one < n.out.val ∧ n.out.val + n.len.val ≤ m.wires ∧
  ((n.kind.val = 0 ∧ n.len.val = 1 ∧ n.first.val + n.count.val ≤ c.terms.val.length ∧
      (∀ z ∈ nodeTerms c n, z.1.val < n.out.val ∧ FpOk z.2) ∧
      ∀ ys, m.val ys n.out.val = ((nodeTerms c n).map fun z => (termOf z).2 * m.val ys (termOf z).1).sum) ∨
    (n.kind.val = 1 ∧ n.first.val + n.count.val ≤ c.inputs.val.length ∧ ∃ l : List (Wv × By),
      List.Forall₂ (fun z y => IsW c z.1 y.1 ∧ IsBy z.2 y.2) (nodeInputs c n) l ∧
      (∀ z ∈ l, z.1.len = n.len.val ∧ (∀ i < n.len.val, z.1.get m.lists i < n.out.val) ∧
        (∀ e ∈ z.2.reads z.1.len, e < m.count) ∧ ∀ s f, z.2 = .kept s f → m.follows = false → f + n.len.val ≤ m.kept.length) ∧
      ∀ ys, ∀ i < n.len.val, m.val ys (n.out.val + i) = (l.map fun z => z.2.lane m.kept ys i * m.val ys (z.1.get m.lists i)).sum) ∨
    (n.kind.val = 2 ∧ n.count.val = 1 ∧ ∃ z p v, c.inputs.val[n.first.val]? = some z ∧ c.maps.val[n.map.val]? = some p ∧
      IsW c z.1 v ∧ v.len = n.len.val ∧ (∀ i < n.len.val, v.get m.lists i < n.out.val) ∧
      ∀ ys, ∀ i < n.len.val, m.val ys (n.out.val + i) = (mapOf p).apply n.len.val (fun j => m.val ys (v.get m.lists j)) i))

def pts (c : program.Program) : List field.Fp := (c.points : alloc.vec.Vec field.Fp).val
structure Prog.Is (c : program.Program) (m : Prog) : Prop where
  follows : c.follows.val = if m.follows then 1 else 0
  signs : c.signs.val = m.signs ∧ m.signs ≤ m.dealt false
  dealt : (c.dealt.val.getD 0 0#usize).val = m.dealt false ∧ (c.dealt.val.getD 1 0#usize).val = m.dealt true
  taken : (c.taken.val.getD 0 0#usize).val = m.taken false ∧ (c.taken.val.getD 1 0#usize).val = m.taken true
  wires : c.wires.val = m.wires ∧ m.one < m.wires
  room : m.Room ∧ c.bounds.val.length ≤ c.lists.val.length
  sizes : c.claims.val.length ≤ m.count ∧ c.nodes.val.length ≤ m.wires ∧ c.maps.val.length ≤ c.nodes.val.length ∧
    c.terms.val.length ≤ 2 ^ 32 * c.nodes.val.length ∧ c.inputs.val.length ≤ 2 ^ 32 * c.nodes.val.length
  lists : c.lists.val.map (·.val) = m.lists
  kept : c.kept.val.map fpOf = m.kept ∧ ∀ x ∈ c.kept.val, FpOk x
  values : c.values.val.map fpOf = m.values ∧ ∀ x ∈ c.values.val, FpOk x
  claims : c.claims.val.flatMap (cw m.lists) = m.claims.map CW.shape
  count : c.count.val = m.count
  shown : m.values.length ≤ m.count
  recs : ∀ r ∈ c.claims.val, r.x.len.val = r.per.val * r.len.val ∧ r.y.len.val = r.x.len.val ∧
    (r.v.len.val = 0 ∨ r.v.len.val = r.len.val) ∧ r.less.val ≤ 1 ∧
    ∀ w ∈ [r.x, r.y, r.v], IsW c w (wv w) ∧ ∀ i < w.len.val, (wv w).get m.lists i < m.wires
  products : c.products.val = m.products
  landed : c.received.val ≤ c.claims.val.length ∧ ((c.claims.val.take c.received.val).flatMap (cw m.lists)).length = m.landed
  ready : ∀ x ∈ m.claims, (∀ p ∈ x.pairs, m.wait p.1 = false ∧ m.wait p.2 = false) ∧ ∀ w ∈ x.add, m.wait w = false
  used : c.used.val.length = (m.one + 63) / 64 ∧ (∀ w ∈ m.used, w < m.one) ∧
    ∀ w < m.one, (c.used.val.getD (w / 64) 0#u64).val.testBit (w % 64) = decide (w ∈ m.used)
  nodes : (∀ n ∈ c.nodes.val, NodeIs c m n) ∧ c.nodes.val.Pairwise (fun a b => a.out.val + a.len.val ≤ b.out.val) ∧
    ∀ w, m.wait w = true ↔ ∃ n ∈ c.nodes.val, n.out.val ≤ w ∧ w < n.out.val + n.len.val
  floor : c.floor.val = (c.nodes.val.head?.map (·.out.val)).getD Usize.max
  points : m.follows = false → (pts c).length = m.wires ∧ ∀ w < m.wires, FpOk ((pts c).getD w 0#u64) ∧
    (m.wait w = false → ∀ v, fpOf ((pts c).getD w 0#u64) = m.val (m.path v) w) ∧ (m.wait w = true → ((pts c).getD w 0#u64).val = 0)
  follower : m.follows = true → pts c = [] ∧ c.kept.val = []
  wide : System.Platform.numBits = 64

theorem Ext.refl (c : program.Program) : Ext c c := ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩
theorem Ext.trans {c c' c'' : program.Program} (h : Ext c c') (h' : Ext c' c'') : Ext c c'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, fun p => h'.2.2.2 (h.2.2.2 p)⟩
theorem Ext.same {c c' : program.Program} (hl : c.lists.val <+: c'.lists.val) (hb : c.bounds.val <+: c'.bounds.val)
    (hc : c'.claims = c.claims) : Ext c c' := ⟨hl, hb, by rw [hc], fun p => by rw [hc]; exact p⟩
theorem Ext.push {c c' : program.Program} (hl : c.lists.val <+: c'.lists.val) (hb : c.bounds.val <+: c'.bounds.val)
    (r : program.Claims) (hc : c'.claims.val = if r.len.val = 0 then c.claims.val else c.claims.val ++ [r]) : Ext c c' := by
  refine ⟨hl, hb, ?_, fun p x hx => ?_⟩
  · rw [hc]; split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _
  · rw [hc] at hx; split at hx
    · exact p x hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact p x hx
      · rw [List.mem_singleton.1 hx]; omega
theorem IsW.ext_of {c c' : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v)
    (el : c.lists.val <+: c'.lists.val) (eb : c.bounds.val <+: c'.bounds.val) : IsW c' w v := by
  refine ⟨h.1, fun hl hn => ?_⟩
  obtain ⟨b1, b2, b3⟩ := h.2 hl hn
  obtain ⟨t, ht⟩ := el
  obtain ⟨t', ht'⟩ := eb
  have top_eq : top c' (w.listed.val - 1) = top c (w.listed.val - 1) := by
    simp only [top, ← ht', List.getElem?_append_left (by omega : w.listed.val - 1 < c.bounds.val.length)]
  refine ⟨by rw [← ht']; simp; omega, by rw [← ht]; simp; omega, fun i hi => ?_⟩
  rw [top_eq, ← ht, List.getD_append _ _ _ _ (by omega)]
  exact b3 i hi
theorem IsW.ext {c c' : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) (e : Ext c c') : IsW c' w v :=
  h.ext_of e.1 e.2.1

namespace Prog
def ptsOf (points : List field.Fp) (d : Bool → ℕ) (b : Bool) (n : ℕ) : Fp :=
  fpOf (points.getD ((if b then d false else 0) + n) 0#u64)
def dealtOf (dealt : Array Usize 2#usize) (b : Bool) : ℕ := (dealt.val.getD (if b then 1 else 0) 0#usize).val
def PreStart (signs : ℕ) (d : Bool → ℕ) : Prop := signs ≤ d false ∧ d false + d true + 1 < 2 ^ 32 - 1
def Places (r : core.ops.range.Range Usize) (z : ℕ × ℕ) : Prop := r.start.val = z.1 ∧ r.end.val = z.2
def IsMasked (c : program.Program) (r : program.Masked) (z : Wv × (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  IsW c r.values z.1 ∧ Places r.masks z.2.1 ∧ Places r.revealed z.2.2
end Prog
end Refine.MoulinMajorityFull
