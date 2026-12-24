import Refine.NunatakCores.Proof.Layout.Grows
/-! # The wires that a call adds -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Refine.SeedEngine.Batch.Build (Call snoc)
open seed_engine.program (Node)

theorem mem_vec {α : Type} {l : List α} {x} (h : x ∈ (vec l).val) : x ∈ l := by
  unfold Batch.Build.vec at h; split at h <;> simp_all
theorem mem_snoc {α : Type} {v : alloc.vec.Vec α} {x y} (h : x ∈ (snoc v y).val) : x ∈ v.val ∨ x = y := by simpa using mem_vec h
/-- Given bits, the bits of sets and low bits stand from the start. -/
def Tidy (y : Node) : Prop := (y.op = .Given → y.ring = .Bit → y.ready.val = 0) ∧ (∀ U, y.op = .OfSet U → y.ready.val = 0) ∧
  ∀ a, y.op = .Low a → y.ready.val = 0
/-- Wire a exists, and is no mask or blind. -/
def Unmasked (P : Plan) (a : ℕ) : Prop := a < P.nodes.val.length ∧
  ∀ G i, (node P a).op = .Drawn G i ∨ (node P a).op = .Second G i → G.val < P.regions.val.length ∧ (region P G.val).stream = .Source
theorem Grows.unmasked {P P' : Plan} (g : Grows P P') {a} (h : Unmasked P a) : Unmasked P' a :=
  ⟨(g.node _ h.1).1, fun G i e => let x := h.2 G i (g.op h.1 ▸ e); ⟨(g.region _ x.1).1, (g.region _ x.1).2.1.trans x.2⟩⟩
/-- Later calls may name wire a. -/
def Lives (c : Program) (a : ℕ) : Prop := Has c a ∧ Unmasked c.plan a
theorem Lives.later {c c' : Program} {a} (h : Lives c a) (e : Extends c c') : Lives c' a := ⟨e.has _ h.1, (grows_of_extends e).unmasked h.2⟩
theorem Lives.stands {c : Program} {P a} (h : Lives c a) (k : Batch.Build.Keeps c P) (F : Batch.FlowOk P) :
    Batch.StandsBy P a (node P a).ready.val := by
  have g := grows_of_keeps k
  refine ⟨(g.node _ h.1.1).1, le_rfl, fun s hs => ⟨fun ho => ?_, fun b hb e => ?_⟩, fun G i op => .inl ⟨G, i, op, ((g.unmasked h.2).2 G i op).2⟩⟩
  swap
  · obtain ⟨G, i, op, u⟩ := F.also.2 s hs b hb
    rw [((g.unmasked h.2).2 G i (e ▸ op)).2] at u; cases u
  obtain ⟨t, ht⟩ := k.lists.2.1
  rcases List.mem_append.1 (ht ▸ hs) with hs | hs
  · exact h.1.2 s hs ho
  · intro m
    obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 m
    have := (k.later s (by rw [← ht]; simpa using hs)).1 y (by simp [hy])
    have := h.1.1
    omega
def Born (P : Program) : Call → Node → Prop
  | .given r _ t _, y => y.op = .Given ∧ y.ring = r ∧ y.ready = t
  | .ofSet U _ t, y => y.op = .OfSet U ∧ y.ready = t
  | .xor a b, y => y.op = .Xor a b
  | .not a, y => y.op = .Not a
  | .and a p, y => y.op = .And a p
  | .flip a p, y => y.op = .Flip a p
  | .concat l, y => y.op = .Concat (vec l)
  | .low a, y => y.op = .Low a ∧ y.ready = (node P.plan a.val).ready
  | .keepUnder _ _ _ a, y => y.op = .Low a ∧ y.ready = (node P.plan a.val).ready ∨ y.op = .Shown
  | .sourceInAll _, _ | .sumOf .., _ | .sourceSmall _, _ => True
  | _, y => y.op ≠ .Given ∧ (∀ U, y.op ≠ .OfSet U) ∧ (∀ a, y.op ≠ .Low a) ∧ Batch.coefficients y.op = [] ∧ Batch.operands y.op = []
def Fit (J : ℕ → Prop) (P : Program) : Call → Prop
  | .given r _ t _ => r = .Bit → t.val = 0
  | .ofSet _ _ t => t.val = 0
  | .xor a b => Lives P a.val ∧ Lives P b.val
  | .not a => Lives P a.val
  | .low a | .keepUnder _ _ _ a => Lives P a.val ∧ (node P.plan a.val).ready.val = 0
  | .and a p | .flip a p => J p.val ∧ Lives P a.val
  | .concat l => ∀ x ∈ l, Lives P x.1.val
  | .sourceInAll _ | .sumOf .. | .sourceSmall _ | .guard .. => False
  | _ => True
theorem Born.fits {J P x y} (h : Born P x y) (f : Fit J P x) :
    (Tidy y ∧ ∀ a ∈ Batch.operands y.op, Lives P a) ∧ ∀ u ∈ Batch.coefficients y.op, J u := by
  cases x
  case concat l =>
    simp only [Born] at h
    refine ⟨⟨by simp [Tidy, h], fun a ha => ?_⟩, by simp [h, Batch.coefficients]⟩
    rw [h] at ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact f x (mem_vec hx)
  case keepUnder => rcases h with h | h <;> simp_all [Fit, Tidy, Batch.coefficients, Batch.operands]
  all_goals simp_all [Born, Fit, Tidy, Batch.coefficients, Batch.operands]
theorem born (x : Call) (c : Program) : ∀ y ∈ (x.next c).plan.nodes.val,
    (∃ z ∈ c.plan.nodes.val, z.op = y.op ∧ z.ring = y.ring ∧ z.ready = y.ready) ∨ Born c x y := by
  intro y hy
  have old : y ∈ c.plan.nodes.val → (∃ z ∈ c.plan.nodes.val, z.op = y.op ∧ z.ring = y.ring ∧ z.ready = y.ready) ∨ Born c x y :=
    fun h => .inl ⟨y, h, rfl, rfl, rfl⟩
  cases x
  case sourceInAll | sourceSmall => exact .inr trivial
  case sourceUp | sourceDown =>
    simp only [Call.next, Batch.Build.sourceUp, Batch.Build.sourceDown, Batch.Build.second] at hy
    split at hy
    · rcases mem_snoc hy with h | rfl
      · rcases mem_snoc h with h | rfl
        exacts [old h, .inr (by simp [Born, Batch.coefficients, Batch.operands])]
      · exact .inr (by simp [Born, Batch.coefficients, Batch.operands])
    · rcases mem_snoc hy with h | rfl
      exacts [old h, .inr (by simp [Born, Batch.coefficients, Batch.operands])]
  case keepUnder =>
    rcases mem_snoc hy with h | rfl
    · rcases mem_snoc h with h | rfl
      exacts [old h, .inr (.inl ⟨rfl, rfl⟩)]
    · exact .inr (.inr rfl)
  case low => exact (mem_snoc hy).elim old fun e => .inr (e ▸ ⟨rfl, rfl⟩)
  case output w =>
    have hy := mem_vec hy
    by_cases hw : w.val < c.plan.nodes.val.length
    · rcases List.mem_or_eq_of_mem_set hy with h | rfl
      · exact old h
      · exact .inl ⟨_, List.getElem_mem hw, by simp [Batch.Build.wire, node, hw]⟩
    · rw [List.set_eq_of_length_le (not_lt.1 hw)] at hy; exact old hy
  case paired k =>
    simp only [Call.next, Batch.Build.paired] at hy
    split at hy
    · rcases mem_snoc hy with h | rfl
      exacts [old h, .inr (by simp [Born, Batch.coefficients, Batch.operands])]
    · rcases mem_snoc hy with h | rfl
      · rcases mem_snoc h with h | rfl
        exacts [old h, .inr (by simp [Born, Batch.coefficients, Batch.operands])]
      · exact .inr (by simp [Born, Batch.coefficients, Batch.operands])
  case input | keep =>
    rcases mem_snoc hy with h | rfl
    · rcases mem_snoc h with h | rfl
      exacts [old h, .inr (by simp [Born, Batch.coefficients, Batch.operands])]
    · exact .inr (by simp [Born, Batch.coefficients, Batch.operands])
  case source | given | ofSet | xor | not | and | flip | concat | loose | sumOf | zeros =>
    rcases mem_snoc hy with h | rfl
    exacts [old h, .inr (by simp [Born, Batch.coefficients, Batch.operands])]
  all_goals exact old hy

end Refine.NunatakCores.Proof
