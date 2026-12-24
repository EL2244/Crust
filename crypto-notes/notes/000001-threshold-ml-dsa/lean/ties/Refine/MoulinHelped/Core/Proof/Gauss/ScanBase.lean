import Refine.MoulinHelped.Core.Statement.Readings.Streams
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open MoulinHelped
namespace Refine.Helped.Scan
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss

abbrev Span := core.ops.range.Range Usize
abbrev nextOf (it : Span) := core.iter.range.IteratorRange.next core.iter.range.StepUsize it
theorem span_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, le_rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s h2 ‹_› e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨e2, by dsimp only; omega, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

def bit (l : List U64) (i k : ℕ) : Bool := (l[i]!).val.testBit k
def rowBit {n : Usize} (rows : Array (Array U64 4#usize) n) (i j d : ℕ) : Bool := bit (rows.val[i]!).val j d
def drawIn (bits : List U64) (j d : ℕ) : ℕ := (bits[8 * d + j]!).val + 2 ^ 64 * (bits[8 * d + 4 + j]!).val
def dig (x place : ℕ) : ℕ := x / 16 ^ place % 16
def placeAt (p : ℕ) : ℕ := 64 * (p % 2) + 8 * (p / 2 % 8) + 4 * (p / 16)
def Ends (below : Array U64 2176#usize) : Prop :=
  ∀ n < 128, ∀ d < 64, bit below.val n d = false ∧ bit below.val (2048 + n) d = true
def Sorted (below : Array U64 2176#usize) (x : ℕ → ℕ → ℕ) : Prop :=
  ∀ v ≤ 16, ∀ p < 32, ∀ j < 4, ∀ d < 64, bit below.val (128 * v + placeAt p + j) d = decide (dig (x j d) p < v)
def TableIs (t : scan.Table) : Prop := t.val.length = 20 ∧ ∀ e < 20, let g := (t.val[e]!).val
  g.length ≤ 32 ∧ 2 * Run.gaTab (8 * e + 1) < 16 ^ g.length ∧ ∀ p < g.length, ∀ i < 8,
    ((g[p]!).val[i / 4]!).val / 2 ^ (16 * (i % 4)) % 2 ^ 16 = 128 * dig (2 * Run.gaTab (8 * e + i + 1)) p + placeAt p
def biased (x : ℕ) : ℕ := if x % 2 = 1 then 256 - size x else 256 + size x
/-- The same for any table tab of E groups of eight entries. -/
def sizeOn (tab : ℕ → ℕ) (x : ℕ) : ℕ := ((Finset.Icc 1 155).filter fun k => x / 2 < tab k).card
def TableOn (tab : ℕ → ℕ) (E : ℕ) (t : scan.Table) : Prop := t.val.length = E ∧ ∀ e < E, let g := (t.val[e]!).val
  g.length ≤ 32 ∧ 2 * tab (8 * e + 1) < 16 ^ g.length ∧ ∀ p < g.length, ∀ i < 8,
    ((g[p]!).val[i / 4]!).val / 2 ^ (16 * (i % 4)) % 2 ^ 16 = 128 * dig (2 * tab (8 * e + i + 1)) p + placeAt p
def biasedOn (tab : ℕ → ℕ) (x : ℕ) : ℕ := if x % 2 = 1 then 256 - sizeOn tab x else 256 + sizeOn tab x
/-- The entries fall, and are 0 past the groups and past place 155. -/
structure Falls (tab : ℕ → ℕ) (E : ℕ) : Prop where
  groups : E ≤ 20
  past : ∀ k, min 155 (8 * E) < k → tab k = 0
  falls : ∀ {a b}, 1 ≤ a → a ≤ b → tab b ≤ tab a
theorem sizeOn_le (tab : ℕ → ℕ) (x : ℕ) : sizeOn tab x ≤ 155 := (Finset.card_filter_le _ _).trans (by simp)

@[step] theorem places_spec : scan.PLACES ⦃ r => r.val = 128 ⦄ := by unfold scan.PLACES; step as ⟨r, e⟩; simpa using e
@[step] theorem below_spec : scan.BELOW ⦃ r => r.val = 2176 ⦄ := by
  unfold scan.BELOW; step as ⟨i, hi⟩; step as ⟨r, e⟩; rw [e, hi]
@[step] theorem place_at_spec (p : Usize) (h : p.val < 32) : scan.place_at p ⦃ r => r.val = placeAt p.val ⦄ := by
  unfold scan.place_at placeAt; step*
theorem size_le (x : ℕ) : size x ≤ 155 := (Finset.card_filter_le _ _).trans (by simp)
end Refine.Helped.Scan
