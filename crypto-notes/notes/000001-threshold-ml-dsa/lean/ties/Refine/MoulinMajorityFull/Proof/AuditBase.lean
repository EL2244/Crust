import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.Round
import Rust.MoulinMajorityFull.Types.Audit
/-! # What the values of audit.rs stand for -/
open Common Moulin MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)

section
variable {α β : Type} {R : α → β → Prop} {l : List α} {n : ℕ} {f g : ℕ → β}
/-- The list l has n entries, and entry i is related to f i by R. -/
def Tab (R : α → β → Prop) (l : List α) (n : ℕ) (f : ℕ → β) : Prop := l.length = n ∧ ∀ i (h : i < l.length), R l[i] (f i)
theorem Tab.len (h : Tab R l n f) : l.length = n := h.1
theorem Tab.get (h : Tab R l n f) (i : ℕ) (hi : i < l.length) : R l[i] (f i) := h.2 i hi
theorem Tab.nil (f : ℕ → β) : Tab R [] 0 f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Tab.congr (h : Tab R l n f) (e : ∀ i < n, f i = g i) : Tab R l n g :=
  ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem Tab.push (h : Tab R l n f) {x : α} (hx : R x (f n)) : Tab R (l ++ [x]) (n + 1) f := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · obtain rfl : i = l.length := by simp at hi; omega
    simpa using hx
theorem Tab.append {l' : List α} {m : ℕ} (h : Tab R l n f) (h' : Tab R l' m fun i => f (n + i)) :
    Tab R (l ++ l') (n + m) f := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp [h'.1], fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · rw [List.getElem_append_right (by omega)]
    have := h'.2 (i - l.length) (by simp at hi; omega)
    simpa only [show l.length + (i - l.length) = i by omega] using this
theorem Tab.set (h : Tab R l n f) {i : ℕ} {x : α} (hx : R x (g i)) (e : ∀ j < n, j ≠ i → f j = g j) :
    Tab R (l.set i x) n g := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [List.getElem_set]
  have hj' : j < l.length := by simpa using hj
  split_ifs with c
  · exact c ▸ hx
  · exact e j (h.1 ▸ hj') (Ne.symm c) ▸ h.2 j hj'
theorem Tab.replicate {x : α} (hx : ∀ i < n, R x (f i)) : Tab R (List.replicate n x) n f :=
  ⟨by simp, fun i hi => by simpa using hx i (by simpa using hi)⟩
theorem Tab.take (h : Tab R l n f) {m : ℕ} (hm : m ≤ n) : Tab R (l.take m) m f :=
  ⟨by simp [h.1, hm], fun i hi => by rw [List.getElem_take]; exact h.2 i _⟩
theorem Tab.drop (h : Tab R l n f) (m : ℕ) : Tab R (l.drop m) (n - m) fun i => f (m + i) :=
  ⟨by simp [h.1], fun i hi => by rw [List.getElem_drop]; exact h.2 _ _⟩
theorem Tab.slice (h : Tab R l n f) {a b : ℕ} (hb : b ≤ n) : Tab R (l.slice a b) (b - a) fun i => f (a + i) :=
  (h.drop a).take (by omega)

theorem deref_val (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem Tab.deref {v : alloc.vec.Vec α} (h : Tab R v.val n f) : Tab R (alloc.vec.Vec.deref v).val n f := by rwa [deref_val]
theorem hcast_small (i : Usize) (h : i.val < 2 ^ 63) : (UScalar.hcast .I64 i).val = i.val := by
  rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem tab_slice (s : Slice α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) : s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem tab_vec (s : alloc.vec.Vec α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) s i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
end

/-- The word x is a reduced value that holds v. -/
def Is {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (x : F) (v : ZMod m) : Prop := L.good x ∧ L.val x = v
/-- A reduced value mod P that holds the given value. -/
abbrev IsP : field.Fp → Fp → Prop := Is fpLaws
/-- A reduced value mod q that holds the given value. -/
abbrev IsQ : field.Fq → Fq → Prop := Is fqLaws
def IsZ (x : I64) (v : ℤ) : Prop := x.val = v
def liftAt (r : Row) (g : ℕ) : ℕ := if g < 1280 then r.lift1 else r.lift2
def ClassIs (c : params.Params) (k : Proof.Class) : Prop :=
  c.id.val = Draw.classNo k ∧ ∀ g : Usize, c.lift g ⦃ r => r.val = liftAt k.row g.val ⦄
def SpreadLaw : Prop := ∀ (x : field.Fp) (d : I128), FpOk x → |d.val| < 2 ^ 62 →
  lift.round_to_q x d ⦃ y => IsQ y ((d.val + (-(q * fpOf x) - d.val : Fp).valMinAbs : ℤ) : Fq) ⦄
def roundedAt (r : Row) (x : ℕ → Fp) (d : ℕ → ℤ) (g : ℕ) : Fq := ((d g + (-(q * (x g * liftAt r g)) - d g : Fp).valMinAbs : ℤ) : Fq)
def dithersOf (X : Tables) (r : Row) (rid nu seed : Bytes) (seat c : ℕ) : Pair :=
  ditherOf r fun j => X.gOf "dither" [seed, rid, nu, MoulinMajority.le 2 seat, MoulinMajority.le 2 c, MoulinMajority.le 2 j]
def seedAt (seeds : Bytes) (k : ℕ) : Bytes := (seeds.drop (64 * k)).take 64
def placeOf (A : Finset ℕ) (n : ℕ) : ℕ := 2816 * (A.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816
def onRow {R : Type} [AddCommMonoid R] (K : ℕ) (rows : ℕ → ℕ → Bool) (g : ℕ) (x : ℕ → R) : R := ∑ n ∈ range (2816 * K) with rows g n, x n
structure DrawnOf (d : audit.Drawn) (T K : ℕ) (A : Finset ℕ) (rows : ℕ → ℕ → Bool) : Prop where
  attempts : T ≤ 32
  most : K ≤ 32
  card : #A = K
  within : A ⊆ range (T + K)
  audited : nats d.audited.val = A.sort (· ≤ ·)
  live : nats d.live.val = (List.range (T + K)).filter (· ∉ A)
  length : d.rows.val.length = 14080 * K
  rows : ∀ g < 40, ∀ n < 2816 * K, rows g n = (d.rows.val[(2816 * K * g + n) / 8]!).val.testBit (n % 8)
structure DrawnIs {G : Setup} (d : audit.Drawn) (t : MoulinMajority.Task G) (A : Finset ℕ) (rows : ℕ → ℕ → Bool) : Prop
    extends DrawnOf d t.attempts t.audits A rows where
  signers : d.signers = decide (t.slots ≠ 0)
def Thins (on : audit.Rounding) (f : ℕ) : Prop := on.f.val = f ∧ 1 ≤ f ∧ f ≤ 63
structure RoundingIs {G : Setup} (on : audit.Rounding) (t : MoulinMajority.Task G) (rid nu : Bytes) : Prop where
  «class» : ClassIs on.params (G.params t.committee)
  f : on.f.val = t.f
  sid : bytes on.rid.val = rid
  nu : bytes on.first_salt.val = nu
structure Rounders (c : quorum.Quorum) (R : ℕ) (no : ℕ → ℕ) : Prop where
  most : R ≤ 128
  places : c.places .Rounders ⦃ r => r.start.val = 0 ∧ r.end.val = R ⦄
  number : ∀ i : Usize, i.val < R → c.number i ⦃ x => x.val = no i.val ⦄

theorem ClassReads.number {c k} (h : ClassReads c k) : c.id.val = Draw.classNo k := by rw [h.1]; cases k <;> rfl
theorem ClassReads.is {c k} (h : ClassReads c k) : ClassIs c k := ⟨ClassReads.number h, lift_reads h⟩
theorem RoundingIs.thins {G : Setup} {on} {t : MoulinMajority.Task G} {rid nu} (h : RoundingIs on t rid nu) (hG : G.Ok) (ht : t.Ok) : Thins on t.f :=
  ⟨h.f, Draw.f_range hG ht⟩
theorem spreadLaw : SpreadLaw := spread_spec
theorem rounded_flat {G : Setup} (t : MoulinMajority.Task G) (x : ℕ → Fp) (d : Pair) {g : ℕ} (hg : g < 2816) :
    ((flat (rounded t x d) g : ℤ) : Fq) = roundedAt t.row x (flat d) g := by
  unfold flat roundedAt liftAt rounded
  by_cases h1 : g < 1280
  · simp only [h1, if_true, nth, dif_pos, residue, both, Prod.fst_add, Pi.add_apply]
    congr 3; ring
  · have h2 : g - 1280 < 6 * 256 := by omega
    simp only [h1, if_false, nth, h2, dif_pos, residue, both, Prod.snd_add, Pi.add_apply]
    rw [show 1280 + (g - 1280) = g by omega]
    congr 3; ring
end Refine.MoulinMajorityFull.Audit
