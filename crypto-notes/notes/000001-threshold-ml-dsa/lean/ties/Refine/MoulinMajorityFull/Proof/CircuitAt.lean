import Refine.MoulinMajorityFull.Proof.CircuitCoinM
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
open Moulin Moulin.Proof.Nonce MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c c' c'' : program.Program} {m m' m'' : Prog} {n k : ℕ}

instance : Inhabited program.Wires := ⟨⟨0#u32, 0#u32, 0#u32, 0#u32⟩⟩
structure Went (pts : Bool → ℕ → Fp) (c : program.Program) (m : Prog) (c' : program.Program) (m' : Prog) (n : ℕ) : Prop where
  (is : Is c' m') (ext : Ext c c') (grows : m.Grows m' n) (fine : m'.Fine pts)
structure Added (pts : Bool → ℕ → Fp) (c : program.Program) (m : Prog) (c' : program.Program) (m' : Prog) (n : ℕ) : Prop where
  (is : Is c' m') (ext : Ext c c') (adds : Adds pts m m' n)
theorem Added.went (h : Added pts c m c' m' n) : Went pts c m c' m' n := ⟨h.is, h.ext, h.adds.grows, h.adds.fine⟩
theorem Added.refl (h : Is c m) (f : m.Fine pts) (n : ℕ) : Added pts c m c m n := ⟨h, .refl c, f.adds n⟩
theorem Added.trans (h : Added pts c m c' m' n) (h' : Added pts c' m' c'' m'' k) : Added pts c m c'' m'' (n + k) :=
  ⟨h'.is, h.ext.trans h'.ext, h.adds.trans h'.adds⟩
theorem Added.mono (h : Added pts c m c' m' n) (e : n ≤ k) : Added pts c m c' m' k := ⟨h.is, h.ext, h.adds.mono e⟩
theorem Went.trans (h : Went pts c m c' m' n) (h' : Went pts c' m' c'' m'' k) : Went pts c m c'' m'' (n + k) :=
  ⟨h'.is, h.ext.trans h'.ext, h.grows.trans h'.grows, h'.fine⟩
theorem Went.mono (h : Went pts c m c' m' n) (e : n ≤ k) : Went pts c m c' m' k := ⟨h.is, h.ext, h.grows.mono e, h.fine⟩
theorem isW_plain (c : program.Program) {w : program.Wires} {v : Wv} (e : wv w = v) (l : v.listed = 0) : IsW c w v :=
  ⟨e.symm, fun h => absurd (e ▸ l) (by simp [wv, h])⟩
theorem isW_run (c : program.Program) {w : program.Wires} {a n : ℕ} (e : wv w = Wv.run a n) : IsW c w (Wv.run a n) := isW_plain c e rfl
theorem lt_missing (h : Is c m) {w : ℕ} (hw : w < m.wires) : w < 2 ^ 32 - 1 := hw.trans h.room.1.1
theorem fresh (f : m.Fine pts) (t : m.PreTake false n) : ∀ k < n, m.first false + m.taken false + k ∉ m.used := fun k hk => by
  rw [add_assoc]; exact f.unused false _ (by omega) (by unfold PreTake at t; omega)
theorem none_ready (m : Prog) : m.Made ⟨0, 0, 1, 0⟩ ∧ ¬ m.Waits ⟨0, 0, 1, 0⟩ := ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
theorem number_spec (x : U64) (a : Fp) (h : Fp1 x a) : program.By.number x ⦃ r => IsBy r (.num a) ⦄ := by
  unfold program.By.number program.NONE
  exact (spec_ok _).2 ⟨by simp [core.num.U32.MAX, U32.rMax], h.1, h.2⟩
theorem kept_spec (x : U64) (a : Fp) (k : U32) (h : Fp1 x a) (hk : k.val + 1 < 2 ^ 31) :
    program.By.kept x k ⦃ r => IsBy r (.kept a k.val) ⦄ := by
  unfold program.By.kept program.KEPT
  step*
  refine ⟨?_, hk, h.1, h.2⟩
  have := Nat.two_pow_add_eq_or_of_lt (show k.val < 2 ^ 31 by omega) 1
  simp_all [Nat.shiftLeft_eq, U32.size, U32.numBits]

structure Holds (m : Prog) (w : program.Wires) (n : ℕ) (f : Ys → ℕ → Fp) : Prop where
  (plain : (wv w).listed = 0) (has : m.Has (wv w) n f) (ready : ¬ m.Waits (wv w))
theorem Holds.grows {w f} (h : Holds m w k f) (g : m.Grows m' n) : Holds m' w k f := ⟨h.plain, h.has.grows g, h.has.ready g h.ready⟩
theorem Holds.land {w f} (h : Holds m w k f) (s : List Fp) : Holds (m.land s) w k f := ⟨h.plain, h.has.land s, ready_land s _⟩
theorem Holds.isW {w f} (h : Holds m w k f) (c : program.Program) : IsW c w (wv w) := isW_plain c rfl h.plain

def SignsAt (s : circuit.Signs) (a n : ℕ) : Prop := wv s.a = Wv.run a n ∧ s.inverses.val = a
structure BlockAt (m : Prog) (b : circuit.Block) (e : ℕ → Fp) : Prop where
  sg : Holds m b.sg 11264 fun _ => after (11264 * 21) e
  la : Holds m b.sums.val[0]! 11264 fun _ => blockHalf e M
  lb : Holds m b.sums.val[1]! 11264 fun _ => blockHalf e V
  lc : Holds m b.sums.val[2]! 11264 fun _ => blockCount e
theorem BlockAt.grows {b e} (h : BlockAt m b e) (g : m.Grows m' n) : BlockAt m' b e :=
  ⟨h.sg.grows g, h.la.grows g, h.lb.grows g, h.lc.grows g⟩
theorem BlockAt.land {b e} (h : BlockAt m b e) (s : List Fp) : BlockAt (m.land s) b e := ⟨h.sg.land s, h.la.land s, h.lb.land s, h.lc.land s⟩
structure CoinBits (m : Prog) (x : circuit.Coin) (B : ℕ) (b : ℕ → Fp) : Prop where
  numbers : ∀ i < 12, wv x.numbers.val[i]! = Wv.run (B + 46 * i) 46
  noise : wv x.noise = Wv.run (B + 552) 124
  candidates : ∀ k < 2, wv x.candidates.val[k]! = Wv.run (B + 676 + 44 * k) 44
  has : m.Has (Wv.run B 764) 764 fun _ => b
  ready : ¬ m.Waits (Wv.run B 764)
theorem CoinBits.grows {x B b} (h : CoinBits m x B b) (g : m.Grows m' n) : CoinBits m' x B b :=
  { h with has := h.has.grows g, ready := h.has.ready g h.ready }
theorem CoinBits.land {x B b} (h : CoinBits m x B b) (s : List Fp) : CoinBits (m.land s) x B b :=
  { h with has := h.has.land s, ready := ready_land s _ }
structure CoinPairs (m : Prog) (x : circuit.Coin) (Q : ℕ) (p : Ys → ℕ → Fp) : Prop where
  parts : x.pairs.val.map wv = (List.range 14).map fun i => Wv.run (Q + pairAt i) (numWidth i / 2)
  has : m.Has (Wv.run Q 320) 320 p
theorem CoinPairs.grows {x Q p} (h : CoinPairs m x Q p) (g : m.Grows m' n) : CoinPairs m' x Q p := ⟨h.parts, h.has.grows g⟩
theorem CoinPairs.land {x Q p} (h : CoinPairs m x Q p) (s : List Fp) : CoinPairs (m.land s) x Q p := ⟨h.parts, h.has.land s⟩
def CoinSets (m : Prog) (x : circuit.Coin) (D : List ℕ) (s : ℕ → Ys → ℕ → Fp) : Prop := ∀ k < 2, m.Sets (setWire x.sets.val[k]!) D (s k)
def CoinSetsFree (m : Prog) (x : circuit.Coin) (D : List ℕ) : Prop := ∀ k < 2, m.SetsFree (setWire x.sets.val[k]!) D
def resultOf (K : List (List (Fp × Fp))) (u : ℕ) : Fp := ((K.getD u []).headD 0).1
end Refine.MoulinMajorityFull.Circ
