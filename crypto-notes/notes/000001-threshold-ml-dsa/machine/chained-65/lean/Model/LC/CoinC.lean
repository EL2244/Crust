import Model.LC.CoinB
/-! Where the products stand, and facts on the tables. -/
namespace MM.Index
open Lean.Grind MM CF
open Sig.Circ (numN drop numN_succ numN_lt numN_split numN_congr testBit_numN)
open Lighter (row65p above)
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Type} [Field F]

def At (n t : Nat) (l : List Prd) : Prop := wide n ≤ t ∧ t + l.length ≤ per n ∧ ((single n).drop (t - wide n)).take l.length = l
instance (n t : Nat) (l : List Prd) : Decidable (At n t l) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem at5 : At 5 0 (pairP 42 4) ∧ (∀ k, k < 7 → At 5 (4 + 3 * k) (pairP (6 * k) 3)) ∧ ∀ s, s < 2 → At 5 (25 + 67 * s) (pairP (oA s + 46) 2) ∧
    (∀ k, k < 16 → At 5 (27 + 67 * s + 3 * k) [(mE s k 2, mE s k 1), (mE s k 4, mE s k 1), (mE s k 4, mE s k 2)]) ∧
    At 5 (75 + 67 * s) (pairP (oR s) 17) := by decide +kernel
theorem at6 : At 6 0 (nibP 42 0 0) ∧ At 6 9 (nibP 42 0 2) ∧ (∀ k, k < 7 → At 6 (18 + 9 * k) (nibP (6 * k) (4 + 3 * k) 0)) ∧ ∀ s, s < 2 →
    At 6 (81 + 53 * s) (nibP (oA s + 46) (25 + 67 * s) 0) ∧ (∀ k, k < 16 → At 6 (90 + 53 * s + k) [(mE s k 3, mE s k 4)]) ∧
    At 6 (106 + 53 * s) (r6 s).1 ∧ At 6 (122 + 53 * s) (joinP (one27 s) (rPair s 14) 2 3) ∧
    At 6 (125 + 53 * s) (nibP (oR s) (75 + 67 * s) 15) := by decide +kernel
theorem at7 : At 7 64 (joinP (nib 42 0 0 0) (nib 42 0 2 9) 16 15) ∧ (∀ k, k < 7 →
    At 7 (289 + 45 * k) (joinP (nib (6 * k) (4 + 3 * k) 0 (18 + 9 * k)) (pair (6 * k) (4 + 3 * k) 2) 16 3)) ∧ ∀ s, s < 2 →
    At 7 (604 + 113 * s) (r7 s).1 ∧ At 7 (612 + 113 * s) (joinP (mLow s) (mHigh s) 8 15) := by decide +kernel
theorem at8 : ∀ s, s < 2 → (At 8 (28 + 19 * s) (a8 s).1 ∧ At 8 (43 + 19 * s) (r8 s).1) ∧
    (At 9 (15 * s) (u9 s).1 ∧ At 9 (6 + 15 * s) (a9 s).1 ∧ At 9 (13 + 15 * s) (r9 s).1) ∧
    (At 10 (7 * s) (u10 s).1 ∧ At 10 (3 + 7 * s) (a10 s).1 ∧ At 10 (6 + 7 * s) (r10 s).1) := by decide +kernel
def Eql (a b : List Prd) : Prop := a = b
instance (a b : List Prd) : Decidable (Eql a b) := inferInstanceAs (Decidable (a = b))
theorem shapes0 : ∀ s, s < 2 → Eql (r10 s).2 [seg (r10 s).2 0] ∧ Eql (u10 s).2 [seg (u10 s).2 0, seg (u10 s).2 1] ∧
    Eql (a10 s).2 [seg (a10 s).2 0, seg (a10 s).2 1] ∧
    Eql (segs 8 (14 * s) 7) ((List.range 7).reverse.map fun d => (ref 8 (14 * s + 2 * (6 - d)), ref 8 (14 * s + 2 * (6 - d) + 1))) ∧
    Eql (segs 7 (32 * s) 16) ((List.range 16).reverse.map fun d => (ref 7 (32 * s + 2 * (15 - d)), ref 7 (32 * s + 2 * (15 - d) + 1))) := by
  decide +kernel
theorem shapes : ∀ s, s < 2 → (r10 s).2 = [seg (r10 s).2 0] ∧ (u10 s).2 = [seg (u10 s).2 0, seg (u10 s).2 1] ∧
    (a10 s).2 = [seg (a10 s).2 0, seg (a10 s).2 1] ∧
    segs 8 (14 * s) 7 = (List.range 7).reverse.map (fun d => (ref 8 (14 * s + 2 * (6 - d)), ref 8 (14 * s + 2 * (6 - d) + 1))) ∧
    segs 7 (32 * s) 16 = (List.range 16).reverse.map fun d => (ref 7 (32 * s + 2 * (15 - d)), ref 7 (32 * s + 2 * (15 - d) + 1)) :=
  shapes0
theorem tabF : ∀ b, b < 256 → (row65p.F.filter fun x => x / 2 ^ 42 = b).length ≤ 1 ∧ cut row65p.F 42 b < 64 ^ 7 ∧
    (b < 162 → base row65p.F 42 b ≠ 0) ∧ (¬ b < 162 → base row65p.F 42 b = 0 ∧ cut row65p.F 42 b = 0) := by decide +kernel
theorem tabA : row65p.A.length = 15 ∧ ∀ b, b < 16 → (row65p.A.filter fun x => x / 2 ^ 46 = b).length ≤ 1 ∧ cut row65p.A 46 b < 8 ^ 16 := by
  decide +kernel

variable {β : Nat → Bool} {ev : Ref → F} (e : Env β ev)
include e
theorem Env.holds {n t : Nat} {l : List Prd} (h5 : 5 ≤ n) (h10 : n ≤ 10) (h : At n t l) : Holds ev n t l := fun k p hp => by
  obtain ⟨a, b, c⟩ := h
  have hk : k < l.length := (List.getElem?_eq_some_iff.1 hp).1
  rw [← c, List.getElem?_take_of_lt hk, List.getElem?_drop] at hp
  have w : ¬ (n = 7 ∧ t + k < 64) ∧ ¬ (n = 8 ∧ t + k < 28) := by unfold wide at a; (repeat' split at a) <;> omega
  rw [e.prod n _ h5 h10 (by omega), prog, if_neg w.1, if_neg w.2, List.getD_eq_getElem?_getD, show t + k - wide n = t - wide n + k by omega, hp]
  simp only [evalP, lsum_cons, lsum_nil, Option.getD_some]; grind
theorem Env.bit' {i : Nat} (hi : i < 356) : evalC ev (Index.bit i) = if β i then 1 else 0 := (evalC_ref ev 4 i).trans (e.bit i hi)
theorem Env.pair {o j n d : Nat} (h : At 5 j (pairP o n)) (hd : d < n) (ho : o + 2 * n ≤ 356) : Mono ev 2 (pair o j d) (drop (o + 2 * d) β) :=
  mono_two (e.bit' (by omega)) (e.bit' (by omega)) ((evalC_ref ev 5 _).trans (e.holds (by omega) (by omega) h d
    (Index.bit (o + 2 * d + 1), Index.bit (o + 2 * d)) (by rw [pairP, List.getElem?_map, List.getElem?_range hd]; rfl)))
theorem Env.nib {o j n d t : Nat} (h : At 5 j (pairP o n)) (hd : d + 1 < n) (ho : o + 2 * n ≤ 356) (h6 : At 6 t (nibP o j d)) :
    Mono ev 4 (nib o j d t) (drop (o + 2 * d) β) :=
  (e.pair h (by omega) ho).join (e.pair h hd ho) (fun k => congrArg β (by omega)) rfl rfl (e.holds (by omega) (by omega) h6)
theorem Env.mU : Mono ev 8 mU (drop 42 β) :=
  (e.nib at5.1 (by omega) (by omega) at6.1).join (e.nib at5.1 (by omega) (by omega) at6.2.1) (fun k => congrArg β (by omega)) rfl rfl
    (e.holds (by omega) (by omega) at7.1)
theorem Env.mD {k : Nat} (hk : k < 7) : Mono ev 6 (mD k) (drop (6 * k) β) :=
  (e.nib (at5.2.1 k hk) (by omega) (by omega) (at6.2.2.1 k hk)).join (e.pair (at5.2.1 k hk) (by omega) (by omega))
    (fun k => congrArg β (by omega)) rfl rfl (e.holds (by omega) (by omega) (at7.2.1 k hk))
variable {s : Nat} (hs : s < 2)
include hs
theorem Env.mA : Mono ev 4 (mA s) (drop (oA s + 46) β) :=
  e.nib (at5.2.2 s hs).1 (by omega) (by unfold oA; omega) (at6.2.2.2 s hs).1
theorem Env.rPair {d : Nat} (hd : d < 17) : Mono ev 2 (rPair s d) (drop (oR s + 2 * d) β) :=
  e.pair (at5.2.2 s hs).2.2 hd (by unfold oR oA; omega)
theorem Env.mR : Mono ev 7 (mR s) (drop (oR s + 27) β) := by
  have a := at6.2.2.2 s hs
  have one : Mono ev 1 (one27 s) (drop (oR s + 27) β) := fun X hX => by
    have b := e.bit' (i := oR s + 27) (by unfold oR oA; omega)
    have : X = 0 ∨ X = 1 := by omega
    rcases this with rfl | rfl <;> simp +decide [one27, all_succ, all_zero, evalC_cst, Ring.intCast_one, b, drop]
  exact (one.join (e.rPair hs (d := 14) (by omega)) (fun k => congrArg β (by omega)) rfl rfl (e.holds (by omega) (by omega) a.2.2.2.1)).join
    (e.nib (at5.2.2 s hs).2.2 (by omega) (by unfold oR oA; omega) a.2.2.2.2) (fun k => congrArg β (by omega)) rfl rfl
    (e.holds (by omega) (by omega) (at7.2.2 s hs).2)
omit e hs in
/-- The low 46 bits of the word for A. -/
def lowA (β : Nat → Bool) (s t : Nat) : Bool := if t < 46 then β (oA s + t) else false
theorem Env.mE {k : Nat} (hk : k < 16) : Mono ev 3 (mE s k) (drop (3 * k) (lowA β s)) := fun X hX => by
  have ab : ∀ t, evalC ev (aBit s t) = if lowA β s t then 1 else 0 := fun t => by
    unfold aBit lowA
    split
    · exact e.bit' (by unfold oA; omega)
    · exact (evalC_cst ev 0).trans Ring.intCast_zero
  have H := e.holds (by omega) (by omega) ((at5.2.2 s hs).2.1 k hk)
  have h3 := H 0 _ rfl; have h5 := H 1 _ rfl; have h6 := H 2 _ rfl
  have h7 := e.holds (by omega) (by omega) ((at6.2.2.2 s hs).2.1 k hk) 0 _ rfl
  simp +decide only [Index.mE, if_true, if_false, ab, evalC_ref, Nat.add_zero] at h3 h5 h6 h7
  rw [show 27 + 67 * s + 3 * k + 1 = 28 + 67 * s + 3 * k by omega] at h5
  rw [show 27 + 67 * s + 3 * k + 2 = 29 + 67 * s + 3 * k by omega] at h6
  rw [h3] at h7
  have : X = 0 ∨ X = 1 ∨ X = 2 ∨ X = 3 ∨ X = 4 ∨ X = 5 ∨ X = 6 ∨ X = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide only [Index.mE, if_true, if_false, ab, evalC_ref, evalC_cst, Ring.intCast_one, h3, h5, h6, h7, all_succ, all_zero, drop,
      Nat.add_zero] <;>
    cases lowA β s (3 * k) <;> cases lowA β s (3 * k + 1) <;> cases lowA β s (3 * k + 2) <;> simp <;> grind
end MM.Index
