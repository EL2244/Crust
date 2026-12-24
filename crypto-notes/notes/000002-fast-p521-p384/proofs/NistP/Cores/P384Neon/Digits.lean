import NistP.Cores.P384Neon.Sides
import NistP.Cores.A64P384.Recode
import NistP.Models.P384Ifma128.Digits
/-! # P-384 in NEON lanes: the recoding of the scalar -/
set_option exponentiation.threshold 800
namespace NistP.Cores.P384Neon
open Isa NistP.Word Isa.Word NistP.Arith NistP.Shell NistP.Cores.P384Adx NistP.Cores.A64P384

/-- The digits of `[k]P`, the mask of an even `k`, and the bit that says that `n - 102` was replaced. -/
def windowsFn : Fn := { A64P384.recodeFn with outs := A64P384.recodeFn.outs.take 6 ++ [.n 7, .n 38] }

def digitsOut : Side := { words := [(6, ⟨-1, 0⟩), (7, ⟨0, 1⟩)], sums := [canon 0], elems := [limbs 64 0 6, [(6, -1)], [(7, 1)]] }
def flags : Side := { words := [(0, ⟨-1, 0⟩), (1, ⟨0, 1⟩)], sums := [], elems := [[(0, -1)], [(1, 1)]] }

def Digits (a b : List (ZMod params384.p)) : Prop :=
  let k := (a.getD 0 0).val
  (0 < k ∧ k < params384.n) ∧ (b.getD 0 0).val = (Models.P384Ifma128.recode k).1 >>> 1 + 2 ^ 383 ∧
    ∃ e s : Bool, b.getD 1 0 = (if e then 1 else 0) ∧ b.getD 2 0 = (if s then 1 else 0) ∧ (e ^^ s) = (Models.P384Ifma128.recode k).2

theorem scalar_in {x : List W} (hx : (baseIn params384.n fmt384).InRange x) :
    (0 < wv (sub x 0 6) ∧ wv (sub x 0 6) < params384.n) ∧ (((baseIn params384.n fmt384).res params384.p x).getD 0 0).val = wv (sub x 0 6) := by
  have ek : (limbs 64 0 6).val [] x = (wv (sub x 0 6) : Nat) := limbs_val x (by decide) fun _ _ => rfl
  have hk := hx.2.1 _ (List.mem_singleton_self _)
  change 1 ≤ (limbs 64 0 6).val [] x ∧ (limbs 64 0 6).val [] x ≤ (params384.n : Int) - 1 at hk
  rw [ek] at hk
  have h2 : wv (sub x 0 6) < params384.n := by omega
  refine ⟨⟨by omega, h2⟩, ?_⟩
  change (((limbs 64 0 6).val [] x : Int) : ZMod params384.p).val = _
  rw [ek, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) (h2.trans (by decide +kernel))]

theorem windows_meets (F : Calls) : Meets params384.p (baseIn params384.n fmt384) digitsOut (windowsFn.eval F) Digits := by
  intro x hx
  obtain ⟨hk, ea⟩ := scalar_in hx
  obtain ⟨e1, e6⟩ := A64P384.recode_words F x hk.2
  have er : Models.Portable.recode params384.n (wv (sub x 0 6)) = Models.P384Ifma128.recode (wv (sub x 0 6)) :=
    (ite_eq_left (by decide +kernel)).trans (by rw [show badScalar params384.n 6 = params384.n - 102 by decide +kernel]; rfl)
  have le : (Models.P384Ifma128.recode (wv (sub x 0 6))).1 ≤ params384.n + 102 := by
    have := makeOdd_le hk.2
    have : 102 < params384.n := by decide +kernel
    unfold Models.P384Ifma128.recode avoid
    split
    · simp only; omega
    · assumption
  rw [er] at e1 e6
  unfold Digits
  dsimp only
  rw [ea]
  generalize Models.P384Ifma128.recode (wv (sub x 0 6)) = K at e1 e6 le
  have hs := A64P384.recodeFn.nodes_sat F x (by decide +kernel)
  have en : windowsFn.nodes F.fn x = A64P384.recodeFn.nodes F.fn x := by unfold Fn.nodes windowsFn; simp only
  unfold Fn.eval at e1 e6 ⊢
  rw [en]
  generalize A64P384.recodeFn.nodes F.fn x = σ at hs e1 e6
  replace e1 : wv ([45, 46, 47, 48, 49, 50].map σ) = _ := e1
  replace e6 : σ 44 = _ := e6
  rw [show windowsFn.outs.map (·.eval σ) = [45, 46, 47, 48, 49, 50, 7, 38].map σ from rfl]
  simp only [A64P384.recodeFn, oddBody, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, atom_c, atom_n, Nat.reduceAdd] at hs
  obtain ⟨s, m, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, z, -, -, -, m', c, m'', -⟩ := hs
  rw [s, even_mask] at m
  generalize decide ((σ 0).toNat % 2 ≠ 1) = e at m
  obtain ⟨t, ht⟩ : ∃ t : Bool, σ 38 = if t then 1 else 0 := ⟨decide (σ 37 = 0), by rw [z]; by_cases h : σ 37 = 0 <;> simp [Op.eval, W.ofBool, h]⟩
  have sg : (e ^^ t) = K.2 := by
    rw [c, m', m, ht, e6] at m''
    revert m''; cases e <;> cases t <;> cases K.2 <;> decide
  have eK : (limbs 64 0 6).val digitsOut.words ([45, 46, 47, 48, 49, 50, 7, 38].map σ) = (K.1 >>> 1 + 2 ^ 383 : Nat) := by
    rw [limbs_val _ (by decide) (by decide), Nat.shiftRight_eq_div_pow]; exact congrArg _ e1
  have hl : K.1 >>> 1 + 2 ^ 383 < params384.p := by
    have : (params384.n + 102) / 2 + 2 ^ 383 < params384.p := by decide +kernel
    rw [Nat.shiftRight_eq_div_pow]; omega
  have i6 : digitsOut.words.int ([45, 46, 47, 48, 49, 50, 7, 38].map σ) 6 = if e then -1 else 0 := by
    rw [Ranges.int_lt _ _ (by decide)]; change dec (-1) (σ 7) = _; rw [m]; cases e <;> rfl
  have i7 : digitsOut.words.int ([45, 46, 47, 48, 49, 50, 7, 38].map σ) 7 = if t then 1 else 0 := by
    rw [Ranges.int_lt _ _ (by decide)]; change dec 0 (σ 38) = _; rw [ht]; cases t <;> rfl
  generalize [45, 46, 47, 48, 49, 50, 7, 38].map σ = y at eK i6 i7
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, hk, ?_, e, t, ?_, ?_, sg⟩
  · simp only [digitsOut, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · change digitsOut.words.int y 6 ≤ 0; rw [i6]; split <;> omega
    · change digitsOut.words.int y 7 ≤ 1; rw [i7]; split <;> omega
  · obtain rfl := List.mem_singleton.1 ha
    rw [canon, eK]; change (0 : Int) ≤ _ ∧ _ ≤ (params384.p : Int) - 1; omega
  · change (((limbs 64 0 6).val digitsOut.words y : Int) : ZMod params384.p).val = _
    rw [eK, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) hl]
  · change ((-1 * digitsOut.words.int y 6 + 0 : Int) : ZMod params384.p) = _
    rw [i6]; cases e <;> simp
  · change ((1 * digitsOut.words.int y 7 + 0 : Int) : ZMod params384.p) = _
    rw [i7]; cases t <;> simp

end NistP.Cores.P384Neon
