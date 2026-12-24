import Cost.Proof.LogicParts
import Quantum.Proof.BuiltOwn
import Rime.Counted.Proof.Library.AnsListFold
import Rime.Counted.Proof.Library.Stream.Ops
open Cost Cost.Circuit
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Cost.Val Cost.Flat

inductive X
  | var (l : ℕ) | st (i : ℕ) | lit (v k : ℕ) | low (e : X) (m hi : ℕ) | shr (e : X) (m lo : ℕ) | shl (e : X) (m hi : ℕ)
  | add (a b : X) | sub (a b : X) | mod (a b : X) | shv (a b : X) | eq (a b : X) | is (e : X) (v k : ℕ) (z : Bool)
  | ite (c a b : X) | look (t k : ℕ) (e : X)
structure Cx where (atom read : ℕ → Code)
structure Wd where (aw : ℕ → ℕ × ℕ) (ak : ℕ) (tw tk : ℕ → ℕ)
def down : ℕ → Code | 0 => .id | D + 1 => .comp (down D) .snd
abbrev by' (o : Op) (c : Code) (m : ℕ) : Code := ap o c (.num m)
abbrev live (r c : Code) : Code := by' .shr (ap .add (by' .shl c 1) (by' .low r 1)) 1
def X.code (C : Cx) (D : ℕ) : X → Code
  | var l => .comp .fst (down (D - 1 - l)) | st i => .comp (C.atom i) (down D) | lit v _ => .num v
  | low e m _ => by' .low (e.code C D) m | shr e m _ => by' .shr (e.code C D) m | shl e m _ => by' .shl (e.code C D) m
  | add a b => ap .add (a.code C D) (b.code C D) | sub a b => ap .sub (a.code C D) (b.code C D)
  | mod a b => ap .mod (a.code C D) (b.code C D) | shv a b => ap .shr (a.code C D) (b.code C D)
  | eq a b => ap .eq (a.code C D) (b.code C D) | is e v _ _ => by' .eq (e.code C D) v
  | ite c a b => .ite (c.code C D) (a.code C D) (b.code C D)
  | look t k e => .comp (C.read t) (.pair (down D) (live (.comp (C.atom 0) (down D)) (by' .add (by' .low (e.code C D) k) (2 ^ k))))
def X.val (σ av : ℕ → ℕ) (tv : ℕ → ℕ → ℕ) : X → ℕ
  | var l => σ l | st i => av i | lit v _ => v
  | low e m _ => e.val σ av tv % 2 ^ m | shr e m _ => e.val σ av tv / 2 ^ m | shl e m _ => e.val σ av tv * 2 ^ m
  | add a b => a.val σ av tv + b.val σ av tv | sub a b => a.val σ av tv - b.val σ av tv
  | mod a b => a.val σ av tv % b.val σ av tv | shv a b => a.val σ av tv / 2 ^ b.val σ av tv
  | eq a b => if a.val σ av tv = b.val σ av tv then 1 else 0 | is e v _ _ => if e.val σ av tv = v then 1 else 0
  | ite c a b => if c.val σ av tv = 0 then b.val σ av tv else a.val σ av tv
  | look t k e => tv t (e.val σ av tv % 2 ^ k)
def X.Ok (kw : ℕ → ℕ) (D : ℕ) : X → Prop
  | var l => l < D | st _ => True | lit v k => v < 2 ^ k
  | low e m hi | shl e m hi => e.Ok kw D ∧ m ≤ hi ∧ hi < 2 ^ 20 | shr e m lo => e.Ok kw D ∧ lo ≤ m ∧ m < 2 ^ 20
  | add a b | sub a b | mod a b | shv a b | eq a b => a.Ok kw D ∧ b.Ok kw D
  | is e v k z => e.Ok kw D ∧ v < 2 ^ k ∧ (z → v ≠ 0) | ite c a b => c.Ok kw D ∧ a.Ok kw D ∧ b.Ok kw D
  | look t k e => e.Ok kw D ∧ k = kw t ∧ k < 2 ^ 14
def X.w (K : Wd) (Γ : ℕ → ℕ × ℕ) : X → ℕ
  | var l => (Γ l).1 | st i => (K.aw i).1 | lit _ k => k
  | low e _ hi => min (e.w K Γ) hi | shr e _ lo => e.w K Γ - lo | shl e _ hi => if e.w K Γ = 0 then 0 else e.w K Γ + hi
  | add a b => max (a.w K Γ) (b.w K Γ) + 1 | sub a _ | mod a _ | shv a _ => a.w K Γ | eq .. => 1
  | is e _ _ z => if z ∧ e.w K Γ = 0 then 0 else 1
  | ite c a b => if c.w K Γ = 0 then b.w K Γ else max (a.w K Γ) (b.w K Γ) | look t .. => K.tw t
def X.steps (K : Wd) (Γ : ℕ → ℕ × ℕ) (D : ℕ) : X → ℕ
  | var l => 2 * (D - 1 - l) + 3 | st _ => K.ak + 2 * D + 2 | lit _ k => k + 1
  | low e .. | shr e .. => e.steps K Γ D + e.w K Γ + 44 | shl e _ hi => e.steps K Γ D + e.w K Γ + hi + 44
  | add a b | sub a b | shv a b | eq a b => a.steps K Γ D + b.steps K Γ D + a.w K Γ + b.w K Γ + 4
  | mod a b => a.steps K Γ D + b.steps K Γ D + (a.w K Γ + 1) * (b.w K Γ + 1) + 2
  | is e _ k _ => e.steps K Γ D + e.w K Γ + 2 * k + 5
  | ite c a b => c.steps K Γ D + max (a.steps K Γ D) (b.steps K Γ D) + 1
  | look t k e => e.steps K Γ D + e.w K Γ + K.ak + (K.aw 0).1 + K.tk t + 6 * k + 4 * D + 100
def stack (σ : ℕ → ℕ) (tail : Val) : ℕ → Val | 0 => tail | D + 1 => pair (num (σ D)) (stack σ tail D)
variable {E : Library} {C : Cx} {K : Wd} {kw σ av : ℕ → ℕ} {tv : ℕ → ℕ → ℕ} {Γ : ℕ → ℕ × ℕ} {tail : Val} {D : ℕ}
theorem to_down : ∀ j D, To E (stack σ tail (D + j)) (down j) (stack σ tail D) (2 * j + 1)
  | 0, _ => .now rfl
  | j + 1, D => ((To.now (j := 1) (v := stack σ tail (D + (j + 1))) (c := .snd) rfl).comp (to_down j D)).le (by omega)
variable (E C K kw av tv tail) in
structure Reads : Prop where
  atom : ∀ i, To E tail (C.atom i) (num (av i)) K.ak ∧ (av i).size ≤ (K.aw i).1
  read : ∀ t, ∀ u < 2 ^ kw t, To E (pair tail (num (u + 2 ^ kw t))) (C.read t) (num (tv t u)) (K.tk t) ∧ (tv t u).size ≤ K.tw t
theorem X.size (H : Reads E C K kw av tv tail) (hσ : ∀ l < D, (σ l).size ≤ (Γ l).1) : ∀ e : X, e.Ok kw D → (e.val σ av tv).size ≤ e.w K Γ
  | var l, h => hσ l h | st i, _ => (H.atom i).2 | lit .., h => Nat.size_le.2 h
  | low e m hi, h => (low_size (e.size H hσ h.1)).trans (min_le_min_left _ h.2.1)
  | shr e m lo, h => (shr_size (e.size H hσ h.1)).trans (Nat.sub_le_sub_left h.2.1 _)
  | shl e m hi, h => by
    have := e.size H hσ h.1
    simp only [val, w]; split_ifs with c
    · rw [Nat.size_eq_zero.1 (show (e.val σ av tv).size = 0 by omega), Nat.zero_mul, Nat.size_zero]
    · exact shl_size this h.2.1
  | add a b, h => sum_size (a.size H hσ h.1) (b.size H hσ h.2)
  | sub a b, h => less_size (Nat.sub_le ..) (a.size H hσ h.1)
  | mod a b, h => less_size (Nat.mod_le ..) (a.size H hσ h.1)
  | shv a b, h => less_size (Nat.div_le_self ..) (a.size H hσ h.1)
  | eq a b, _ => by simp only [val, w]; split_ifs <;> decide
  | is e v k z, h => by
    have := e.size H hσ h.1
    simp only [val, w]; split_ifs with c c' <;> try decide
    exact absurd (c ▸ Nat.size_eq_zero.1 (by omega)) (h.2.2 c'.1)
  | ite c a b, h => by
    have := c.size H hσ h.1; have := a.size H hσ h.2.1; have := b.size H hσ h.2.2
    simp only [val, w]; split_ifs with p q q <;> try omega
    exact absurd (Nat.size_eq_zero.1 (by omega)) p
  | look t k e, h => (H.read t _ (h.2.1 ▸ Nat.mod_lt _ (Nat.two_pow_pos _))).2
theorem sz {m : ℕ} (h : m < 2 ^ 20) : m.size ≤ 20 := Nat.size_le.2 h
theorem X.run (H : Reads E C K kw av tv tail) (hσ : ∀ l < D, (σ l).size ≤ (Γ l).1) :
    ∀ e : X, e.Ok kw D → To E (stack σ tail D) (e.code C D) (num (e.val σ av tv)) (e.steps K Γ D)
  | var l, h => by
    have := to_down (E := E) (σ := σ) (tail := tail) (D - 1 - l) (l + 1)
    rw [show l + 1 + (D - 1 - l) = D by change l < D at h; omega] at this
    exact (this.comp (.now (j := 1) rfl)).le (by simp only [steps]; omega)
  | st i, _ => by
    have := to_down (E := E) (σ := σ) (tail := tail) D 0
    rw [Nat.zero_add] at this
    exact (this.comp (H.atom i).1).le (by simp only [steps]; omega)
  | lit v k, h => (To.lit v).le (Nat.succ_le_succ (Nat.size_le.2 h))
  | low e m hi, h => ((e.run H hσ h.1).low (.lit m)).le (by have := e.size H hσ h.1; have := sz (h.2.1.trans_lt h.2.2); simp only [steps]; omega)
  | shr e m lo, h => ((e.run H hσ h.1).shr (.lit m)).le (by have := e.size H hσ h.1; have := sz h.2.2; simp only [steps]; omega)
  | shl e m hi, h => ((e.run H hσ h.1).shl (.lit m)).le (by
    have := e.size H hσ h.1; have := sz (h.2.1.trans_lt h.2.2); have := h.2.1; simp only [steps]; omega)
  | add a b, h => ((a.run H hσ h.1).add (b.run H hσ h.2)).le (by have := a.size H hσ h.1; have := b.size H hσ h.2; simp only [steps]; omega)
  | sub a b, h => ((a.run H hσ h.1).sub (b.run H hσ h.2)).le (by have := a.size H hσ h.1; have := b.size H hσ h.2; simp only [steps]; omega)
  | shv a b, h => ((a.run H hσ h.1).shr (b.run H hσ h.2)).le (by have := a.size H hσ h.1; have := b.size H hσ h.2; simp only [steps]; omega)
  | eq a b, h => ((a.run H hσ h.1).eq (b.run H hσ h.2)).le (by have := a.size H hσ h.1; have := b.size H hσ h.2; simp only [steps]; omega)
  | mod a b, h => ((a.run H hσ h.1).op .mod (b.run H hσ h.2)).le (by
    have := grid_le (a.size H hσ h.1) (b.size H hσ h.2); simp only [steps, Op.run, Val.nat]; omega)
  | is e v k z, h => ((e.run H hσ h.1).eq (.lit v)).le (by have := e.size H hσ h.1; have := Nat.size_le.2 h.2.1; simp only [steps]; omega)
  | ite c a b, h => by
    simp only [val, code, steps]; split_ifs with p
    · exact (To.no (p ▸ c.run H hσ h.1) (b.run H hσ h.2.2)).le (by omega)
    · exact (To.yes (c.run H hσ h.1) (fun q => p (num.inj q)) (a.run H hσ h.2.1)).le (by omega)
  | look t k e, h => by
    obtain ⟨h1, rfl, h3⟩ := h
    have d := to_down (E := E) (σ := σ) (tail := tail) D 0
    rw [Nat.zero_add] at d
    have lt := Nat.mod_lt (e.val σ av tv) (Nat.two_pow_pos (kw t))
    have key := ((((((e.run H hσ h1).low (.lit (kw t))).add (.lit (2 ^ kw t))).shl (.lit 1)).add ((d.comp (H.atom 0).1).low (.lit 1))).shr (.lit 1))
    simp only [val, code]
    generalize e.val σ av tv % 2 ^ kw t = u at *
    have b := Nat.mod_lt (av 0) (show 0 < 2 ^ 1 by decide)
    have s1 : u.size ≤ kw t := Nat.size_le.2 lt
    have s2 : (u + 2 ^ kw t).size ≤ kw t + 1 := Nat.size_le.2 (by rw [pow_succ]; omega)
    have s3 := shl_size (e := 1) s2 le_rfl
    have s4 : (av 0 % 2 ^ 1).size ≤ 1 := Nat.size_le.2 b
    have s5 := sum_size s3 s4
    rw [show ((u + 2 ^ kw t) * 2 ^ 1 + av 0 % 2 ^ 1) / 2 ^ 1 = u + 2 ^ kw t by omega] at key
    refine ((d.pair key).comp (H.read t u lt).1).le ?_
    have := e.size H hσ h1; have := (H.atom 0).2; have : (kw t).size ≤ 14 := Nat.size_le.2 h3
    simp only [steps, Nat.size_pow, Nat.size_one]; omega
end Rime.Counted.Answers
