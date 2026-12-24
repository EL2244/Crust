import Aggregate.Unregistered.Proof.Key.CountSound

namespace Aggregate.Circuit.Unregistered.Count

open Aggregate.Circuit.Unregistered

theorem eval_congr {v v' : Var → Bool} (l : Lin) (h : ∀ x ∈ l.vs, v x = v' x) : l.eval v = l.eval v' := by
  obtain ⟨vs, k⟩ := l
  unfold Lin.eval
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    simp only [List.foldr_cons]
    rw [h x (by simp), ih fun y hy => h y (by simp only [List.mem_cons] at hy ⊢; exact Or.inr hy)]

section Honest
variable (v₀ : Var → Bool)

def d (a e : ℕ) : Bool := v₀ (.val 0 a e)
def h1 (a k : ℕ) : Bool := if k < 5 then !d v₀ a k && !d v₀ a (8 + k) else d v₀ a (8 + k) && d v₀ a (15 + k)
def h2 (a k : ℕ) : Bool :=
  if k < 3 then h1 v₀ a k && !d v₀ a (5 + k)
  else if k = 3 then h1 v₀ a 3 && h1 v₀ a 4 else h1 v₀ a (min (k + 1) 7) && d v₀ a (12 + k)
def h3 (a k : ℕ) : Bool := h2 v₀ a (2 * k) && h2 v₀ a (2 * k + 1)
def h4 (a k : ℕ) : Bool := h3 v₀ a (2 * k) && h3 v₀ a (2 * k + 1)
def hc (j a : ℕ) : Bool := (refs (ref v₀) (a + 1)).testBit j

def withMoves (t : ℕ → ℕ → Bool) : Var → Bool
  | .cnt j a => hc v₀ j a
  | .tk s i => t s i
  | _ => false

def upTo : ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ => false
  | n + 1 => fun s i =>
    if s = n then (cTk n i).a.eval (withMoves v₀ (upTo n)) && hc v₀ n (i + 2 ^ n) else upTo n s i

def ht (s i : ℕ) : Bool := upTo v₀ (s + 1) s i

theorem upTo_eq (s i : ℕ) : ∀ n, s < n → upTo v₀ n s i = ht v₀ s i
  | n + 1, h => by
    by_cases e : s = n
    · subst e; rfl
    · rw [upTo]; simp only [if_neg e]; exact upTo_eq s i n (by omega)

def hv : ℕ → ℕ → ℕ → Bool
  | 0, i, e => d v₀ i e
  | b + 1, i, e =>
    if i + 2 ^ b < places b then (ht v₀ b i && (hv b i e ^^ hv b (i + 2 ^ b) e)) ^^ hv b i e else hv b i e

def hon : Var → Bool
  | .p1 a k => h1 v₀ a k
  | .p2 a k => h2 v₀ a k
  | .p3 a k => h3 v₀ a k
  | .p4 a k => h4 v₀ a k
  | .cnt j a => hc v₀ j a
  | .high => hc v₀ 4 279 && hc v₀ 3 279
  | .tk b i => ht v₀ b i
  | .val b i e => hv v₀ b i e

theorem hon_draw (a e : ℕ) : hon v₀ (.val 0 a e) = v₀ (.val 0 a e) := rfl

theorem l1_hon (a k : ℕ) : (c1 a k).Ok (hon v₀) := by
  unfold c1
  split_ifs with h <;> simp [ok_mk, hon, h1, hv, h]

theorem l2_hon (a k : ℕ) : (c2 a k).Ok (hon v₀) := by
  unfold c2
  split_ifs with h h' <;> simp [ok_mk, hon, h2, hv, *]

theorem l3_hon (a k : ℕ) : (c3 a k).Ok (hon v₀) := by simp [c3, ok_mk, hon, h3]

theorem l4_hon (a k : ℕ) : (c4 a k).Ok (hon v₀) := by simp [c4, ok_mk, hon, h4]

theorem tk_hon (b i : ℕ) : (cTk b i).Ok (hon v₀) := by
  have e : (cTk b i).a.eval (hon v₀) = (cTk b i).a.eval (withMoves v₀ (upTo v₀ b)) := by
    refine eval_congr _ fun x hx => ?_
    simp only [cTk, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | ⟨s, hs, hx | rfl⟩
    · split_ifs at hx
      · rw [List.mem_singleton.1 hx]; rfl
      · simp at hx
    · rfl
    · split_ifs at hx
      · rw [List.mem_singleton.1 hx]; exact (upTo_eq v₀ s _ b hs).symm
      · simp at hx
    · exact (upTo_eq v₀ s _ b hs).symm
  show ((cTk b i).a.eval (hon v₀) && (pos (.cnt b (i + 2 ^ b))).eval (hon v₀)) = (pos (.tk b i)).eval (hon v₀)
  rw [e, eval_pos, eval_pos]
  show _ = upTo v₀ (b + 1) b i
  rw [upTo]
  simp only [if_true]
  rfl

theorem val_hon (b i e : ℕ) : (cVal b i e).Ok (hon v₀) := by
  unfold cVal
  split_ifs with h
  · simp only [ok_mk, eval_pos, Lin.eval, List.foldr_cons, List.foldr_nil, hon, hv, if_pos h, pos]
    cases ht v₀ b i <;> cases hv v₀ b i e <;> cases hv v₀ b (i + 2 ^ b) e <;> rfl
  · simp only [ok_mk, eval_nil, Lin.eval, List.foldr_cons, List.foldr_nil, hon, hv, if_neg h, nil]
    cases hv v₀ b i e <;> rfl

end Honest

theorem ref_congr {v v₀ : Var → Bool} (h : ∀ a e, v (.val 0 a e) = v₀ (.val 0 a e)) : ref v = ref v₀ := by
  funext a
  have e : num v 0 a = num v₀ 0 a := by simp only [num, h]
  unfold ref
  rw [e]

theorem cnt_hon (v₀ : Var → Bool) (h : refs (ref v₀) 280 ≤ 24) (a : ℕ) (ha : a < 280) :
    ∀ j < 6, (cCnt j a).Ok (hon v₀) := by
  have hm := refs_mono (ref v₀) (show a + 1 ≤ 280 by omega)
  have hs := refs_succ (ref v₀) a
  rw [rows_iff_step, flag _ a (fun k _ => l1_hon v₀ a k) (fun k _ => l2_hon v₀ a k) (fun k _ => l3_hon v₀ a k)
    (fun k _ => l4_hon v₀ a k), ref_congr (hon_draw v₀), step_iff (refs (ref v₀) a) (by omega), ← hs]
  · exact ⟨by omega, fun j _ => rfl⟩
  · intro j _
    unfold prev
    split_ifs with h0
    · show (refs (ref v₀) (a - 1 + 1)).testBit j = _
      rw [Nat.sub_add_cancel h0]
    · rw [show a = 0 by omega, refs_zero, Nat.zero_testBit]

theorem sys_hon (v₀ : Var → Bool) (h : refs (ref v₀) 280 ≤ 24) : Sys (hon v₀) where
  l1 a _ k _ := l1_hon v₀ a k
  l2 a _ k _ := l2_hon v₀ a k
  l3 a _ k _ := l3_hon v₀ a k
  l4 a _ k _ := l4_hon v₀ a k
  cnt j hj a ha := cnt_hon v₀ h a ha j hj
  high := by simp only [cHigh, ok_mk, eval_pos, hon]
  low j hj := by
    obtain ⟨l0, l1, l2⟩ := (cap_bits (refs (ref v₀) 280) (by omega)).2 h
    simp only [cLow, ok_mk, eval_pos, eval_nil, hon, hc, Nat.reduceAdd]
    interval_cases j
    · exact l0
    · exact l1
    · exact l2
  tk b _ i _ := tk_hon v₀ b i
  val b _ i _ e _ := val_hon v₀ b i e

end Aggregate.Circuit.Unregistered.Count

namespace Aggregate.Circuit.Unregistered

theorem sys_complete : SysComplete := fun v₀ h => ⟨Count.hon v₀, Count.hon_draw v₀, Count.sys_hon v₀ h⟩

end Aggregate.Circuit.Unregistered
