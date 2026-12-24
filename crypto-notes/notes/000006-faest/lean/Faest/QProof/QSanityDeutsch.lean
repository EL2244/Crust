import Faest.Spec.QStatement
import Faest.Proof.ProbWP
import Faest.Proof.AvgReg
/-! Deutsch's algorithm in the model, and the classical lower bound. -/
namespace Faest
open Prog
namespace Deutsch

def x0 : Query := ⟨.H0, [false]⟩
def x1 : Query := ⟨.H0, [true]⟩
/-- The statement compares bit `i = 0` of the first value. -/
def check (i : Nat) (b : Bool) : Prog (RO 8) Bool :=
  .query x0 fun a0 => .query x1 fun a1 => .pure (b == (a0.getLsbD i == a1.getLsbD 0))

theorem wp_query {m α} (q : Query) (k : BitVec m → Prog (RO m) α) (c f) :
    wp (.query q k) c f = wp (ask (S := RO m) q) c fun r => wp (k r.1) r.2 f :=
  wp_bind (ask (S := RO m) q) k c f

variable {i : Nat} (hi : i < 8)

include hi in
theorem half (g : Bool → Bool) (hg : ∀ v, g (!v) = !g v) :
    avg (fun a : BitVec 8 => ind (g (a.getLsbD i) = true)) = 1 / 2 := by
  have h1 := Reg.xor_right (.allOnes 8) fun a => ind (g (a.getLsbD i) = true)
  have h2 : avg (fun a : BitVec 8 => ind (g ((a ^^^ .allOnes 8).getLsbD i) = true) + ind (g (a.getLsbD i) = true))
      = avg fun _ : BitVec 8 => (1 : Rat) := avg_congr fun a => by
    have : (a ^^^ .allOnes 8).getLsbD i = !a.getLsbD i := by rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes]; simp [hi]
    rw [this, hg]
    cases g (a.getLsbD i) <;> simp [ind_true, ind_false]
  rw [avg_add, h1, avg_const] at h2
  grind

theorem le_of_eq1 {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
theorem ne01 : x0 ≠ x1 := by decide
theorem ne10 : x1 ≠ x0 := by decide

include hi in
theorem check_le (b : Bool) (c : Cache 8) (h : c.lookup x0 = none ∨ c.lookup x1 = none) :
    wp (check i b) c (fun r => ind (r.1 = true)) ≤ 1 / 2 := by
  unfold check
  rw [wp_query]
  simp only [wp_query, wp_pure]
  cases h1 : c.lookup x1 with
  | none =>
    have key : ∀ (a0 : BitVec 8) (c' : Cache 8), c'.lookup x1 = none →
        wp (ask (S := RO 8) x1) c' (fun r => ind ((b == (a0.getLsbD i == r.1.getLsbD 0)) = true)) ≤ 1 / 2 := by
      intro a0 c' hc
      rw [wp_ask_miss hc]
      exact le_of_eq1 (half (by decide) (fun v => b == (a0.getLsbD i == v)) fun v => by
        cases b <;> cases a0.getLsbD i <;> cases v <;> rfl)
    cases h0 : c.lookup x0 with
    | none => rw [wp_ask_miss h0]; exact avg_le fun a => key a _ (by rw [lookup_cons_ne ne10, h1])
    | some a => rw [wp_ask_hit h0]; exact key a _ h1
  | some a1 =>
    have h0 : c.lookup x0 = none := by rcases h with h | h; exact h; rw [h1] at h; cases h
    rw [wp_ask_miss h0]
    have : ∀ a : BitVec 8, ((x0, a) :: c).lookup x1 = some a1 := fun a => by rw [lookup_cons_ne ne10, h1]
    simp only [wp_ask_hit (this _)]
    exact le_of_eq1 (half hi (fun v => b == (v == a1.getLsbD 0)) fun v => by
      cases b <;> cases a1.getLsbD 0 <;> cases v <;> rfl)

include hi in
theorem zero_le (p : Prog (RO 8) Bool) (hp : p.AtMost (fun _ => true) 0) (c : Cache 8)
    (h : c.lookup x0 = none ∨ c.lookup x1 = none) :
    wp (p.bind (check i)) c (fun r => ind (r.1 = true)) ≤ 1 / 2 := by
  induction p with
  | pure b => exact check_le hi b c h
  | unif n k ih => rw [unif_bind, wp_unif]; exact avg_le fun i => ih i (hp i)
  | query q k ih => simp [AtMost] at hp

include hi in
theorem one_le (p : Prog (RO 8) Bool) (hp : p.AtMost (fun _ => true) 1) :
    wp (p.bind (check i)) [] (fun r => ind (r.1 = true)) ≤ 1 / 2 := by
  induction p with
  | pure b => exact check_le hi b [] (.inl rfl)
  | unif n k ih => rw [unif_bind, wp_unif]; exact avg_le fun i => ih i (hp i)
  | query q k _ =>
    rw [query_bind, wp_query, wp_ask_miss rfl]
    have hk : ∀ r, (k r).AtMost (fun _ => true) 0 := by
      simp only [AtMost, ite_true] at hp; exact hp.2
    refine avg_le fun a => zero_le hi _ (hk a) _ ?_
    by_cases e : x0 = q
    · subst e; exact .inr (by rw [lookup_cons_ne ne10]; rfl)
    · exact .inl (by rw [lookup_cons_ne e]; rfl)

def had (i j : Fin 4) : Rat :=
  if (i.val % 2 = 1 ∧ j.val % 2 = 1) != (2 ≤ i.val ∧ 2 ≤ j.val) then -1 / 2 else 1 / 2
def sw (w : Fin 4) : Fin 4 := match w with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
def prep (i j : Fin 4) : Rat := had i (sw j)

theorem sum4 (f : Fin 4 → Rat) : sumFin 4 f = f 0 + f 1 + f 2 + f 3 := by
  simp only [sumFin]; rw [Rat.zero_add]; rfl

theorem v3 : ((3 : Fin 4) : Nat) = 3 := rfl

theorem had_short (ψ : QState 4) : qnorm (applyGate had ψ) ≤ qnorm ψ := by
  simp only [qnorm, applyGate, sum4, had]; simp [v3]; grind
theorem prep_short (ψ : QState 4) : qnorm (applyGate prep ψ) ≤ qnorm ψ := by
  simp only [qnorm, applyGate, sum4, had, prep, sw]; simp [v3]; grind

def xs (w : Fin 4) : Query := if w.val < 2 then x0 else x1
def put (i : Nat) (y : BitVec 8) (w : Fin 4) : Fin 4 := if y.getLsbD (if w.val < 2 then i else 0) then sw w else w
theorem keeps (y : BitVec 8) (w : Fin 4) : xs (put i y w) = xs w ∧ put i y (put i y w) = w := by
  match w with
  | 0 | 1 | 2 | 3 => cases h : y.getLsbD i <;> cases h' : y.getLsbD 0 <;> simp [put, sw, xs, v3, h, h', -BitVec.getLsbD_eq_getElem]

def prog (i : Nat) : QProg (RO 8) 8 4 Bool :=
  .gate prep prep_short (.qquery xs (put i) keeps (.gate had had_short
    (.measure (fun w => decide (w.val < 2)) .pure)))

theorem quantum : probQROM ((prog i).bind fun b => .ofProg (check i b)) = 1 := by
  show wp _ [] _ = 1
  have fr : List.finRange 4 = [0, 1, 2, 3] := by decide
  have l1 : ∀ a : BitVec 8, [(x0, a)].lookup x0 = some a := fun a => lookup_cons_self _ _ _
  have l2 : ∀ a : BitVec 8, [(x0, a)].lookup x1 = none := fun a => by rw [lookup_cons_ne ne10]; rfl
  have l3 : ∀ a b : BitVec 8, [(x1, b), (x0, a)].lookup x1 = some b := fun a b => lookup_cons_self _ _ _
  have l4 : ∀ a b : BitVec 8, [(x1, b), (x0, a)].lookup x0 = some a := fun a b => by
    rw [lookup_cons_ne ne01]; exact l1 a
  have e0 : xs 0 = x0 := rfl
  have e1 : xs 1 = x0 := rfl
  have e2 : xs 2 = x1 := rfl
  have e3 : xs 3 = x1 := rfl
  simp only [prog, QProg.bind, QProg.weight, check, QProg.ofProg, fr, mapList, wp_bind, wp_pure,
    wp_query]
  erw [e0, e2]
  rw [wp_ask_miss rfl]
  refine (avg_congr (g := fun _ => 1) fun a => ?_).trans (avg_const _)
  rw [wp_ask_hit (l1 _), wp_ask_miss (l2 _)]
  refine (avg_congr (g := fun _ => 1) fun b => ?_).trans (avg_const _)
  rw [wp_ask_hit (l3 _ _), wp_ask_hit (l4 _ _), wp_ask_hit (l3 _ _), wp_ask_hit (l4 _ _),
    wp_ask_hit (l3 _ _)]
  simp only [qnorm, applyGate, sum4, put, qinit, prep, had]
  have g2 : [a, a, b, b].getD 2 0 = b := rfl
  have g3 : [a, a, b, b].getD 3 0 = b := rfl
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD 0 <;> simp [sw, ha, hb, v3, -BitVec.getLsbD_eq_getElem] <;> decide +kernel

end Deutsch

theorem qDeutsch : QDeutsch :=
  ⟨⟨Deutsch.prog 0, by simp [Deutsch.prog, QProg.AtMost], Deutsch.quantum (i := 0)⟩,
    fun p hp => by rw [probROM_eq]; exact Deutsch.one_le (i := 0) (by decide) p hp⟩

end Faest
