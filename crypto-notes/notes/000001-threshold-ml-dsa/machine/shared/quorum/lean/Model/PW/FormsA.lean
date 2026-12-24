import Model.PW.Stmt
import Model.PB.AlgVal
/-! The private values of the true outputs are those of the table. -/
namespace E2E.PW.Fm
open Lean.Grind MM Fields Classical Skel PF2 PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo tab

def hidV (k : FKey) (B : HBat) (V : Views) : Sec := hidB k B.f B.K V.live V.ins B.xk B.d
theorem add0 (a : FP) : a + 0 = a := by grind
theorem add0' (a : FP) : 0 + a = a := by grind
theorem drop0 (a e b : FP) : a + 0 * e + b = a + b := by grind
theorem out_eq (k : FKey) (B : HBat) (V : Views) (i : Id) (n : Nat) :
    (V.out k B i).p n = (V.a i).p n + (hidV k B V).p n * ell ptP V.C (ptP i) + privAt B.st B.H i n := rfl
theorem out_low (k : FKey) (B : HBat) (V : Views) (i : Id) {n : Nat} (h : n < pv) :
    (V.out k B i).p n = (V.a i).p n + (hidV k B V).p n * ell ptP V.C (ptP i) := by
  rw [out_eq]; unfold privAt; dsimp only; rw [if_pos h, add0]
theorem out_high {k : FKey} {B : HBat} {V : Views} (h : V.Ok B) (i : Id) (m : Nat) :
    (V.out k B i).p (pd + m) = (V.a i).p (pd + m) + privAt B.st B.H i (pd + m) := by
  have z : (hidV k B V).p (pd + m) = 0 := by
    have c := h.ins.2 (pd + m) (by unfold pv pd; omega)
    simp only [hidV, hidB, newB]
    rw [if_neg (by unfold pd; omega), if_neg (by unfold pd; omega), if_pos (by unfold xb pd; omega), if_neg (by rw [c]; decide)]
  rw [out_eq, z, drop0]
theorem priv_at (st : Lab → Id → Id → Nat → FP) (G : List Id) (i l : Id) {m p n : Nat} (hm : m < 524288) (h1 : m % 8192 / 60 = l.val)
    (h2 : m % 262144 / 8192 = p) (h3 : m % 8192 % 60 = n) : privAt st G i (pd + m) =
      if l ∈ G ∧ l ≠ i then (if m < 262144 then rowAt st i l p n else rowAt st l i p n) else 0 := by
  have e : Fin.ofNat 256 l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  unfold privAt
  dsimp only
  rw [Nat.add_sub_cancel_left, h1, h2, h3, e, if_neg (by unfold pv pd; omega), if_neg (by omega)]
  exact ite_congr (propext ⟨fun x => x.2, fun x => ⟨hm, x⟩⟩) (fun _ => rfl) fun _ => rfl
theorem cut {m q r d : Nat} (h : m = r + d * q) (hr : r < d) : m % d = r ∧ m / d = q := by
  rw [h, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega), Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, Nat.zero_add]
  exact ⟨rfl, rfl⟩
theorem digits {m p l n : Nat} (w : Nat) (h : m = 262144 * w + 8192 * p + 60 * l + n) (hp : p < 24) (hl : l < 128) (hn : n < 60) :
    m % 8192 / 60 = l ∧ m % 262144 / 8192 = p ∧ m % 8192 % 60 = n := by
  rw [(cut (m := m) (d := 8192) (r := n + 60 * l) (q := 32 * w + p) (by omega) (by omega)).1,
    (cut (m := m) (d := 262144) (r := n + 60 * l + 8192 * p) (q := w) (by omega) (by omega)).1]
  exact ⟨(cut rfl hn).2, (cut rfl (by omega)).2, (cut rfl hn).1⟩
theorem peer_of {B : HBat} {V : Views} (h : V.Ok B) {i l : Id} (hl : l ∈ (V.partySlot B i).peers) : l.val < 128 ∧ l ≠ i :=
  have m := List.mem_filter.1 hl
  ⟨h.sets.2.2.1 l (List.mem_append_left _ m.1), _root_.of_decide_eq_true m.2⟩

/-- The accessor c agrees with the outputs o at all places that phase number p reads. -/
def Agrees (G : PartySlot) (o : Sec) (p : Nat) (c : Acc) : Prop :=
  ∀ n, n < 60 → xiAt o p n = c.xi n ∧ ∀ l ∈ G.peers, ownAt o p l n = c.own l n ∧ farAt o p l n = c.far l n
theorem agrees {k : FKey} {B : HBat} {V : Views} {κ c} (h : V.Ok B) (F : Fits k B V κ c) {i : Id} (hi : i ∈ B.H) {p : Nat}
    (hp : p < min nPh (V.vt.length / 3)) : Agrees (V.partySlot B i) (V.out k B i) p (acc V B.H (c (p, 1)).T p i) := fun n hn => by
  have p1 : p < 24 := Nat.lt_of_lt_of_le hp (Nat.min_le_left _ _)
  have f := (F.ph p hp).2.2
  refine ⟨(f i hi n hn).1.symm, fun l hl => ?_⟩
  obtain ⟨l1, l2⟩ := peer_of h hl
  have a : ownAt (V.out k B i) p l n = ownAt (V.a i) p l n + if l ∈ B.H ∧ l ≠ i then rowAt B.st i l p n else 0 := by
    have d := digits (m := 8192 * p + 60 * l.val + n) 0 (by omega) p1 l1 hn
    unfold ownAt
    rw [out_high h, priv_at _ _ i l (by clear d; omega) d.1 d.2.1 d.2.2,
      if_pos (show 8192 * p + 60 * l.val + n < 262144 by clear d; omega)]
  have b : farAt (V.out k B i) p l n = farAt (V.a i) p l n + if l ∈ B.H ∧ l ≠ i then rowAt B.st l i p n else 0 := by
    have d := digits (m := 262144 + 8192 * p + 60 * l.val + n) 1 (by omega) p1 l1 hn
    unfold farAt
    rw [out_high h, priv_at _ _ i l (by clear d; omega) d.1 d.2.1 d.2.2,
      if_neg (show ¬ 262144 + 8192 * p + 60 * l.val + n < 262144 by clear d; omega)]
  rw [a, b]
  show _ = (if l ∈ B.H then _ else _) ∧ _ = (if l ∈ B.H then _ else _)
  by_cases m : l ∈ B.H
  · have z := h.zero i hi l m p n (by omega) hn
    have m' : l ∈ B.H ∧ l ≠ i := ⟨m, l2⟩
    rw [if_pos m', if_pos m', if_pos m, if_pos m, z.1, z.2, add0', add0', (f i hi n hn).2 l m l2, (f l m n hn).2 i hi (Ne.symm l2)]
    exact ⟨rfl, rfl⟩
  · have m' : ¬ (l ∈ B.H ∧ l ≠ i) := fun x => m x.1
    rw [if_neg m', if_neg m', if_neg m, if_neg m, add0, add0]
    exact ⟨rfl, rfl⟩

section
variable {G : PartySlot} {o : Sec} {p : Nat} {c : Acc} (h : Agrees G o p c)
include h
theorem curve_eq (d : Nat) {n : Nat} (hn : n < 60) (l : Id) : curve G o p d n l = curveA G c d n l := by
  unfold curve curveA through
  refine interp_congr (fun x hx => ?_) _
  rcases List.mem_cons.1 hx with rfl | hx
  · exact (h n hn).1
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ((h n hn).2 y (List.mem_of_mem_take hy)).1
theorem rests_eq (d : Nat) {n : Nat} (hn : n + 10 ≤ 60) : rests G o p d n = restsA G c d n := by
  unfold rests restsA
  refine flat_congr fun l hl => tab_congr fun e he => ?_
  rw [curve_eq h d (by omega), ((h (n + e) (by omega)).2 l (List.mem_of_mem_drop hl)).1]
theorem part_eq {j : Nat} (hj : j < 3) (x : FP) : partAt G o p j x = partA G c j x := by
  unfold partAt partA
  rw [rests_eq h _ (by omega), rests_eq h _ (by omega),
    flat_congr (l := G.peers) (g := fun l => tab 10 fun e => c.far l (20 * j + e) * x + c.far l (20 * j + 10 + e)) fun l hl =>
      tab_congr fun e he => by rw [((h _ (by omega)).2 l hl).2, ((h (20 * j + 10 + e) (by omega)).2 l hl).2],
    tab_congr (n := 10) (g' := fun e => curveA G c G.f (20 * j + e) G.i * x + curveA G c (2 * G.f) (20 * j + 10 + e) G.i) fun e he => by
      rw [curve_eq h _ (by omega), curve_eq h _ (n := 20 * j + 10 + e) (by omega)]]
theorem key_eq {u : Nat} (hu : u < 8) : keyO o p (pos u) (sgn u) = keyX c.xi u := by
  have b : pos u < 3 := by unfold pos; split <;> omega
  unfold keyO keyX
  generalize pos u = j at b
  refine tab_congr fun e he => ?_
  rw [(h _ (by omega)).1, MM.lsum_congr (g := fun w => c.xi (20 * w + 10 + e)) fun w hw =>
    (h _ (by have := List.mem_range.1 hw; omega)).1]
theorem term_eq {j : Nat} (hj : j < 3) {l : Id} (hl : l ∈ G.peers) (z : List FP) : TermOk o p j l z ↔ z.tail = termA c j l (z.headD 0) := by
  unfold TermOk termA
  rw [tab_congr (n := 10) (g' := fun e => c.own l (20 * j + e) * z.headD 0 + c.own l (20 * j + 10 + e)) fun e he => by
    rw [((h _ (by omega)).2 l hl).1, ((h (20 * j + 10 + e) (by omega)).2 l hl).1]]
end

end E2E.PW.Fm
