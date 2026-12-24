import Model.PW.DealB
/-! Keys and rows that are read from the late streams are uniform. -/
namespace E2E.PW.Dl
open Lean.Grind MM Fields Classical Skel Skel.Dist PF2 E2E.PF
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat privAt rowAt

def wl (B : HBat) (lt : Ix → FP) : HBat := { B with lt := lt }
/-- The true table of phase number p, and cells that hold such tables. -/
noncomputable def truth (k : FKey) (B : HBat) (V : Views) (p : Nat) : Tb :=
  fun i l n => if l = i then xiAt (V.out k B i) p n else rowAt B.st i l p n
def Held (H : List Id) (x : Nat × Nat) (i l : Id) : Prop := x.1 < 32 ∧ x.2 = 1 ∧ i ∈ H ∧ l ∈ H
noncomputable def setR (H : List Id) (v : Nat → Tb) (c : Nat × Nat → Cell) : Nat × Nat → Cell :=
  fun x => ⟨(c x).er, fun i l n => if Held H x i l ∧ n < 60 then v x.1 i l n else (c x).T i l n⟩
theorem two_mem {H : List Id} (hn : H.Nodup) (h2 : 2 ≤ H.length) : ∃ i ∈ H, ∃ j ∈ H, j ≠ i := by
  match H, hn, h2 with
  | a :: b :: l, hn, _ =>
    exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self,
      fun e => (List.nodup_cons.1 hn).1 (by rw [← e]; exact List.mem_cons_self)⟩
theorem add_left {a b c d : FP} (h : b = c + d) : a + b = d + (a + c) := by grind
theorem add_turn {b c d : FP} (h : b = c + d) : b = d + c := by grind
theorem add_nil (a : FP) : a = a + 0 := by grind

theorem out_p (k : FKey) (B : HBat) (V : Views) (lt : Ix → FP) (i : Id) (n : Nat) : (V.out k (wl B lt) i).p n =
    ((V.a i).add ((PB.hidB k B.f B.K V.live V.ins B.xk B.d).at V.C i)).p n + privAt (rdS lt (.inl ())) B.H i n := rfl
theorem truth_bump (k : FKey) {B : HBat} (V : Views) {i0 i1 : Id} (hn : B.H.Nodup) (h0 : i0 ∈ B.H) (h1 : i1 ∈ B.H) (n1 : i1 ≠ i0)
    (T : Nat → Tb) (lt : Ix → FP) (i l : Id) {p n : Nat} (hp : p < 32) (h : n < 60) :
    truth k (wl B (bump i0 i1 T lt)) V p i l n = T p i l n + truth k (wl B lt) V p i l n := by
  unfold truth
  by_cases c : l = i
  · subst c
    rw [if_pos rfl, if_pos rfl]
    unfold xiAt
    rw [show pv + 8192 * p + 7680 + n = pv + (8192 * p + 7680 + n) by omega, out_p, out_p]
    exact add_left (priv_key T hn h0 h1 n1 lt l (by omega) fun j => gain_key _ _ _ _ _ _ h)
  · rw [if_neg c, if_neg c]
    exact add_turn (row_bump i0 i1 T lt i l hp h)

attribute [local irreducible] truth in
theorem stepA (k : FKey) {B : HBat} (V : Views) (hn : B.H.Nodup) (h2 : 2 ≤ B.H.length) (G : (Nat × Nat → Cell) → Rat) :
    (unifT (Ix → FP)).E (fun lt => cells.E fun c => G (setR B.H (truth k (wl B lt) V) c)) = cells.E G := by
  obtain ⟨i0, h0, i1, h1, n1⟩ := two_mem hn h2
  let F : (Ix → FP) → (Nat × Nat → Cell) → Rat := fun lt c => G (setR B.H (truth k (wl B lt) V) c)
  refine trick unifT_mass F (fun lt c => F (bump i0 i1 (fun p => (c (p, 1)).T) lt) c) _
    (fun c => (fun_shift (fun x : Ix => amt i0 i1 (fun p => (c (p, 1)).T) x.2.2.1 x.2.2.2.1 x.2.2.2.2.val) fun lt => F lt c).symm) fun lt => ?_
  let cU : Nat × Nat → Tb := fun x i l n => if Held B.H x i l then truth k (wl B lt) V x.1 i l n else 0
  refine Eq.trans (E_congr _ fun c => ?_) (prodF_move (fun _ => cellLaw) (fun _ => cell0) cellIx
    (fun j z => ⟨z.er, fun i l n => z.T i l n + if n < 60 then cU j i l n else 0⟩) (fun j _ => cell_shift (cU j))
    (fun j hj z => cell_ext rfl fun i l n => ?_) G)
  · refine congrArg G (funext fun x => cell_ext rfl fun i l n => ?_)
    show (if Held B.H x i l ∧ n < 60 then truth k (wl B (bump i0 i1 (fun p => (c (p, 1)).T) lt)) V x.1 i l n else (c x).T i l n) =
      (c x).T i l n + if n < 60 then (if Held B.H x i l then truth k (wl B lt) V x.1 i l n else 0) else 0
    by_cases a : Held B.H x i l
    · by_cases b : n < 60
      · obtain ⟨p, s⟩ := x
        obtain rfl : s = 1 := a.2.1
        rw [if_pos ⟨a, b⟩, if_pos b, if_pos a]
        exact truth_bump k V hn h0 h1 n1 _ lt i l a.1 b
      · rw [if_neg fun z => b z.2, if_neg b]; exact add_nil _
    · rw [if_neg fun z => a z.1, if_neg a, ite_self]; exact add_nil _
  · have w : cU j i l n = 0 := if_neg fun z => hj (mem_cellIx.2 ⟨z.1, by have := z.2.1; omega⟩)
    show z.T i l n + (if n < 60 then cU j i l n else 0) = z.T i l n
    rw [w, ite_self]; exact (add_nil _).symm

end E2E.PW.Dl
