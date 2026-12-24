import ListChild.ChildRelationRowFacts
import ServiceJoin.TaggedHashChains
/-! The hidden child's rows give linked rows that pass (row_ok), with no collision term, and a run Jn.Srv for each port in use (child_srv). -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildRowRelation
open Safe
variable {o : Ops W4} {P : Par} {L : Tab}
def Tab.blk (L : Tab) (i l : Nat) : List W4 := [w4 (L.T i) (16*l), w4 (L.T i) (16*l+4), w4 (L.T i) (16*l+8), w4 (L.T i) (16*l+12)]
theorem out_tree (i l) (h : l < 14) :
    L.out i l = L.Kp (l4 (w4 (L.T i) 264) ++ ((L.blk i l).flatMap l4 ++ [L.T i (if l = 0 then 269 else 268)])) := by
  have a : l ≠ 14 := by omega
  have b : ¬ 14 < l := by omega
  by_cases z : l = 0 <;> simp [Tab.out, List.range_succ, inSrc, a, b, h, z, l4, w4, Tab.blk]
theorem out_link (i) : L.out i 14 = L.Kp (l4 (w4 (L.T i) 256) ++ ((L.blk i 14).flatMap l4 ++ [L.T i 270])) := rfl
def pk4 (x : U) (k : Nat) : Nat := if tb x (k+3) then 3 else if tb x (k+2) then 2 else if tb x (k+1) then 1 else 0
theorem pk4_ok {x k} (h : par4 x k = true) : pk4 x k < 4 ∧ tb x (k + pk4 x k) = true := by
  unfold pk4; (repeat' split) <;> simp_all [par4]
/-- first level with the exit bit, else a + f -/
def exit (x : U) : Nat → Nat → Nat | 0, a => a | f+1, a => if tb x a then a else exit x f (a+1)
theorem exit_ok (x : U) : ∀ f a, exit x f a ≤ a + f ∧ (∀ l, a ≤ l → l < exit x f a → tb x l = false) ∧
    (tb x (exit x f a) = false → exit x f a = a + f)
  | 0, a => ⟨Nat.le_refl _, fun l p q => by simp only [exit] at q; omega, fun _ => rfl⟩
  | f+1, a => by
    have ⟨p, q, r⟩ := exit_ok x f (a+1)
    unfold exit; split
    · next h => exact ⟨by omega, fun l p q => by omega, fun z => by simp [h] at z⟩
    · next h => exact ⟨by omega, fun l u v => if e : l = a then by simpa [e] using h else q l (by omega) v, fun z => by have := r z; omega⟩
def Tab.e (L : Tab) (i : Nat) : Nat := exit (L.T i 273) 13 0
def Tab.src (L : Tab) (i l : Nat) : Nat := if l ≤ L.e i then l else 14
def Tab.c (L : Tab) (i l : Nat) : Nat := if l < L.e i then pk4 (L.T i 272) (4*l) else pk4 (L.T i 273) 20
theorem f_link (H : L.Holds) {i} (hi : i < L.R) (lv : L.s2 i 24 = true) (l) (h : l ≤ L.e i) :
    L.c i l < 4 ∧ w4 (L.T i) (16 * L.src i (l+1) + 4 * L.c i l) = L.out i l := by
  have pqr : L.e i ≤ 13 ∧ (∀ l, 0 ≤ l → l < L.e i → L.s2 i l = false) ∧ (L.s2 i (L.e i) = false → L.e i = 13) := exit_ok (L.T i 273) 13 0
  obtain ⟨p, q, r⟩ := pqr
  have k : ∀ l, l ≤ L.e i → L.s2 i l = false → l < 13 ∧ par4 (L.T i 272) (4*l) = true := by
    intro l
    induction l with
    | zero => exact fun _ z => f_par H hi 0 (by omega) z lv
    | succ l ih => exact fun u z => f_par H hi (l+1) (by omega) z (ih (by omega) (q l (by omega) u)).2
  unfold Tab.c Tab.src
  by_cases u : l < L.e i
  · have a := k l h (q l (by omega) u)
    rw [if_pos u, if_pos (show l + 1 ≤ L.e i from u)]
    exact ⟨(pk4_ok a.2).1, f_sel H hi a.1 (pk4_ok a.2).1 (pk4_ok a.2).2⟩
  · obtain rfl : l = L.e i := by omega
    have a := pk4_ok (f_live H hi lv).2.2.2.2.2.2.1
    have x : L.s2 i (L.e i) = true := by
      cases z : L.s2 i (L.e i); · have := r z; have := (k _ h z).1; omega
      rfl
    rw [if_neg u, if_neg (by omega)]
    exact ⟨a.1, (f_top H hi a.1 a.2).symm.trans (f_ex H hi (by omega) x)⟩

def Tab.on (L : Tab) (i : Nat) : Bool := L.s2 i 24
def Tab.row (L : Tab) (i : Nat) : Row W4 U Bool :=
  ⟨(List.range 62).map fun j => if j = 61 then L.ka i else w4 (L.T i) (if j = 0 then 256 else 16 * L.src i ((j-1)/4) + 4*((j-1)%4)),
   [L.T i 270 >>> 24 &&& 0xffffff, L.T i 270 &&& 0xffffff, L.T i 270 >>> 48 &&& 0xff],
   (List.range 53).map fun j => if j = 0 then L.on i else if j < 3 then L.s2 i (16+j) else
     if 44 ≤ j then L.on i && (if j = 44 then !L.s2 i 26 else tb (L.T i 274) (j-45) && tb (L.T i 276) (j-45))
     else if 30 < j then decide (30 + L.e i < j)
     else if j % 2 = 0 then L.c i ((j-3)/2) / 2 == 1 else L.c i ((j-3)/2) % 2 == 1, []⟩
theorem row_ok (w : WiredQuad o L.pk L.Kp finB) (H : L.Holds) {i} (hi : i < L.R) (lv : L.s2 i 24 = true) :
    (L.row i).OkLink o 13 (w4 (L.T i) 240) (L.out i 14) ∧ (L.row i).Pass o 13 := by
  have el : L.e i ≤ 13 := (exit_ok _ 13 0).1
  have ww : ∀ l k, l < 15 → k < 4 → (L.row i).w (val o) (4*l+(k+1)) = w4 (L.T i) (16 * L.src i l + 4*k) := fun l k h u =>
    (getD_range _ _ (by omega)).trans (by
      rw [if_neg (by omega), if_neg (by omega), show (4*l+(k+1)-1)/4 = l by omega, show (4*l+(k+1)-1)%4 = k by omega])
  have q : ∀ l, l < 15 → (L.row i).q (val o) l = L.blk i (L.src i l) := fun l h => by
    simp only [Row.q, Tab.blk, ww l 0 h (by omega), ww l 1 h (by omega), ww l 2 h (by omega), ww l 3 h (by omega)]; rfl
  have ps : ∀ l, l < 14 → (L.row i).pass (val o) 13 l = decide (L.e i < l) := fun l h => by
    unfold Row.pass; split
    · next z => simp [z, val]
    · exact (getD_range _ _ (by omega)).trans (by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp)
  refine ⟨?_, fun l h s => ?_⟩
  rotate_left
  · rw [ps l h, decide_eq_true_eq] at s
    rw [q _ (by omega), q _ (by omega), Tab.src, Tab.src, if_neg (by omega), if_neg (by omega)]
  obtain ⟨f1, f2, f3, f4, f5, f6, _, _, f7, f8⟩ := f_live H hi lv
  have g : (L.row i).gap (val o) 0 = w4 (L.T i) 244 ∧ (L.row i).gap (val o) 1 = w4 (L.T i) 248 := by
    have b1 : (L.row i).b (val o) 1 = L.s2 i 17 := rfl
    have b2 : (L.row i).b (val o) 2 = L.s2 i 18 := rfl
    have w0 : ∀ k, k < 4 → (L.row i).w (val o) (k+1) = w4 (L.T i) (4*k) := fun k h => by simpa [Tab.src] using ww 0 k (by omega) h
    simp only [Row.gap, b1, b2, w0 0 (by omega), w0 1 (by omega), w0 2 (by omega), w0 3 (by omega)]
    cases u2 : L.s2 i 18
    · cases u1 : L.s2 i 17
      · exact (f_gap H hi (a := 0) (by omega) (f6 u1 u2)).imp .symm .symm
      · exact (f_gap H hi (a := 1) (by omega) u1).imp .symm .symm
    · exact (f_gap H hi (a := 2) (by omega) u2).imp .symm .symm
  refine ⟨?_, by rw [g.1, w.lt]; exact f7, by rw [g.2, w.lt]; exact f8, fun l h s => ?_⟩
  · rw [w.link, q _ (by omega), out_link, ← f4, Tab.src, if_neg (by omega)]; rfl
  · rw [ps l h, decide_eq_false_iff_not] at s
    have e : o.H (tagQuad l) ((L.row i).q (val o) l) = L.out i l := by
      rw [tagQuad, w.tree, q l (by omega), out_tree i l h, f1, Tab.src, if_pos (by omega)]; split <;> simp only [f2, f3]
    have b3 : (L.row i).b (val o) (2*l+3) = (L.c i l % 2 == 1) := (getD_range _ _ (by omega)).trans (by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show (2*l+3-3)/2 = l by omega])
    have b4 : (L.row i).b (val o) (2*l+4) = (L.c i l / 2 == 1) := (getD_range _ _ (by omega)).trans (by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show (2*l+4-3)/2 = l by omega])
    have ⟨c4, k⟩ := f_link H hi lv l (by omega)
    rw [e, Row.pick, b3, b4, ← k, ← ww (l+1) _ (by omega) c4]
    generalize L.c i l = c at *
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
theorem nx_eq {i} (h : i + 1 < L.R) : L.nx i = L.T (i+1) := funext fun _ => if_pos h
def KA0 : W4 := ⟨.ofNat (ka0 0), .ofNat (ka0 1), .ofNat (ka0 2), .ofNat (ka0 3)⟩
/-- the calls that the live rows evaluate -/
def Tab.calls (L : Tab) (o : Ops W4) : List (Call W4) := (List.range L.R).flatMap fun i => if L.s2 i 24 then Jn.dj (w4 (L.T i) 476) (w4 (L.T i) 240) :: rowCQuad o 13 (L.row i) else []
/-- from a row of run a, a chain reaches the port -/
theorem reach (w : WiredQuad o L.pk L.Kp finB) (hd : ∀ a g, CachedHistory.hc o (Jn.dj a g) = dgB KA0 g a) (H : L.Holds) {D} (c : L.calls o ⊆ D) {a} (h4 : a < 4) : ∀ k i, i + (k+1) = L.R → tb (L.T i 274) a = true →
    let S := Jn.Srv o 13 D (L.X (10+6*a)) (w4 L.X (6+6*a)); S (w4 L.X 0) (w4 L.X (30+6*a)) ∨ S (L.out i 14) (w4 (L.T i) 404) := by
  have ha : a < 8 := by omega
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro i r id
    have hi : i < L.R := by omega
    have lv := f_rid H hi ha id
    have ⟨ok, ps⟩ := row_ok w H hi lv
    have m : ∀ x ∈ Jn.dj (w4 (L.T i) 476) (w4 (L.T i) 240) :: rowCQuad o 13 (L.row i), x ∈ D := fun x u => c (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by rwa [if_pos lv]⟩)
    have ou : w4 (L.T i) 404 = CachedHistory.hc o (Jn.dj (w4 (L.T i) 476) (w4 (L.T i) 240)) := (f_live H hi lv).2.2.2.2.1.trans (f_ka0 H hi lv ▸ (hd ..).symm)
    cases en : tb (L.T i 276) a
    · have n := f_next H hi a
      have lt : i + 1 < L.R := Classical.byContradiction fun c => by simp [Tab.nx, c, tb_zero, id, en] at n
      rw [nx_eq lt, id, en] at n
      have id' : tb (L.T (i+1) 274) a = true := by
        cases s : tb (L.T (i+1) 275) a
        · simpa [s] using n
        · exact (f_st H lt ha s).1
      refine (ih (k-1) (by omega) (i+1) (by omega) id').elim .inl fun y => ?_
      cases s : L.s2 (i+1) 26
      · have ct := (f_live H lt (f_rid H lt ha id')).2.2.2.2.2.2.2.1 s
        rw [← f_ct H lt ct, f_key H lt ct, ← nx_eq lt, ← f_prev H hi, ← f_out H hi] at y
        exact .inr (.more ok ps (fun _ u => m _ (.tail _ u)) (m _ (.head _)) ou y)
      · rw [← f_sa H lt s, f_so H lt h4 (f_rs H lt ha id' s)] at y; exact .inl y
    · exact .inr (.one ok ps (fun _ u => m _ (.tail _ u)) ((f_en H hi ha en).2 ▸ m _ (.head _)) (f_en H hi ha en).1.symm ((f_en H hi ha en).2 ▸ ou))
theorem started (H : L.Holds) {a} (ha : a < 8) (b : L.be a = true) : ∃ i, i < L.R ∧ tb (L.T i 275) a = true := by
  have e : ∀ n, tb (L.stSum n) a = true → ∃ i, i < n ∧ tb (L.T i 275) a = true := by
    intro n
    induction n with
    | zero => simp [Tab.stSum, tb_zero]
    | succ n ih =>
      rw [Tab.stSum, tb_xor]
      cases s : tb (L.T n 275) a
      · exact fun h => (ih (by simpa using h)).imp fun _ z => ⟨by omega, z.2⟩
      · exact fun _ => ⟨n, by omega, s⟩
  refine e _ (H.sum ▸ ?_)
  have t : ∀ n, n < 8 → ∀ a, a < 8 → tb (eb n) a = decide (n = a) := by decide +kernel
  have : ∀ n, n ≤ 8 → tb (L.beW n) a = decide (a < n) := by
    intro n
    induction n with
    | zero => simp [Tab.beW, tb_zero]
    | succ n ih =>
      intro l
      rw [Tab.beW, tb_xor, ih (by omega)]
      by_cases q : n = a
      · simp [q, b, t a ha a ha]
      · have : (a < n + 1) = (a < n) := propext (by omega)
        cases L.be n <;> simp [t n l a ha, q, tb_zero, this]
  simp [this 8 (Nat.le_refl _), ha]

/-- Service child => Jn.Srv, on the port words of the table; port a holds the word at lo, port a + 4 the digest at the top -/
theorem child_srv (w : WiredQuad o L.pk L.Kp finB) (hd : ∀ a g, CachedHistory.hc o (Jn.dj a g) = dgB KA0 g a) (H : L.Holds) {D} (c : L.calls o ⊆ D) {a} (h4 : a < 4) (b : L.be a = true) :
    Jn.Srv o 13 D (L.X (10+6*a)) (w4 L.X (6+6*a)) (w4 L.X 0) (w4 L.X (30+6*a)) := by
  have ha : a < 8 := by omega
  obtain ⟨i, hi, s⟩ := started H ha b
  have ⟨s1, s2⟩ := f_st H hi ha s
  refine (reach w hd H c h4 (L.R - i - 1) i (by omega) s1).elim id fun y => ?_
  rwa [← f_sa H hi s2, f_so H hi h4 s] at y
end LedgerRules.ChainCircuits.ChildRowRelation
#print axioms LedgerRules.ChainCircuits.ChildRowRelation.child_srv
