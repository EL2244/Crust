import MoulinProg.KStepGA
/-! Key generation: steps of the comparisons on the log. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {hd px a d lt eq : Vec} {s : Val → FP} {cs : List Common} (hg : R.kind = .keygen) (hh : HdrK R i hd px a) (hd' : IsD R d)
theorem rowsOfG {α : Type} {m c p : Nat} {F G : Nat → α} {H : Nat → Nat → α} (h : ∀ k j, k < m → j < c → G (c * k + j) = H k j)
    (h' : ∀ k j, k < m → j < c → F (p + k * c + j) = H k j) (n : Nat) (hn : n < m * c) : F (p + n) = G n := by
  have hc : 0 < c := Nat.pos_of_ne_zero fun e => by subst e; omega
  have h1 := Nat.mod_lt n hc
  have h2 : n / c < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have e := Nat.div_add_mod n c
  have a := h _ _ h2 h1
  have b := h' _ _ h2 h1
  rw [e] at a
  rw [Nat.mul_comm, Nat.add_assoc, e] at b
  exact b.trans a.symm
include hg hh hd'
variable {m n t p T L : Nat} {G : Nat → Nat → SV} (hm : m = 92 ∧ n ≤ 5 ∨ m = 146 ∧ 5 ≤ n) (hn : n ≤ 9) (hk : KeepG R cs s p T a)
include hm hn
section
variable {mk rl : Nat} (h1 : 1 ≤ n) (hs : lt.size = 3504 ∧ eq.size = 3504) (hr : segs 17 t = (keyRow (n - 1)).1 + 1 ∧ (keyRow (n - 1)).2.1 = rl)
  (hS : SegMem a 1139120 3504 m (fun _ => segs 17 t) fun k => G k t)
  (hw : W8 a (801920 + 8 * rl) (m * (segs 17 t - 1)) fun j => wireK s (R.zp cs) (mk + j) (rl + j))
  (hG : ∀ k, G k (t + 1) = stepV (segs 17 t) (G k t) fun u => wireK s (R.zp cs) (mk + k * (segs 17 t - 1) + u) (rl + k * (segs 17 t - 1) + u))
include h1 hs hr hS hw hG
theorem less_last : j_keyLess.Does O [m, n, 0, 0] [a, lt, eq, d] fun _ out => Only a (out 0) [(1139120, 1195184)] ∧
    IsSeg (out 1) (out 2) 3504 m (fun _ => segs 17 (t + 1)) fun k => G k (t + 1) := by
  obtain ⟨-, -, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have h := keyLess_spec O hg hh hd' (fresh := 0) (more := 0) (c := segs 17 t) (S := fun k => G k t)
    (w := fun j => wireK s (R.zp cs) (mk + j) (rl + j)) hm hn nofun hs (fun _ => ⟨h1, hr.1, by rw [hN]; exact hS, by rw [hZ, hr.2]; exact hw⟩)
    (by decide) nofun
  simp only [hN, Nat.zero_ne_one, if_false] at h
  refine h.mono fun _ out ⟨a1, a2, _⟩ => ⟨a1, ?_⟩
  simp only [hG, Nat.mul_comm _ (segs 17 t - 1), Nat.add_assoc]
  exact a2
include hk in
theorem less_on (h2 : n ≤ 8 ∧ (m = 92 → n ≤ 4) ∧ (keyRow n).1 + 1 = segs 17 (t + 1) ∧ (keyRow n).2.2 = p) (hL : L = m * (segs 17 (t + 1) - 1))
    (hp : p + L ≤ 22197 ∧ T ≤ 39022) (hP : ∀ k j, k < m → j < segs 17 (t + 1) - 1 →
      prodAt s R cs (p + k * (segs 17 (t + 1) - 1) + j) = stepP (G k (t + 1)) j) :
    j_keyLess.Does O [m, n, 0, 1] [a, lt, eq, d] fun _ out =>
      Only a (out 0) [(1139120, 1195184), (446768 + 8 * p, 446768 + 8 * (p + L)), (624344 + 8 * p, 624344 + 8 * (p + L))] ∧
      KeepG R cs s (p + L) T (out 0) ∧ SegMem (out 0) 1139120 3504 m (fun _ => segs 17 (t + 1)) fun k => G k (t + 1) := by
  obtain ⟨-, -, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have h := keyLess_spec O hg hh hd' (fresh := 0) (more := 1) (c := segs 17 t) (S := fun k => G k t)
    (w := fun j => wireK s (R.zp cs) (mk + j) (rl + j)) hm hn nofun hs (fun _ => ⟨h1, hr.1, by rw [hN]; exact hS, by rw [hZ, hr.2]; exact hw⟩)
    (by decide) fun _ => ⟨h2.1, h2.2.1, h2.2.2.1⟩
  have e1 : (keyRow n).1 = segs 17 (t + 1) - 1 := by omega
  have e2 : (segs 17 t + 1) / 2 = segs 17 (t + 1) := rfl
  simp only [hN, hX, hY, Nat.zero_ne_one, if_false, if_true, e1, e2, h2.2.2.2, ← hL, forall_const] at h
  have eG : (fun k => stepV (segs 17 t) (G k t) fun j => wireK s (R.zp cs) (mk + ((segs 17 t - 1) * k + j)) (rl + ((segs 17 t - 1) * k + j))) =
      fun k => G k (t + 1) := by simp only [hG, Nat.mul_comm _ (segs 17 t - 1), Nat.add_assoc]
  refine h.mono fun _ out ⟨a1, _, a3, f, g, a4, a5, a6⟩ => ?_
  have o : Only a (out 0) [(1139120, 1195184), (446768 + 8 * p, 446768 + 8 * (p + L)), (624344 + 8 * p, 624344 + 8 * (p + L))] := by
    simpa only [Nat.mul_add, Nat.add_assoc] using a1
  refine ⟨o, (hk.only o (by omega) ?_).grow a4 a5 rfl rfl fun k hk => ?_, eG ▸ a3⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega
  · exact rowsOfG (G := fun x => (f x, g x)) (fun k j b c => (a6 k j b c).trans (congrArg (stepP · j) (congrFun eG k))) hP k (hL ▸ hk)
end
include hk in
theorem less_new (hS : IsSeg lt eq 3504 m (fun _ => 17) fun k => G k 0) (h2 : n ≤ 8 ∧ (m = 92 → n ≤ 4) ∧ (keyRow n).1 = 16 ∧ (keyRow n).2.2 = p)
    (hL : L = m * 16) (hp : p + L ≤ 22197 ∧ T ≤ 39022) (hP : ∀ k j, k < m → j < 16 → prodAt s R cs (p + k * 16 + j) = stepP (G k 0) j) :
    j_keyLess.Does O [m, n, 1, 1] [a, lt, eq, d] fun _ out =>
      Only a (out 0) [(1139120, 1195184), (446768 + 8 * p, 446768 + 8 * (p + L)), (624344 + 8 * p, 624344 + 8 * (p + L))] ∧
      KeepG R cs s (p + L) T (out 0) ∧ SegMem (out 0) 1139120 3504 m (fun _ => 17) fun k => G k 0 := by
  obtain ⟨-, -, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have hs : lt.size = 3504 ∧ eq.size = 3504 := by obtain ⟨f, g, b, c, -⟩ := hS; exact ⟨b.1, c.1⟩
  have h := keyLess_spec O hg hh hd' (fresh := 1) (more := 1) (c := 17) (S := fun k => G k 0) (w := fun _ => 0) hm hn (fun _ => hS) hs nofun
    (by decide) fun _ => ⟨h2.1, h2.2.1, by rw [h2.2.2.1]; rfl⟩
  simp only [hN, hX, hY, if_true, h2.2.2.1, h2.2.2.2, ← hL, forall_const, Nat.reduceSub] at h
  refine h.mono fun _ out ⟨a1, _, a3, f, g, a4, a5, a6⟩ => ?_
  have o : Only a (out 0) [(1139120, 1195184), (446768 + 8 * p, 446768 + 8 * (p + L)), (624344 + 8 * p, 624344 + 8 * (p + L))] := by
    simpa only [Nat.mul_add, Nat.add_assoc] using a1
  refine ⟨o, (hk.only o (by omega) ?_).grow a4 a5 rfl rfl fun k hk => ?_, a3⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega
  · exact rowsOfG (G := fun x => (f x, g x)) a6 hP k (hL ▸ hk)
end Threshold.JPf
