import TwinCircuits.ProofCallGates
import RecursiveVerifier.CompressLevelOk
import RecursiveGate.RootCheck
/-! Gates meet Hp.Ok for any function O on whole messages. A pair is asked only where its blocks are the stock call of its point. -/
set_option linter.deprecated false
namespace TwinCircuits
open TowerField List Leaf RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits hiding V4 ev
open RecursiveVerifier.WholeMessageStep (Wi ms w4)
open TowerProofs.ChildLayoutSteps (Cell)
open RecursiveGate (lo chn tr top xof xo)
open RecursiveGate.RootCheck (wi)
attribute [local irreducible] Wp
/-- the first n words of block j -/
def outs (c : Cell) (j n : ℕ) : List K := ((c (.ofNat _ j)).lo.l ++ (c (.ofNat _ j)).hi.l).take n
/-- the extra words are O's; the blocks give the stock hash over c -/
def Pr.Tru (O : Wi → Cell) (p : Pr) : Prop := p.u = outs (O (wi p.a)) p.j p.u.length
def Pr.Stock (c : Cf) (p : Pr) : Prop := p.r = outs (xo c (wi p.a)) p.j p.u.length
variable {ρ : Env} {B : ℕ → Cu → Prop} {o : ℕ} {O : Wi → Cell} {Ms : TowerProofs.Log Wi Cell}
theorem wi_eq (k : D Tm) {m : List Tm} (l : (vk ρ m).length ≤ 2048) : wi (vk ρ (k.l ++ m)) = (D4 ρ k, ⟨vk ρ m, l⟩) := Prod.ext rfl (Subtype.ext (take_of_length_le l))
theorem wp_nod (t f x v) {b c} (h : b.v ρ = RowChecker.bitK c) : Wp ρ B (nod o t f x v b) fun y => ∃ p q, vk ρ y.2 = p.l ++ q.l ∧ (if c then q else p) = V4 ρ v ∧ Al ρ B o ((t.v ρ, lfK 64 f, V4 ρ x, p, q), []) (V4 ρ y.1) :=
  (wp_any _).bind fun s _ => (wp_outv ..).bind fun _ ⟨_, l, e⟩ => .pure ⟨V4 ρ (if c then q4 s 0 else v), V4 ρ (if c then v else q4 s 0), by
    simp only [vk, CompiledCircuits.zip, D.l, cons_append, nil_append, map_cons, show ∀ x y, (sw b x y).v ρ = _ from RecursiveGate.RootCheck.v_sw h]; cases c <;> rfl, by cases c <;> rfl, by
    simp only [cuo, sem, vk, D.l, map_cons, cons_append, nil_append, getD_cons_succ, getD_cons_zero, h] at l e
    exact ⟨cD_inj (D4_of (e := []) (e.trans (by cases c <;> rfl))), forall_mem_singleton.2 (by cases c <;> exact l)⟩⟩
variable (hx : ∀ n x, (ρ.x n x).getD 0 0 = 0 → let p := Pr.of n x; p.md = false → p.Stock ρ.c → Ms (wi p.a, O (wi p.a)) ∧ p.Tru O)
include hx
theorem wp_gate (j a) {r : List Tm} (l : r.length = 4 ∨ r.length = 8) (s : vk ρ r = outs (xo ρ.c (wi (vk ρ a))) j r.length) :
    Wp ρ B (gate false j a r) fun u => Ms (wi (vk ρ a), O (wi (vk ρ a))) ∧ vk ρ u = outs (O (wi (vk ρ a))) j r.length := (wp_vars _ _).bind fun u n => (wp_zeros _).bind fun _ z => .pure <| by
  have e : Pr.of (4 * j + 2 * (r.length / 8) + false.toNat) (vk ρ (r ++ u ++ a)) = ⟨false, j, vk ρ r, vk ρ u, vk ρ a⟩ := by
    have a1 : (vk ρ r).length = r.length := length_map _; have a2 : (vk ρ u).length = r.length := (length_map _).trans n
    rw [Pr.of, show vk ρ (r ++ u ++ a) = vk ρ r ++ (vk ρ u ++ vk ρ a) by simp only [vk, map_append, append_assoc], show 4 + 4 * ((4 * j + 2 * (r.length / 8) + false.toNat) / 2 % 2) = r.length by simp only [Bool.toNat_false]; omega]
    rw [take_left' a1, drop_left' a1, take_left' a2, two_mul r.length, ← drop_drop, drop_left' a1, drop_left' a2]; congr 1 <;> simp only [Bool.toNat_false, decide_eq_false_iff_not] <;> omega
  have := hx _ _ (by have := z _ (.head _); rwa [v_ap] at this); rw [show map _ _ = vk ρ (r ++ u ++ a) from rfl, e] at this
  simpa only [Pr.Tru, vk, length_map, n] using this rfl (by simpa only [Pr.Stock, vk, length_map, n] using s)
theorem wp_gt4 {k r} {m : List Tm} (l : (vk ρ m).length ≤ 2048) (s : V4 ρ r = lo ρ.c (top ρ.c (V4 ρ k) (vk ρ m)).1) : let z := wi (vk ρ (k.l ++ m))
    Wp ρ B (gt4 k m r) fun y => Ms (z, O z) ∧ (O z 0).lo = D4 ρ y ∧ ms z = vk ρ m ∧ z.1 = D4 ρ k :=
  (wp_gate hx 0 _ (.inl rfl) (by rw [wi_eq k l]; exact congrArg D.l (s.trans (lo_top _)))).bind fun _ h => .pure ⟨h.1, (D4_of (e := []) h.2).symm, by rw [wi_eq k l]; rfl, rfl⟩
def hpT_ok (kg tw) : (hpT kg o tw).Ok ρ B Ms where
  cl h := O (wi (vk ρ h.2))
  Hv h := xo ρ.c (wi (vk ρ h.2)) = cel fun j => ρ.c (.ofNat 64 j) (lfK h.1.2.2.2.1 h.1.2.2.2.2) (V4 ρ h.1.1) (V4 ρ h.1.2.1) (V4 ρ h.1.2.2.1)
  TI k t j w s := vk ρ s.2 = w ∧ w.length = 8 * j ∧ s.1.length = j ∧ ∀ i < j, Al ρ B o (rb t i (if i % 16 = 0 then V4 ρ k else V4 ρ (s.1.getD (i - 1) k)) w) (V4 ρ (s.1.getD i k))
  kh k m l := have n : (vk ρ m).length ≤ 2048 := by rw [vk, length_map]; omega
    (wp_khS k ⟨l.1.le, l.2⟩).bind fun y h => (wp_gt4 hx n h.1.1).bind fun _ g => .pure ⟨by rw [wi_eq k n]; exact congrArg cel (funext fun j => show xof ρ.c (V4 ρ k) (vk ρ m) j = _ by rw [xof, h.2]), g.2.1, _, g.1, g.2.2⟩
  xo {h} v j hi l := (wp_cl ..).bind fun y e => have n : y.length = if hi then 8 else 4 := (length_map _).symm.trans ((congrArg length e.2.1).trans (by cases hi <;> rfl))
    (wp_gate hx j _ (by cases hi; exacts [.inl n, .inr n]) (by rw [v, e.2.1, n, outs, cel, show (Fin.ofNat 257 j).1 = j from Nat.mod_eq_of_lt (by omega)]; cases hi <;> rfl)).mono fun _ g => g.2.trans (by rw [n]; cases hi <;> rfl)
  lf k m l := (wp_khP k ⟨l.1, by omega⟩).bind fun _ h => (wp_gt4 hx (by rw [vk, length_map]; omega) h.1).mono fun _ g => ⟨_, g⟩
  nd k u b c h := (wp_nod _ _ k u h).bind fun y ⟨p, q, m, e, a⟩ => (wp_gt4 hx (by rw [m]; exact (by decide : 8 ≤ 2048)) (by rw [m, top_nd]; exact a.1)).mono fun _ g => ⟨_, g.1, g.2.1, by rw [g.2.2.1, m, D4, ← e]; cases c <;> rfl⟩
  t0 _ _ := ⟨rfl, rfl, rfl, nofun⟩
  tp {k t j w s} u b c i l h := (wp_nod _ _ _ u h).bind fun y ⟨p, q, m, e, a⟩ => .pure ⟨p.l ++ q.l, rfl, by rw [D4, ← e]; cases c <;> rfl, i.1 ▸ m ▸ map_append, by rw [length_append, i.2.1]; rfl, by rw [length_append, i.2.2.1]; rfl, fun n v => by
    replace i := i.2; dsimp only
    have g : ∀ x < j, (s.1 ++ [y.1]).getD x k = s.1.getD x k := fun x v => getD_append _ _ _ _ (i.2.1 ▸ v)
    obtain v | rfl := Nat.lt_succ_iff_lt_or_eq.1 v
    · rw [g _ v, g _ (by omega), rb, dg_app (by have := i.1; omega), dg_app (by have := i.1; omega)]; exact i.2.2 n v
    · rw [getD_append_right _ _ _ _ i.2.1.le, i.2.1, Nat.sub_self, rb, dg_r i.1 4, show dg _ (8 * n) = _ from dg_r i.1 0]; rw [apply_ite (V4 ρ)] at a
      by_cases z : n % 16 = 0
      · rw [if_pos z] at a ⊢; exact a
      · rw [if_neg z] at a ⊢; rw [g _ (by omega)]; exact a⟩
  te {k t w s} i l n := (wp_parP _ _ _ _ _ _ (by omega) (by omega)).bind fun y h => (wp_gt4 hx (by rw [i.1]; omega) (by
    rw [i.1, RecursiveGate.top, n, show (8 * t + 127) / 128 = (t + 15) / 16 by omega]
    refine (h w fun a _ p => ?_).1
    have := root_chn (y := fun j => V4 ρ (s.1.getD j k)) n i.2.2.2 a (min 15 ((w.length - 1) / 8 - 16 * a)) (by omega) (by omega)
    rwa [show 16 * a + min 15 ((w.length - 1) / 8 - 16 * a) = min (16 * a + 15) (t - 1) by omega] at this)).mono fun _ g => ⟨_, g.1, g.2.1, g.2.2.1.trans i.1⟩
#print axioms hpT_ok
end TwinCircuits
