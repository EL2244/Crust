import RowVerifier.TreesLine
/-! A column and the nodes above it. -/
set_option maxRecDepth 4000
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SqueezeOracle List
variable {ρ : Env} {L0 : Log TowerProofs.SqueezeOracle.In Cell} {F : Type} [Field F] [CharP F 2] [Fintype F] (e : Emb F) {c : Par} {V : ℕ → ℕ → ℕ → Tm} (o : c.ok = true)
theorem node {x : List K} {t l A B a m f r s β} (h : BL ρ L0 (x.getD 0 0, LF, dg x 1, dg x (if x.getD 5 0 = 1 then 10 else 6), dg x (if x.getD 5 0 = 1 then 6 else 10))) (e : x.getD 0 0 = t) (x1 : t.toNat = tg 3 (l + 1) A)
    (h5 : x.getD 5 0 = RowChecker.bitK β) (tb : β.toNat = B % 2) (bb : l + 1 < 256 ∧ A < 2 ^ 32) (b0 : B < 2 ^ 13) (g : a = 2 ∧ m = 1 ∧ l = 0 ∨ a = 3 ∧ m = l) (ih : Pa L0 ((tg a m B, f) :: r) s (dg x 6)) :
    Pa L0 ((tg 3 (l + 1) A, false) :: (tg a m B, f) :: r) s (dg (R 4 ((sem ρ (.node 27) x).getD · 0)) 0) := by
  subst e
  have i : Is (x.getD 0 0, dg x 1, dg x (if x.getD 5 0 = 1 then 10 else 6), dg x (if x.getD 5 0 = 1 then 6 else 10)) _ := is_leaf (.inr rfl) bb x1
  have n : tg a m B ≠ tg 3 (l + 1) A := by unfold tg; omega
  have k : tg a m B % 2 = B % 2 := by unfold tg; omega
  refine Pa.next (t := (_, false)) i n (h rfl (pre i (by omega))) ?_
  rw [TowerProofs.SqueezeOracle.part, i.1, kd_tg (by omega), kd_tg (by omega), if_neg (by omega), k, ← tb]
  exact sel _ _ h5 ▸ ih
/-- the digest of the child among the arguments of a node -/
theorem dg_below (t d0 d1 d2 d3 β k0 k1 k2 k3 : Tm) (r) : dg (vl ρ [k0, k1, k2, k3]) 0 = dg (vl ρ ([t, d0, d1, d2, d3] ++ [β, k0, k1, k2, k3] ++ r)) 6 := rfl
include e o in
theorem path {b n} {j : Fin c.s.t} {p : Fin (2 ^ c.s.d)} (hb : ∀ i < c.s.d, (w b i).v ρ = RowChecker.bitK (p.1.testBit i)) (s : Some ρ L0 (top c V n b j)) : Pa L0 (rt (p + 2 ^ c.s.d * j) c.s.d) (cv20 ρ c V n j) (dg (vl ρ (top c V n b j)) 0) := by
  have x := fun l h => e.ix_v ρ o (j := j) (l := l) hb h
  have d := (Par.el o).1
  have bi : ∀ l < c.s.d, (w b l).v ρ = RowChecker.bitK ((p + 2 ^ c.s.d * j : ℕ).testBit l) := fun l h => by rw [add_comm, Nat.testBit_two_pow_mul_add _ p.2, if_pos h, hb l h]
  have lt : (p + 2 ^ c.s.d * j : ℕ) < 2 ^ 13 := (finProdFinEquiv (j, p)).2.trans_le (Par.N o)
  generalize (p + 2 ^ c.s.d * j : ℕ) = i at *
  have dv := fun l => Nat.div_le_self i (2 ^ l)
  replace d : c.s.d ≤ 8 := by omega
  unfold top at s ⊢; generalize ix c b j = t at *; clear hb p; generalize c.s.d = l at *
  induction l with
  | zero =>
    have x0 : ((t 0).v ρ).toNat = tg 2 0 i := by rw [x 0 le_rfl, TG_v (by simp; omega)]; simp
    have l1 := hc_len (t 0) ((R 4 (V n 0)).take 4) ((col c V n j).take 8) false
    have i0 : Is (hz ρ (t 0) (R 4 (V n 0)) ((col c V n j).take 8)) _ := is_leaf (.inl rfl) (by omega) x0
    have i1 : Is (hz ρ (X [t 0, C (p2 32)]) (hc (t 0) ((R 4 (V n 0)).take 4) ((col c V n j).take 8)) ((col c V n j).drop 8)) (tg 2 1 i) := is_leaf (.inl rfl) (by omega) (by
      rw [hz, X2_v, BitVec.toNat_xor, x0, show ((C (p2 32)).v ρ).toNat = 2 ^ 32 from rfl, ← Nat.div_add_mod (_ ^^^ _) (2 ^ 32), Nat.xor_div_two_pow, Nat.xor_mod_two_pow, show tg 2 0 i / 2 ^ 32 = 0xe0b10200 by unfold tg; omega, show tg 2 0 i % 2 ^ 32 = i by unfold tg; omega]; simp [tg])
    have := Pa.next (t := (_, true)) (c := (tg 2 0 i, true)) (r := []) i1 (by simp [tg]) (hc_log (hi := false) l1 s i1 (by omega)) (w := _) (by
      rw [TowerProofs.SqueezeOracle.part, i1.1, kd_tg (by omega), kd_tg (by omega), if_pos (by omega), hz, hc_v _ le_rfl]; exact .first i0 (hc_log (hi := false) le_rfl (take_some l1 (hc_arg s).1) i0 (by omega)))
    exact (congrArg (fun q => Pa L0 _ _ (dg q 0)) (hc_v _ l1 _ false)).mpr this
  | succ l ih =>
    simp only [range_succ, foldl_append, foldl_cons, foldl_nil] at s ⊢
    have h4 : ∀ (f : List Tm → ℕ → Tm) (q : List Tm), q.length = 4 → (foldl (fun k l => outs 4 (f k l)) q (range l)).length = 4 := fun f q h => by cases l; exact h; rw [range_succ, foldl_append]; rfl
    replace ih := fun s => ih (fun l h => bi l (by omega)) (by omega) s (fun l h => x l (by omega))
    have h4 := h4 (fun k l => ap (.node 27) (t (l + 1) :: (hd c V n).1 ++ w b l :: k ++ R 4 fun i => V n (300 + j) (4 * l + i))) (hc (X [t 0, C (p2 32)]) (hc (t 0) (R 4 (V n 0)) ((col c V n j).take 8)) ((col c V n j).drop 8)) rfl
    dsimp only at ih; generalize foldl _ _ _ = k at *
    obtain ⟨k0, k1, k2, k3, rfl⟩ : ∃ a b c d, k = [a, b, c, d] := by match k, h4 with | [a, b, c, d], _ => exact ⟨_, _, _, _, rfl⟩
    obtain ⟨d0, d1, d2, d3, hd4⟩ : ∃ x y z u, (hd c V n).1 = [x, y, z, u] := ⟨_, _, _, _, rfl⟩
    rw [hd4] at s ⊢; rw [vl, outs, R, map_map, ← R]; simp only [Function.comp_def, v_out]
    obtain ⟨_, m, s⟩ := s; obtain ⟨_, -, rfl⟩ := mem_map.1 m; replace s := in_ap.1 s
    obtain ⟨a, m, f, r, er, g⟩ := rt_hd i l
    have x1 : ((t (l + 1)).v ρ).toNat = tg 3 (l + 1) (i / 2 ^ (l + 1)) := by rw [x _ le_rfl, if_neg l.succ_ne_zero]; exact TG_v ⟨by omega, by omega, (dv _).trans_lt (by omega)⟩
    have bb : l + 1 < 256 ∧ i / 2 ^ (l + 1) < 2 ^ 32 := ⟨by omega, (dv _).trans_lt (by omega)⟩
    have b0 : i / 2 ^ l < 2 ^ 13 := (dv l).trans_lt lt
    have tb := Nat.toNat_testBit i l
    rw [rt, er]; rw [er] at ih; clear er x dv; generalize i / 2 ^ (l + 1) = A at *; generalize i / 2 ^ l = B at *
    exact node (s.2 _ rfl) (t := (t (l + 1)).v ρ) (by rw [cons_append, cons_append, map_cons, getD_cons_zero]) x1 (bi l (by omega)) tb bb b0 g
      ((congrArg (Pa L0 _ _) (dg_below ..)).mp (ih ⟨k0, .head _, s.1 _ (by simp)⟩))
end CompiledCircuits.BlakeRowVerifier
