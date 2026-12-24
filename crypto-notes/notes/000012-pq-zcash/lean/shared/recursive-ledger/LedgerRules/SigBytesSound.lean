import LedgerRules.SigBytesLayerOpen
import LedgerRules.GateRelation
/-! The signature circuit is sound: if its terms vanish, the signature read off the variables verifies. For any compression function. -/
set_option linter.unusedSimpArgs false
namespace ChainSigSet
open TowerField RowChecker Leaf CompiledCircuits LedgerRules.ChainCircuits
variable {ρ : Env}
theorem v_pin (a x) : (pin a x).v ρ = x.v ρ := by simp [pin, v_dot, dotK]
theorem v_own (o i x) : (own o i x).v ρ = x.v ρ := by unfold own; split <;> simp [v_pin]
theorem v_key (a k) : V4 ρ (mapD (pin a) k) = V4 ρ k := by simp only [V4, mapD, v_pin]
variable {o : Option Tm}
theorem v_n (i b) : ((tP o).n i b).v ρ = (kL ρ.c).n i (b.map (VB ρ)) := by simp only [tP, kL, v_own, v_ap, sem, List.getD_cons_zero, bits_ok]
theorem v_x (a b) : ((tP o).x a b).v ρ = (kL ρ.c).x (a.v ρ) (b.v ρ) := v_x2 ..
theorem v_sw (b x y) : VL ρ ((tP o).sw b x y) = (kL ρ.c).sw (VB ρ b) (x.v ρ) (y.v ρ) := by
  by_cases h : b.v ρ = 1#64 <;> simp [tP, kL, VL, VB, h, xc, xl (y.v ρ)]
theorem v_d4 (l j) : V4 ρ (d4 (tP o) l j) = d4 (kL ρ.c) (l.map (·.v ρ)) j := by
  have : ∀ i, (l.getD i ((tP o).c 0)).v ρ = (l.map (·.v ρ)).getD i ((kL ρ.c).c 0) := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
  simp only [d4, V4, mapD, this]
theorem v_f (n e k p q) : V4 ρ ((tP o).f n e k p q) = (kL ρ.c).f n e (V4 ρ k) (V4 ρ p) (V4 ρ q) := v4_call ..
theorem v_khN : ∀ n k l, V4 ρ (khN (tP o) n k l) = khN (kL ρ.c) n (V4 ρ k) (l.map (·.v ρ))
  | 0, k, l => by rw [khN, khN, v_f, v_d4, v_d4, List.length_map]
  | n + 1, k, l => by rw [khN, khN, v_khN, v_f, v_d4, v_d4, List.map_drop]
theorem v_kh (k l) : V4 ρ (kh (tP o) k l) = kh (kL ρ.c) (V4 ρ k) (l.map (·.v ρ)) := by rw [kh, kh, List.length_map, v_khN]
theorem v_lo (x) : VL ρ (lo x) = lo (V4 ρ x) := rfl
theorem v_th (k l) : VL ρ (th (tP o) k l) = th (kL ρ.c) (V4 ρ k) (l.map (·.v ρ)) := by rw [th, th, ← v_kh]; rfl
theorem v_ad (t l r) : (ad (tP o) t l r).v ρ = ad (kL ρ.c) t l r := by rw [ad, ad, v_x]; exact congrArg _ (v_own ..)
theorem v_flat (l) : (flat l).map (·.v ρ) = flat (l.map (VL ρ)) := by simp [flat, List.map_flatMap, List.flatMap_map]
theorem v_climb (k) {a a'} (h : ∀ j b, VL ρ (a j b) = a' j (b.map (VB ρ))) : ∀ bs ss j x,
    V4 ρ (climb (tP o) k a j x bs ss) = climb (kL ρ.c) (V4 ρ k) a' j (V4 ρ x) (bs.map (VB ρ)) (ss.map (VL ρ))
  | [], _, _, _ => by simp [climb]
  | _ :: _, [], _, _ => by simp [climb]
  | b :: bs, s :: ss, j, x => by
    have u := v_sw (ρ := ρ) (o := o) b x.a s.1; have v := v_sw (ρ := ρ) (o := o) b x.b s.2
    simp only [List.map_cons, climb, v_climb k h bs ss, v_kh, ← h, mapD, ← u, ← v]; rfl
theorem v_trees (k a ix) : ∀ l i fb, (trees (tP o) k a ix i fb l).map (VL ρ) = trees (kL ρ.c) (V4 ρ k) a (ix.v ρ) i (fb.map (VB ρ)) (l.map (VT ρ))
  | [], _, _ => rfl
  | t :: l, i, fb => by
    rw [List.map_cons, trees, trees, List.map_cons, v_trees k a ix l, v_lo, v_climb (a' := fun j b => (ix.v ρ, (kL ρ.c).x (ad (kL ρ.c) 6 j (512 * i)) ((kL ρ.c).n 14 b))), v_kh]
    · simp only [List.map_cons, List.map_nil, v_x, v_ad, v_n, List.map_take, List.map_drop]
    · intros; simp only [VL, v_x, v_ad, v_n]
theorem v_fors (k a ib fb f) : V4 ρ (fors (tP o) k a ib fb f) = fors (kL ρ.c) (V4 ρ k) a (ib.map (VB ρ)) (fb.map (VB ρ)) (f.map (VT ρ)) := by
  simp only [fors, v_kh, List.map_cons, v_n, v_flat, v_trees]; rfl
theorem v_msg (k l bs x t) : VL ρ (msg (tP o) k l bs x t) = msg (kL ρ.c) (V4 ρ k) l (bs.map (VB ρ)) (V4 ρ x) (t.v ρ) := by
  simp only [msg, v_th, List.map_cons, v_n, v_ad]; rfl
theorem v_step (k l bs u t c x) : VL ρ (step (tP o) k l bs u t c x) = step (kL ρ.c) (V4 ρ k) l (bs.map (VB ρ)) (VB ρ u) (VB ρ t) (c.v ρ) (VL ρ x) := by
  simp only [step, v_th, List.map_cons, List.map_nil, v_x, v_ad, v_n]
theorem v_up (k l bs e p) : V4 ρ (up (tP o) k l bs e p) = up (kL ρ.c) (V4 ρ k) l (bs.map (VB ρ)) (e.map (VL ρ)) (p.map (VL ρ)) := by
  rw [up, up, v_climb (a' := fun j b => ((kL ρ.c).n 0 b, ad (kL ρ.c) 3 l j)), v_kh]
  · simp only [two, leafI, List.map_cons, v_ad, v_n, v_flat, v_th, List.map_take, List.map_drop]
  · intros; simp only [VL, v_ad, v_n]
theorem back_shape {k} : ∀ ys w bs x, (back ρ k ys w bs x).map (·.path.length) = ys.map (·.path.length) ∧ (back ρ k ys w bs x).all (·.vs.length == 64) = ys.all (·.vs.length == 64)
  | [], _, _, _ => ⟨rfl, rfl⟩
  | y :: r, w, bs, x => by simp only [back, List.map_cons, List.all_cons, back_shape r, opens, List.length_map, List.length_zipIdx, and_self]
theorem van_root {x y} : Van ρ ((zip x2 x y).l.map ("sc.root", ·)) ↔ V4 ρ x = V4 ρ y := by simp [Van, zip, D.l, V4, mapD, BitVec.xor_eq_zero_iff]
theorem walk_ok {k d rt} (hd : d < 2 ^ 64) : ∀ ys w bs x, Van ρ (walkT k d rt ys w bs x) →
    walk ρ.c (V4 ρ k) d (back ρ (V4 ρ k) ys w (bs.map (VB ρ)) (V4 ρ x)) (bs.map (VB ρ)) (V4 ρ x) = some (V4 ρ rt)
  | [], _, _, x, h => congrArg some (van_root.1 h)
  | y :: r, w, bs, x, h => by
    simp only [walkT, Van, List.forall_mem_append] at h
    have e := walk_ok hd r _ _ _ h.2
    have n : ∀ k w bs x, (back ρ k r w bs x).length = r.length := fun _ _ _ _ => by simpa using congrArg List.length (back_shape ..).1
    obtain ⟨s, u⟩ := layer_ok (v_step _ _ _) hd h.1
    simp only [v_msg, v_key, v_up, List.map_drop] at s u e
    simp only [back, walk, n, s, u, ite_true, List.length_map, e]
theorem v_bits (x) : (bitsTm x).map (VB ρ) = bitsOf (x.v ρ) := by
  rw [bitsTm, bitsOf, List.map_map]
  refine List.map_congr_left fun j h => ?_
  simp [VB, v_out, sem, List.getD_eq_getElem?_getD, List.mem_range.1 h]
theorem v_draw (S k ak m r) : let h := digest tL k ak m r
    draw S (digest (kL ρ.c) (V4 ρ k) (V4 ρ ak) (V4 ρ m) (V4 ρ r)) = (((bitsTm h.a).take S.hs.sum).map (VB ρ), ([h.b, h.c, h.d].flatMap bitsTm).map (VB ρ)) := by
  have : digest (kL ρ.c) (V4 ρ k) (V4 ρ ak) (V4 ρ m) (V4 ρ r) = V4 ρ (digest tL k ak m r) := by simp only [digest, v_kh]; rfl
  simp only [this, draw, List.flatMap_cons, List.flatMap_nil, List.map_append, v_bits, List.map_nil, List.map_take]; rfl
theorem v_mid (S p) : key (kL ρ.c) S (V4 ρ p) = V4 ρ (key tL S p) := by rw [key, key, v_f]; rfl
theorem sound (S : Set) (ak m : D Tm) (w : Wit) (hd : S.d < 2 ^ 64) (hs : w.shape S) (h : ∀ z ∈ zeros S ak m w, z.2.v ρ = 0) :
    verify ρ.c S (V4 ρ ak) (V4 ρ m) (w.sig ρ S (V4 ρ ak) (V4 ρ m)) = true := by
  have e := walk_ok hd _ _ _ _ h
  simp only [Sig.shape, Bool.and_eq_true, beq_iff_eq] at hs
  simp only [verify, Wit.sig, v_mid, v_draw, Sig.shape, Bool.and_eq_true, beq_iff_eq, back_shape]
  exact ⟨⟨⟨by simpa [Function.comp_def] using hs.1.1, hs.1.2⟩, hs.2⟩, by rwa [v_fors] at e⟩
theorem vars_shape (S : Set) : (vars S).shape S := by
  have : ∀ l o, (lays o l).map (·.path.length) = l ∧ (lays o l).all (·.vs.length == 64) := fun l => by
    induction l with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons h l ih => intro o; simp only [lays, List.map_cons, List.all_cons, ih]; simp [vs]
  simp only [Sig.shape, vars, this]; simp [vs, Function.comp_def]
/-- variables that meet the row decode to a signature that the verifier accepts -/
theorem met_verify (S : Set) (hd : S.d < 2 ^ 64) {c : Cf} {k m : Dg} {σ} (h : (stm S).Met c (k.l ++ m.l) σ) : verify c S k m (sigOf S c σ) = true := by
  have e : V4 ⟨σ, c, fun _ _ => []⟩ ⟨vr 0, vr 1, vr 2, vr 3⟩ = k ∧ V4 ⟨σ, c, fun _ _ => []⟩ ⟨vr 4, vr 5, vr 6, vr 7⟩ = m := by
    have := h.2; simp only [stm, D.l, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at this
    simp only [V4, mapD, this, and_self]
  have z : ∀ z ∈ named S, z.2.v ⟨σ, c, fun _ _ => []⟩ = 0 := fun z m => h.1 z.2 (List.mem_map_of_mem m)
  have := sound S _ _ (vars S) hd (vars_shape S) z
  rw [← e.1, ← e.2]; exact this
end ChainSigSet
#print axioms ChainSigSet.met_verify
