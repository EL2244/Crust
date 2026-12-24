import LedgerRules.SigLayerOpenings
import LedgerRules.GateRelation
/-! The signature circuit is sound: if its terms vanish, the signature read off the variables verifies. For any compression function. -/
set_option linter.unusedSimpArgs false
namespace ByteSigSet
open TowerField RowChecker Leaf CompiledCircuits LedgerRules.ChainCircuits
variable {ρ : Env}
theorem v_pin (a x) : (pin a x).v ρ = x.v ρ := by simp [pin, v_dot, dotK]
theorem v_own (o i x) : (own o i x).v ρ = x.v ρ := by unfold own; split <;> simp [v_ap, sem, pin, dotK, xc]
theorem v_key (a k) : V4 ρ (mapD (pin a) k) = V4 ρ k := by simp only [V4, mapD, v_pin]
variable {o : Option (Tm × K)}
theorem v_n (i b) : ((tP o).n i b).v ρ = (kL ρ.c).n i (b.map (VB ρ)) := by simp only [tP, kL, v_own, v_ap, sem, List.getD_cons_zero, bits_ok]
theorem v_x (a b) : ((tP o).x a b).v ρ = (kL ρ.c).x (a.v ρ) (b.v ρ) := v_x2 ..
theorem v_sw (b x y) : VL ρ ((tP o).sw b x y) = (kL ρ.c).sw (VB ρ b) (x.v ρ) (y.v ρ) := by
  by_cases h : b.v ρ = 1#64 <;> simp [tP, kL, VL, VB, h, xc, xl (y.v ρ)]
theorem v_d4 (l j) : V4 ρ (d4 (tP o) l j) = d4 (kL ρ.c) (l.map (·.v ρ)) j := by
  have : ∀ i, (l.getD i ((tP o).c 0)).v ρ = (l.map (·.v ρ)).getD i ((kL ρ.c).c 0) := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
  simp only [d4, V4, mapD, this]
theorem v_f (t n e k p q) : V4 ρ ((tP o).f t n e k p q) = (kL ρ.c).f t n e (V4 ρ k) (V4 ρ p) (V4 ρ q) := by simp only [V4, mapD, tP, CompiledCircuits.outs, v_out]; rfl
theorem v_khN (t e) : ∀ n k l, V4 ρ (khN (tP o) t e n k l) = khN (kL ρ.c) t e n (V4 ρ k) (l.map (·.v ρ))
  | 0, k, l => by rw [khN, khN, v_f, v_d4, v_d4, List.length_map]
  | n + 1, k, l => by rw [khN, khN, v_khN, v_f, v_d4, v_d4, List.map_drop]
theorem v_kh (k l) : V4 ρ (kh (tP o) k l) = kh (kL ρ.c) (V4 ρ k) (l.map (·.v ρ)) := by
  rw [kh, kh, List.length_map]; split
  · rw [v_khN]
  · rw [v_f, v_khN, v_khN, List.map_take, List.map_drop]; rfl
theorem v_th (k l) : VL ρ (th (tP o) k l) = th (kL ρ.c) (V4 ρ k) (l.map (·.v ρ)) := by rw [th, th, ← v_kh]; rfl
theorem v_ad (t l r s) : (ad (tP o) t l r s).v ρ = ad (kL ρ.c) t l r (s.map (VB ρ)) := by rw [ad, ad, v_x, v_n]; rfl
theorem v_flat (l) : (flat l).map (·.v ρ) = flat (l.map (VL ρ)) := by simp [flat, List.map_flatMap, List.flatMap_map]
theorem v_climb (k) {a a'} (h : ∀ j b, VL ρ (a j b) = a' j (b.map (VB ρ))) : ∀ bs ss j x,
    VL ρ (climb (tP o) k a j x bs ss) = climb (kL ρ.c) (V4 ρ k) a' j (VL ρ x) (bs.map (VB ρ)) (ss.map (VL ρ))
  | [], _, _, _ => by simp [climb]
  | _ :: _, [], _, _ => by simp [climb]
  | b :: bs, s :: ss, j, x => by simp only [List.map_cons, climb, v_climb k h bs ss, v_th, ← h, ← v_sw (o := o)]; rfl
theorem v_trees (k a ix s) : ∀ l i fb, (trees (tP o) k a ix s i fb l).map (VL ρ) = trees (kL ρ.c) (V4 ρ k) a (ix.v ρ) (s.map (VB ρ)) i (fb.map (VB ρ)) (l.map (VT ρ))
  | [], _, _ => rfl
  | t :: l, i, fb => by
    rw [List.map_cons, trees, trees, List.map_cons, v_trees k a ix s l, v_climb (a' := fun j b => (ix.v ρ, (kL ρ.c).x (ad (kL ρ.c) 6 j (512 * i) (s.map (VB ρ))) ((kL ρ.c).n 14 b))), v_th]
    · simp only [List.map_cons, List.map_nil, v_x, v_ad, v_n, List.map_take, List.map_drop]
    · intros; simp only [VL, v_x, v_ad, v_n]
theorem v_up (k l bs s e p) : VL ρ (up (tP o) k l bs s e p) = up (kL ρ.c) (V4 ρ k) l (bs.map (VB ρ)) (s.map (VB ρ)) (e.map (VL ρ)) (p.map (VL ρ)) := by
  rw [up, up, v_climb (a' := fun j b => ((kL ρ.c).n 0 b, ad (kL ρ.c) 3 l j (s.map (VB ρ)))), v_th]
  · simp only [List.map_cons, v_ad, v_n, v_flat]
  · intros; simp only [VL, v_ad, v_n]
theorem back_shape {k sb} : ∀ ys w bs x, (back ρ k sb ys w bs x).map (·.path.length) = ys.map (·.path.length) ∧ (back ρ k sb ys w bs x).all (·.vs.length == 63) = ys.all (·.vs.length == 63)
  | [], _, _, _ => ⟨rfl, rfl⟩
  | y :: r, w, bs, x => by simp only [back, List.map_cons, List.all_cons, back_shape r, opens, List.length_map, List.length_zipIdx, and_self]
theorem walk_ok {k d sb rt} (hd : d < 2 ^ 64) : ∀ ys w bs x, Van ρ (walkT k d sb rt ys w bs x) →
    walk ρ.c (V4 ρ k) d (sb.map (VB ρ)) (back ρ (V4 ρ k) (sb.map (VB ρ)) ys w (bs.map (VB ρ)) (VL ρ x)) (bs.map (VB ρ)) (VL ρ x) = some (VL ρ rt)
  | [], _, _, x, h => by simpa [walkT, back, walk, Van, VL, BitVec.xor_eq_zero_iff] using h
  | y :: r, w, bs, x, h => by
    simp only [walkT, Van, List.forall_mem_append] at h
    have e := walk_ok hd r _ _ _ h.2
    have n : ∀ k sb w bs x, (back ρ k sb r w bs x).length = r.length := fun _ _ _ _ _ => by simpa using congrArg List.length (back_shape ..).1
    obtain ⟨s, u⟩ := layer_ok (g := step (kL ρ.c) (V4 ρ k) r.length (List.map (VB ρ) _) (List.map (VB ρ) _))
      (fun _ _ _ _ => by simp only [step, v_th, v_key, List.map_cons, List.map_nil, v_x, v_ad, v_n]; rfl) hd h.1
    simp only [msg, v_th, v_key, List.map_cons, List.map_nil, v_ad, v_n, v_up, apply_ite (List.map (VB ρ)), List.map_drop] at s u e
    simp only [back, walk, n, msg, s, u, ite_true, List.length_map, e]
theorem v_bits (x) : (bitsTm x).map (VB ρ) = bitsOf (x.v ρ) := by
  rw [bitsTm, bitsOf, List.map_map]
  refine List.map_congr_left fun j h => ?_
  simp [VB, v_out, sem, List.getD_eq_getElem?_getD, List.mem_range.1 h]
theorem sound (S : Set) (ak m : D Tm) (w : Wit) (hd : S.d < 2 ^ 64) (hs : w.shape S) (h : ∀ z ∈ zeros S ak m w, z.2.v ρ = 0) :
    verify ρ.c S (V4 ρ ak) (V4 ρ m) (w.sig ρ S (V4 ρ ak) (V4 ρ m)) = true := by
  simp only [zeros, List.forall_mem_append, List.forall_mem_map, Sig.shape, Bool.and_eq_true, beq_iff_eq] at h hs
  have e := walk_ok hd _ _ _ _ h.2
  have k : V4 ρ (key tL S ak) = key (kL ρ.c) S (V4 ρ ak) := v_f ..
  have dg : ∀ z, digest (kL ρ.c) (key (kL ρ.c) S (V4 ρ ak)) S (V4 ρ ak) (V4 ρ m) ⟨w.slot.map (VB ρ), mapD (·.v ρ) w.r, w.ctr.v ρ, w.fors.map (VT ρ), z⟩ = V4 ρ (digest tL (key tL S ak) S ak m w.toSig) := fun _ => by
    simp only [digest, v_kh, List.map_cons, v_ad, k, List.map_append, List.map_take]; rfl
  have b : ∀ y : D Tm, [(V4 ρ y).b, (V4 ρ y).c, (V4 ρ y).d].flatMap bitsOf = ([y.b, y.c, y.d].flatMap bitsTm).map (VB ρ) := fun y => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, v_bits, List.map_nil]; rfl
  simp only [verify, Wit.sig, dg, b, Sig.shape, Bool.and_eq_true, beq_iff_eq, ← List.map_take, ← List.map_drop, back_shape]
  refine ⟨⟨⟨⟨⟨by simp [hs.1.1.1], by simpa [Function.comp_def] using hs.1.1.2⟩, hs.1.2⟩, hs.2⟩, ?_⟩, ?_⟩
  · simp only [List.all_map, List.all_eq_true]; intro x a; simp [VB, h.1 x a]
  · simp only [fors, v_th, List.map_cons, v_n, v_ad, v_flat, v_trees, k, List.map_take (f := VB ρ) (l := bitsTm _), v_bits] at e
    exact e
theorem vars_shape (S : Set) : (vars S).shape S := by
  have : ∀ l o, (lays o l).map (·.path.length) = l ∧ (lays o l).all (·.vs.length == 63) := fun l => by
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
end ByteSigSet
#print axioms ByteSigSet.met_verify
