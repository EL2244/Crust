import LedgerRules.SigWordsLayerOpen
/-! The signature circuit is sound: if its terms vanish, the signature read off the variables verifies. For any compression function. -/
set_option linter.unusedSimpArgs false
namespace WordSigSet
open TowerField RowChecker Leaf CompiledCircuits LedgerRules.ChainCircuits
open ChainSigSet (Van VB kL tP tL kh ad pin bitsTm bitsOf v_key v_n v_x v_sw v_kh v_ad v_bits v_band van_root)
variable {ρ : Env} {o : Option Tm}
abbrev VW (ρ : Env) (l : List Tm) : List K := l.map (·.v ρ)
theorem v_th (k l) : VL ρ (th (tP o) k l) = th (kL ρ.c) (V4 ρ k) (VW ρ l) := by rw [th, th, ← v_kh]; rfl
theorem v_flat (l) : VW ρ (flat l) = flat (l.map (VL ρ)) := by simp [VW, flat, List.map_flatMap, List.flatMap_map]
theorem v_pair (a b x s) : VW ρ (pair (tP o) a b x s) = pair (kL ρ.c) (VP ρ a) (VB ρ b) (VL ρ x) (VL ρ s) := by
  simp only [pair, ← v_sw (ρ := ρ) (o := o)]; rfl
theorem v_climb (k) {a a'} (h : ∀ j b, VP ρ (a j b) = a' j (b.map (VB ρ))) : ∀ bs ss j w,
    VW ρ (climb (tP o) k a j w bs ss) = climb (kL ρ.c) (V4 ρ k) a' j (VW ρ w) (bs.map (VB ρ)) (ss.map (VL ρ))
  | [], _, _, _ => by simp [climb]
  | _ :: _, [], _, _ => by simp [climb]
  | b :: bs, s :: ss, j, x => by simp only [List.map_cons, climb, v_climb k h bs ss, v_pair, v_th, h]
theorem v_trees (k a ix) : ∀ l i fb, (trees (tP o) k a ix i fb l).map (VW ρ) = trees (kL ρ.c) (V4 ρ k) a (ix.v ρ) i (fb.map (VB ρ)) (l.map (VT ρ))
  | [], _, _ => rfl
  | t :: l, i, fb => by
    rw [List.map_cons, trees, trees, List.map_cons, v_trees k a ix l, VW, List.map_drop, ← VW, v_climb (a' := fun j b => (ix.v ρ, (kL ρ.c).x (ad (kL ρ.c) 6 j (1024 * i)) ((kL ρ.c).n 14 b)))]
    · simp only [VW, List.map_cons, List.map_nil, v_x, v_ad, v_n, List.map_take, List.map_drop]
    · intros; simp only [VP, v_x, v_ad, v_n]
theorem v_fors (k a ib fb f) : VW ρ (fors (tP o) k a ib fb f) = fors (kL ρ.c) (V4 ρ k) a (ib.map (VB ρ)) (fb.map (VB ρ)) (f.map (VT ρ)) := by
  have : ∀ r t, VW ρ (keyI (tP o) ib r t) = keyI (kL ρ.c) (ib.map (VB ρ)) r (t.map (VW ρ)) := fun _ _ => by simp only [VW, keyI, List.map_cons, v_n, v_ad, List.map_flatten]
  rw [fors, fors, halves, halves, VW, List.map_cons, List.map_cons, ← VW, v_flat]
  simp only [List.map_cons, List.map_nil, v_th, this, List.map_take, List.map_drop, v_trees, v_n]; rfl
theorem v_msgI (l bs x t) : (msgI (tP o) l bs x t).map (·.v ρ) = msgI (kL ρ.c) l (bs.map (VB ρ)) (VW ρ x) (t.v ρ) := by
  simp only [msgI, List.map_cons, v_n, v_ad, v_x, List.map_drop]
theorem v_step (k l bs u t c x) : VL ρ (step (tP o) k l bs u t c x) = step (kL ρ.c) (V4 ρ k) l (bs.map (VB ρ)) (VB ρ u) (VB ρ t) (VP ρ c) (VL ρ x) := by
  simp only [step, v_th, VW, List.map_cons, List.map_nil, v_x, v_ad, v_n]
theorem v_up (k l bs e p) : VW ρ (up (tP o) k l bs e p) = up (kL ρ.c) (V4 ρ k) l (bs.map (VB ρ)) (e.map (VL ρ)) (p.map (VL ρ)) := by
  rw [up, up, v_climb (a' := fun j b => ((kL ρ.c).n 0 b, ad (kL ρ.c) 3 l j))]
  · have := @v_flat ρ
    simp only [VW] at this
    simp only [VW, two, one, List.map_cons, List.map_nil, List.map_append, v_ad, v_n, this, v_th, List.map_take, List.map_drop]
  · intros; simp only [VP, v_ad, v_n]
theorem back_shape {k v d n} : ∀ ys w bs x, (back ρ k v d ys w bs x).map (·.path.length) = ys.map (·.path.length) ∧ (back ρ k v d ys w bs x).all (·.vs.length == n) = ys.all (·.vs.length == n) ∧
    (back ρ k v d ys w bs x).map (·.ctr) = VW ρ (ys.map (·.ctr))
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | y :: r, w, bs, x => by simp only [back, List.map_cons, List.all_cons, back_shape (n := n) r, opens, List.length_map, List.length_zipIdx, and_self]
theorem v_y {v} (hv : v ≤ 80) (k i l bs x t) : V4 ρ (putT v i (cutT v (kh (tP o) (mapD (pin t) k) (msgI (tP o) l bs x t)))) =
    put v (ρ.v i = 1) (ρ.v (i + 1) = 1) (cut v (kh (kL ρ.c) (V4 ρ k) (msgI (kL ρ.c) l (bs.map (VB ρ)) (VW ρ x) (t.v ρ)))) := by rw [v_put, v_cut hv, v_kh, v_key, v_msgI]
theorem walk_ok {k v d rt} (hd : d < 2 ^ 64) (hv : v ≤ 80) : ∀ ys w bs x, Van ρ (walkT k v d rt ys w bs x) →
    walk ρ.c (V4 ρ k) v d (back ρ (V4 ρ k) v d ys w (bs.map (VB ρ)) (VW ρ x)) (bs.map (VB ρ)) (VW ρ x) = some (V4 ρ rt)
  | [], _, _, x, h => congrArg some ((v_kh ..).symm.trans (van_root.1 h))
  | y :: r, w, bs, x, h => by
    simp only [walkT, Van, List.forall_mem_append] at h
    have e := walk_ok hd hv r _ _ _ h.2
    have n : ∀ k w bs x, (back ρ k v d r w bs x).length = r.length := fun _ _ _ _ => by simpa using congrArg List.length (back_shape (n := 0) ..).1
    obtain ⟨s, u⟩ := layer_ok (v_step _ _ _) hd hv (by rw [v_y hv]; exact (put_ok hv (cut_low ..) _ _).1.le (by omega)) h.1
    rw [v_y hv] at s u; have t := put_slack hv (cut_low ..) s; rw [t, ← msg] at s u
    simp only [v_key, v_up, List.map_drop] at u e
    simp only [back, walk, n, s, u, ite_true, List.length_map, e]
theorem v_draw (S k m r) : let h := digT k m r
    draw S (digest ρ.c (V4 ρ k) (V4 ρ m) (V4 ρ r)) = (((bitsTm (.out 0 h)).take S.hs.sum).map (VB ρ), ([Tm.out 1 h, .out 2 h, .out 3 h, .out 4 h].flatMap bitsTm).map (VB ρ)) := by
  simp only [draw, List.flatMap_cons, List.flatMap_nil, List.map_append, v_bits, List.map_nil, List.map_take, digT, v_out, D.l, List.cons_append, List.nil_append, List.map_cons, v_x2]; rfl
theorem v_mid (S p) : key (kL ρ.c) S (V4 ρ p) = V4 ρ (key tL S p) := ChainSigSet.v_mid ..
theorem v_zb (S : Set) (f : α → β) (l) : zb S (l.map f) = (zb S l).map f := by simp only [zb, List.map_take, List.map_drop]
theorem sound (S : Set) (ak m : D Tm) (w : Wit) (hd : S.d < 2 ^ 64) (hv : S.v ≤ 80) (hs : w.shape S) (h : ∀ z ∈ zeros S ak m w, z.2.v ρ = 0) :
    verify ρ.c S (V4 ρ ak) (V4 ρ m) (w.sig ρ S (V4 ρ m)) = true := by
  simp only [zeros, List.forall_mem_append, List.forall_mem_map, v_band, v_cs] at h
  have e := walk_ok hd hv _ _ _ _ h.2.2
  simp only [Sig.shape, Bool.and_eq_true, beq_iff_eq] at hs
  simp only [verify, Wit.sig, v_mid, v_draw, Sig.shape, Sig.ctrs, Bool.and_eq_true, beq_iff_eq, back_shape (n := S.v), v_zb]
  refine ⟨⟨⟨⟨⟨by simpa [Function.comp_def] using hs.1.1, hs.1.2⟩, hs.2⟩, ?_⟩, ?_⟩, by rwa [v_fors] at e⟩
  · exact List.all_eq_true.2 (List.forall_mem_map (l := w.ctrs) (f := (·.v ρ)) |>.2 fun x a => beq_iff_eq.2 (h.1 x a))
  · exact List.all_eq_true.2 (List.forall_mem_map.2 fun x a => by simp [VB, h.2.1 x a])
theorem vars_shape (S : Set) : (vars S).shape S := by
  have : ∀ l o, (lays S.v o l).map (·.path.length) = l ∧ (lays S.v o l).all (·.vs.length == S.v) := fun l => by
    induction l with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons h l ih => intro o; simp only [lays, List.map_cons, List.all_cons, ih]; simp [vs]
  simp only [Sig.shape, vars, this]; simp [vs, Function.comp_def]
/-- variables that meet the row decode to a signature that the verifier accepts -/
theorem met_verify (S : Set) (hd : S.d < 2 ^ 64) (hv : S.v ≤ 80) {c : Cf} {k m : Dg} {σ} (h : (stm S).Met c (k.l ++ m.l) σ) : verify c S k m (sigOf S c σ) = true := by
  have e : V4 ⟨σ, c, fun _ _ => []⟩ ⟨vr 0, vr 1, vr 2, vr 3⟩ = k ∧ V4 ⟨σ, c, fun _ _ => []⟩ ⟨vr 4, vr 5, vr 6, vr 7⟩ = m := by
    have := h.2; simp only [stm, D.l, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at this
    simp only [V4, mapD, this, and_self]
  have z : ∀ z ∈ named S, z.2.v ⟨σ, c, fun _ _ => []⟩ = 0 := fun z m => h.1 z.2 (List.mem_map_of_mem m)
  have := sound S _ _ (vars S) hd hv (vars_shape S) z
  rw [← e.1, ← e.2]; exact this
end WordSigSet
#print axioms WordSigSet.met_verify
