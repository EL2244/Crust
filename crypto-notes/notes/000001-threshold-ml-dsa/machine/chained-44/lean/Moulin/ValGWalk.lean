import Moulin.ValGBase
/-! The rounds of key generation as values. -/
namespace Threshold.Moulin.Val.G
open E2E hiding Vec Head
open Lean.Grind Fields MM MM.Pg Threshold.JPf
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] forN lessAll Pg.sum List.range

theorem segV_congr {β β' π π' : Nat → FP} (bd : Nat) (h : ∀ t, t < 34 → β t = β' t) (h' : ∀ d, d < 17 → π d = π' d) :
    segV β π bd 17 = segV β' π' bd 17 := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp only [segV, digV] <;>
    rw [h _ (by omega), h (2 * (17 - 1 - k) + 1) (by omega), h' _ (by omega)]
theorem num_val {σ : Pl → FP} {β : Nat → A FP} {f : Nat → FP} {n : Nat} (h : ∀ t, t < n → (β t).eval σ = f t) : (Pg.num β n).eval σ = numV f n := by
  rw [Pg.num, eval_sum]; exact lsum_congr fun t ht => by rw [eval_smul, h t (List.mem_range.1 ht)]
theorem slot_val {σ : Pl → FP} {a : Nat → A FP} {f : Nat → FP} (k : Nat) (h : ∀ t, t < 256 → (a t).eval σ = f t) :
    (Pg.slot realC.ω k a).eval σ = slotV k f := by
  rw [Pg.slot, eval_sum]; exact lsum_congr fun t ht => by rw [eval_smul, h t (List.mem_range.1 ht)]; rfl
theorem pick_congr {g g' : Nat → FP} (h : ∀ c, c < 92 → g c = g' c) (n : Nat) : pick g n = pick g' n := by
  unfold pick
  rw [List.filter_congr (q := fun c => decide (g' c = 1)) fun c hc => by rw [h c (List.mem_range.1 hc)]]
theorem pairNo_congr {g g' : Nat → FP} (h : ∀ c, c < 3550 → g c = g' c) (n : Nat) : pairNo g n = pairNo g' n := by
  unfold pairNo
  rw [List.filter_congr (q := fun c => decide (g' c = 0)) fun c hc => by rw [h c (List.mem_range.1 hc)]]
theorem lau_val {σ : Pl → FP} {γ : Nat → A FP} {v : Nat → FP} (h : ∀ k, k < 325 → (γ k).eval σ = v k) (m : Nat) :
    (lau realC γ m).eval σ = lauV v m := by
  rw [lau, eval_smul, eval_sum, lauV]
  refine congrArg _ (lsum_congr fun k hk => ?_)
  have := List.mem_range.1 hk
  rw [eval_smul, h _ (by omega)]; rfl
theorem gam_val {σ : Pl → FP} {γ : Nat → A FP} {v : Nat → FP} (h : ∀ k, k < 325 → (γ k).eval σ = v k) (m : Nat) :
    (gam realC γ m).eval σ = foldV v m := by
  rw [gam, eval_add, eval_smul, lau_val h, lau_val h, foldV]
  generalize lauV v m = x, lauV v (m + 392) = y
  grind

variable (s : Val → FP) (z : Nat → FP) (E : Tab)
abbrev sig : Pl → FP := fun p => s (keygenPlace p)
abbrev lessPart (T : Nat → SV) (g m a t p : Nat) : Prop :=
  Part (sig s) E (fun j => ([stepP (T (j / g)) (j % g)], 0, some .W)) (some .W) (cnt3 a 2373 0) t p (m * g) 1
noncomputable def gam2V (j : Nat) : FP := if j < 63 then gamV s z (127 - j) else 0
/-- The segments of the log, and the outputs. -/
structure Facts (o : KeyOut FP) : Prop where
  f4a : Part (sig s) E (fun j => ([(bitV s z (3 * j + 2), bitV s z (3 * j) + bitV s z (3 * j + 1))], 0, none)) none (cnt3 0 0 0) 13778 13778 3550 1
  f4b : Part (sig s) E (fun d => ([(bitV s z (10650 + (2 * d + 1)), bitV s z (10650 + 2 * d))], 0, some .W)) (some .W) (cnt3 0 0 0) 17328 17328 1564 1
  f5a : Part (sig s) E (fun i => ([], sK s z i, some .O)) (some .O) (cnt3 1564 0 0) 18892 18892 2048 0
  f5b : Part (sig s) E (fun k => ((List.range 8).map fun b => (gHalf b * slotK s z b k, slotK s z b ((648 - k) % 648)), 0, some .O)) (some .O)
    (cnt3 1564 2048 0) 20940 18892 325 8
  f5c : Part (sig s) E (fun k => ((List.range 4).map fun b => (slotK s z b k, slotK s z b ((648 - k) % 648)), 0, some .W)) (some .W)
    (cnt3 1564 2373 0) 21265 21492 325 4
  f5d : lessPart s E (less1 s z · 0) 16 92 1889 21590 22792
  f6a : Part (sig s) E (fun j => ([(gamV s z (j + 1), gamV s z (j + 1)), (gam2V s z j, gam2V s z j)], 0, some .W)) (some .W)
    (cnt3 3361 2373 0) 23062 24264 64 2
  f6b : Part (sig s) E (fun _ => ((List.range 127).map fun j => (gamW s z (j + 1), gamW s z (j + 1)), 0, some .W)) (some .W)
    (cnt3 3425 2373 0) 23126 24392 1 127
  f6c : lessPart s E (less1 s z · 1) 8 92 3426 23127 24519
  f7 : lessPart s E (less1 s z · 2) 4 92 4162 23863 25255
  f8 : lessPart s E (less1 s z · 3) 2 92 4530 24231 25623
  f9 : lessPart s E (less1 s z · 4) 1 92 4714 24415 25807
  f10 : Part (sig s) E (fun c => ([], (less1 s z c 5).1 0, none)) none (cnt3 4806 2373 0) 24507 25899 92 0
  f11 : Part (sig s) E (fun n => ([], testV s z n + numV (candK s z (pickK z n)) 34, none)) none (cnt3 4806 2373 0) 24599 25899 73 0
  f12 : lessPart s E (less2 s z · 0) 16 146 4806 24672 25899
  f13 : lessPart s E (less2 s z · 1) 8 146 7142 27008 28235
  f14 : lessPart s E (less2 s z · 2) 4 146 8310 28176 29403
  f15 : lessPart s E (less2 s z · 3) 2 146 8894 28760 29987
  f16a : Part (sig s) E (fun _ => ((List.range 74).map fun k => bitK (less2 s z · 4) (74 * 0 + k), ltK (less2 s z · 4) 0 + indK z 0, some .O)) (some .O)
    (cnt3 9186 2373 0) 29052 30279 1 74
  f16b : Part (sig s) E (fun _ => ((List.range 72).map fun k => bitK (less2 s z · 4) (74 * 1 + k), ltK (less2 s z · 4) 1 + indK z 1, some .O)) (some .O)
    (cnt3 9186 2374 0) 29053 30353 1 72
  os : ∀ i, i < 2048 → (o.s i).eval (sig s) = outK s z i (18892 + i)
  oγ : ∀ j, (gam realC o.γ j).eval (sig s) = gamV s z j
  ob : ∀ n, n < 2 → (o.bit n).eval (sig s) = outK s z (2373 + n) (29052 + n)

theorem slotP_val {sq y : Nat → FP} (hw : ∀ i, i < 2048 → (sW realC sq y i).eval (sig s) = sK s z i) {n : Nat} (hn : n ≤ 8) (w : Nat → FP) (k : Nat) :
    pv (sig s) (slotP realC sq y n w k) = (List.range n).map fun b => (w b * slotK s z b k, slotK s z b ((648 - k) % 648)) := by
  rw [pv, slotP, List.map_map]
  refine List.map_congr_left fun b hb => ?_
  have := List.mem_range.1 hb
  simp only [Function.comp, eval_smul]
  rw [slot_val k fun n hn => hw _ (by omega), slot_val _ fun n hn => hw _ (by omega)]; rfl
theorem tested_val {γ γ' x : Nat → A FP} {y : A FP} (h1 : (gam realC γ 0).eval (sig s) = gamV s z 0) (h2 : (gam realC γ' 0).eval (sig s) = gamW s z 0)
    (hx : ∀ j, j < 64 → (x j).eval (sig s) = xK s z j) (hy : y.eval (sig s) = xK s z 64) (n : Nat) :
    (tested realC γ γ' x y n).eval (sig s) = testV s z n := by
  unfold tested testV
  by_cases a : n = 0
  · rw [if_pos a, if_pos a, h1]
  rw [if_neg a, if_neg a]
  by_cases b : n < 65
  · rw [if_pos b, if_pos b, hx _ (by omega)]
  rw [if_neg b, if_neg b]
  by_cases c : n < 70
  · rw [if_pos c, if_pos c, eval_sum]
    refine lsum_congr fun j hj => hx _ ?_
    have := List.mem_range.1 hj
    split at this <;> omega
  rw [if_neg c, if_neg c]
  by_cases d : n = 70
  · rw [if_pos d, if_pos d, eval_sum]
    exact lsum_congr fun j hj => hx _ (List.mem_range.1 hj)
  rw [if_neg d, if_neg d]
  by_cases e : n = 71
  · rw [if_pos e, if_pos e, h2]
  · rw [if_neg e, if_neg e, hy]

theorem walk {o : KeyOut FP} (h : Go (sig s) E z (keygen realC) o 0 0 (cnt3 0 0 0)) : Facts s z E o := by
  have u1 : ∀ {x : Nat → FP × FP} {l : Nat → FP} {k : Option Pg.Kind} {n : Nat} j, j < n → ([x j], l j, k).1.length = 1 ∧ ([x j], l j, k).2.2 = k :=
    fun _ _ => ⟨rfl, rfl⟩
  have u0 : ∀ {l : Nat → FP} {k : Option Pg.Kind} {n : Nat} j, j < n → (([] : List (FP × FP)), l j, k).1.length = 0 ∧ (([] : List (FP × FP)), l j, k).2.2 = k :=
    fun _ _ => ⟨rfl, rfl⟩
  unfold keygen at h
  -- round 3
  obtain ⟨w, h⟩ := h.round
  obtain ⟨-, e, h⟩ := h.last ((LVal.each (r := fun i => ⟨⟨[(var (.src i), var (.src i))], cst 0⟩, none⟩) 13778 fun _ => rfl).congr rfl
    (v' := fun j => ([(s (.inl j), s (.inl j))], 0, none)) fun j _ => by
      simp only [rval, pv, List.map_cons, List.map_nil, eval_var, eval_cst]; rfl) 1 none u1 13778 13778 (cnt3 0 0 0)
  have hsq : ∀ n, n < 13778 → (squares 13778).k w n = z n := fun n hn => by
    have := e n hn
    rw [Nat.zero_add] at this
    rw [squares, each_k (fun _ => rfl) w hn]
    exact congrArg Aff.c this
  generalize (squares 13778).k w = sq at h hsq
  have hb : ∀ n, n < 13778 → (bitW realC sq n).eval (sig s) = bitV s z n := fun n hn => by
    simp only [bitW, sign, eval_smul, eval_add, eval_cst, eval_var, hsq n hn]; rfl
  -- round 4
  obtain ⟨w, h⟩ := h.round
  have va := (LVal.each (σ := sig s) (f := fun j => reveal [(bitW realC sq (3 * j + 2), add (bitW realC sq (3 * j)) (bitW realC sq (3 * j + 1)))] (cst 0))
    (r := fun j => ⟨⟨[(bitW realC sq (3 * j + 2), add (bitW realC sq (3 * j)) (bitW realC sq (3 * j + 1)))], cst 0⟩, none⟩) 3550 fun _ => rfl).congr rfl
    (v' := fun j => ([(bitV s z (3 * j + 2), bitV s z (3 * j) + bitV s z (3 * j + 1))], 0, none)) fun j hj => by
      simp only [rval, pv, List.map_cons, List.map_nil, eval_cst, eval_add]; rw [hb _ (by omega), hb _ (by omega), hb _ (by omega)]
  obtain ⟨f4a, ea, h⟩ := h.step va 1 _ u1 3550 17328 17328 (cnt3 0 0 0)
  obtain ⟨f4b, eb, h⟩ := h.last ((LVal.each (r := fun d => ⟨⟨[(bitW realC sq (10650 + (2 * d + 1)), bitW realC sq (10650 + 2 * d))], cst 0⟩, some .W⟩)
    1564 fun _ => rfl).congr rfl (v' := fun d => ([(bitV s z (10650 + (2 * d + 1)), bitV s z (10650 + 2 * d))], 0, some .W)) fun j hj => by
      simp only [rval, pv, List.map_cons, List.map_nil, eval_cst]; rw [hb _ (by omega), hb _ (by omega)]) 1 _ u1 18892 18892 (cnt3 1564 0 0)
  have hy : ∀ j, j < 3550 → ((kg4 realC sq).k w).1 j = z (13778 + j) := fun j hj => by
    have := ea j hj
    rw [Nat.zero_add] at this
    exact (each_k (fun _ => rfl) w hj).trans (congrArg Aff.c this)
  have hp : ∀ d, d < 1564 → (((kg4 realC sq).k w).2 d).eval (sig s) = wireK s z d (17328 + d) := fun d hd => by
    rw [show ((kg4 realC sq).k w).2 d = w (3550 + d) from (each_k (fun _ => rfl) _ hd).trans (congrArg (fun n => w (n + d)) va.1), eb d hd, wire_val]
    simp only [mv, cnt3, Nat.zero_add]; rfl
  generalize (kg4 realC sq).k w = r4 at h hy hp
  have hc : ∀ c bd, c < 92 → ev (sig s) (segInit (cand realC sq c) (piC r4.2 c) bd 17) = segV (candK s z c) (piK s z c) bd 17 := fun c bd hc => by
    rw [seg_ev]
    exact segV_congr bd (fun t ht => hb _ (by omega)) fun d hd => (hp _ (by omega)).trans (by simp only [piK, Nat.add_assoc])
  have ht : ∀ n, (trit realC sq (pairNo r4.1 n)).eval (sig s) = tritV s z (pairK z n) := fun n => by
    have l := pairNo_lt r4.1 n
    rw [show pairK z n = pairNo r4.1 n from (pairNo_congr hy n).symm, trit, eval_add, eval_add, eval_add, eval_smul, eval_smul, eval_cst,
      hb _ (by omega), hb _ (by omega), hb _ (by omega), tritV]
  have hw : ∀ i, i < 2048 → (sW realC sq r4.1 i).eval (sig s) = sK s z i := fun i _ => by
    rw [sW, ht]; rfl
  -- round 5
  obtain ⟨w, h⟩ := h.round
  have va := (LVal.each (σ := sig s) (f := fun i => mul .O [] (sW realC sq r4.1 i)) (r := fun i => ⟨⟨[], sW realC sq r4.1 i⟩, some .O⟩) 2048
    fun _ => rfl).congr rfl (v' := fun i => ([], sK s z i, some .O)) fun j hj => by simp only [rval, pv, List.map_nil, hw j hj]
  have vb := (LVal.each (σ := sig s) (f := fun k => mul .O (slotP realC sq r4.1 8 gHalf k) (cst 0))
    (r := fun k => ⟨⟨slotP realC sq r4.1 8 gHalf k, cst 0⟩, some .O⟩) 325 fun _ => rfl).congr rfl
    (v' := fun k => ((List.range 8).map fun b => (gHalf b * slotK s z b k, slotK s z b ((648 - k) % 648)), 0, some .O)) fun k _ => by
      simp only [rval, eval_cst, slotP_val s z hw (Nat.le_refl 8)]
  have vc := (LVal.each (σ := sig s) (f := fun k => mul .W (slotP realC sq r4.1 4 (fun _ => 1) k) (cst 0))
    (r := fun k => ⟨⟨slotP realC sq r4.1 4 (fun _ => 1) k, cst 0⟩, some .W⟩) 325 fun _ => rfl).congr rfl
    (v' := fun k => ((List.range 4).map fun b => (slotK s z b k, slotK s z b ((648 - k) % 648)), 0, some .W)) fun k _ => by
      have om : ∀ x : FP, 1 * x = x := fun x => by grind
      simp only [rval, eval_cst, slotP_val s z hw (show 4 ≤ 8 by decide), om]
  obtain ⟨f5a, ea, h⟩ := h.step va 0 _ u0 2048 20940 18892 (cnt3 1564 2048 0)
  obtain ⟨f5b, eb, h⟩ := h.step vb 8 _ (fun _ _ => ⟨by simp, rfl⟩) 2373 21265 21492 (cnt3 1564 2373 0)
  obtain ⟨f5c, ec, h⟩ := h.step vc 4 _ (fun _ _ => ⟨by simp, rfl⟩) 2698 21590 22792 (cnt3 1889 2373 0)
  obtain ⟨f5d, k, h⟩ := h.less (T := (less1 s z · 0)) (fun c hc' => hc c _ hc') 16 23062 24264 3361
  have os : ∀ i, i < 2048 → (((kg5 realC sq r4.1 r4.2).k w).1 i).eval (sig s) = outK s z i (18892 + i) := fun i hi => by
    rw [show ((kg5 realC sq r4.1 r4.2).k w).1 i = w (0 + i) from (each_k (fun _ => rfl) w hi).trans (congrArg w (Nat.zero_add i).symm),
      ea i hi, wire_val]
    simp only [mv, cnt3, Nat.zero_add]; rfl
  have hγ : ∀ i, i < 325 → (((kg5 realC sq r4.1 r4.2).k w).2.1 i).eval (sig s) = outK s z (2048 + i) (20940 + i) := fun i hi => by
    rw [show ((kg5 realC sq r4.1 r4.2).k w).2.1 i = w (2048 + i) from
      (each_k (fun _ => rfl) _ hi).trans (congrArg (fun n => w (n + i)) va.1), eb i hi, wire_val]
    rfl
  have hγ' : ∀ i, i < 325 → (((kg5 realC sq r4.1 r4.2).k w).2.2.1 i).eval (sig s) = wireK s z (1564 + i) (21265 + i) := fun i hi => by
    rw [show ((kg5 realC sq r4.1 r4.2).k w).2.2.1 i = w (2373 + i) from
      (each_k (fun _ => rfl) _ hi).trans (congrArg w (by have := va.1; have := vb.1; show _ + (_ + i) = _; omega)), ec i hi, wire_val]
    rfl
  have hs : ∀ c, c < 92 → ev (sig s) (((kg5 realC sq r4.1 r4.2).k w).2.2.2 c) = less1 s z c 1 :=
    k _ fun j => congrArg w (by have := va.1; have := vb.1; have := vc.1; show _ + (_ + (_ + j)) = _; omega)
  generalize (kg5 realC sq r4.1 r4.2).k w = r5 at h os hγ hγ' hs
  have oγ : ∀ j, (gam realC r5.2.1 j).eval (sig s) = gamV s z j := gam_val hγ
  have oγ' : ∀ j, (gam realC r5.2.2.1 j).eval (sig s) = gamW s z j := gam_val hγ'
  have o2 : ∀ j, (gam2 realC r5.2.1 j).eval (sig s) = gam2V s z j := fun j => by
    unfold gam2 gam2V
    split
    · exact oγ _
    · exact eval_cst ..
  -- rounds 6 to 9
  obtain ⟨w, h⟩ := h.round
  have va := (LVal.each (σ := sig s)
    (f := fun j => mul .W [(gam realC r5.2.1 (j + 1), gam realC r5.2.1 (j + 1)), (gam2 realC r5.2.1 j, gam2 realC r5.2.1 j)] (cst 0))
    (r := fun j => ⟨⟨[(gam realC r5.2.1 (j + 1), gam realC r5.2.1 (j + 1)), (gam2 realC r5.2.1 j, gam2 realC r5.2.1 j)], cst 0⟩, some .W⟩) 64
    fun _ => rfl).congr rfl (v' := fun j => ([(gamV s z (j + 1), gamV s z (j + 1)), (gam2V s z j, gam2V s z j)], 0, some .W)) fun j _ => by
      simp only [rval, pv, List.map_cons, List.map_nil, eval_cst, oγ, o2]
  obtain ⟨f6a, ea, h⟩ := h.step va 2 _ (fun _ _ => ⟨rfl, rfl⟩) 64 23126 24392 (cnt3 3425 2373 0)
  obtain ⟨f6b, eb, h⟩ := h.step ((LVal.one _).congr rfl (v' := fun _ => ((List.range 127).map fun j =>
    (gamW s z (j + 1), gamW s z (j + 1)), 0, some .W)) fun _ _ => by
      simp only [rval, pv, List.map_map, eval_cst, Function.comp_def, oγ']) 127 _ (fun _ _ => ⟨by simp, rfl⟩) 65 23127 24519 (cnt3 3426 2373 0)
  obtain ⟨f6c, k, h⟩ := h.less (T := (less1 s z · 1)) hs 8 23863 25255 4162
  have hx : ∀ j, j < 64 → (((kg6 realC r5.2.1 r5.2.2.1 r5.2.2.2).k w).1 j).eval (sig s) = xK s z j := fun j hj => by
    rw [show ((kg6 realC r5.2.1 r5.2.2.1 r5.2.2.2).k w).1 j = w (0 + j) from
      (each_k (fun _ => rfl) w hj).trans (congrArg w (Nat.zero_add j).symm), ea j hj, wire_val]
    rfl
  have hx' : (((kg6 realC r5.2.1 r5.2.2.1 r5.2.2.2).k w).2.1).eval (sig s) = xK s z 64 := by
    rw [show ((kg6 realC r5.2.1 r5.2.2.1 r5.2.2.2).k w).2.1 = w (64 + 0) from congrArg (fun n => w (n + 0)) va.1, eb 0 (by decide), wire_val]
    rfl
  have hs : ∀ c, c < 92 → ev (sig s) (((kg6 realC r5.2.1 r5.2.2.1 r5.2.2.2).k w).2.2 c) = less1 s z c 2 :=
    k _ fun j => congrArg w (by have := va.1; show _ + (1 + j) = _; omega)
  generalize (kg6 realC r5.2.1 r5.2.2.1 r5.2.2.2).k w = r6 at h hx hx' hs
  obtain ⟨w, h⟩ := h.round
  obtain ⟨f7, k, h⟩ := h.less (T := (less1 s z · 2)) hs 4 24231 25623 4530
  have hs : ∀ c, c < 92 → ev (sig s) ((lessAll 92 (fun _ => 17) 2 r6.2.2).k w c) = less1 s z c 3 := k _ fun j => by rw [Nat.zero_add]
  generalize (lessAll 92 (fun _ => 17) 2 r6.2.2).k w = s7 at h hs
  obtain ⟨w, h⟩ := h.round
  obtain ⟨f8, k, h⟩ := h.less (T := (less1 s z · 3)) hs 2 24415 25807 4714
  have hs : ∀ c, c < 92 → ev (sig s) ((lessAll 92 (fun _ => 17) 3 s7).k w c) = less1 s z c 4 := k _ fun j => by rw [Nat.zero_add]
  generalize (lessAll 92 (fun _ => 17) 3 s7).k w = s8 at h hs
  obtain ⟨w, h⟩ := h.round
  obtain ⟨f9, k, h⟩ := h.less (T := (less1 s z · 4)) hs 1 24507 25899 4806
  have hs : ∀ c, c < 92 → ev (sig s) ((lessAll 92 (fun _ => 17) 4 s8).k w c) = less1 s z c 5 := k _ fun j => by rw [Nat.zero_add]
  generalize (lessAll 92 (fun _ => 17) 4 s8).k w = s9 at h hs
  -- rounds 10 and 11
  obtain ⟨w, h⟩ := h.round
  obtain ⟨f10, e, h⟩ := h.last ((LVal.each (r := fun c => ⟨⟨[], (s9 c).lt 0⟩, none⟩) 92 fun _ => rfl).congr rfl
    (v' := fun c => ([], (less1 s z c 5).1 0, none)) fun c hc => by rw [← hs c hc]; rfl) 0 _ u0 24599 25899 (cnt3 4806 2373 0)
  have hk : ∀ n, pick ((kg10 s9).k w) n = pickK z n := pick_congr fun c hc => by
    have := e c hc
    rw [Nat.zero_add] at this
    exact (each_k (fun _ => rfl) w hc).trans (congrArg Aff.c this)
  generalize (kg10 s9).k w = g at h hk
  have hv := tested_val s z (oγ 0) (oγ' 0) hx hx'
  generalize tested realC r5.2.1 r5.2.2.1 r6.1 r6.2.1 = v at h hv
  obtain ⟨w, h⟩ := h.round
  obtain ⟨f11, e, h⟩ := h.last ((LVal.each (r := fun n => ⟨⟨[], add (v n) (Pg.num (cand realC sq (pick g n)) 34)⟩, none⟩) 73 fun _ => rfl).congr rfl
    (v' := fun n => ([], testV s z n + numV (candK s z (pickK z n)) 34, none)) fun n _ => by
      have := pick_lt g n
      simp only [rval, pv, List.map_nil, eval_add]
      rw [num_val (β := cand realC sq (pick g n)) (f := candK s z (pick g n)) fun t ht => hb _ (by omega), hk, hv]) 0 _ u0 24672 25899 (cnt3 4806 2373 0)
  have ho : ∀ n, n < 73 → (kg11 realC sq v g).k w n = z (24599 + n) := fun n hn => by
    have := e n hn
    rw [Nat.zero_add] at this
    exact (each_k (fun _ => rfl) w hn).trans (congrArg Aff.c this)
  generalize (kg11 realC sq v g).k w = y at h ho
  -- rounds 12 to 16
  obtain ⟨w, h⟩ := h.round
  obtain ⟨f12, k, h⟩ := h.less (T := (less2 s z · 0)) (fun i hi => by
    rw [cmpT, hc _ _ (pick_lt ..), hk, ho _ (by omega)]; rfl) 16 27008 28235 7142
  have hs : ∀ c, c < 146 → ev (sig s) ((lessAll 146 (fun _ => 17) 0 (cmpT realC sq r4.2 g y)).k w c) = less2 s z c 1 := k _ fun j => by rw [Nat.zero_add]
  generalize (lessAll 146 (fun _ => 17) 0 (cmpT realC sq r4.2 g y)).k w = t12 at h hs
  obtain ⟨w, h⟩ := h.round
  obtain ⟨f13, k, h⟩ := h.less (T := (less2 s z · 1)) hs 8 28176 29403 8310
  have hs : ∀ c, c < 146 → ev (sig s) ((lessAll 146 (fun _ => 17) 1 t12).k w c) = less2 s z c 2 := k _ fun j => by rw [Nat.zero_add]
  generalize (lessAll 146 (fun _ => 17) 1 t12).k w = t13 at h hs
  obtain ⟨w, h⟩ := h.round
  obtain ⟨f14, k, h⟩ := h.less (T := (less2 s z · 2)) hs 4 28760 29987 8894
  have hs : ∀ c, c < 146 → ev (sig s) ((lessAll 146 (fun _ => 17) 2 t13).k w c) = less2 s z c 3 := k _ fun j => by rw [Nat.zero_add]
  generalize (lessAll 146 (fun _ => 17) 2 t13).k w = t14 at h hs
  obtain ⟨w, h⟩ := h.round
  obtain ⟨f15, k, h⟩ := h.less (T := (less2 s z · 3)) hs 2 29052 30279 9186
  have hs : ∀ c, c < 146 → ev (sig s) ((lessAll 146 (fun _ => 17) 3 t14).k w c) = less2 s z c 4 := k _ fun j => by rw [Nat.zero_add]
  generalize (lessAll 146 (fun _ => 17) 3 t14).k w = t15 at h hs
  obtain ⟨w, h⟩ := h.round
  obtain ⟨f16a, ea, h⟩ := h.step ((LVal.one ⟨⟨bitP t15 0, bitL realC t15 y 0⟩, some .O⟩).congr rfl
    (v' := fun _ => ((List.range 74).map fun k => bitK (less2 s z · 4) (74 * 0 + k), ltK (less2 s z · 4) 0 + indK z 0, some .O)) fun _ _ => by
      rw [rval, bitP_val hs (show 0 < 2 by decide), bitL_val hs ho (show 0 < 2 by decide)]) 74 _ (fun _ _ => ⟨by simp, rfl⟩) 1 29053 30353 (cnt3 9186 2374 0)
  obtain ⟨f16b, eb, h⟩ := h.last ((LVal.one ⟨⟨bitP t15 1, bitL realC t15 y 1⟩, some .O⟩).congr rfl
    (v' := fun _ => ((List.range 72).map fun k => bitK (less2 s z · 4) (74 * 1 + k), ltK (less2 s z · 4) 1 + indK z 1, some .O)) fun _ _ => by
      rw [rval, bitP_val hs (show 1 < 2 by decide), bitL_val hs ho (show 1 < 2 by decide)]) 72 _ (fun _ _ => ⟨by simp, rfl⟩) 29054 30425 (cnt3 9186 2375 0)
  obtain rfl := h.2
  refine ⟨f4a, f4b, f5a, f5b, f5c, f5d, f6a, f6b, f6c, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16a, f16b, os, oγ, fun n hn => ?_⟩
  show ((kg16 realC t15 y).k w n).eval _ = _
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · rw [show (kg16 realC t15 y).k w 0 = w (0 + 0) from rfl, ea 0 (by decide), wire_val]; rfl
  · rw [show (kg16 realC t15 y).k w 1 = w (1 + 0) from rfl, eb 0 (by decide), wire_val]; rfl
end Threshold.Moulin.Val.G
