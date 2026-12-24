import Model.PW.Stmt
/-! The hidden values of rows. -/
namespace E2E.PW.Al
open Lean.Grind MM Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast

theorem tabE {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) : tab n f = tab n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem getT {α : Type} (n : Nat) (f : Nat → α) (z : α) {e : Nat} (h : e < n) : (tab n f).getD e z = f e := by
  simp [tab, List.getD, h]
theorem flatE {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem pt_ne (k : Id) : ptP k ≠ 0 := placePt_ne (by decide) k

theorem through_shift {l : List Id} (hn : l.Nodup) (h0 : ∀ k ∈ l, k.val < 128) {d : Nat} {g : FP → FP} (hg : IsPoly (d + 1) g)
    (hl : d ≤ l.length) {u u' : FP} {v v' : Id → FP} (hu : u' = u + g 0) (hv : ∀ k ∈ l, v' k = v k + g (ptP k)) (y : FP) :
    through l u' v' y = through l u v y + g y := by
  have D : Distinct ptO (none :: l.map some) := by
    have a : Distinct ptP l := placePt_distinct (by decide) hn (.inl h0)
    unfold Distinct at a ⊢
    rw [List.map_cons, List.map_map, List.nodup_cons]
    refine ⟨fun m => ?_, a⟩
    obtain ⟨k, -, e⟩ := List.mem_map.1 m
    exact pt_ne k e
  have p := interp_poly D hg (by rw [List.length_cons, List.length_map]; omega) y
  unfold through
  rw [← p, ← interp_add]
  refine interp_congr (fun o ho => ?_) y
  rcases List.mem_cons.1 ho with rfl | m
  · exact hu
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
    exact hv k hk

theorem ar_rest (a b c : FP) : a + c - (b + c) = a - b := by grind
theorem ar_own {a b c d x : FP} (h : c * x + d = 0) : (a + c) * x + (b + d) = a * x + b := by grind
theorem part_same (G : PartySlot) (hn : G.peers.Nodup) (h0 : ∀ k ∈ G.peers, k.val < 128) (hl : 2 * G.f ≤ G.peers.length) (c c' : Acc) (j : Nat)
    (x : FP) (a z : Nat → FP → FP) (ha : ∀ e, IsPoly (G.f + 1) (a e)) (hz : ∀ e, IsPoly (2 * G.f + 1) (z e))
    (x1 : ∀ e, e < 10 → c'.xi (20 * j + e) = c.xi (20 * j + e) + a e 0 ∧ c'.xi (20 * j + 10 + e) = c.xi (20 * j + 10 + e) + z e 0)
    (o1 : ∀ e, e < 10 → ∀ k ∈ G.peers, c'.own k (20 * j + e) = c.own k (20 * j + e) + a e (ptP k) ∧
      c'.own k (20 * j + 10 + e) = c.own k (20 * j + 10 + e) + z e (ptP k))
    (f1 : ∀ e, e < 10 → ∀ l ∈ G.peers,
      c'.far l (20 * j + e) * x + c'.far l (20 * j + 10 + e) = c.far l (20 * j + e) * x + c.far l (20 * j + 10 + e))
    (i1 : ∀ e, e < 10 → a e (ptP G.i) * x + z e (ptP G.i) = 0) : partA G c' j x = partA G c j x := by
  have cv : ∀ d n (g : FP → FP), d ≤ 2 * G.f → IsPoly (d + 1) g → c'.xi n = c.xi n + g 0 →
      (∀ k ∈ G.peers, c'.own k n = c.own k n + g (ptP k)) → ∀ k, curveA G c' d n k = curveA G c d n k + g (ptP k) :=
    fun d n g hd hg h1 h2 k => through_shift (hn.sublist (List.take_sublist d _)) (fun k m => h0 k (List.mem_of_mem_take m)) hg
      (by rw [List.length_take]; omega) h1 (fun k m => h2 k (List.mem_of_mem_take m)) _
  have ca := fun e he => cv G.f _ (a e) (by omega) (ha e) (x1 e he).1 fun k m => (o1 e he k m).1
  have cz := fun e he => cv (2 * G.f) _ (z e) (Nat.le_refl _) (hz e) (x1 e he).2 fun k m => (o1 e he k m).2
  have r1 : restsA G c' G.f (20 * j) = restsA G c G.f (20 * j) := flatE fun k m => tabE fun e he => by
    rw [ca e he, (o1 e he k (List.mem_of_mem_drop m)).1, ar_rest]
  have r2 : restsA G c' (2 * G.f) (20 * j + 10) = restsA G c (2 * G.f) (20 * j + 10) := flatE fun k m => tabE fun e he => by
    rw [cz e he, (o1 e he k (List.mem_of_mem_drop m)).2, ar_rest]
  have r3 : (G.peers.flatMap fun l => tab 10 fun e => c'.far l (20 * j + e) * x + c'.far l (20 * j + 10 + e)) =
      G.peers.flatMap fun l => tab 10 fun e => c.far l (20 * j + e) * x + c.far l (20 * j + 10 + e) :=
    flatE fun l m => tabE fun e he => f1 e he l m
  have r4 : (tab 10 fun e => curveA G c' G.f (20 * j + e) G.i * x + curveA G c' (2 * G.f) (20 * j + 10 + e) G.i) =
      tab 10 fun e => curveA G c G.f (20 * j + e) G.i * x + curveA G c (2 * G.f) (20 * j + 10 + e) G.i := tabE fun e he => by
    rw [ca e he, cz e he, ar_own (i1 e he)]
  unfold partA
  rw [r1, r2, r3, r4]

theorem fit_val {d : Nat} {S : List Id} {s : Id → FP} {v v' : FP} (h : Fit ptP d S s v) (e : v = v') : Fit ptP d S s v' := e ▸ h
theorem zz : (0 : FP) + 0 = 0 := by grind
theorem fit_sum {f : Nat} {H : List Id} (n : Nat) {s : Nat → Id → FP} (h : ∀ j, j < n → Fit ptP f H (s j) 0) :
    Fit ptP f H (fun i => Sig.sumTo n fun j => s j i) 0 := by
  induction n with
  | zero => simp only [Sig.sumTo_zero]; exact Fit.const _ _ _ _
  | succ n ih => simp only [Sig.sumTo_succ]; exact fit_val ((ih fun j hj => h j (by omega)).add (h n (by omega))) zz
section
variable {B : HBat} {V : Views}
theorem fit_b (hV : V.Ok B) (x : Nat × FP) (hx : x.1 < 160) : Fit ptP B.f B.H (fun k => bShare (V.a k) x) 0 := by
  unfold bShare
  refine fit_sum 122 (s := fun j i => if rowL.Admits x.2.val (2 ^ 27 * j : Nat) then (V.a i).p (side x.1 + 1 + j) else 0) fun j hj => ?_
  by_cases c : rowL.Admits x.2.val (2 ^ 27 * j : Nat)
  · simp only [if_pos c]
    exact hV.fit _ (by unfold side base; omega) (by unfold side base pv; omega)
  · simp only [if_neg c]
    exact Fit.const _ _ _ _
theorem fit_get (hV : V.Ok B) (L : List (Nat × FP)) (hL : ∀ x ∈ L, x.1 < 160) (m : Nat) :
    Fit ptP B.f B.H (fun k => (L.map (bShare (V.a k))).getD m 0) 0 := by
  cases e : L[m]? with
  | none => exact (Fit.const _ _ _ 0).congr fun k _ => by rw [List.getD_eq_getElem?_getD, List.getElem?_map, e]; rfl
  | some x =>
    refine (fit_b hV x (hL x (List.mem_of_getElem? e))).congr fun k _ => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, e]; rfl
theorem side_lt (hV : V.Ok B) (I : List Nat) (cs : Ch) : ∀ t ∈ (V.rows I cs).map (·.2.1), t < 160 := by
  intro t m
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 m
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hr
  have : ((V.vt.drop (3 * phNo I)).take (nonces I).length).getD (w.2 / 2) 0 < 80 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : ((V.vt.drop (3 * phNo I)).take (nonces I).length)[w.2 / 2]? with
    | none => exact (by decide : 0 < 80)
    | some t => exact (hV.vt.2 t (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_getElem? e)))).1
  show 2 * ((V.vt.drop (3 * phNo I)).take (nonces I).length).getD (w.2 / 2) 0 + w.2 % 2 < 160
  omega
theorem ell_poly (hV : V.Ok B) : IsPoly (B.f + 1) (ell ptP V.C) := (ell_isPoly ptP V.C).mono (Nat.succ_le_succ hV.sets.2.2.2.2.1)
theorem ell_0 (C : List Id) : ell ptP C 0 = 1 := ell_zero fun c _ => pt_ne c
theorem ar_x (b : FP) : 0 - 0 + b * 1 = b := by grind
theorem fit_x (hV : V.Ok B) (I : List Nat) (y : Dat) (j : Nat) : Fit ptP B.f B.H (fun k => xOf V I y k j) (y.bf j) := by
  have g := fit_get hV (((V.rows I y.cs).map (·.2.1)).zip y.v) fun x m => side_lt hV I y.cs x.1 (List.of_mem_zip m).1
  have l : Fit ptP B.f B.H (fun k => ell ptP V.C (ptP k)) 1 := ⟨ell ptP V.C, ell_poly hV, fun _ _ => rfl, ell_0 _⟩
  unfold xOf bOf
  exact fit_val (((g (2 * j)).sub (g (2 * j + 1))).add (l.smul (y.bf j))) (ar_x _)
end

/-- The hidden value of row j of l, or 0 behind the challenge that opens. -/
def hid (y : Dat) (d : Id × Nat → List FP) (l : Id) (j e : Nat) : FP := if sOf y.js j / 3 = j then (d (l, sOf y.js j)).getD e 0 else 0
theorem ar_a (t w h : FP) : t + 1 * w * h = t + w * h := by grind
theorem ar_z (t x w h : FP) : t + - x * w * h = t - x * w * h := by grind
theorem ar_a0 (t w : FP) : t + 0 = t + w * 0 := by grind
theorem ar_z0 (t w : FP) : t + 0 = t - w * 0 := by grind
section
variable (V : Views) (I : List Nat) (y : Dat) (d : Id × Nat → List FP) {j e : Nat}
theorem sh_at (l k : Id) (hj : j < 3) (he : e < 10) :
    shiftT V I y d l k (20 * j + e) = y.T l k (20 * j + e) + (if l = k then 1 else ell ptP V.C (ptP k)) * hid y d l j e ∧
    shiftT V I y d l k (20 * j + 10 + e) = y.T l k (20 * j + 10 + e) -
      (if l = k then y.bf j else xOf V I y k j) * (if l = k then 1 else ell ptP V.C (ptP k)) * hid y d l j e := by
  have a1 : (20 * j + e) / 20 = j := by omega
  have a2 : (20 * j + e) % 10 = e := by omega
  have a3 : (20 * j + e) % 20 < 10 := by omega
  have a4 : 20 * j + e < 60 := by omega
  have b1 : (20 * j + 10 + e) / 20 = j := by omega
  have b2 : (20 * j + 10 + e) % 10 = e := by omega
  have b3 : ¬ (20 * j + 10 + e) % 20 < 10 := by omega
  have b4 : 20 * j + 10 + e < 60 := by omega
  unfold shiftT hid
  dsimp only
  rw [a1, a2, b1, b2, if_pos a3, if_neg b3]
  by_cases o : sOf y.js j / 3 = j
  · rw [if_pos (And.intro o a4), if_pos (And.intro o b4), if_pos o]
    exact ⟨ar_a .., ar_z ..⟩
  · rw [if_neg fun c : sOf y.js j / 3 = j ∧ 20 * j + e < 60 => o c.1, if_neg fun c : sOf y.js j / 3 = j ∧ 20 * j + 10 + e < 60 => o c.1, if_neg o]
    exact ⟨ar_a0 .., ar_z0 ..⟩
theorem sh_self (l : Id) (hj : j < 3) (he : e < 10) :
    shiftT V I y d l l (20 * j + e) = y.T l l (20 * j + e) + 1 * hid y d l j e ∧
    shiftT V I y d l l (20 * j + 10 + e) = y.T l l (20 * j + 10 + e) - y.bf j * 1 * hid y d l j e := by
  have := sh_at V I y d l l hj he
  rwa [if_pos rfl, if_pos rfl] at this
theorem sh_ne {l k : Id} (h : l ≠ k) (hj : j < 3) (he : e < 10) :
    shiftT V I y d l k (20 * j + e) = y.T l k (20 * j + e) + ell ptP V.C (ptP k) * hid y d l j e ∧
    shiftT V I y d l k (20 * j + 10 + e) = y.T l k (20 * j + 10 + e) - xOf V I y k j * ell ptP V.C (ptP k) * hid y d l j e := by
  have := sh_at V I y d l k hj he
  rwa [if_neg h, if_neg h] at this
end

theorem s_one (js : Option Nat) (j : Nat) : sOf js j / 3 ≤ j ∧ sOf js (sOf js j / 3) = sOf js j := by
  cases js with
  | none => simp only [sOf]; omega
  | some g =>
    by_cases c : g / 2 ≤ j
    · have e : sOf (some g) j = 3 * (g / 2) + 1 + g % 2 := if_pos c
      have f : (3 * (g / 2) + 1 + g % 2) / 3 = g / 2 := by omega
      rw [e, f]
      exact ⟨c, if_pos (Nat.le_refl _)⟩
    · have e : sOf (some g) j = 3 * j := if_neg c
      have f : 3 * j / 3 = j := by omega
      rw [e, f]
      exact ⟨Nat.le_refl _, e⟩
theorem s_two (js : Option Nat) {j w : Nat} (h1 : w ≤ j) (h2 : w ≠ sOf js j / 3) (h3 : sOf js w / 3 = w) : sOf js w % 3 = 0 := by
  cases js with
  | none => simp only [sOf]; omega
  | some g =>
    by_cases c : g / 2 ≤ w
    · have e : sOf (some g) w = 3 * (g / 2) + 1 + g % 2 := if_pos c
      have e' : sOf (some g) j = 3 * (g / 2) + 1 + g % 2 := if_pos (Nat.le_trans c h1)
      omega
    · have e : sOf (some g) w = 3 * w := if_neg c
      omega
theorem ar_l (h : FP) : 0 * 1 * h = 0 := by grind
theorem ar_r (h : FP) : h * 0 = 0 := by grind
theorem sum_hid {y : Dat} (hy : y.Ok) (d : Id × Nat → List FP) (i : Id) {j : Nat} (hj : j < 3) (e : Nat) :
    MM.lsum (List.range (j + 1)) (fun w => y.bf w * 1 * hid y d i w e) = cOf (sOf y.js j) * 1 * (d (i, sOf y.js j)).getD e 0 := by
  obtain ⟨a, b⟩ := s_one y.js j
  have o : sOf y.js (sOf y.js j / 3) / 3 = sOf y.js j / 3 := by rw [b]
  refine (MM.lsum_single List.nodup_range (a := sOf y.js j / 3) (List.mem_range.2 (by omega)) fun w hw ne => ?_).trans ?_
  · have lt := List.mem_range.1 hw
    by_cases c : sOf y.js w / 3 = w
    · have z : cOf (sOf y.js w) = 0 := if_pos (s_two y.js (by omega) ne c)
      rw [hy.2 w (by omega) c, z]
      exact ar_l _
    · have z : hid y d i w e = 0 := if_neg c
      rw [z]
      exact ar_r _
  · have z : hid y d i (sOf y.js j / 3) e = (d (i, sOf y.js (sOf y.js j / 3))).getD e 0 := if_pos o
    rw [hy.2 _ (by omega) o, z, b]
theorem ar_k1 (s t u c h : FP) : s * (t + 1 * h) + (u - c * 1 * h) = s * t + u + (s - c) * h := by grind
theorem ar_k0 (s t u c h : FP) : s * (t + 1 * 0) + (u - c * 1 * h) = s * t + u + (0 - c) * h := by grind
theorem key_shift (V : Views) (I : List Nat) {y : Dat} (hy : y.Ok) (d : Id × Nat → List FP) (i : Id) {u : Nat} (hu : u < 8) :
    keyX (shiftT V I y d i i) u = moved (keyX (y.T i i) u) (d (i, sOf y.js (pos u))) (cf (sOf y.js (pos u)) u) := by
  have p : pos u < 3 := by unfold pos; split <;> omega
  unfold moved keyX
  refine tabE fun e he => ?_
  have hs : MM.lsum (List.range (pos u + 1)) (fun w => shiftT V I y d i i (20 * w + 10 + e)) =
      MM.lsum (List.range (pos u + 1)) (fun w => y.T i i (20 * w + 10 + e)) -
        MM.lsum (List.range (pos u + 1)) fun w => y.bf w * 1 * hid y d i w e := by
    rw [← MM.lsum_sub]
    exact MM.lsum_congr fun w hw => (sh_self V I y d i (by have := List.mem_range.1 hw; omega) he).2
  rw [getT _ _ _ he, hs, sum_hid hy d i p, (sh_self V I y d i p he).1]
  unfold hid cf
  by_cases o : sOf y.js (pos u) / 3 = pos u
  · rw [if_pos o, if_pos o.symm]; exact ar_k1 ..
  · rw [if_neg o, if_neg (Ne.symm o)]; exact ar_k0 ..

theorem ar_1 (t b h : FP) : t - b * 1 * h = t + - (b * 1 * h) := by grind
theorem ar_2 (t x w h : FP) : t - x * w * h = t + - (x * w * h) := by grind
theorem ar_3 (t h : FP) : t = t + 0 * h := by grind
theorem ar_4 (t x h : FP) : t = t + - (x * 0 * h) := by grind
theorem ar_5 (a z w h x : FP) : (a + w * h) * x + (z - x * w * h) = a * x + z := by grind
theorem ar_6 (w h x : FP) : w * h * x + - (x * w * h) = 0 := by grind
theorem ar_7 (a z w h x x' : FP) : (a + w * h) * x + (z - x' * w * h) = a * x + z + w * (x - x') * h := by grind
theorem ar_8 (a z w h x x' : FP) : (a + w * 0) * x + (z - x' * w * 0) = a * x + z + 0 * h := by grind
theorem own_in {V : Views} {H : List Id} {k : Id} (h : k ∈ H) (T : Tb) (p i n) : (acc V H T p i).own k n = T i k n := if_pos h
theorem own_out {V : Views} {H : List Id} {k : Id} (h : k ∉ H) (T : Tb) (p i n) : (acc V H T p i).own k n = ownAt (V.a i) p k n := if_neg h
theorem far_in {V : Views} {H : List Id} {k : Id} (h : k ∈ H) (T : Tb) (p i n) : (acc V H T p i).far k n = T k i n := if_pos h
theorem far_out {V : Views} {H : List Id} {k : Id} (h : k ∉ H) (T : Tb) (p i n) : (acc V H T p i).far k n = farAt (V.a i) p k n := if_neg h

theorem _root_.E2E.PW.alg : StAlg := by
  intro B V _ hV I y hy d i hi y'
  obtain ⟨wn, -, lt, wl, -, hH⟩ := hV.sets
  have mH : ∀ k, k ∈ B.H ↔ k ∈ V.W ∧ k ∉ V.C := fun k => by rw [hH, List.mem_filter, decide_eq_true_eq]
  have mP : ∀ k ∈ (V.partySlot B i).peers, k ∈ V.W ∧ k ≠ i := fun k m =>
    ⟨(List.mem_filter.1 m).1, of_decide_eq_true (List.mem_filter.1 m).2⟩
  refine ⟨fun j hj => ?_, fun u hu => key_shift V I hy d i hu, fun j hj l hl x => ?_⟩
  · obtain ⟨X, x1, x2, x3⟩ := fit_x hV I y j
    have x2 : ∀ k ∈ B.H, xOf V I y k j = X (ptP k) := x2
    have pl : (V.partySlot B i).peers.length + 1 = V.W.length := length_filter_ne wn ((mH i).1 hi).1
    have ex : xOf V I y' i j = xOf V I y i j := by unfold xOf; rfl
    unfold partY
    rw [ex]
    refine part_same (V.partySlot B i) (wn.sublist List.filter_sublist) (fun k m => lt k (List.mem_append_left _ (mP k m).1))
      (show 2 * B.f ≤ _ by omega) (acc V B.H y.T (phNo I) i) (acc V B.H (shiftT V I y d) (phNo I) i) j _
      (fun e t => ell ptP V.C t * hid y d i j e) (fun e t => - (X t * ell ptP V.C t * hid y d i j e))
      (fun e => (ell_poly hV).mul_const _) (fun e => (((x1.mul (ell_poly hV)).mul_const _).neg).mono (show _ ≤ 2 * B.f + 1 by omega))
      (fun e he => ?_) (fun e he k m => ?_) (fun e he l m => ?_) fun e he => ?_
    · have s := sh_self V I y d i hj he
      rw [ell_0, x3]
      exact ⟨s.1, s.2.trans (ar_1 ..)⟩
    · by_cases c : k ∈ B.H
      · have s := sh_ne V I y d (mP k m).2.symm hj he
        rw [own_in c, own_in c, own_in c, own_in c, ← x2 k c]
        exact ⟨s.1, s.2.trans (ar_2 ..)⟩
      · have z : ell ptP V.C (ptP k) = 0 := ell_pt ptP (Classical.byContradiction fun n => c ((mH k).2 ⟨(mP k m).1, n⟩))
        rw [own_out c, own_out c, own_out c, own_out c, z]
        exact ⟨ar_3 .., ar_4 ..⟩
    · by_cases c : l ∈ B.H
      · have s := sh_ne V I y d (mP l m).2 hj he
        rw [far_in c, far_in c, far_in c, far_in c, s.1, s.2]
        exact ar_5 ..
      · rw [far_out c, far_out c, far_out c, far_out c]
    · rw [x2 i hi]
      exact ar_6 ..
  · show termA (acc V B.H (shiftT V I y d) (phNo I) i) j l x = _
    unfold moved termA
    refine tabE fun e he => ?_
    rw [getT _ _ _ he]
    by_cases c : l ∈ B.H
    · have s := sh_ne V I y d (mP l hl).2.symm hj he
      rw [own_in c, own_in c, own_in c, own_in c, s.1, s.2]
      unfold hid
      by_cases o : sOf y.js j / 3 = j
      · rw [if_pos o, if_pos (And.intro c o)]; exact ar_7 ..
      · rw [if_neg o, if_neg fun a : l ∈ B.H ∧ sOf y.js j / 3 = j => o a.2]; exact ar_8 ..
    · rw [own_out c, own_out c, own_out c, own_out c, if_neg fun a : l ∈ B.H ∧ sOf y.js j / 3 = j => c a.1]
      exact ar_3 ..

end E2E.PW.Al
