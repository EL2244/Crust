import MoulinProg.CPD
import Model.PE.OnW
/-! One more reply: values, layout, tests and messages of the packed check. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
theorem getD_more {α : Type} (l : List α) (x d : α) {n : Nat} (h : n < l.length) : (l ++ [x]).getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_last {α : Type} (l : List α) (x d : α) {n : Nat} (h : l.length = n) : (l ++ [x]).getD n d = x := by
  subst h; simp [List.getD_eq_getElem?_getD]
section
variable (R : Par) (v : View) (i : Place) (tr : List Reply) (x : Reply) (cs : List Common) (c : Common)
theorem on_more (h : 10 ≤ tr.length) : R.onS v i (tr ++ [x]) = R.onS v i tr ∧ R.onW v i (tr ++ [x]) = R.onW v i tr ∧ R.onQ v i (tr ++ [x]) = R.onQ v i tr := by
  have e : (tr ++ [x]).headD .nil = tr.headD .nil := by cases tr with | nil => simp at h | cons => rfl
  refine ⟨funext fun n => ?_, funext fun n => ?_, funext fun n => ?_⟩
  · unfold Par.onS
    rw [e, Basics.flatMap_congr (l := List.range 8) fun r hr => by rw [getD_more _ _ _ (by have := List.mem_range.1 hr; omega)]]
  · exact congrFun (E2E.PE.onW_same rfl e (getD_more _ _ _ (by omega))) n
  · unfold Par.onQ
    rw [e]
theorem lay_more (h : 10 ≤ cs.length) : ∃ a b c' d e f, R.lay (cs ++ [c]) = { R.lay cs with ς := a, γ := b, γ1 := c', γ2 := d, s1 := e, s2 := f } := by
  have e1 : R.live (cs ++ [c]) = R.live cs := by unfold Par.live Par.pDraw; rw [getD_more _ _ _ (by omega)]
  have e2 : R.opened (cs ++ [c]) = R.opened cs := by unfold Par.opened; rw [getD_more _ _ _ (by omega)]
  have e3 : Par.uSum (cs ++ [c]) = Par.uSum cs := by unfold Par.uSum; rw [getD_more _ _ _ (by omega)]
  refine ⟨R.pCoin (cs ++ [c]) 10 1, R.pCoin (cs ++ [c]) 10 0, R.pCoin (cs ++ [c]) 12 0, R.pCoin (cs ++ [c]) 14 0, (R.lay (cs ++ [c])).s1,
    (R.lay (cs ++ [c])).s2, ?_⟩
  unfold Par.lay
  rw [e1, e2, e3]
theorem layP_more (h : 10 ≤ cs.length) : (R.lay (cs ++ [c])).P = (R.lay cs).P := by
  obtain ⟨_, _, _, _, _, _, e⟩ := lay_more R cs c h
  rw [e]; rfl
theorem coin_more {r : Nat} (h : r < cs.length) : R.pCoin (cs ++ [c]) r = R.pCoin cs r := by unfold Par.pCoin; rw [getD_more _ _ _ h]
theorem coinQ_more (h : 10 < cs.length) : R.pCoinQ (cs ++ [c]) = R.pCoinQ cs := by unfold Par.pCoinQ; rw [getD_more _ _ _ h]
theorem Vecs.more {f a b sx} (h : 13 ≤ cs.length) (V : Vecs R i f a b cs sx) : Vecs R i f a b (cs ++ [c]) sx := by
  have e1 : (R.lay (cs ++ [c])).γ = (R.lay cs).γ := congrFun (coin_more R cs c (r := 10) (by omega)) 0
  have e2 : (R.lay (cs ++ [c])).ς = (R.lay cs).ς := congrFun (coin_more R cs c (r := 10) (by omega)) 1
  have e3 : (R.lay (cs ++ [c])).γ1 = (R.lay cs).γ1 := congrFun (coin_more R cs c (r := 12) (by omega)) 0
  have e4 : (R.lay (cs ++ [c])).s1 = (R.lay cs).s1 := by unfold Par.lay; dsimp only; rw [getD_more _ _ _ (by omega)]
  unfold Vecs
  dsimp only
  rw [layP_more R cs c (by omega), e1, e2, e3, e4]
  exact V
theorem testP_iff : let eP := fun j => (c.ents j).p; let eQ := fun j => (c.ents j).q
    (cs.length = 10 → (R.testP cs c ↔ FitAll ptP R.f R.D eP 0 16 ∧ FitAll ptQ R.f R.D eQ 0 16 ∧ eltAt XP (valAt ptP R.D eP) 8 ≠ 0)) ∧
    (cs.length = 11 ∨ cs.length = 13 → R.testP cs c) ∧ (cs.length = 12 → (R.testP cs c ↔ FitAll ptP R.f R.D eP 0 8)) ∧
    (cs.length = 14 → (R.testP cs c ↔ FitAll ptP R.f R.D eP 0 8 ∧ ∀ j, 1 ≤ j → j ≤ R.task.M2 → eltAt XP (valAt ptP R.D eP) 0 ≠ natE j)) ∧
    (cs.length = 15 → (R.testP cs c ↔ Gate R (R.pCoin cs 10 1) c.ents)) :=
  ⟨fun e => ⟨fun h => h.2.1 e, fun h => ⟨fun _ => by omega, fun _ => h, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩⟩,
   fun e => ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩,
   fun e => ⟨fun h => h.2.2.1 e, fun h => ⟨fun _ => by omega, fun _ => by omega, fun _ => h, fun _ => by omega, fun _ => by omega⟩⟩,
   fun e => ⟨fun h => h.2.2.2.1 e, fun h => ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => h, fun _ => by omega⟩⟩,
   fun e => ⟨fun h => h.2.2.2.2 e, fun h => ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => h⟩⟩⟩
theorem coords_elt (b : Nat → FP) (o : Nat) : coords XP (eltAt XP b o) = tab 8 fun t => b (o + t) := by
  rw [coords, dimP, tab, tab]
  exact List.map_congr_left fun k hk => XP.coord_ofCoords _ k (by rw [dimP]; exact List.mem_range.1 hk)
theorem send_elt {n e : Nat} (h : tr.length = n) (he : n = 12 ∧ e = 2 ∨ n = 14 ∧ e = 3) : R.sendP v i tr =
    if i ∈ R.D then { ent := ⟨coords XP (eltAt XP (R.onW v i tr) (Packed.Lay.oE R.task + 8 * e)), []⟩ } else {} := by
  have k : coords XP (eltAt XP (R.onW v i tr) (Packed.Lay.oE R.task + 8 * e)) = tab 8 fun t => R.onW v i tr (Packed.Layout.iel R.task e t) := by
    rw [coords_elt]; congr 1; funext t; rw [Packed.Layout.iel, Nat.add_assoc]
  rw [k]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := he <;> simp only [Par.sendP, h, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, ite_not]
theorem send_last (h : tr.length = 16) : R.sendP v i tr = { ent := ⟨[], []⟩ } := by
  simp only [Par.sendP, h, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, ite_self]; rfl
end
theorem wd_cut {p : Nat} [FermatPrime p] {s o N k n x l : Nat} {a : Vec} {f : Nat → Zp p} (h : Wd s a o N f) (hk : k + n ≤ N) (hx : x = o + s * k)
    (hl : l = s * n) : Wd s (slice a x l) 0 n fun i => f (k + i) := by
  have w := h.sub hk
  have := w.slice (u := x) (l := l) (by omega) (by omega) (by have := w.1; omega)
  rwa [show o + s * k - x = 0 by omega] at this
theorem sum_at {R : Par} {i : Place} {r rc : Nat} {y : Got} {inp ix : Vec} (hp : R.pk) (L : Located (runPlan R i r rc) y inp ix) :
    Has inp (rd ix 0) (encP y.1.x.com.sum.p) ∧ y.1.x.com.sum.p.length = (R.sumLen r).1 := by
  have h := L.sum.1
  rw [show (runPlan R i r rc).roots = false from decide_eq_false fun c => c.2.2 hp] at h
  exact ⟨h, L.fits.1.1⟩
theorem ent_at {R : Par} {i : Place} {rc : Nat} (hp : R.pk) : (∀ j ∈ R.D, (runPlan R i 10 rc).ent j = (16, 16)) ∧
    ∀ r, r = 12 ∨ r = 14 → ∀ j ∈ R.D, (runPlan R i r rc).ent j = (8, 0) :=
  ⟨fun j hj => by simp [runPlan, Par.lst, hp, Par.lstP, on, hj], fun r hr j hj => by
    obtain rfl | rfl := hr <;> simp [runPlan, Par.lst, hp, Par.lstP, on, hj]⟩
theorem c_length_encP (l : List FP) : (encP l).length = lenP l.length := by rw [← encZ_P, length_encZ, lenZ_P]
/-- The first coins: the verdict, and what is kept. -/
theorem first_coins {g : Nat → EP} {gQ : EQ} {F1 F2 Te : Prop} {vp : Nat → FP} {vq : Nat → Fq} {px c gq a b : Vec} {o s k0 k sm ok : Nat}
    (e1 : ∀ e, g e = eltAt XP vp (8 * e)) (e2 : gQ = eltAt MM.XQ vq 0) (t : Te ↔ F1 ∧ F2 ∧ eltAt XP vp 8 ≠ 0) (hs : s = 0) (bp : Bnd px 256)
    (ho : o + 320 ≤ px.size) (c1 : k0 = bit F1) (c3 : k0 = 1 → IsV c 16 vp) (q1 : k = bit F2) (q3 : k = 1 → IsV gq 16 vq)
    (hsm : sm = bit (slice c 8 8 = zeros 8)) (hok : ok = k0 &&& k &&& (sm ^^^ 1))
    (ha : a.size = 8 * 16 ∧ Bnd a 256 ∧ Wd 8 a 0 16 fun i => (nat (rd c i) : FP)) (hb : b.size = 4 * 16 ∧ Bnd b 256 ∧ Wd 4 b 0 16 fun i => (nat (rd gq i) : Fq)) :
    But (Ico o (o + 320)) px (splice (splice px o a) (o + 128) b) ∧ ok ≤ 1 ∧ (ok = 1 ↔ (s = 0 → Te)) ∧ (ok = 1 → IsEs c 2 g ∧ IsE MM.XQ gq gQ ∧
      WE (splice (splice px o a) (o + 128) b) o 2 (fun e => g e) ∧ W4 (splice (splice px o a) (o + 128) b) (o + 128) 16 (MM.XQ.coord gQ) ∧ g 1 ≠ 0) := by
  have B1 := But.splice bp ha.2.1 (o := o) (by omega)
  have B2 := But.splice B1.bnd hb.2.1 (o := o + 128) (by rw [size_splice]; omega)
  have es : k0 = 1 → IsEs c 2 g := fun h => (c3 h).congr fun z hz => by
    rw [e1, eltAt, XP.coord_ofCoords _ _ (by rw [dimP]; omega), Nat.div_add_mod]
  have nz : k0 = 1 → (slice c 8 8 = zeros 8 ↔ eltAt XP vp 8 = 0) := fun h => by
    rw [IsE.inj Md.P extOk_P ((es h).row (k := 1) (by decide)) c_isE_zero, e1]
  have eq : k = 1 → IsE MM.XQ gq gQ := fun h => e2 ▸ IsE.of_isV (IsV.congr (n := 16) (q3 h) fun z _ => by rw [Nat.zero_add])
  have x1 : sm ^^^ 1 = bit (¬ slice c 8 8 = zeros 8) := by rw [hsm]; by_cases h : slice c 8 8 = zeros 8 <;> simp [bit, h]
  have I : ok = 1 ↔ k0 = 1 ∧ k = 1 ∧ ¬ slice c 8 8 = zeros 8 := by
    rw [hok, x1, c1, q1, c_bit_and, c_bit_and, bit_eq_one, bit_eq_one, bit_eq_one, and_assoc]
  refine ⟨(B1.in (by omega)).trans (B2.in (by omega)), by rw [hok, x1]; exact Nat.le_trans Nat.and_le_right bit_le, ?_, fun h => ?_⟩
  · rw [I, t]
    refine ⟨fun h _ => ⟨bit_eq_one.1 (c1 ▸ h.1), bit_eq_one.1 (q1 ▸ h.2.1), mt (nz h.1).2 h.2.2⟩, fun h => ?_⟩
    have k1 := c1.trans (bit_pos (h hs).1)
    exact ⟨k1, q1.trans (bit_pos (h hs).2.1), mt (nz k1).1 (h hs).2.2⟩
  · obtain ⟨h1, h2, h3⟩ := I.1 h
    refine ⟨es h1, eq h2, WE.ico ?_ B2 (.inl (by omega)), ?_, by rw [e1]; exact mt (nz h1).2 h3⟩
    · exact ((ha.2.2.splice (a := px) (u := o) (by omega)).congr fun z hz => by rw [(es h1).2 z hz, nat_val] :)
    · exact ((hb.2.2.splice (a := splice px o a) (u := o + 128) (by rw [size_splice]; omega)).congr fun z hz => by rw [(eq h2).2 z hz, nat_val] :)
end Threshold.JPf
