import Model.PW.FormsA
namespace E2E.PW.Fm
open Lean.Grind MM Fields Classical Skel PF2 PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast

theorem set_tab (old : Nat → KitDraw) {m j : Nat} (a : Nat) (h : j < m) (er : Er) :
    setKit old (tab m (a + ·)) er ((tab m (a + ·)).getD j 0) = er.getD j kit0 := by
  have nd : (tab m (a + ·)).Nodup := List.Pairwise.map _ (fun a b (p : a ≠ b) q => p (Nat.add_left_cancel q)) List.nodup_range
  have l : j < (tab m (a + ·)).length := by simpa [tab] using h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, Option.getD_some, setKit, if_pos (List.getElem_mem l), nd.idxOf_getElem j l]
attribute [local irreducible] Sig.sumTo tab phNo vShare zShare bShare
variable {E : Env} {k : FKey} {B : HBat} {V : Views}
theorem flat_eq (i : Id) {w : What} (hw : w.flat) (hl : w.low) : form E (V.out k B i) (V.key k i) w =
    (form E (V.a i) (V.kv i) w).plus (form E (hidV k B V) (hk k) w) V.C i := by
  rw [← form_plus' _ _ _ _ _ _ _ _ hw]
  exact form_low' E _ (fun n hn => out_low k B V i hn) (funext fun n => AddCommMonoid.add_zero _) w hw hl
theorem vb_congr {B' : HBat} {a t t' : Nat} (c : Sig.NP Int) (h0 : B'.d.nonce a = B.d.nonce a) (h1 : B'.d.nonceKit (t' / 2) = B.d.nonceKit (t / 2))
    (h2 : t' % 2 = t % 2) : B'.v k a t' c = B.v k a t c ∧ B'.bit k a t' c = B.bit k a t c := by
  have e : B'.v k a t' c = B.v k a t c := by unfold HBat.v; rw [h0, h1, h2]
  exact ⟨e, by unfold HBat.bit; simp only [e, h1, h2]⟩
theorem bOf_lc {β : Type} (L : List β) (u v : β → FP) (α : FP) (r : Nat) :
    bOf (L.map fun x => u x + v x * α) r = bOf (L.map u) r + bOf (L.map v) r * α := by
  unfold bOf; rw [getD_map_lc, getD_map_lc]; grind
theorem getD_mem {l : List Nat} {j : Nat} (h : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
theorem map_at {α : Type} (l : List Nat) (f : Nat → α) (z : α) {j : Nat} (h : j < l.length) : (l.map f).getD j z = f (l.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl
attribute [local irreducible] HBat.v HBat.z HBat.bit
/-- The rows on kits that were moved to other numbers. -/
theorem rows_eq (I ts : List Nat) (cs : Ch) (hl : ts.length = (nonces I).length) (hc : cs.length = 2 * (nonces I).length) :
    rowsOf k B I (tsOf I) (ts.map B.d.nonceKit) cs =
      (withKits I ts cs).map fun x => (B.v k x.1 x.2.1 x.2.2, B.bit k x.1 x.2.1 x.2.2, B.z k x.1 x.2.2) := by
  unfold rowsOf withKits
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have l : x.2 / 2 < (nonces I).length := by have := List.snd_lt_of_mem_zipIdx hx; omega
  have e1 : ∀ t, (2 * t + x.2 % 2) / 2 = t := fun t => by omega
  have a := vb_congr (k := k) (B := B) (B' := { B with d := { B.d with nonceKit := setKit B.d.nonceKit (tsOf I) (ts.map B.d.nonceKit) } })
    (a := (nonces I).getD (x.2 / 2) 0) (t := 2 * ts.getD (x.2 / 2) 0 + x.2 % 2) (t' := 2 * (tsOf I).getD (x.2 / 2) 0 + x.2 % 2) x.1 rfl
    (by rw [e1, e1]; exact (set_tab _ _ l _).trans (map_at _ _ _ (by omega))) (by omega)
  rw [Function.comp_apply, Function.comp_apply]
  exact congr (congrArg Prod.mk a.1) (congrArg (·, _) a.2)
theorem z_at (I ts : List Nat) (cs : Ch) (f : Nat × Nat × Sig.NP Int → Row) {g : Nat} (h : g < cs.length) :
    ∃ t, zAt ((withKits I ts cs).map f) g = (f ((nonces I).getD (g / 2) 0, t, cs.getD g 0)).2.2 := by
  refine ⟨2 * ts.getD (g / 2) 0 + g % 2, ?_⟩
  unfold zAt withKits
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx, List.getD_eq_getElem?_getD (l := cs), List.getElem?_eq_getElem h, Nat.zero_add]
  rfl

theorem _root_.E2E.PW.forms : StForms := by
  intro E k B V κ c hB h F i hi I s hp o fm p
  have K := hB.2.1; have n4 := nonces_le3 s
  obtain ⟨f0, f1, -⟩ := F.ph p hp
  have p1 : p < nPh := Nat.lt_of_lt_of_le hp (Nat.min_le_left _ _)
  have p2 : p < V.vt.length / 3 := Nat.lt_of_lt_of_le hp (Nat.min_le_right _ _)
  have ag := agrees h F hi hp
  refine ⟨fun M => congrArg AH.vec ?_, fun cs hy => ?_⟩
  · rw [flat_eq i (w := .psi I M) rfl s.2.2.2.2.1, f0]
    refine congrArg (Vec.plus _ · _ _) (vec_ext (tab_congr fun e he => ?_) rfl)
    rw [Nat.add_assoc]; exact hid_ex' k B _ _ (h.ins.1 p e p1 he)
  have tl : ((V.vt.drop (3 * p)).take (nonces I).length).length = (nonces I).length := by
    rw [List.length_take, List.length_drop]; omega
  have R : rowsOf k B I (tsOf I) ((c (p, 0)).er.take (nonces I).length) cs =
      (V.rows I cs).map fun x => (B.v k x.1 x.2.1 x.2.2, B.bit k x.1 x.2.1 x.2.2, B.z k x.1 x.2.2) := by
    rw [f1, ← List.map_take, List.take_take, Nat.min_eq_left n4]
    exact rows_eq I _ cs tl hy
  have a32 : ∀ j, (nonces I).getD j 0 < 32 := getD_lt (fun z hz => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz; exact Nat.mod_lt _ (by decide)) (by decide)
  have mem : ∀ x ∈ V.rows I cs, x.1 < 32 ∧ x.2.1 / 2 < 80 ∧ V.live (x.2.1 / 2) = true := fun x hx => by
    have m := h.vt.2 _ (List.mem_of_mem_drop (List.mem_of_mem_take (wt_ts (by rw [tl]; omega) hx)))
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨a32 _, m⟩
  rw [R]
  intro y
  have yv : y.v = (V.rows I cs).map fun x => B.v k x.1 x.2.1 x.2.2 := List.map_map
  refine ⟨congrArg AH.vec ?_, fun j hj => ?_, fun u hu => key_eq ag hu, fun g hg => ?_, fun j hj l hl z => term_eq ag hj hl z⟩
  · rw [flat_eq i (w := .v _ I (V.rows I cs)) rfl fun x hx => by have := mem x hx; omega, hidV,
      hid_v' E k B _ _ I _ fun x hx => by have := mem x hx; exact ⟨by omega, by omega, by omega, this.2.2⟩, ← yv]
    rfl
  · have op : ((V.rows I y.cs).map (·.2.1)).zip y.v = V.opens k B I cs := by rw [yv]; exact List.zip_map'
    have yb : y.bf j = bOf ((V.opens k B I cs).map (bShare (hidV k B V))) j := by
      refine congrArg (bOf · j) ?_
      unfold Views.opens
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      have m := mem x hx
      exact (hid_b' k B _ _ x.2.2 ⟨by omega, m.2.2⟩ (F.rng _ m.2.1 _)).symm
    unfold partOf partY xOf
    rw [part_eq ag (by omega), op, yb, ← bOf_lc]
    refine congrArg (fun L => partA _ _ j (bOf L j)) (List.map_congr_left fun x hx => ?_)
    refine bShare_lc' _ _ _ _ (fun n hn => out_low k B V i hn) x ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    have := (mem z hz).2.1
    show z.2.1 < 160
    omega
  · obtain ⟨t, e⟩ := z_at I ((V.vt.drop (3 * phNo I)).take (nonces I).length) cs
      (fun x => (B.v k x.1 x.2.1 x.2.2, B.bit k x.1 x.2.1 x.2.2, B.z k x.1 x.2.2)) (g := g) (by omega)
    have e' : y.zf g = B.z k ((nonces I).getD (g / 2) 0) (cs.getD g 0) := e
    unfold text
    rw [if_pos (by omega), e', zShare_lc' (V.a i) o (hidV k B V) (V.kv i) (V.key k i) (hk k) (ell ptQ V.C (ptQ i))
      (fun n => AddCommMonoid.add_zero _) fun _ => rfl]
    refine congrArg encRespText (tab_congr fun n hn => ?_)
    rw [hidV, hid_z' k B _ _ (by have := a32 (g / 2); omega), tab_getD _ (B.z k _ _), if_pos hn]
    rfl

end E2E.PW.Fm
