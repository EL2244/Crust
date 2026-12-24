import MoulinProg.PRelVal
import MoulinProg.PWords
/-! Contracts with values as ghost arguments, and the values of the second list. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem lay (T : Task) (e : Nat) : xB T e = e + 8 * (nS T + 8) ∧ xQ T e = xB T e + 8 * (nW T + 8) ∧ xZ T e = xQ T e + 8 * T.n2 ∧
    xZ T e ≤ xH T e ∧ xX T e = xH T e + 22528 * T.Kc ∧ xX T e ≤ xX' T e ∧ xY' T e = xX' T e + 57024 * T.K ∧ xU T e = xY' T e + 57024 * T.K ∧
    xN T e = xU T e + 5184 * T.K ∧ xD T e = xN T e + 8 * (T.κ * T.b) ∧ xC T e = xD T e + 8 * (T.κ * (248 * T.G)) ∧ xC T e ≤ top T e :=
  ⟨rfl, rfl, rfl, Nat.le_add_right .., rfl, by unfold xX' xM xL xY; omega, rfl, rfl, rfl, rfl, rfl, by unfold top; omega⟩
theorem sized {T : Task} {e me : Nat} {z : Vec} (h : Dims T e me z) : 2 ≤ T.κ ∧ T.κ ≤ 63 ∧ 5 ≤ T.c ∧ T.c ≤ 128 ∧ 1 ≤ T.G ∧ T.G ≤ 42 ∧ 4 ≤ T.K ∧
    T.K ≤ 32 ∧ T.Ka ≤ 8 ∧ T.Kc = T.K + T.Ka ∧ T.b ≤ 45056 ∧ T.κ * T.b ≤ 111936 ∧ T.κ * (248 * T.G) ≤ 40000 ∧ nW T < 2 ^ 20 := by
  have := h.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
theorem room_but {T : Task} {e : Nat} {a b : Vec} {q : Nat → Prop} (h : Room T e a) (hb : But q a b) : Room T e b :=
  ⟨hb.bnd, by rw [hb.size]; exact h.small, by rw [hb.size]; exact h.top⟩
theorem val64 (v : FP) : v.val < 2 ^ 64 := Nat.lt_trans (md_lt Md.P v) (by decide)
theorem res_val {r : Nat} {v : FP} (h : r < Fields.P) (e : (nat r : FP) = v) : r = v.val := (val_nat h).symm.trans (congrArg _ e)
theorem sc_cancel {a c : FP} (h : a * sc Fields.P = c * sc Fields.P) : a = c := by
  have k := Lean.Grind.Field.mul_inv_cancel (sc_ne Md.P)
  generalize (sc Fields.P)⁻¹ = i at k
  generalize sc Fields.P = s at h k
  grind
theorem sc_inv (a : FP) : sc Fields.P * ((sc Fields.P)⁻¹ * a) = a := by
  have k := Lean.Grind.Field.mul_inv_cancel (sc_ne Md.P)
  generalize (sc Fields.P)⁻¹ = i at k
  generalize sc Fields.P = s at k
  grind
theorem addN (x y : FP) (a b : Nat) (ha : a = x.val) (hb : b = y.val) : j_add.Does O [a, b, 16291530649] [] fun r _ => r = (x + y).val := by
  subst ha hb
  exact (j_add.spec O (p := Fields.P) x.val y.val Md.P (val_lt _) (val_lt _)).mono fun r _ h => res_val h.1 (by rw [h.2, nat_val, nat_val])
theorem subN (x y : FP) (a b : Nat) (ha : a = x.val) (hb : b = y.val) : j_sub.Does O [a, b, 16291530649] [] fun r _ => r = (x - y).val := by
  subst ha hb
  exact (j_sub.spec O (p := Fields.P) x.val y.val Md.P (val_lt _) (val_lt _)).mono fun r _ h => res_val h.1 (by rw [h.2, nat_val, nat_val])
theorem upN (x : FP) (a : Nat) (ha : a = x.val) : j_up.Does O [a, 16291530649] [] fun r _ => r = (sc Fields.P * x).val := by
  subst ha
  exact (j_up.spec O (p := Fields.P) x.val Md.P (val_lt _)).mono fun r _ h => res_val h.1 (by rw [h.2, nat_val])
theorem montN (x y : FP) (a b : Nat) (ha : a = x.val) (hb : b = (sc Fields.P * y).val) :
    j_mont.Does O [a, b, 16291530649] [] fun r _ => r = (y * x).val := by
  subst ha hb
  exact (j_mont.spec O (p := Fields.P) x.val (sc Fields.P * y).val Md.P (val_lt _) (val_lt _)).mono fun r _ h =>
    res_val h.1 (sc_cancel (by rw [h.2, nat_val, nat_val]; grind))
theorem dotU {m : Nat} {X Y : Nat → FP} {x y : Vec} (hx : IsV x m X) (hy : IsV y m Y) (hm : m ≤ 128) :
    j_dot1.Does O [0, 1, 16291530649] [x, y] fun r _ => r = ((sc Fields.P)⁻¹ * lsum (List.range m) fun k => X k * Y k).val :=
  (dotN O Md.P m (fun k => (sc Fields.P)⁻¹ * X k) Y x y (hx.congr fun k _ => (sc_inv _).symm) hy.bnd hm (Nat.le_of_eq hy.size.symm)
    (fun k hk => hy.get hk) (by rw [hy.size]; omega)).mono fun r _ h => by
      rw [h, ← lsum_mul_left]; congr 1; exact lsum_congr fun k _ => Lean.Grind.Semiring.mul_assoc ..
theorem pwN {s : Vec} {o N k : Nat} {f : Nat → FP} (h : W8 s o N f) (bs : Bnd s 256) (ss : s.size < 2 ^ 40) (hk : k < N) (o' k' : Nat)
    (e1 : o' = o) (e2 : k' = k) : j_pw.Does O [o', k'] [s] fun r _ => r = (f k).val := by
  subst e1 e2
  exact (j_pw.spec O s o' k' bs (by have := h.1; omega) ss).mono fun r _ g => g.1.trans (h.2 k' hk)
theorem pgetN {s : Vec} {o k : Nat} {l : List FP} (h : Has s o (encP l)) (hk : k < l.length) (bs : Bnd s 256) (ss : s.size < 2 ^ 40) (k' : Nat)
    (e : k' = k) : j_pget.Does O [o, k', 16291530649] [s] fun r _ => r = (l.getD k 0).val := by
  subst e
  exact pget_spec O Md.P (encZ_P l ▸ h) hk bs ss
theorem putN {s : Vec} {o k : Nat} (v : FP) (bs : Bnd s 256) (ss : s.size < 2 ^ 40) (hs : o + 8 * k + 8 ≤ s.size) (o' k' x : Nat)
    (e1 : o' = o) (e2 : k' = k) (e3 : x = v.val) : j_pput.Does O [o', k', x] [s] fun _ out =>
      But (Ico (o + 8 * k) (o + 8 * k + 8)) s (out 0) ∧ Num.le (out 0).toList (o + 8 * k) 8 = v.val := by
  subst e1 e2 e3
  exact j_pput.spec O s o' k' _ bs hs ss (val64 v)
/-- One more word of an array that is filled in order. -/
theorem pushN {s0 s : Vec} {q : Nat → Prop} {o n : Nat} {f : Nat → FP} (h : But q s0 s ∧ W8 s o n f) (ss : s0.size < 2 ^ 40)
    (hs : o + 8 * n + 8 ≤ s0.size) (hq : ∀ y, o + 8 * n ≤ y → y < o + 8 * n + 8 → q y) (o' k' x : Nat) (e1 : o' = o) (e2 : k' = n)
    (e3 : x = (f n).val) : j_pput.Does O [o', k', x] [s] fun _ out => But q s0 (out 0) ∧ W8 (out 0) o (n + 1) f :=
  (putN O (f n) h.1.bnd (by rw [h.1.size]; exact ss) (by rw [h.1.size]; exact hs) o' k' x e1 e2 e3).mono fun _ _ g =>
    ⟨but_trans h.1 g.1 fun y hy => hy.elim id fun c => hq y c.1 c.2, wd_push (s := 8) h.2 g.1 (by rw [h.1.size]; exact hs) g.2⟩
theorem punN {T : Task} {e me : Nat} {z : Vec} (h : Dims T e me z) {n g : Nat} (hn : n < T.wd * T.nun) (hg : g < T.κ) (n' g' : Nat) (e1 : n' = n)
    (e2 : g' = g) : j_pun.Does O [n', g'] [z] fun r _ => r = T.un n g := by
  subst e1 e2
  exact (pun_spec O h hn hg).mono fun _ _ g => g.1
theorem cells_step {a b : Vec} {o k : Nat} {f : Nat → Nat} {S S' : Nat → Prop} (h : Cells a o f S) (hb : But (Ico (o + 8 * k) (o + 8 * k + 8)) a b)
    (e : Num.le b.toList (o + 8 * k) 8 = f k) (hS : ∀ x, S' x → S x ∨ x = k) : Cells b o f S' := fun x hx => by
  by_cases c : x = k
  · subst c; exact e
  · rw [← h x ((hS x hx).resolve_right c)]
    exact le_keep fun j hj => hb.same _ (by unfold Ico; omega)
theorem w8_nil {a : Vec} {o : Nat} {f : Nat → FP} (h : o ≤ a.size) : W8 a o 0 f := ⟨h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

theorem getD_flat {α : Type} {m : Nat} (f : Nat → List α) (hf : ∀ t, (f t).length = m) (d : α) {i : Nat} (hi : i < m) (n : Nat) :
    ((List.range n).flatMap f).length = m * n ∧ ∀ t, t < n → ((List.range n).flatMap f).getD (m * t + i) d = (f t).getD i d := by
  induction n with
  | zero => exact ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rw [flatMap_range_succ]
    refine ⟨by rw [List.length_append, ih.1, hf, Nat.mul_succ], fun t ht => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases c : t < n
    · rw [List.getElem?_append_left (by rw [ih.1]; exact Index.divmod_lt hi c), ← List.getD_eq_getElem?_getD, ih.2 t c, List.getD_eq_getElem?_getD]
    · obtain rfl : t = n := by omega
      rw [List.getElem?_append_right (by rw [ih.1]; omega), ih.1, Nat.add_sub_cancel_left]
theorem lsum_byIndex {α : Type} (l : List α) (d : α) (g : α → FP) : lsum (List.range l.length) (fun i => g (l.getD i d)) = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, lsum_range_succ', lsum_cons, ← ih]; rfl
section
variable {T : Task} (L : Packed.Layout FP EP Place T) (b : Nat → FP)
theorem nc_val (p g : Nat) : evA b (L.ncA p g) = b (T.un (T.n6 L.live p) g) + b (baseW T + T.κ * p + g) := by
  simp only [evA, Packed.Aff.fn, Packed.Layout.ncA, lsum_cons, lsum_nil]; grind
noncomputable def wv : Packed.WAtom → FP
  | .nc p g => evA b (L.ncA p g)
  | .sh j => b (oS T + j)
theorem evA_wform (l : List (FP × Packed.WAtom)) : evA b (L.wform l) = lsum l fun t => t.1 * wv L b t.2 := by
  rw [evA, Packed.Aff.fn, Packed.Layout.wform]
  simp only [lsum_flatMap]
  rw [Lean.Grind.Semiring.add_zero]
  refine lsum_congr fun t _ => ?_
  obtain ⟨c, w⟩ := t
  cases w <;> simp only [Packed.Layout.watom, wv, nc_val, lsum_cons, lsum_nil] <;> grind
end
section
variable {R : Par} (cs : List Common) (b : Nat → FP)
theorem usp_eq : (R.lay cs).usp = Packed.Less.uspReal R.task om := rfl
theorem uprods_take (t : Nat) : ((R.lay cs).uprods t).take 11 =
    (Packed.Less.uspCore R.task om t).map fun p => ((R.lay cs).wform p.1, (R.lay cs).wform p.2) := by
  rw [Packed.Layout.uprods, ← List.map_take, usp_eq, Packed.Less.uspReal_take]
theorem uprods_len (t : Nat) : ((((R.lay cs).uprods t).take 11).map fun p => (evA b p.1, evA b p.2)).length = 11 := by
  rw [List.length_map, uprods_take, List.length_map, (Packed.Less.uspCore_ok ..).1]
theorem prods2_at {t i : Nat} (ht : t < 648 * R.task.K) (hi : i < 11) : (prods2 (R.lay cs) b).getD (11 * t + i) (0, 0) =
    ((((R.lay cs).uprods t).take 11).map fun p => (evA b p.1, evA b p.2)).getD i (0, 0) := (getD_flat _ (uprods_len cs b) _ hi _).2 t ht
theorem prods2_get {a k i : Nat} (ha : a < R.task.K) (hk : k < 648) (hi : i < 11) : (prods2 (R.lay cs) b).getD (11 * (648 * a + k) + i) (0, 0) =
    (lsum (List.range 256) fun j => om ^ (k * j) * evA b ((R.lay cs).ncA (R.task.crd a (256 * i + j)).1 (R.task.crd a (256 * i + j)).2),
      lsum (List.range 256) fun j => om ^ ((648 - k) % 648 * j) * b (oS R.task + (256 * i + j))) := by
  rw [prods2_at cs b (by omega) hi, uprods_take, Packed.Less.uspCore, List.map_map, List.map_map, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi, show (648 * a + k) % 648 = k by omega, show (648 * a + k) / 648 = a by omega, Nat.mod_eq_of_lt ha]
  simp only [Option.map_some, Option.getD_some, Function.comp, evA_wform, lsum_map, wv]
theorem uval_eq {t : Nat} (ht : t < 648 * R.task.K) : lsum (List.range 11) (fun i => ((prods2 (R.lay cs) b).getD (11 * t + i) (0, 0)).1 *
    ((prods2 (R.lay cs) b).getD (11 * t + i) (0, 0)).2) = (R.lay cs).C.uval t (fun n _ => b n) 0 := by
  have k := lsum_byIndex ((((R.lay cs).uprods t).take 11).map fun p => (evA b p.1, evA b p.2)) (0, 0) fun x => x.1 * x.2
  rw [uprods_len] at k
  rw [lsum_congr fun i hi => by rw [prods2_at cs b ht (List.mem_range.1 hi)], k, lsum_map, uprods_take, lsum_map]
  show _ = lsum ((R.lay cs).uprods t) fun p => evA b p.1 * evA b p.2
  rw [Packed.Layout.uprods, usp_eq, lsum_map]
  exact (Packed.Less.lsum_uspReal _ _ _ (fun p => evA b ((R.lay cs).wform p.1) * evA b ((R.lay cs).wform p.2))
    (by simp only [evA_wform, lsum_nil]; grind)).symm
end
theorem addPad_eq (st : E2E.Lab → Place → Place → Nat → FP) (l : E2E.Lab) (G : List Place) (i : Place) (n : Nat) (f : Nat → FP) :
    addPad st l G i (tab n f) = tab n fun t => f t + padAt st l G i t := by
  apply List.ext_getElem <;> simp [addPad, tab]
end Threshold.JPf.Pk
