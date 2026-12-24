import Seed.Proof.KeyNtt
import Seed.Proof.PhaseKeys
/-! # Layouts meet the phase's premises -/
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Seed.Phase
open Classical Seed.Keys Seed.Setup
variable {A : Kinds} {K G Col I Root U C : Type} {k f : ℕ}
section Any
variable (L : KeyLayout U Col f) (m : Timelock.Kem C) (y : Fin (f + 1) × Col → Zp) (ω : U × Fin 44 → Zp)

/-- The linear part of the entries. -/
def linEntries : KeyPoints U →ₗ[Zp] (U → KeyEntry) where
  toFun t u := let o := Bt.lin m (fun x => y (L.sq (u, x))) (rho fun l => ω (u, l)) (valsOf t.1 u)
    if Keyed L.sq y u then (o.2.1, fun g => o.2.2 g - t.2 (u, g)) else 0
  map_add' a b := funext fun u => by
    simp only [Pi.add_apply, show valsOf (a + b).1 u = valsOf a.1 u + valsOf b.1 u from rfl, map_add]
    split_ifs
    · refine Prod.ext rfl (funext fun g => ?_)
      simp only [Prod.snd_add, Pi.add_apply]
      ring
    · exact (add_zero _).symm
  map_smul' c a := funext fun u => by
    simp only [Pi.smul_apply, RingHom.id_apply, show valsOf (c • a).1 u = c • valsOf a.1 u from rfl, map_smul]
    split_ifs
    · refine Prod.ext rfl (funext fun g => ?_)
      simp only [Prod.smul_snd, Pi.smul_apply, smul_sub]
    · exact (smul_zero _).symm
theorem linEntries_at (t u) : linEntries L m y ω t u =
    let o := Bt.lin m (fun x => y (L.sq (u, x))) (rho fun l => ω (u, l)) (valsOf t.1 u)
    if Keyed L.sq y u then (o.2.1, fun g => o.2.2 g - t.2 (u, g)) else 0 := rfl
theorem linEntries_add (t) : linEntries L m y ω t + keyEntries L.sq m y ω 0 = keyEntries L.sq m y ω t :=
    funext fun u => by
  simp only [Pi.add_apply, linEntries_at, keyEntries, Bt.forms_eq, show valsOf (0 : KeyPoints U).1 u = 0 from rfl,
    map_zero]
  split_ifs
  · refine Prod.ext (by simp) (funext fun g => ?_)
    simp only [Prod.snd_add, Pi.add_apply, Prod.snd_zero, Pi.zero_apply]
    ring
  · exact add_zero _
theorem cover_lin (c : Zp) (a b) : keyCover L m y ω (c • a + b) = c • keyCover L m y ω a + keyCover L m y ω b := by
  funext ⟨u, o⟩
  cases o with
  | inr l => simp [keyCover]
  | inl x =>
    simp only [keyCover, Sum.elim_inl, Pi.add_apply, Pi.smul_apply]
    split_ifs
    · have e : unpackLow (fun g => c • a (u, g) + b (u, g)) = c • unpackLow (fun g => a (u, g)) +
          unpackLow fun g => b (u, g) := by
        funext i j; simp only [unpackLow, Pi.add_apply, Pi.smul_apply]; split_ifs <;> simp
      have e' : ∀ (M : Mat) (p q : Keys.Vec), ![c • p + q, 0 - app M (c • p + q)] =
          c • ![p, 0 - app M p] + ![q, 0 - app M q] := fun M p q => by
        funext t
        fin_cases t <;> simp [Bt.app_add, Bt.app_smul, add_comm]
      simp only [back, e, e', unsign_lin, Pi.add_apply, Pi.smul_apply]
    · simp
def keyCoverL : (U × Fin 205 → Zp) →ₗ[Zp] (KeyV U → Zp) where
  toFun := keyCover L m y ω
  map_add' a b := by simpa only [one_smul] using cover_lin L m y ω 1 a b
  map_smul' c a := by
    have z : keyCover L m y ω 0 = 0 := by
      have := cover_lin L m y ω 1 0 0
      rwa [one_smul, one_smul, add_zero, left_eq_add] at this
    simpa only [add_zero, z, RingHom.id_apply] using cover_lin L m y ω c a 0
theorem linEntries_cover (t) : linEntries L m y ω (keyCover L m y ω t, t) = 0 := funext fun u => by
  rw [linEntries_at]
  dsimp only
  split_ifs with c
  · obtain ⟨a, ha⟩ := c.2
    have : valsOf (keyCover L m y ω t) u =
        back m (fun x => y (L.sq (u, x))) (rho fun l => ω (u, l)) (0, 0, fun g => t (u, g)) := by
      refine Prod.ext (funext fun x => ?_) rfl
      simp only [valsOf, keyCover, Sum.elim_inl, if_pos c]
    rw [this, ha, Bt.lin_back m _ (ha ▸ c.1)]
    exact Prod.ext rfl (funext fun g => sub_self _)
  · rfl
variable {L} (r : L.Reads)
def keyLin : KeyPoints U →ₗ[Zp] (Fin (f + 1) × Col → Zp) := (r y).1.mk' _ ∘ₗ linEntries L m y ω
theorem keyLin_add (t) : keyLin m y ω r t + keyForms L m y ω 0 = keyForms L m y ω t :=
  ((r y).1.map_add _ _).symm.trans (congrArg (L.put y) (linEntries_add L m y ω t))

variable {m} {w : KeyCore A K G Col I Root U k f} (h : Laid L m w)
include h
theorem Laid.keyish : Keyish L.sq m w := ⟨h.square, h.digit, fun y ω t t' e =>
  add_right_cancel ((h.lin y ω t).trans ((congrArg (L.put y) e).trans (h.lin y ω t').symm))⟩
include r
theorem Laid.lin_eq (y ω t) : w.base.lin y ω t = L.put y (linEntries L m y ω t) :=
  add_right_cancel ((h.lin y ω t).trans (keyLin_add m y ω r t).symm)
theorem Laid.holds : Holds L m w := fun y ω t u c => by
  rw [h.const, h.lin]
  exact (r y).2 _ u c
theorem Laid.covers (y ω t) : (∀ l, w.cover y ω t (w.base.digit l) = 0) ∧ w.base.lin y ω (w.cover y ω t, t) = 0 := by
  refine ⟨fun l => by rw [h.cover, h.digit]; rfl, ?_⟩
  rw [h.lin_eq r, h.cover, linEntries_cover, (r y).1.map_zero]
theorem Laid.solves : Solves w := And.symm <| And.intro (h.covers r) fun y t => by
  refine ⟨fun l => by rw [h.solve, h.digit]; rfl, ?_⟩
  rw [h.solve, h.lin_eq r, h.lin_eq r]
  generalize (fun l => t.1 (w.base.digit l)) = ω
  refine congrArg (L.put y) (funext fun u => ?_)
  by_cases c : Keyed L.sq y u
  · obtain ⟨a, ha⟩ := c.2
    rw [← (r y).2 (linEntries L m y ω t) u c]
    generalize L.put y (linEntries L m y ω t) = o
    have e : signs (fun x => y (L.sq (u, x))) (valsOf (keySolve L y ω o).1 u).1 = ![0, (L.get y o u).1] := by
      have : (valsOf (keySolve L y ω o).1 u).1 = unsign (fun x => y (L.sq (u, x))) ![0, (L.get y o u).1] := by
        funext x
        simp only [valsOf, keySolve, Sum.elim_inl, if_pos c]
      rw [this, ha]
      exact Bt.signs_unsign (ha ▸ c.1) _
    have z : Bt.packL 0 = 0 := by simpa using Bt.packL_smul 0 0
    simp only [linEntries_at, if_pos c, Bt.lin, LinearMap.coe_mk, AddHom.coe_mk, e, Matrix.cons_val_zero,
      Matrix.cons_val_one, app_zero, z, zero_add, Pi.zero_apply, zero_sub]
    exact Prod.ext rfl (funext fun g => (congrArg Neg.neg (if_pos c)).trans (neg_neg _))
  · simp only [linEntries_at, if_neg c]
omit h r
variable (A K G I Root k L m) in
theorem layoutClaim : LayoutClaim A K G I Root k L m := fun r _ =>
  ⟨⟨_, _, fun y ω => keyLin m y ω r, _, _, keyCoverL L m, rfl, rfl, fun _ _ => rfl, fun y ω => keyLin_add m y ω r, rfl,
    fun _ _ _ => rfl⟩, fun h => ⟨h.keyish, h.solves r, h.holds r⟩⟩
end Any

theorem linear_of {M N : Type} [AddCommGroup M] [Module Zp M] [AddCommGroup N] [Module Zp N] {g : M → N}
    (h : ∀ (c : Zp) a b, g (c • a + b) = c • g a + g b) : IsLinearMap Zp g := by
  have z : g 0 = 0 := by
    have := h 1 0 0
    rwa [one_smul, one_smul, add_zero, left_eq_add] at this
  exact ⟨fun a b => by simpa only [one_smul] using h 1 a b, fun c a => by simpa only [add_zero, z] using h c a 0⟩
theorem slotted : Slotted := fun U Col f S y => by
  refine ⟨linear_of fun c a b => funext fun s => ?_, fun z u _ => Prod.ext (funext fun i => funext fun c => ?_)
    (funext fun g => ?_)⟩
  · by_cases h : ∃ q, S.out q = s
    · obtain ⟨⟨u, q⟩, rfl⟩ := h
      simp only [KeySlots.layout, Pi.add_apply, Pi.smul_apply, S.out.injective.extend_apply]
      cases q <;> rfl
    · simp only [KeySlots.layout, Pi.add_apply, Pi.smul_apply, Function.extend_apply' _ _ _ h, Pi.zero_apply, smul_zero,
        add_zero]
  all_goals simp only [KeySlots.layout, S.out.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

/-! ## The list of the specification -/
/-- l is c times a plus b, place by place. -/
def Comb (c : Zp) (l a b : List Zp) : Prop :=
  a.length = l.length ∧ b.length = l.length ∧ ∀ i, l.getD i 0 = c * a.getD i 0 + b.getD i 0
section Comb
variable {c : Zp} {l a b l' a' b' : List Zp}
theorem Comb.ofFn {n : ℕ} (a b : Fin n → Zp) : Comb c (List.ofFn (c • a + b)) (List.ofFn a) (List.ofFn b) :=
  ⟨by simp, by simp, fun i => by by_cases h : i < n <;> simp [List.getD_eq_getElem?_getD, h]⟩
theorem Comb.append (h : Comb c l a b) (h' : Comb c l' a' b') : Comb c (l ++ l') (a ++ a') (b ++ b') := by
  refine ⟨by simp [h.1, h'.1], by simp [h.2.1, h'.2.1], fun i => ?_⟩
  by_cases e : i < l.length
  · rw [List.getD_append _ _ _ _ e, List.getD_append _ _ _ _ (h.1 ▸ e), List.getD_append _ _ _ _ (h.2.1 ▸ e), h.2.2]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by rw [h.1]; omega),
      List.getD_append_right _ _ _ _ (by rw [h.2.1]; omega), h.1, h.2.1, h'.2.2]
theorem Comb.flatMap {α : Type} {p q r : α → List Zp} (h : ∀ u, Comb c (p u) (q u) (r u)) (ks : List α) :
    Comb c (ks.flatMap p) (ks.flatMap q) (ks.flatMap r) := by
  induction ks with
  | nil => exact ⟨rfl, rfl, fun _ => by simp⟩
  | cons u ks ih => exact (h u).append ih
theorem Comb.cut {n : ℕ} (h : Comb c l a b) : cut (f := f) (c := n) l = c • cut a + cut b := funext fun s => by
  simp only [Phase.cut, Pi.add_apply, Pi.smul_apply, h.1, h.2.1, h.2.2, smul_eq_mul]
  split_ifs <;> simp
end Comb
theorem le_rows (f n : ℕ) : n ≤ (f + 1) * widthOf f n := by
  have := Nat.lt_mul_div_succ (n + f) f.succ_pos
  unfold widthOf
  nlinarith
theorem uncut_cut {c i : ℕ} (l : List Zp) (hc : widthOf f l.length ≤ c) (hi : i < l.length) :
    uncut (f := f) (c := c) l.length (cut l) i = l.getD i 0 := by
  have h := le_rows f l.length
  have w0 : 0 < widthOf f l.length := Nat.pos_of_ne_zero fun z => by rw [z] at h; omega
  rw [uncut, dif_pos ⟨(Nat.div_lt_iff_lt_mul w0).2 (by omega), (Nat.mod_lt _ w0).trans_le hc⟩, cut,
    if_pos (Nat.mod_lt _ w0), Nat.div_add_mod']
theorem flat_length {α : Type} (l : List α) (g : α → List Zp) (n : ℕ) (h : ∀ a, (g a).length = n) :
    (l.flatMap g).length = l.length * n := by
  rw [List.length_flatMap, List.map_congr_left fun a _ => h a, List.map_const', List.sum_replicate, smul_eq_mul]
/-- Place i of the piece of item k, in a list of pieces of one length. -/
theorem flat_at {α : Type} (l : List α) (g : α → List Zp) (n : ℕ) (h : ∀ a, (g a).length = n) {k i : ℕ}
    (hk : k < l.length) (hi : i < n) : (l.flatMap g).getD (n * k + i) 0 = (g l[k]).getD i 0 := by
  have e : (List.take k l).flatMap g ++ (g l[k] ++ (l.drop (k + 1)).flatMap g) = l.flatMap g := by
    rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hk, ← List.flatMap_append, List.take_append_drop]
  have len : ((List.take k l).flatMap g).length = n * k := by
    rw [flat_length _ _ n h, List.length_take_of_le hk.le, Nat.mul_comm]
  rw [← e, List.getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by rw [h]; exact hi)]
theorem ofFn_at {n : ℕ} (a : Fin n → Zp) (i : Fin n) : (List.ofFn a).getD i.val 0 = a i := by
  simp [List.getD_eq_getElem?_getD]
/-- What one entry adds to the list. -/
def piece (z : KeyEntry) : List Zp := (List.finRange 4).flatMap (fun i => List.ofFn (ntt (z.1 i))) ++ List.ofFn z.2
theorem front_length (z : KeyEntry) : ((List.finRange 4).flatMap fun i => List.ofFn (ntt (z.1 i))).length = 1024 :=
  flat_length _ _ 256 fun _ => List.length_ofFn
theorem piece_length (z : KeyEntry) : (piece z).length = 1229 := by
  rw [piece, List.length_append, front_length, List.length_ofFn]
theorem piece_front (z : KeyEntry) (i : Fin 4) (c : Fin 256) :
    (piece z).getD (256 * i.val + c.val) 0 = ntt (z.1 i) c := by
  rw [piece, List.getD_append _ _ _ _ (by rw [front_length]; omega),
    flat_at _ _ 256 (fun _ => List.length_ofFn) (by simp) c.isLt, ofFn_at, List.getElem_finRange]
  rfl
theorem piece_back (z : KeyEntry) (g : Fin 205) : (piece z).getD (1024 + g.val) 0 = z.2 g := by
  rw [piece, List.getD_append_right _ _ _ _ (by rw [front_length]; omega), front_length, Nat.add_sub_cancel_left,
    ofFn_at]

variable {n : ℕ} (y : Fin (f + 1) × KeyCols n f → Zp)
theorem mem_keyedViews {u} : u ∈ keyedViews y ↔ Keyed (printedSquares n f) y u := by simp [keyedViews]
theorem printed_reads (n f : ℕ) : (printed n f).Reads := fun y => by
  refine ⟨linear_of fun c a b => Comb.cut (.flatMap (fun u => .append (.flatMap (fun i => ?_) _) (.ofFn _ _)) _),
    fun z u c => ?_⟩
  · rw [show ((c • a + b) u).1 i = c • (a u).1 i + (b u).1 i from rfl, Ntt.ntt_lin]
    exact Comb.ofFn _ _
  have mem := (mem_keyedViews y).2 c
  have lt := List.idxOf_lt_length_of_mem mem
  have len := flat_length (keyedViews y) (fun u => piece (z u)) 1229 fun _ => piece_length _
  have few : (keyedViews y).length ≤ n := (List.length_filter_le _ _).trans List.length_finRange.le
  have read : ∀ i < 1229, uncut ((keyedViews y).length * 1229) ((printed n f).put y z)
      (1229 * (keyedViews y).idxOf u + i) = (piece (z u)).getD i 0 := fun i hi => by
    rw [← len]
    refine (uncut_cut _ ?_ (by rw [len]; omega)).trans ?_
    · rw [len]
      exact Nat.div_le_div_right (by omega)
    · rw [flat_at _ _ 1229 (fun _ => piece_length _) lt hi, List.getElem_idxOf]
  refine Prod.ext (funext fun i => ?_) (funext fun g => (read _ (by omega)).trans (piece_back _ g))
  exact (congrArg intt (funext fun c => (read _ (by omega)).trans (piece_front _ i c))).trans (Ntt.intt_ntt _)
theorem printedClaim : Printed := by
  refine ⟨fun g => ⟨Ntt.ntt_intt g, Ntt.intt_ntt g⟩, fun n f => ⟨fun l hl u x => ?_, printed_reads n f,
    fun C m y ω t => congrArg cut (List.flatMap_congr fun u hu => ?_)⟩⟩
  · rw [cut, hl, if_pos (Fin.isLt _)]
    exact congrArg (l.getD · 0) ((Nat.div_add_mod' _ _).trans (Nat.add_comm _ _))
  · have c : Keyed (printed n f).sq y u := (mem_keyedViews y).1 hu
    simp only [keyEntries, if_pos c, forms, Pi.add_apply, Ntt.ntt_add, Ntt.convolution]
    rfl
end Seed.Phase
