import NistP.Models.Link.Defs
import NistP.Arith.NetSound
import NistP.Arith.SlpEquivSound
import Mathlib.Algebra.Field.ZMod
/-! # Soundness of the polynomial part of the checker -/
set_option linter.unusedSectionVars false

namespace NistP.Link
open Isa.Sym NistP.FPoly

variable {m : Nat} [Fact m.Prime]

/-- The product of the factors. -/
def valF (u : Nat → ZMod m) : Facs → ZMod m
  | [] => 1
  | a :: l => val u a.2 * valF u l

/-- The relations, definitions and multiplications that the checker knows hold under the valuation `u`. -/
structure Alg.Ok (s : Alg) (u : Nat → ZMod m) : Prop where
  rels : ∀ k l, s.rels.get k = some l → ∀ e ∈ l, monVal u e.1 = val u e.2
  defs : ∀ x q, s.defs.get x = some q → u x = val u q
  prods : ∀ k l, s.prods.get k = some l → ∀ e ∈ l, val u e.1 = val u e.2.1 * val u e.2.2
  facs : ∀ k l, s.facs.get k = some l → ∀ e ∈ l, val u e.1 = e.2.1 * valF u e.2.2
  byFac : ∀ k l, s.byFac.get k = some l → ∀ e ∈ l, valF u e.1 = val u e.2

/-- A set of valuations that leaves the ghosts from `N` on free. -/
structure Free (W : (Nat → ZMod m) → Prop) (N : Nat) : Prop where
  ne : ∃ u, W u
  upd : ∀ u, W u → ∀ g c, N ≤ g → g % K ≠ 0 → W (Function.update u g c)

structure Alg.Good (s : Alg) (W : (Nat → ZMod m) → Prop) : Prop where
  free : Free W s.N
  ok : ∀ u, W u → s.Ok u

variable {s s' : Alg} {u : Nat → ZMod m} {W : (Nat → ZMod m) → Prop}

theorem Free.mono {N N' : Nat} (h : Free W N) (hN : N ≤ N') : Free W N' :=
  ⟨h.ne, fun u hu g c hg hK => h.upd u hu g c (hN.trans hg) hK⟩

private theorem hm0 : ((m : ℕ) : ZMod m) = 0 := ZMod.natCast_self m

private theorem hpos : 0 < m := (Fact.out : m.Prime).pos

theorem monEq_eq : ∀ {a b : Mon}, monEq a b = true → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [monEq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, monEq_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem termsEq_eq {p q : Terms} (h : termsEq p q = true) : p = q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons _ _ => cases h
  | cons t p ih => cases q with
    | nil => cases h
    | cons t' q =>
      obtain ⟨a, c⟩ := t; obtain ⟨b, d⟩ := t'
      simp only [termsEq, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1.1, monEq_eq h.1.2, ih h.2]

theorem listEq_eq {p q : List Terms} (h : listEq p q = true) : p = q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons _ _ => cases h
  | cons t p ih => cases q with
    | nil => cases h
    | cons t' q =>
      simp only [listEq, Bool.and_eq_true] at h
      rw [termsEq_eq h.1, ih h.2]

theorem val_add' (p q : Terms) : val u (add m p q) = val u p + val u q := val_add u hm0 p q

theorem val_mul' (p q : Terms) : val u (mul m p q) = val u p * val u q := val_mul u hm0 p q

theorem val_neg' (p : Terms) : val u (neg m p) = -val u p := val_neg u hm0 hpos p

theorem val_const' (c : Int) : val u (const m c) = c := val_const u hm0 hpos c

theorem val_mulTerm' (a : Mon) (c : Nat) (q : Terms) :
    val u (mulTerm m a c q) = c * monVal u a * val u q := val_mulTerm u hm0 a c q

theorem val_one (x : Nat) : val u [([x], 1)] = u x := by simp [val, monVal]

theorem val_sub (p q : Terms) : val u (sub m p q) = val u p - val u q := by
  rw [sub, val_add', val_neg', sub_eq_add_neg]

theorem val_monic (p : Terms) : val u (monic m p) = (inv m (lead p).2 : ZMod m) * val u p := by
  rw [monic, val_mulTerm']; simp [monVal]

theorem lookMon_mem {a : Mon} {r : Terms} : ∀ {l : List (Mon × Terms)}, lookMon a l = some r → (a, r) ∈ l
  | [], h => by cases h
  | (b, q) :: l, h => by
    unfold lookMon at h
    cases e : monEq a b
    · rw [e] at h; exact List.mem_cons_of_mem _ (lookMon_mem h)
    · rw [e] at h; cases h; rw [monEq_eq e]; exact List.mem_cons_self ..

theorem Alg.Ok.find (h : s.Ok u) {a : Mon} {r : Terms} (e : s.find a = some r) : monVal u a = val u r := by
  unfold Alg.find at e
  split at e
  · cases e
  · rename_i l hl; exact h.rels _ l hl _ (lookMon_mem e)

theorem splits_val : ∀ {a : Mon} {e : Nat × Mon}, e ∈ splits a → monVal u a = u e.1 * monVal u e.2
  | [], _, h => by cases h
  | x :: a, e, h => by
    simp only [splits, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨e', he, rfl⟩
    · rfl
    · simp only [monVal, splits_val he]; ring

theorem Alg.Ok.findOne (h : s.Ok u) {pre : Mon} {r : Terms} {z : ZMod m} :
    ∀ {l : List (Nat × Mon)}, (∀ e ∈ l, z = u e.1 * monVal u e.2) → s.findOne m pre l = some r →
      val u r = monVal u pre * z
  | [], _, e => by cases e
  | (x, a) :: l, hl, e => by
    unfold Alg.findOne at e
    split at e
    · rename_i q hq
      cases e
      rw [val_mulTerm', ← h.find hq, monVal_ins, hl _ (List.mem_cons_self ..)]; push_cast; ring
    · exact h.findOne (fun e he => hl e (List.mem_cons_of_mem _ he)) e

theorem Alg.Ok.findTwo (h : s.Ok u) {r : Terms} {z : ZMod m} :
    ∀ {l : List (Nat × Mon)}, (∀ e ∈ l, z = u e.1 * monVal u e.2) → s.findTwo m l = some r → val u r = z
  | [], _, e => by cases e
  | (x, a) :: l, hl, e => by
    unfold Alg.findTwo at e
    split at e
    · rename_i q hq
      cases e
      rw [h.findOne (fun e he => splits_val he) hq, hl _ (List.mem_cons_self ..)]; simp [monVal]
    · exact h.findTwo (fun e he => hl e (List.mem_cons_of_mem _ he)) e

theorem Alg.Ok.redMon (h : s.Ok u) {r : Terms} : ∀ {a : Mon}, s.redMon m a = some r → val u r = monVal u a
  | [], e => by cases e
  | [x], e => (h.find e).symm
  | x :: y :: a, e => by
    rw [Alg.redMon] at e
    split at e
    · rename_i q hq
      cases e
      rw [h.findOne (fun e he => splits_val he) hq]; simp [monVal]
    · split at e
      · rename_i q hq; cases e; exact (h.find hq).symm
      · cases ha : a.isEmpty
        · rw [ha] at e; exact h.findTwo (fun e he => splits_val he) e
        · rw [ha] at e; cases e

theorem Alg.Ok.pass (h : s.Ok u) : ∀ p : Terms, val u (s.pass m p).1 = val u p
  | [] => rfl
  | (a, c) :: p => by
    have ih := h.pass p
    unfold Alg.pass
    split
    · rename_i q _ r hq hr
      rw [hq] at ih
      simp only [val_add', val_mulTerm', h.redMon hr, val, monVal] at ih ⊢
      rw [ih]; ring
    · rename_i q hq hr
      rw [hq] at ih
      simp only [val] at ih ⊢; rw [ih]
    · rename_i q hq hr
      rw [hq] at ih
      simp only [val_add', val] at ih ⊢; rw [ih]; ring

theorem Alg.Ok.reduceF (h : s.Ok u) : ∀ (f : Nat) (p : Terms), val u (s.reduceF m f p) = val u p
  | 0, _ => rfl
  | f + 1, p => by
    have := h.pass p
    unfold Alg.reduceF
    split
    · rename_i q hq; rw [hq] at this; rw [h.reduceF f q, this]
    · rename_i q hq; rw [hq] at this; exact this

theorem Alg.Ok.reduce (h : s.Ok u) (p : Terms) : val u (s.reduce m p) = val u p := h.reduceF _ p

private theorem bucket {α : Type} {t : Trie (List α)} {Q : α → Prop} (h : ∀ k l, t.get k = some l → ∀ e ∈ l, Q e)
    {x : α} (hx : Q x) (k : Nat) :
    ∀ j l, (t.set k (x :: (t.get k).getD [])).get j = some l → ∀ e ∈ l, Q e := by
  intro j l hl e he
  rw [Trie.get_set] at hl
  split at hl
  · cases hl
    rcases List.mem_cons.1 he with rfl | he
    · exact hx
    · cases hk : t.get k with
      | none => rw [hk] at he; cases he
      | some l => rw [hk] at he; exact h k l hk e he
  · exact h j l hl e he

theorem Alg.Ok.addRel (h : s.Ok u) {p : Terms} (hp : val u p = 0) : (s.addRel m p).Ok u := by
  unfold Alg.addRel
  simp only
  split
  · exact h
  · refine ⟨bucket h.rels ?_ _, h.defs, h.prods, h.facs, h.byFac⟩
    rw [val_sub, val_monic, h.reduce, hp]; simp [val]

theorem Alg.Ok.addProd (h : s.Ok u) {r a b : Terms} (e : val u r = val u a * val u b) :
    (s.addProd m r a b).Ok u := by
  refine ⟨h.rels, h.defs, bucket h.prods ?_ _, h.facs, h.byFac⟩
  simp only [val_mulTerm', e]; ring

theorem Alg.Ok.setDef (h : s.Ok u) {x : Nat} {q : Terms} (e : u x = val u q) (N : Nat) (t : Trie Nat) :
    Alg.Ok { s with N := N, defs := s.defs.set x q, smp := t } u := by
  refine ⟨h.rels, fun y r hy => ?_, h.prods, h.facs, h.byFac⟩
  simp only [Trie.get_set] at hy
  split at hy
  · cases hy; subst_vars; exact e
  · exact h.defs y r hy

@[simp] theorem Alg.addRel_N (p : Terms) : (s.addRel m p).N = s.N := by
  unfold Alg.addRel
  simp only
  split <;> rfl

theorem Alg.Ok.setN (h : s.Ok u) (N : Nat) : Alg.Ok { s with N := N } u := ⟨h.1, h.2, h.3, h.4, h.5⟩

theorem Alg.Ok.note (h : s.Ok u) {r a b : Terms} (e : val u r = val u a * val u b) : (s.note m r a b).Ok u :=
  have := h.addProd e; ⟨this.1, this.2, this.3, this.4, this.5⟩

theorem valF_append (l r : Facs) : valF u (l ++ r) = valF u l * valF u r := by
  induction l with
  | nil => simp [valF]
  | cons a l ih => simp only [List.cons_append, valF, ih, mul_assoc]

theorem valF_merge (l r : Facs) : valF u (merge l r) = valF u l * valF u r := by
  induction l generalizing r with
  | nil => simp [merge, valF]
  | cons a l ih =>
    rw [merge]
    induction r with
    | nil => simp [mergeHead, valF]
    | cons b r ihr => unfold mergeHead; cases Nat.ble a.1 b.1 <;> simp only [cond, valF, ih, ihr] <;> ring

theorem termsEq'_val : ∀ {l r : Facs}, termsEq' l r = true → valF u l = valF u r
  | [], [], _ => rfl
  | a :: l, b :: r, h => by
    simp only [termsEq', Bool.and_eq_true] at h
    rw [valF, valF, termsEq_eq h.1.2, termsEq'_val h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem mem_getD {α : Type} {t : Trie (List α)} {Q : α → Prop} (h : ∀ k l, t.get k = some l → ∀ e ∈ l, Q e)
    (k : Nat) : ∀ e ∈ (t.get k).getD [], Q e := by
  cases g : t.get k with
  | none => simp
  | some l => exact h k l g

theorem lookFac_mem {p : Terms} {r} : ∀ {l}, lookFac p l = some r → (p, r) ∈ l
  | [], h => by cases h
  | (q, t) :: l, h => by
    unfold lookFac at h
    cases e : termsEq p q
    · rw [e] at h; exact List.mem_cons_of_mem _ (lookFac_mem h)
    · rw [e] at h; cases h; rw [termsEq_eq e]; exact List.mem_cons_self ..

theorem cast_inv {c : Nat} (h : Nat.beq (c * inv m c % m) 1 = true) : (c : ZMod m) * (inv m c : ZMod m) = 1 := by
  rw [← Nat.cast_mul, ← ZMod.natCast_mod, Nat.eq_of_beq_eq_true h, Nat.cast_one]

theorem Alg.Ok.facOf1 (h : s.Ok u) (x : Terms) : val u x = (s.facOf1 m x).1 * valF u (s.facOf1 m x).2 := by
  unfold Alg.facOf1
  simp only
  cases g : isConst x
  · cases g' : Nat.beq ((lead x).2 * inv m (lead x).2 % m) 1
    · simp [valF]
    · have e : val u x = (lead x).2 * val u (monic m x) := by rw [val_monic, ← mul_assoc, cast_inv g', one_mul]
      simp only [cond]
      split
      · rename_i r hr
        have := mem_getD h.facs _ _ (lookFac_mem hr)
        simp only at this
        rw [e, this, ZMod.natCast_mod, Nat.cast_mul, mul_assoc]
      · simp only [valF, mul_one]; exact e
  · unfold isConst at g
    split at g
    · simp [lead, val]
    · simp [lead, val, valF, monVal]
    · cases g

theorem Alg.Ok.facMon (h : s.Ok u) (c : Nat) : ∀ a : Mon,
    (c : ZMod m) * monVal u a = (s.facMon m c a).1 * valF u (s.facMon m c a).2
  | [] => rfl
  | v :: a => by
    have e := h.facOf1 [([v], 1)]
    rw [val_one] at e
    simp only [Alg.facMon, monVal, valF_merge, ZMod.natCast_mod, Nat.cast_mul]
    linear_combination u v * h.facMon c a + ((s.facMon m c a).1 * valF u (s.facMon m c a).2) * e

theorem Alg.Ok.facOf (h : s.Ok u) (x : Terms) : val u x = (s.facOf m x).1 * valF u (s.facOf m x).2 := by
  unfold Alg.facOf
  split
  · rw [← h.facMon, val, val, add_zero]
  · exact h.facOf1 _

theorem lookProd_val {p : Facs} {r} : ∀ {l}, (∀ e ∈ l, valF u e.1 = val u e.2) → lookProd p l = some r →
    valF u p = val u r
  | [], _, h => by cases h
  | (q, t) :: l, hl, h => by
    unfold lookProd at h
    cases e : termsEq' p q
    · rw [e] at h; exact lookProd_val (fun e he => hl e (List.mem_cons_of_mem _ he)) h
    · rw [e] at h; cases h; rw [termsEq'_val e]; exact hl _ (List.mem_cons_self ..)

theorem Alg.Ok.prodOf (h : s.Ok u) {l : Facs} {r : Terms} (e : s.prodOf l = some r) : valF u l = val u r :=
  lookProd_val (mem_getD h.byFac _) e

theorem Alg.Ok.addFac (h : s.Ok u) {r : Terms} {c : Nat} {l : Facs} (e : val u r = c * valF u l) :
    (s.addFac m r c l).Ok u := by
  unfold Alg.addFac
  rw [Bool.cond_eq_ite]
  split
  · rename_i g
    simp only [Bool.and_eq_true] at g
    refine ⟨h.rels, h.defs, h.prods, bucket h.facs ?_ _, bucket h.byFac ?_ _⟩
    · simp only [val_monic, e, ZMod.natCast_mod, Nat.cast_mul, mul_assoc]
    · simp only [val_mulTerm', e, monVal]
      linear_combination (-valF u l) * cast_inv g.1.1
  · exact h

@[simp] theorem Alg.addFac_N (r : Terms) (c : Nat) (l : Facs) : (s.addFac m r c l).N = s.N := by
  unfold Alg.addFac; rw [Bool.cond_eq_ite]; split <;> rfl

theorem facEq_val {a b : Nat × Facs} (h : facEq a b = true) : (a.1 : ZMod m) * valF u a.2 = b.1 * valF u b.2 := by
  simp only [facEq, Bool.and_eq_true, Nat.beq_eq] at h
  rw [h.1, termsEq'_val h.2]

theorem val_substMon1 {x : Nat} {q : Terms} (e : u x = val u q) (c : Nat) :
    ∀ a : Mon, val u (substMon1 m x q c a) = c * monVal u a
  | [] => by simp [substMon1, val]
  | v :: a => by
    unfold substMon1
    cases hv : Nat.beq v x
    · simp only [cond, val_mulTerm', val_substMon1 e c a, monVal]; push_cast; ring
    · simp only [cond, val_mul', val_substMon1 e c a, monVal, Nat.eq_of_beq_eq_true hv, e]; ring

theorem val_subst1 {x : Nat} {q : Terms} (e : u x = val u q) : ∀ p : Terms, val u (subst1 m x q p) = val u p
  | [] => rfl
  | (a, c) :: p => by simp only [subst1, val_add', val_substMon1 e, val_subst1 e p, val]

theorem zeroX_val {d : Trie Terms} (hd : ∀ x q, d.get x = some q → u x = val u q) :
    ∀ (f : Nat) (p : Terms), zeroX m d f p = true → val u p = 0
  | _, [], _ => rfl
  | 0, _ :: _, h => by simp [zeroX] at h
  | f + 1, t :: p, h => by
    unfold zeroX at h
    rw [Bool.and_eq_true] at h
    have h := h.2
    split at h
    · cases h
    · split at h
      · rename_i q hq
        rw [← val_subst1 (hd _ q hq)]; exact zeroX_val hd f _ h
      · cases h

theorem Alg.Ok.same (h : s.Ok u) {p q : Terms} (e : s.same m p q = true) : val u p = val u q := by
  simp only [Alg.same, Bool.or_eq_true, List.isEmpty_iff] at e
  rcases e with ((e | e) | e) | e
  · rw [termsEq_eq e]
  · have := h.reduce (sub m p q)
    rw [e, val_sub] at this
    exact sub_eq_zero.1 this.symm
  · rw [h.facOf p, h.facOf q, facEq_val e]
  · have := zeroX_val h.defs _ _ (Bool.and_eq_true_iff.1 e).2
    rwa [h.reduce, val_sub, sub_eq_zero] at this

theorem Alg.Ok.sames (h : s.Ok u) {p q : List Terms} (e : s.sames m p q = true) :
    p.map (val u) = q.map (val u) := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons _ _ => cases e
  | cons t p ih => cases q with
    | nil => cases e
    | cons t' q =>
      simp only [Alg.sames, Bool.and_eq_true] at e
      simp only [List.map_cons, h.same e.1, ih e.2]

theorem ok_congr {N : Nat} {u u' : Nat → ZMod m} (hu : ∀ i, i < N ∨ i % K = 0 → u' i = u i) {p : Terms}
    (h : ok N p = true) : val u' p = val u p := by
  have hm : ∀ a : Mon, monOk N a = true → monVal u' a = monVal u a := by
    intro a ha
    induction a with
    | nil => rfl
    | cons x a ih =>
      simp only [monOk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at ha
      simp only [monVal, hu x ha.1, ih ha.2]
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨a, c⟩ := t
    simp only [ok, Bool.and_eq_true] at h
    simp only [val, hm a h.1, ih h.2]

theorem ok_mono {N N' : Nat} (hN : N ≤ N') {p : Terms} (h : ok N p = true) : ok N' p = true := by
  have hm : ∀ a : Mon, monOk N a = true → monOk N' a = true := by
    intro a ha
    induction a with
    | nil => rfl
    | cons x a ih =>
      simp only [monOk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at ha ⊢
      exact ⟨ha.1.imp_left fun h => h.trans_le hN, ih ha.2⟩
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨a, c⟩ := t
    simp only [ok, Bool.and_eq_true] at h ⊢
    exact ⟨hm a h.1, ih h.2⟩

theorem ok_update {N g : Nat} {p : Terms} (h : ok N p = true) (hg : N ≤ g) (hK : g % K ≠ 0) (c : ZMod m) :
    val (Function.update u g c) p = val u p :=
  ok_congr (u := u) (fun i hi => Function.update_of_ne (show i ≠ g by rintro rfl; omega) _ _) h

/-- The result of a computation on the state: a smaller set of valuations, on which `Q` holds. -/
def Alg.Ext (W : (Nat → ZMod m) → Prop) (s' : Alg) (Q : (Nat → ZMod m) → Prop) : Prop :=
  ∃ W', s'.Good W' ∧ (∀ u, W' u → W u) ∧ ∀ u, W' u → Q u

theorem Alg.Good.mulCut (h : s.Good W) {x y q : Terms} (e : s.mulCut m x y = some (s', q)) :
    s'.Ext W fun u => val u q = val u x * val u y := by
  unfold Alg.mulCut at e
  cases h1 : (isConst x || isConst y)
  swap
  · rw [h1] at e; cases e; exact ⟨W, h, fun _ h => h, fun u _ => val_mul' x y⟩
  rw [h1] at e
  simp only [cond] at e
  have hr : ∀ u, W u → val u (s.reduce m (mul m x y)) = val u x * val u y := fun u hu => by
    rw [(h.ok u hu).reduce, val_mul']
  generalize s.reduce m (mul m x y) = r at e hr
  have hf : ∀ u, W u → val u x * val u y = ((s.facOf m x).1 * (s.facOf m y).1 % m : Nat) *
      valF u (merge (s.facOf m x).2 (s.facOf m y).2) := fun u hu => by
    rw [valF_merge, ZMod.natCast_mod, Nat.cast_mul, mul_mul_mul_comm, ← (h.ok u hu).facOf, ← (h.ok u hu).facOf]
  generalize (s.facOf m x).1 * (s.facOf m y).1 % m = c at e hf
  generalize merge (s.facOf m x).2 (s.facOf m y).2 = l at e hf
  split at e
  · rename_i t ht
    cases e
    have k : ∀ u, W u → val u (mulTerm m [] c t) = val u x * val u y := fun u hu => by
      rw [val_mulTerm', hf u hu, (h.ok u hu).prodOf ht]; simp [monVal]
    exact ⟨W, ⟨by simpa [Alg.note, Alg.addOp, Alg.addProd] using h.free, fun u hu =>
      ((h.ok u hu).addRel (by rw [val_sub, hr u hu, k u hu, sub_self])).note (k u hu)⟩, fun _ h => h,
      fun u hu => ((h.ok u hu).reduce _).trans (k u hu)⟩
  split at e
  · cases e
    exact ⟨W, ⟨by simpa [Alg.note, Alg.addOp, Alg.addProd] using h.free, fun u hu =>
      ((h.ok u hu).note (hr u hu)).addFac ((hr u hu).trans (hf u hu))⟩, fun _ h => h, hr⟩
  split at e
  swap
  · cases e
  rename_i h3
  cases e
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
  have hK : s.N % K ≠ 0 := by
    intro h0; rw [h0] at h3; simp at h3
  refine ⟨fun u => W u ∧ u s.N = val u r, ⟨⟨?_, ?_⟩, fun u hu => ?_⟩, fun _ h => h.1, fun u hu => ?_⟩
  · obtain ⟨u, hu⟩ := h.free.ne
    exact ⟨_, h.free.upd u hu s.N (val u r) le_rfl hK, by rw [ok_update h3.2 le_rfl hK]; simp⟩
  · intro u hu g c hg hgK
    have hg' : s.N + 1 ≤ g := by simpa [Alg.note, Alg.addOp, Alg.addProd] using hg
    refine ⟨h.free.upd u hu.1 g c (by omega) hgK, ?_⟩
    rw [ok_update h3.2 (by omega) hgK, Function.update_of_ne (by omega), hu.2]
  · refine (Alg.Ok.note (Alg.Ok.addRel ((h.ok u hu.1).setDef hu.2 _ _) ?_) ?_).addFac ?_
    · rw [val_sub, val_one, hu.2, sub_self]
    · rw [val_one, hu.2, hr u hu.1]
    · rw [val_one, hu.2, hr u hu.1, hf u hu.1]
  · show val u [([s.N], 1)] = _
    rw [val_one, hu.2, hr u hu.1]

theorem val_getD (env : List Terms) (i : Nat) :
    val u (env.getD i []) = (env.map (val u)).getD i ((0 : Int) : ZMod m) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases env[i]? <;> simp [val]

theorem Alg.Good.evalE {env : List Terms} (ex : Expr) : ∀ {s s' : Alg} {W : (Nat → ZMod m) → Prop} {q : Terms},
    s.Good W → Alg.evalE m env ex s = some (s', q) →
      s'.Ext W fun u => val u q = ex.eval (env.map (val u)) := by
  induction ex with
  | var i => intro s s' W q h e; cases e; exact ⟨W, h, fun _ h => h, fun u _ => val_getD env i⟩
  | const c => intro s s' W q h e; cases e; exact ⟨W, h, fun _ h => h, fun u _ => val_const' c⟩
  | add a b iha ihb | sub a b iha ihb =>
    intro s s' W q h e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨W1, g1, s1, q1⟩ := iha h hx
    obtain ⟨W2, g2, s2, q2⟩ := ihb g1 hy
    exact ⟨W2, g2, fun u h => s1 u (s2 u h), fun u hu => by
      simp only [val_add', val_sub, Expr.eval, q1 u (s2 u hu), q2 u hu]⟩
  | neg a iha | smul c a iha =>
    intro s s' W q h e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨W1, g1, s1, q1⟩ := iha h hx
    exact ⟨W1, g1, s1, fun u hu => by simp only [val_neg', val_mul', val_const', Expr.eval, q1 u hu]⟩
  | mul a b iha ihb =>
    intro s s' W q h e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨W1, g1, s1, q1⟩ := iha h hx
    obtain ⟨W2, g2, s2, q2⟩ := ihb g1 hy
    obtain ⟨W3, g3, s3, q3⟩ := g2.mulCut e
    exact ⟨W3, g3, fun u h => s1 u (s2 u (s3 u h)), fun u hu => by
      simp only [Expr.eval, q3 u hu, q1 u (s2 u (s3 u hu)), q2 u (s3 u hu)]⟩
  | sq a iha =>
    intro s s' W q h e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨W1, g1, s1, q1⟩ := iha h hx
    obtain ⟨W3, g3, s3, q3⟩ := g1.mulCut e
    exact ⟨W3, g3, fun u h => s1 u (s3 u h), fun u hu => by
      simp only [Expr.eval, q3 u hu, q1 u (s3 u hu)]⟩

theorem Alg.Good.evalLines (es : List Expr) : ∀ {env o : List Terms} {s s' : Alg} {W : (Nat → ZMod m) → Prop},
    s.Good W → Alg.evalLines m es env s = some (s', o) →
      s'.Ext W fun u => o.map (val u) = Slp.runLines (env.map (val u)) es := by
  induction es with
  | nil => intro env o s s' W h e; cases e; exact ⟨W, h, fun _ h => h, fun _ _ => rfl⟩
  | cons ex es ih =>
    intro env o s s' W h e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨W1, g1, s1, q1⟩ := Alg.Good.evalE ex h hx
    obtain ⟨W2, g2, s2, q2⟩ := ih g1 e
    exact ⟨W2, g2, fun u h => s1 u (s2 u h), fun u hu => by
      show o.map (val u) = _
      rw [q2 u hu, Slp.runLines, List.map_append, List.map_singleton, q1 u (s2 u hu)]⟩

theorem Alg.Good.evalSlp (h : s.Good W) {p : Slp} {a o : List Terms} (e : s.evalSlp m p a = some (s', o)) :
    ∃ W', s'.Good W' ∧ (∀ u, W' u → W u) ∧ ∀ u, W' u → p.eval (a.map (val u)) = o.map (val u) := by
  obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  obtain ⟨W1, g1, s1, q1⟩ := Alg.Good.evalLines _ h hx
  refine ⟨W1, g1, s1, fun u hu => ?_⟩
  simp only [Slp.eval, ← q1 u hu, List.map_map]
  exact List.map_congr_left fun i _ => (val_getD _ i).symm

theorem Alg.Ok.define (h : s.Ok u) {q : List Terms} {b : Nat}
    (e : q.map (val u) = (outP b q.length).map (val u)) : (s.define m q b).Ok u := by
  induction q generalizing s b with
  | nil => exact h
  | cons t q ih =>
    simp only [List.length_cons, outP, List.map_cons, List.cons.injEq, val_one] at e
    refine ih (Alg.Ok.addRel (h.setDef e.1.symm s.N _) ?_) e.2
    rw [val_sub, val_one, e.1, sub_self]

@[simp] theorem Alg.define_N (q : List Terms) (b : Nat) : (s.define m q b).N = s.N := by
  induction q generalizing s b with
  | nil => rfl
  | cons t q ih => rw [Alg.define, ih, Alg.addRel_N]

theorem val_linP {v : Nat → ZMod m} (h : ∀ i, u (K * i) = v i) (l : Arith.Net.Lin) :
    val u (linP m l) = l.eval v := by
  obtain ⟨t, c⟩ := l
  simp only [linP, Arith.Net.Lin.eval]
  induction t with
  | nil => simp [val_const', Arith.Net.linSum]
  | cons e t ih =>
    obtain ⟨i, d⟩ := e
    simp only [List.foldr_cons, val_add', val_mulTerm', val_const', ih, Arith.Net.linSum, monVal, h]
    push_cast; ring

theorem val_outP {v : Nat → ZMod m} (h : ∀ i, u (K * i) = v i) (b n : Nat) :
    (outP b n).map (val u) = (List.range' b n).map v := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [outP, List.range', val_one, h, ih]

theorem val_evalPs (env : List Terms) (l : List Expr) :
    (evalPs m env l).map (val u) = l.map (Expr.eval (env.map (val u))) := by
  simp only [evalPs, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  have := (hom u (hm0 (m := m)) hpos).expr (env.map fun t => (⟨t⟩ : FPoly m)) e
  simpa [List.map_map, Function.comp_def] using this

theorem Alg.Ok.facE (h : s.Ok u) (env : List Terms) (e : Expr) :
    e.eval (env.map (val u)) = (s.facE m env e).1 * valF u (s.facE m env e).2 := by
  have base : ∀ e : Expr, e.eval (env.map (val u)) = (s.facOf m (s.reduce m (evalP m env e))).1 *
      valF u (s.facOf m (s.reduce m (evalP m env e))).2 := fun e => by
    rw [← h.facOf, h.reduce]
    exact (List.cons.inj (val_evalPs (u := u) env [e])).1.symm
  induction e with
  | mul a b iha ihb =>
    simp only [Alg.facE, Expr.eval, valF_merge, ZMod.natCast_mod, Nat.cast_mul]
    rw [mul_mul_mul_comm, ← iha, ← ihb]
  | sq a iha =>
    simp only [Alg.facE, Expr.eval, valF_merge, ZMod.natCast_mod, Nat.cast_mul]
    rw [mul_mul_mul_comm, ← iha]
  | smul c a iha =>
    have e : ((lead (const m c)).2 : ZMod m) = c := by
      rw [← val_const' (u := u) c, const, mulTerm]
      cases Nat.beq ((c % m).toNat * 1 % m) 0 <;> simp [mulTerm, lead, val, monMul, monVal]
    simp only [Alg.facE, Expr.eval, ZMod.natCast_mod, Nat.cast_mul, e]
    rw [mul_assoc, ← iha]
  | neg a iha =>
    simp only [Alg.facE, Expr.eval, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pred (hpos (m := m)), hm0]
    rw [mul_assoc, ← iha]; ring
  | _ => exact base _

theorem length_fresh (N k : Nat) : (fresh N k).length = k := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih => simp [fresh, ih]

theorem val_fresh (N k : Nat) : (fresh N k).map (val u) = (List.range' N k).map u := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih => simp [fresh, List.range', val_one, ih]

/-- The ghosts `N, .., N + k - 1` can be given any values. -/
theorem Free.setList {N₀ : Nat} (h : Free W N₀) : ∀ (g : List (ZMod m)) {N : Nat} {u : Nat → ZMod m}, W u → N₀ ≤ N →
    0 < N % K → N % K + g.length < K →
    ∃ u', W u' ∧ (∀ i, i < N ∨ i % K = 0 → u' i = u i) ∧ (List.range' N g.length).map u' = g
  | [], _, u, hu, _, _, _ => ⟨u, hu, fun _ _ => rfl, rfl⟩
  | c :: g, N, u, hu, hN, h0, hk => by
    simp only [List.length_cons, K] at hk h0
    obtain ⟨u', h1, h2, h3⟩ := h.setList g (N := N + 1) (h.upd u hu N c hN (by simp only [K]; omega)) (by omega)
      (by simp only [K]; omega) (by simp only [K]; omega)
    refine ⟨u', h1, fun i hi => ?_, ?_⟩
    · rw [h2 i (hi.imp_left Nat.lt_succ_of_lt), Function.update_of_ne]
      rintro rfl; simp only [K] at hi; omega
    · simp only [List.length_cons, List.range', List.map_cons, h3, h2 N (.inl (Nat.lt_succ_self _))]
      simp

/-- New ghosts can take any values, and a property of their values and of older polynomials cuts out a set of
valuations that leaves the later ghosts free. -/
theorem Free.fresh {N k : Nat} (h : Free W N) (h0 : 0 < N % K) (hk : N % K + k < K) {env : List Terms}
    (he : env.all (ok N) = true) {Q : List (ZMod m) → Prop}
    (hQ : ∀ u, W u → ∃ g : List (ZMod m), g.length = k ∧ Q (env.map (val u) ++ g)) :
    Free (fun u => W u ∧ Q ((env ++ fresh N k).map (val u))) (N + k) := by
  have henv : ∀ {u u' : Nat → ZMod m}, (∀ i, i < N ∨ i % K = 0 → u' i = u i) →
      env.map (val u') = env.map (val u) := fun hu =>
    List.map_congr_left fun p hp => ok_congr hu (List.all_eq_true.1 he p hp)
  constructor
  · obtain ⟨u, hu⟩ := h.ne
    obtain ⟨g, rfl, hg⟩ := hQ u hu
    obtain ⟨u', h1, h2, h3⟩ := h.setList g hu le_rfl h0 hk
    exact ⟨u', h1, by rwa [List.map_append, val_fresh, h3, henv h2]⟩
  · intro u hu g c hg hK
    refine ⟨h.upd u hu.1 g c (by omega) hK, ?_⟩
    have e1 := henv (u := u) (u' := Function.update u g c) fun i hi =>
      Function.update_of_ne (by rintro rfl; omega) _ _
    have e2 : (List.range' N k).map (Function.update u g c) = (List.range' N k).map u :=
      List.map_congr_left fun i hi => Function.update_of_ne (by
        rw [List.mem_range'_1] at hi; omega) _ _
    have := hu.2
    rw [List.map_append, val_fresh] at this ⊢
    rwa [e1, e2]

end NistP.Link
