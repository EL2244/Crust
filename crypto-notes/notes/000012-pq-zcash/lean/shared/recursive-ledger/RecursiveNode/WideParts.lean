import RecursiveNode.WideLayout
import RecursiveNode.LaidOutNatural
/-! The four parts are natural and give steps. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') (v : Vars W N B)
include h
theorem upsD_hom {d} : ∀ p x, upsD A' (after f v) d (f.w x) p = (upsD A v d x p).map f.w
  | [], _ => rfl
  | o :: p, x => by simp only [upsD, map_cons, ← upsD_hom p, h.Hb, h.sel, map_nil]; rfl
theorem slotD_hom (d o) : slotD A' (after f v) d o = mapC f (slotD A v d o) := by
  have e : ∀ l : List B, f.b (l.foldr A.or (A.cB false)) = (l.map f.b).foldr A'.or (A'.cB false) := fun l => by induction l <;> simp only [foldr, map, h.cB, h.or, *]
  have : (range' (o + 2 * d + 1) (d + 1)).map (after f v).b = ((range' (o + 2 * d + 1) (d + 1)).map v.b).map f.b := by simp only [map_map]; rfl
  unfold slotD; rw [this]; generalize map v.b _ = s
  simp only [show (after f v).w o = f.w (v.w o) from rfl, upsD_hom h v, mapC, map_cons, Chk.map, h.tt, e, zip_map, map_map]; rfl
end
theorem kd_nat (P) : (kdR P).Natural := fun h v => ⟨kid_hom P h v 5, rfl, by simp only [kdR, map_cons, map_nil, h.H]; rfl⟩
theorem tp_nat (k) : (tpR k).Natural := fun {_ _ _ _ _ _ f _ _} h v => ⟨rfl, rfl, by simp only [tpR, topA, map_cons, apply_ite f.w, h.sel, ch_hom h, h.z, ← tree_hom h, map_map]; rfl⟩
theorem sl_nat (n d) : (slR n d).Natural := fun h v => ⟨by simp only [slR, funext (slotD_hom h v d), mapC, map_flatMap], rfl, by simp only [slR, map_cons, map_nil, ch_hom h]; rfl⟩
theorem fn_nat (m) : (fnR m).Natural := fun h v => ⟨by simp only [fnR, map_cons, map_nil, Chk.map, h.cB, h.z]; rfl, rfl, by
  simp only [fnR, map_cons, map_nil, h.H]; split <;> simp only [map_cons, map_nil, map_flatMap] <;> rfl⟩
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {sg lk rr : W → W → Bool} {d : Nat} {alg : U}
def slW2 (v : Vars W U Bool) (d s : Nat) : Slot W := ⟨v.b s, v.w s, (range' (s + 1) d).map fun o => (v.b (o + d), v.b o, v.w o), (range' (s + 2 * d + 1) (d + 1)).map v.b⟩
omit [DecidableEq W] in
theorem upsD_val {v : Vars W U Bool} {d} : ∀ p (x : W), upsD (val o) v d x p = (ups o x (p.map fun o => (v.b (o + d), v.b o, v.w o))).1
  | [], _ => rfl
  | k :: p, x => by simp only [upsD, upsD_val p, map_cons, ups, pair]; cases v.b k <;> rfl
theorem slD_ok {v : Vars W U Bool} {d s} (k : Ok (slotD (val o) v d s)) : (slW2 v d s).ok o true d (v.w 1) := by
  simp only [Ok, slotD, forall_mem_cons, upsD_val, Chk.ok] at k
  have e : ∀ l : List Bool, l.foldr (val o).or ((val o).cB false) = l.contains true := fun l => by induction l <;> simp_all [val]
  exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by simp [slW2], Bool.or_eq_true_iff.2 (.inr (e _ ▸ k.1))⟩, all_eq_true.2 (forall_mem_map.1 k.2)⟩
theorem copies_ok {n} {s : Nat → List (W × Bool)} {y : Nat → W} (l : ∀ i, (s i).length = n) : ∀ m j, (∀ i < j + m, (chain o (y i) (s i)).1 = y (i + 1)) →
    let c := copies o n ((range' j m).map y) ((range' j m).flatMap s) (y j); c.1 = y (j + m) ∧ c.2.1
  | 0, _, _ => ⟨rfl, rfl⟩
  | m + 1, j, h => by
    have i := copies_ok l m (j + 1) (Nat.add_right_comm j 1 m ▸ h)
    simp only [range', map_cons, flatMap_cons, copies, take_left' (l j), drop_left' (l j), h j (by omega), i.1, i.2, Nat.add_right_comm j 1 m]; simp [Nat.add_assoc]
theorem kids_ok {r t : Nat → W} {x y} {vk : Nat → Vars W U Bool} {us} (v : valid o P Hs sg d alg lk rr us) : ∀ l : List Nat, (∀ i ∈ l, (kdR P).Holds o (vk i) y [t i, r i, x] ∧ r i ∈ us.map (·.root o)) →
    let s := l.map fun i => StStep.baseStep (.n k1 [r i] (rlW P (vk i) 0 0).w); valid o P Hs sg d alg lk rr (s ++ us) ∧ ∀ i ∈ l, o.H DomainTagNumber.it [t i, x] ∈ (s ++ us).map (·.root o)
  | [], _ => ⟨v, nofun⟩
  | i :: l, h => by
    obtain ⟨⟨⟨a, -, b⟩, c⟩, h⟩ := forall_mem_cons.1 h; have ih := kids_ok v l h
    simp only [kdR, cons.injEq, and_true] at b
    refine ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨all_eq_true.2 (forall_mem_singleton.2 (contains_iff_mem.2 (map_subset _ (subset_append_right ..) c))), ?_⟩, ih.1⟩,
      forall_mem_cons.2 ⟨b.1 ▸ b.2.2 ▸ .head _, fun j m => .tail _ (ih.2 j m)⟩⟩
    rw [← b.2.1]; exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨kid_ok a rfl rfl, rfl⟩⟩, rfl⟩
/-- wr (m = 0), wc (m = k parts of n slots): nodes of the recursive design, with one lifting step per child, give steps that keep validity and put z among the roots, given the children's roots -/
theorem wide_ok {k m n e} {r t p q : Nat → W} {x y u z} {vk vs : Nat → Vars W U Bool} {vt vf} (c : m = 0 ∨ m = k ∧ 0 < k ∧ 0 < n) (hk : ∀ i ∈ range' 1 k, (kdR P).Holds o (vk i) y [t i, r i, x])
    (ht : (tpR k).Holds o vt y (u :: (range' 1 k).map t)) (hs : ∀ i < m, (slR n e).Holds o (vs i) y [p i, q i, u]) (hf : (fnR m).Holds o vf y (z :: x :: if m = 0 then [u] else (range m).flatMap fun i => [p i, q i])) :
    ∃ s : List (StStep W), (∀ y w, .baseStep (.s y w) ∉ s) ∧ ∀ us, valid o P Hs sg d alg lk rr us → (∀ i ∈ range' 1 k, r i ∈ us.map (·.root o)) → valid o P Hs sg d alg lk rr (s ++ us) ∧ z ∈ (s ++ us).map (·.root o) := by
  obtain ⟨-, -, ht⟩ := ht; obtain ⟨f1, -, hf⟩ := hf
  simp only [tpR, fnR, cons.injEq] at ht hf; obtain ⟨rfl, rfl, hf⟩ := hf
  let w : RecursiveRows.Wit W := ⟨vf.w 1, u, u, u, u, u, 0, (range' 1 k).map fun i => ⟨vt.w i, vf.w 1, 0, false, vt.b i, replicate (P.lgE + 2) (false, u), []⟩, (range' (k + 1) (k - 1)).map vt.b, vt.b 0, false, false,
    (range' 0 m).flatMap fun i => (sls n e).map (slW2 (vs i) e), (range' 0 m).map fun i => vf.w (2 + i), []⟩
  let g : Cfg := ⟨k, m * n, e, 0, 0, true⟩
  have top : (w.top o g).1 = u := by
    rw [← ht.1]; simp only [Wit.top, Wit.ts, Kid.val, w, g, topA, tree_val, ch_val, map_map, zip_map', Nat.lt_irrefl, false_and, ite_true, ite_false]; split <;> rfl
  have kd : ((((range' 1 k).map fun i => o.H DomainTagNumber.it [vt.w i, vf.w 1]).zip w.kids).all fun y => y.2.ok o P g w y.1) := by simp [w, g, zip_map', Kid.ok, unOk]
  have ok : w.ok o P g ((range' 1 k).map fun i => o.H DomainTagNumber.it [vt.w i, vf.w 1]) ∧ w.t o g = vf.w (2 + m) := by
    simp only [Wit.ok, Wit.t, kd, top]
    obtain rfl | ⟨rfl, c1, c2⟩ := c
    · simpa [g, w] using (cons.inj hf).1.symm
    have z : m * n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos c1 c2)
    have j : ∀ l : List Nat, (l.flatMap fun i => [vf.w (2 + (i + 1)), vf.w (2 + i)]) = l.flatMap (fun i => [p i, q i]) → ∀ i ∈ l, vf.w (2 + (i + 1)) = p i ∧ vf.w (2 + i) = q i := fun l => by induction l <;> simp_all
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hf
    have hs' := fun i h => cons.inj (hs i h).2.2
    have := copies_ok (o := o) (s := fun i => (sls n e).map fun s => ((vs i).w s, (vs i).b s)) (y := fun i => vf.w (2 + i)) (n := n) (by simp [sls]) m 0 fun i h => by
      have h := Nat.zero_add m ▸ h; have a := j _ hf i (mem_range.2 h); simp only [a.1, a.2, ← (hs' i h).1, ← (cons.inj (hs' i h).2).1, ch_val]
    have f0 : vf.w (2 + 0) = zero o := by have := f1 _ (.head _); rw [show (m != 0) = true by simp; omega] at this; exact eq_of_beq this
    simp only [f0, Nat.zero_add] at this
    have cp : (w.cp o g).1 = vf.w (2 + m) ∧ (w.cp o g).2.1 := by simp only [Wit.cp, Wit.sv, w, g, Nat.mul_div_cancel_left _ c1, map_flatMap, map_map]; exact this
    have sl : w.slots.all (·.ok o true e u) := all_eq_true.2 (forall_mem_flatMap.2 fun i h => forall_mem_map.2 fun s a => by
      have h : i < m := by simpa using h
      exact (cons.inj (cons.inj (hs' i h).2).2).1 ▸ slD_ok fun _ b => (hs i h).1 _ (mem_flatMap.2 ⟨s, a, b⟩))
    simp only [cp.1, cp.2]; simp only [g, z, ite_false, Nat.lt_irrefl, show w.u = u from rfl, sl]; simp [w, sls, Function.comp_def, map_const']
  refine ⟨.baseStep (.n g _ w) :: _, ?_, fun us v h => have a := kids_ok v _ fun i m => ⟨hk i m, h i m⟩; ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨all_eq_true.2 (forall_mem_map.2 fun i m => contains_iff_mem.2 ?_), ok.1⟩, a.1⟩, ok.2 ▸ .head _⟩⟩
  · simp
  · rw [map_inj_left.1 ht.2 i m]; exact a.2 i m
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.wide_ok
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.sl_nat
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.tp_nat
