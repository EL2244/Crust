import FaestRefine.Proof.WiresCons
/-! `Wires::new` is linear in the witness and the constant 1. -/
namespace FaestRefine.Wires
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Enc TfCore faest tf_core quicksilver
variable {x : K} {a b c a' b' c' : B}

/-- `c = a + x b` -/
def Lin (x : K) (a b c : B) : Prop := ∃ f g, a = U f ∧ b = U g ∧ c = U fun i => f i + x * g i

theorem U_inj {f g : Nat → K} (h : U f = U g) {i : Nat} (hi : i < 8) : f i = g i := by
  simp only [U, Faest.Byte.ofFn, Faest.Byte.mk.injEq, Prod.mk.injEq, and_true] at h
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp only [h]
theorem xtimeBits_U (Δ : K) (f : Nat → K) : (vz Δ).xtimeBits (U f) =
    U fun i => [f 7, f 0 + f 7, f 1, f 2 + f 7, f 3 + f 7, f 4, f 5, f 6].getD i 0 := by
  simp only [ZK.xtimeBits, U, Faest.Byte.ofFn, add_same]; rfl

namespace Lin
theorem add (h : Lin x a b c) (h' : Lin x a' b' c') :
    Lin x ((vz 0).addByte a a') ((vz 1).addByte b b') ((vz x).addByte c c') := by
  obtain ⟨f, g, rfl, rfl, rfl⟩ := h; obtain ⟨f', g', rfl, rfl, rfl⟩ := h'
  exact ⟨_, _, addByte_U, addByte_U, addByte_U.trans (U_congr fun _ _ => by grind)⟩
theorem cbyte (k : B8) : Lin x ((vz 0).cbyte k) ((vz 1).cbyte k) ((vz x).cbyte k) :=
  ⟨_, _, cbyte_U k, cbyte_U k, (cbyte_U k).trans (U_congr fun _ _ => by split <;> grind)⟩
theorem inverseAffine (h : Lin x a b c) : Lin x ((vz 0).inverseAffine a) ((vz 1).inverseAffine b) ((vz x).inverseAffine c) := by
  obtain ⟨f, g, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, inverseAffine_U, inverseAffine_U, inverseAffine_U.trans (U_congr fun _ _ => by split <;> grind)⟩
theorem conjugates (h : Lin x a b c) : Lin x ((vz 0).conjugates a) ((vz 1).conjugates b) ((vz x).conjugates c) := by
  obtain ⟨f, g, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, conjugates_U, conjugates_U, conjugates_U.trans (U_congr fun _ _ => by simp only [comb]; grind)⟩
theorem byteCombine (h : Lin x a b c) : ((vz x).byteCombine c).1 = ((vz 0).byteCombine a).1 + x * ((vz 1).byteCombine b).1 := by
  obtain ⟨f, g, rfl, rfl, rfl⟩ := h
  simp only [byteCombine_U, comb]; grind
theorem xtime (h : Lin x a b c) : Lin x ((vz 0).xtimeBits a) ((vz 1).xtimeBits b) ((vz x).xtimeBits c) := by
  obtain ⟨f, g, rfl, rfl, rfl⟩ := h
  refine ⟨_, _, xtimeBits_U .., xtimeBits_U .., (xtimeBits_U ..).trans ?_⟩
  simp only [U, Faest.Byte.ofFn, List.getD_cons_succ, List.getD_cons_zero, Faest.Byte.mk.injEq, Prod.mk.injEq, and_true]
  grind
theorem entries {p q r : Arr 8#usize} (h : Lin x (up p) (up q) (up r)) {j : Nat} (hj : j < 8) :
    r.val[j]! = p.val[j]! + x * q.val[j]! := by
  obtain ⟨f, g, h1, h2, h3⟩ := h
  rw [U_inj h1 hj, U_inj h2 hj, U_inj h3 hj]
theorem low (h : Lin x a b c) : c.b0.1 = a.b0.1 + x * b.b0.1 ∧ c.b1.1 = a.b1.1 + x * b.b1.1 := by
  obtain ⟨f, g, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
end Lin

/-- The same for every place. -/
def Lins (x : K) (u v w : Nat → B) : Prop := ∀ i, Lin x (u i) (v i) (w i)
variable {u v w i₀ i₁ i₂ o₀ o₁ o₂ k₀ k₁ k₂ : Nat → B}

namespace Lins
theorem keyByte (h : Lins x u v w) : Lins x (keyByte 0 u) (keyByte 1 v) (keyByte x w) := fun t => by
  induction t using Nat.strong_induction_on with | _ t ih => ?_
  rw [Wires.keyByte, Wires.keyByte.eq_1 1, Wires.keyByte.eq_1 x]
  split
  · exact h _
  split
  · exact h _
  · exact (ih _ (by omega)).add (ih _ (by omega))
theorem keyOut (h : Lins x u v w) (j i : Nat) : Lin x (keyOut 0 u j i) (keyOut 1 v j i) (keyOut x w j i) := by
  have := (h (16 + (4 * j + i))).add (h.keyByte (16 * j + i))
  unfold Wires.keyOut; dsimp only
  refine Lin.inverseAffine ?_
  split
  · obtain ⟨f, g, h1, h2, h3⟩ := id this
    rw [h1, h2, h3, addc_U, addc_U, addc_U, ← h1, ← h2, ← h3]
    exact this.add (.cbyte _)
  · exact this
theorem const (y : List B8) : Lins x (const 0 y) (const 1 y) (const x y) := fun _ => .cbyte _
theorem keys (h : Lins x u v w) (em y) : Lins x (keys 0 em u y) (keys 1 em v y) (keys x em w y) := by
  cases em; exacts [h.keyByte, const _]
theorem input (h : Lins x u v w) (em y) : Lins x (input 0 em u y) (input 1 em v y) (input x em w y) := by
  cases em; exacts [const _, h]
theorem output (h : Lins x u v w) (em y) : Lins x (output 0 em u y) (output 1 em v y) (output x em w y) := fun i => by
  cases em; exacts [const _ i, (h i).add (const _ i)]
variable (hi : Lins x i₀ i₁ i₂) (ho : Lins x o₀ o₁ o₂) (h : Lins x u v w) (hk : Lins x k₀ k₁ k₂)
include ho h hk
theorem mid (r : Nat) : Lins x (mid 0 o₀ u k₀ r) (mid 1 o₁ v k₁ r) (mid x o₂ w k₂ r) := fun i => by
  unfold Wires.mid; split
  exacts [h _, (ho _).add (hk _)]
include hi
theorem state (r : Nat) : Lins x (state 0 i₀ o₀ u k₀ r) (state 1 i₁ o₁ v k₁ r) (state x i₂ o₂ w k₂ r) := fun i => by
  refine Lin.add ?_ (hk _)
  cases r with
  | zero => exact hi i
  | succ r =>
    have m := mid ho h hk r
    exact ((((m _).xtime.add (m _)).add (m _)).add (m _).xtime).add (m _)
end Lins

/-- `r = p + x q`, entry by entry. -/
def Sums {N : Usize} (x : K) (p q r : List (Arr N)) : Prop :=
  r.length = p.length ∧ ∀ i < p.length, ∀ j < N.val, r[i]!.val[j]! = p[i]!.val[j]! + x * q[i]!.val[j]!

theorem list_bang_ext {α : Type} [Inhabited α] {l l' : List α} (h : l.length = l'.length) (e : ∀ i < l.length, l[i]! = l'[i]!) :
    l = l' := List.ext_getElem h fun i h1 h2 => by simpa [h1, h2] using e i h1
theorem arr_ext {N : Usize} {p q : Arr N} (h : ∀ j < N.val, p.val[j]! = q.val[j]!) : p = q :=
  Std.Array.ext _ _ (list_bang_ext (by simp) (by simpa using h))
theorem Sums.unique {N : Usize} {p q : List (Arr N)} {r r' : alloc.vec.Vec (Arr N)} (h : Sums x p q r.val) (h' : Sums x p q r'.val) :
    r = r' := alloc.vec.Vec.ext _ _ (list_bang_ext (h.1.trans h'.1.symm) fun i hi =>
      arr_ext fun j hj => (h.2 i (h.1 ▸ hi) j hj).trans (h'.2 i (h.1 ▸ hi) j hj).symm)

theorem plus_multiple_spec {N : Usize} (p q : Arr N) (x : K) :
    plus_multiple p q x ⦃ r => ∀ j < N.val, r.val[j]! = p.val[j]! + x * q.val[j]! ⦄ := by
  unfold plus_multiple plus_multiple_loop
  refine fill_all _ (fun j y => y = p.val[j]! + x * q.val[j]!) _ ?_ ?_
  · intro i it it' y hi e _ h
    simp only [plus_multiple_loop.body, e]; step*
    simp_all
  · intro it it' a e; simp [plus_multiple_loop.body, e]

theorem combine_spec {N : Usize} (p q : alloc.vec.Vec (Arr N)) (h : q.val.length = p.val.length) (x : K) :
    combine p.deref q.deref x ⦃ r => Sums x p.val q.val r.val ⦄ := by
  have deref {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  unfold combine combine_loop
  refine index_loop _ (fun n (r : alloc.vec.Vec (Arr N)) => r.val.length = n ∧
    ∀ i < n, ∀ j < N.val, r.val[i]!.val[j]! = p.val[i]!.val[j]! + x * q.val[i]!.val[j]!) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < p.val.length := by simpa [deref] using hi
    simp only [combine_loop.body, e, bind_tc_ok]
    step as ⟨a1, e1⟩; step as ⟨a2, e2⟩
    step with plus_multiple_spec as ⟨a3, e3⟩
    step as ⟨o, eo⟩
    refine ⟨_, rfl, by simp [eo, h1], fun k hk j hj => ?_⟩
    by_cases c : k < i.val
    · rw [← h2 k c j hj, eo]; simp [List.getElem?_append_left, h1, c]
    · obtain rfl : k = i.val := by omega
      simp_all
  · rintro it it' r e ⟨h1, h2⟩
    simpa [combine_loop.body, e, Sums, deref] using ⟨by simpa [deref] using h1, by simpa [deref] using h2⟩

theorem new_linear {k : keys.PublicKey} {y z : BitVec 128} (hy : Enc k.x.val y) (hz : Enc k.y.val z) {n : Nat} {s₀ s₁ s₂ : Slice K}
    (l₀ : s₀.length = 8 * (n + 64)) (l₁ : s₁.length = 8 * (n + 64)) (l₂ : s₂.length = 8 * (n + 64))
    (hs : ∀ i : Nat, s₂.val[i]! = s₀.val[i]! + x * s₁.val[i]!) {W₀ W₁ W₂ : Wires}
    (e₀ : Wires.new k s₀ 0 = ok W₀) (e₁ : Wires.new k s₁ 1 = ok W₁) (e₂ : Wires.new k s₂ x = ok W₂) :
    W₀.plus_multiple W₁ x ⦃ W => W = W₂ ⦄ := by
  have h₀ := new_spec (Δ := 0) hy hz rfl l₀; have h₁ := new_spec (Δ := 1) hy hz rfl l₁; have h₂ := new_spec (Δ := x) hy hz rfl l₂
  rw [e₀, spec_ok] at h₀; rw [e₁, spec_ok] at h₁; rw [e₂, spec_ok] at h₂
  obtain ⟨a₀, -, -, ⟨f₀, r₀, b₀⟩, c₀⟩ := h₀; obtain ⟨a₁, -, -, ⟨f₁, r₁, b₁⟩, c₁⟩ := h₁; obtain ⟨a₂, -, -, ⟨f₂, r₂, b₂⟩, c₂⟩ := h₂
  replace f₀ := map_eq_tab f₀; replace f₁ := map_eq_tab f₁; replace f₂ := map_eq_tab f₂
  replace r₀ := map_eq_tab r₀; replace r₁ := map_eq_tab r₁; replace r₂ := map_eq_tab r₂
  replace b₀ := map_eq_tab b₀; replace b₁ := map_eq_tab b₁; replace b₂ := map_eq_tab b₂
  replace c₀ := map_eq_tab c₀; replace c₁ := map_eq_tab c₁; replace c₂ := map_eq_tab c₂
  have hw : Lins x (wit s₀) (wit s₁) (wit s₂) := fun i => ⟨_, _, rfl, rfl, U_congr fun _ _ => hs _⟩
  generalize k.scheme.params.even_mansour = em at *
  have hk := hw.keys em (bytesOf y); have ho := hw.output em (bytesOf z)
  have ht : Lins x (fun i => wit s₀ (n + i)) (fun i => wit s₁ (n + i)) (fun i => wit s₂ (n + i)) := fun _ => hw _
  unfold Wires.plus_multiple
  step with plus_multiple_spec as ⟨a, ha⟩
  step with combine_spec _ _ (c₁.1.trans c₀.1.symm) as ⟨c, hc⟩
  step with combine_spec _ _ (f₁.1.trans f₀.1.symm) as ⟨f, hf⟩
  step with combine_spec _ _ (r₁.1.trans r₀.1.symm) as ⟨r, hr⟩
  step with combine_spec _ _ (b₁.1.trans b₀.1.symm) as ⟨b, hb⟩
  obtain ⟨a', c', f', r', b'⟩ := W₂
  congr 1
  · refine arr_ext fun j hj => ?_
    rw [ha j hj, a₀, a₁, a₂]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by have : j < 2 := hj; omega
    exacts [(hs 0).symm, (hs 1).symm]
  · refine hc.unique ⟨c₂.1.trans c₀.1.symm, fun i hi j hj => ?_⟩
    rw [c₀.1] at hi
    rw [c₀.2 i hi, c₁.2 i hi, c₂.2 i hi]
    have p := (hw.keyByte (16 * (i / 4) + (12 + (i % 4 + 1) % 4))).conjugates.low
    have q := (hw.keyOut (i / 4) (i % 4)).conjugates.low
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by have : j < 4 := hj; omega
    exacts [p.1, p.2, q.1, q.2]
  · refine hf.unique ⟨f₂.1.trans f₀.1.symm, fun i hi j hj => Lin.entries ?_ hj⟩
    rw [f₀.1] at hi
    rw [f₀.2 i hi, f₁.2 i hi, f₂.2 i hi]
    exact (Lins.state (hw.input em _) ho ht hk _ _).conjugates
  · refine hr.unique ⟨r₂.1.trans r₀.1.symm, fun i hi j hj => ?_⟩
    rw [r₀.1] at hi
    obtain rfl : j = 0 := by have : j < 1 := hj; omega
    have := (hk (16 * (2 * (i / 16) + 1) + i % 16)).byteCombine
    rwa [← r₀.2 i hi, ← r₁.2 i hi, ← r₂.2 i hi] at this
  · refine hb.unique ⟨b₂.1.trans b₀.1.symm, fun i hi j hj => Lin.entries ?_ hj⟩
    rw [b₀.1] at hi
    rw [b₀.2 i hi, b₁.2 i hi, b₂.2 i hi]
    exact (Lins.mid ho ht hk _ _).inverseAffine.conjugates

end FaestRefine.Wires
