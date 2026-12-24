import NistP.Small.A64.Sides
import NistP.Small.Words.Signed
import NistP.Small.Check.A64Whole
/-! # A turn of TWICE from its products -/
namespace NistP.Small.A64
open Isa NistP.Arith NistP.Small.Inv
variable {F : Calls} {p L : ℕ} {X : Format p}

/-- Lists of L words that hold these residues in these classes. -/
inductive Has (X : Format p) (L : ℕ) : List ℕ → List (List W) → List (ZMod p) → Prop
  | nil : Has X L [] [] []
  | cons {c l v cs ls vs} : l.length = L ∧ X.rep c l v → Has X L cs ls vs → Has X L (c :: cs) (l :: ls) (v :: vs)

/-- From elements of the classes cs, f makes one of the class d. -/
def Makes (X : Format p) (L : ℕ) (f : List W → List W) (cs : List ℕ) (d : ℕ) (g : List (ZMod p) → List (ZMod p)) : Prop :=
  ∀ ls vs, Has X L cs ls vs → ∀ z, g vs = [z] → (f ls.flatten).length = L ∧ X.rep d (f ls.flatten) z

theorem words_shift (l r : List W) (a n : ℕ) : words (l ++ r) (List.range' (l.length + a) n) = words r (List.range' a n) := by
  simp only [words, ← List.map_add_range', List.map_map]
  exact List.map_congr_left fun i _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem Has.at {cs ls vs} (h : Has X L cs ls vs) : vs.length = cs.length ∧ ∀ j < cs.length, X.rep (cs.getD j 0) (words ls.flatten (List.range' (L * j) L)) (vs.getD j 0) := by
  induction h with
  | nil => exact ⟨rfl, nofun⟩
  | @cons c l v cs ls vs a _ ih =>
    refine ⟨by simp [ih.1], fun j hj => ?_⟩
    obtain ⟨rfl, a⟩ := a
    cases j with
    | zero =>
      have : words (l :: ls).flatten (List.range' (l.length * 0) l.length) = l := List.ext_getElem (by simp [words]) fun i h _ => by
        simp only [words, List.length_map, List.length_range'] at h; simp [words, h, List.getElem?_append_left]
      rwa [this]
    | succ j => rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm (_ * j), words_shift]; exact ih.2 j (by simpa using hj)

theorem makes_signed {S : Signed} {f P g cs d} (h : Refines p (S.side cs) (S.side [d]) f P g) (ok : Signed.sideOk (S.side cs) && Signed.sideOk (S.side [d])) (len : ∀ x, (f x).length = S.limbs) :
    Makes (S.format p) S.limbs f cs d g := fun ls vs H z e => by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨r, v⟩ := Signed.in_rep ok.1 H.at.2 H.at.1
  have := Signed.out_rep ok.2 ⟨(h _ r).2.1, (h _ r).2.2.trans (v.symm ▸ e)⟩ (k := S.limbs) (by simp) (j := 0) (by simp)
  rw [Cert.Inv.range_map_getD (len _), Signed.place, Nat.mul_zero, ← List.range_eq_range', words, Cert.Inv.range_map_getD (len _)] at this
  exact ⟨len _, this⟩

theorem sat_parts {σ b} (len : ∀ k y, b ≤ k → k < b + 8 → (F.fn k y).length = L) : ∀ (l : List (List ℕ)) (n i : ℕ), n + l.length ≤ 8 →
    Sat F σ (L * i) ((l.zipIdx n).map fun s => .app (b + s.2) (s.1.flatMap fun e => nodes (L * e) L) L) →
    ∀ k s, l[k]? = some s → seg σ (L * (i + k)) L = F.fn (b + (n + k)) (s.map fun e => seg σ (L * e) L).flatten
  | t :: l, n, i, hn, h, 0, s, e => by
    cases e
    have := seg_of h.1 (len _ _ (by omega) (by simp at hn; omega))
    simp only [List.map_flatMap, nodes_eval] at this
    exact this.symm
  | t :: l, n, i, hn, h, k + 1, s, e => by
    have := sat_parts len l (n + 1) (i + 1) (by simp at hn; omega) (Nat.mul_succ L i ▸ h.2) k s e
    rwa [Nat.add_right_comm i, Nat.add_right_comm n] at this

theorem sides' {m a b a' b' f P g} (h : Refines m a b f P g) (e : (a, b) = (a', b')) : Refines m a' b' f P g := by cases e; exact h

theorem identity' {m a b f P g} (h : Refines m a b f P g) (l : a.elems.length = 1) (e : ∀ a, g [a] = [a]) : Refines m a b f P id := fun x hx => by
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 ((a.length_res m x).trans l)
  have := h x hx
  rwa [hz, e, ← hz] at this

/-- What the steps of a stage say of its chain. -/
macro "by_steps " p:term:max s:ident : tactic => `(tactic| (have t := @$s (ZMod $p) _; simp only [exists_eq_left] at t; intros; erw [t]; first | done | rfl | simp [Expr.value, sq]))

theorem parts_length {t} (h : Gives F t) (ok : (List.range' (baseOf "part0") 8).all fun k => t[k]?.any (·.outs.length == L)) (k y) (a : baseOf "part0" ≤ k) (b : k < baseOf "part0" + 8) : (F.fn k y).length = L := by
  obtain ⟨f, e, l⟩ := (Option.any_eq_true ..).1 (List.all_eq_true.1 ok k (List.mem_range'_1.2 ⟨a, b⟩))
  rw [h k f e, Fn.eval, List.length_map, beq_iff_eq.1 l]

/-- The elements on the way. -/
theorem chained_elements {parts} (len : ∀ k y, baseOf "part0" ≤ k → k < baseOf "part0" + 8 → (F.fn k y).length = L) (wf : wfBody (4 * L) (chained L parts).body && parts.length == 8) (x : List W) :
    ∃ e : ℕ → List W, (∀ j, (e j).length = L) ∧ (∀ j < 4, words x (List.range' (L * j) L) = e j) ∧ (∀ k s, parts[k]? = some s → e (4 + k) = F.fn (baseOf "part0" + k) (s.map e).flatten) ∧
      ∀ j < 4, words ((List.range (4 * L)).map (((chained L parts).eval F x).getD · 0)) (List.range' (L * j) L) = e (8 + j) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at wf
  have s := (chained L parts).nodes_sat F x wf.1
  have i := (chained L parts).nodes_in F x
  rw [Fn.eval]
  generalize Fn.nodes _ _ x = σ at *
  have within {j k} (hj : j < 4) (hk : k < L) : L * j + k < 4 * L := by have := Nat.mul_le_mul_left L (show j + 1 ≤ 4 from hj); rw [Nat.mul_succ] at this; omega
  refine ⟨fun j => seg σ (L * j) L, fun _ => seg_length .., fun j hj => ?_, fun k t e => ?_, fun j hj => ?_⟩
  · exact List.ext_getElem (by simp [words]) fun k h _ => by
      simp only [words, List.length_map, List.length_range'] at h; simp [words, seg, i _ (within hj h)]
  · simpa using sat_parts len parts 0 4 (by omega) (Nat.mul_comm 4 L ▸ s) k t e
  · exact List.ext_getElem (by simp [words]) fun k h _ => by
      simp only [words, List.length_map, List.length_range'] at h
      simp [words, seg, chained, nodes, Atom.eval, within hj h, Nat.mul_add, Nat.mul_comm L 8, Nat.add_assoc]

/-- Beyond the links of a field, no base has lanes. -/
theorem no_link {U : Setup} {D f w k n} (le : n ≤ k) (a : (List.range' n (120 - n)).all fun j => (U.base (baseOf "link0" + j)).isEmpty)
    (b : bases.length == baseOf "link0" + 120 && (U.base bases.length).isEmpty) : Means X D f w (U.base (baseOf "link0" + k)) := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true] at a b
  by_cases h : k < 120
  · rw [a k (List.mem_range'_1.2 (by omega))]; exact fun _ _ => nofun
  · have := b.2
    rw [Setup.base, List.getD_eq_default _ _ le_rfl] at this
    rw [Setup.base, List.getD_eq_default _ _ (by omega), this]; exact fun _ _ => nofun

/-- The class 9 of words384 is the class 8 of sve384. -/
theorem in_limbs {D x y e} {l : List (List ℕ)} {pos} (h : Lane.Holds sve384 D x y ⟨"", l.map (.elem 8), [.elem 8 pos e], []⟩) : Lane.Holds words384 D x y ⟨"", l.map (.elem 9), [.elem 9 pos e], []⟩ := by
  refine Lane.plain fun vs hv o ho => ?_
  obtain rfl := List.mem_singleton.1 ho
  exact h nofun vs (by rw [List.forall₂_map_left_iff] at hv ⊢; exact hv) (by simp) _ (.head _)

end NistP.Small.A64
