import Model.Bridge
import Model.LK.Base
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical

section Pos
variable {F : Type} [Field F] {α β : Type}
def Pos (zp : Nat → F) : MM.Pg.Circ F α → Nat → List Nat → (α → Prop) → Prop
  | .done a, _, _, Q => Q a
  | .round reqs k, t, ns, Q => ∀ w, (∀ j r, reqs[j]? = some r → r.kind = none → (w j).c = zp (t + j)) →
      Pos zp (k w) (t + ns.headD 0) ns.tail Q
def RPos (z : Nat → F) (b : Rnd F α) (Q : α → Prop) : Prop :=
  ∀ w, (∀ j r, b.reqs[j]? = some r → r.kind = none → (w j).c = z j) → Q (b.k w)
theorem Pos.run {zp : Nat → F} {P : MM.Pg.Circ F α} {t : Nat} {ns : List Nat} {Q : α → Prop} (h : Pos zp P t ns Q) (c : Cnt)
    (hl : (P.run zp t c).1.map List.length = ns) : Q (P.run zp t c).2 := by
  induction P generalizing t ns c with
  | done a => exact h
  | round reqs k ih =>
    simp only [MM.Pg.Circ.run, List.map_cons, length_alloc] at hl ⊢
    subst hl
    refine ih _ (h _ fun j r hr hk => ?_) _ rfl
    obtain ⟨e, he, _, hm⟩ := alloc_get c reqs j hr
    simp only [wires, he, Ent.wire, hm hk]; rfl
theorem Pos.then {zp : Nat → F} {b : Rnd F β} {f : β → MM.Pg.Circ F α} {t n : Nat} {ns : List Nat} {R : β → Prop}
    {Q : α → Prop} (h : RPos (fun j => zp (t + j)) b R) (h' : ∀ x, R x → Pos zp (f x) (t + n) ns Q) :
    Pos zp (b.then f) t (n :: ns) Q := fun w hw => h' _ (h w hw)
theorem rpos_true (z : Nat → F) (b : Rnd F α) : RPos z b fun _ => True := fun _ _ => trivial
theorem RPos.left {z : Nat → F} {a : Rnd F α} (b : Rnd F β) {Q : α → Prop} (h : RPos z a Q) :
    RPos z (a.both b) fun x => Q x.1 := fun w hw => h w fun j r hr => hw j r (by
  show (a.reqs ++ b.reqs)[j]? = _
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr).1]; exact hr)
theorem rpos_reveals (z : Nat → F) (n : Nat) (ps : Nat → List (A F × A F)) (l : Nat → A F) :
    RPos z (forN n fun i => reveal (ps i) (l i)) fun g => ∀ i, i < n → g i = z i := by
  induction n with
  | zero => exact fun _ _ i hi => absurd hi (by omega)
  | succ n ih =>
    intro w hw i hi
    have len : (forN n fun i => reveal (ps i) (l i)).reqs.length = n := by
      rw [len_forN (m := 1) fun _ => rfl, Nat.mul_one]
    rw [forN] at hw ⊢
    show (if i = n then (w (_ + 0)).c else (forN n fun i => reveal (ps i) (l i)).k w i) = _
    split
    · next e =>
      subst e
      rw [len]
      refine hw i ⟨⟨ps i, l i⟩, none⟩ ?_ rfl
      show (_ ++ [_])[i]? = _
      rw [List.getElem?_append_right (by omega), len, Nat.sub_self]; rfl
    · exact ih.left _ w hw i (by omega)

theorem rowOf_at (ns : List Nat) (xs : List (Nat → F)) (r j : Nat) (hr : r < xs.length) (hj : j < ns.getD r 0) :
    rowOf ns xs ((ns.take r).sum + j) = xs.getD r (fun _ => 0) j := by
  induction r generalizing ns xs with
  | zero =>
    cases ns with
    | nil => simp at hj
    | cons n ns => cases xs with
      | nil => simp at hr
      | cons x xs => simp at hj; simp [rowOf, hj]
  | succ r ih =>
    cases ns with
    | nil => simp at hj
    | cons n ns => cases xs with
      | nil => simp at hr
      | cons x xs =>
        rw [List.take_succ_cons, List.sum_cons, rowOf, List.getD_cons_succ]
        rw [List.getD_cons_succ] at hj
        rw [if_neg (by omega), show n + (ns.take r).sum + j - n = (ns.take r).sum + j by omega]
        exact ih ns xs (by simpa using hr) hj
end Pos

def kgLens : List Nat := [22628, 8064, 5962, 801, 368, 184, 92, 92, 73, 2336, 1168, 584, 292, 2]
theorem kgLens_eq : keygenShape.map List.length = kgLens := keygen_counts.1

attribute [local irreducible] forN forL sum List.range List.replicate in
theorem keygen_where {F : Type} [Field F] [DecidableEq F] (C : Consts F) (zp : Nat → F) :
    let o := (keygen C).out zp
    (∀ n, n < 22628 → o.sq n = zp n) ∧ (∀ j, j < 6500 → o.z j = zp (22628 + j)) ∧
    (∀ c, c < 92 → o.good c = zp (38099 + c)) ∧ ∀ n, n < 73 → o.o n = zp (38191 + n) := by
  refine Pos.run (ns := kgLens) (Q := fun o : KeyOut F => (∀ n, n < 22628 → o.sq n = zp n) ∧
    (∀ j, j < 6500 → o.z j = zp (22628 + j)) ∧ (∀ c, c < 92 → o.good c = zp (38099 + c)) ∧
    ∀ n, n < 73 → o.o n = zp (38191 + n)) ?_ _ ?_
  · unfold keygen kgLens
    refine Pos.then (rpos_reveals _ _ _ _) fun sq q3 =>
      Pos.then ((rpos_reveals _ 6500 (fun j => [(bitW C sq (3 * j + 2), add (bitW C sq (3 * j)) (bitW C sq (3 * j + 1)))]) fun _ => cst 0).left _) fun r4 q4 =>
      Pos.then (rpos_true _ _) fun r5 _ =>
      Pos.then (rpos_true _ _) fun r6 _ => Pos.then (rpos_true _ _) fun r7 _ => Pos.then (rpos_true _ _) fun s8 _ =>
      Pos.then (rpos_true _ _) fun s9 _ => Pos.then (rpos_reveals _ 92 (fun _ => []) _) fun g qg =>
      Pos.then (rpos_reveals _ 73 (fun _ => []) _) fun o qo => Pos.then (rpos_true _ _) fun _ _ =>
      Pos.then (rpos_true _ _) fun _ _ => Pos.then (rpos_true _ _) fun _ _ => Pos.then (rpos_true _ _) fun _ _ =>
      Pos.then (rpos_true _ _) fun _ _ => ⟨fun n hn => (q3 n hn).trans (by rw [Nat.zero_add]), q4, qg, qo⟩
  · rw [← kgLens_eq, ← ((good_keygen C).run zp 0).1, List.map_map]
    exact List.map_congr_left fun _ _ => by simp

end E2E.PE
