import Model.Batch.PackedMask
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM MM.Packed
variable {E : Type} [Field E] {d : Nat}

theorem poly_cg {n : Nat} {g g' : E → E} (h : IsPoly n g) (e : ∀ x, g' x = g x) : IsPoly n g' := (funext e : g' = g) ▸ h
def DP (d : Nat) (f f' : E → E) : Prop := IsPoly d fun x => f' x - f x
theorem DP.refl (f : E → E) : DP d f f := poly_cg (IsPoly.zero d) fun _ => by grind
theorem DP.smul (c : E) {f f' : E → E} (h : DP d f f') : DP d (fun x => c * f x) fun x => c * f' x :=
  poly_cg (IsPoly.smul c h) fun _ => by grind
theorem DP.add {f f' g g' : E → E} (h : DP d f f') (h' : DP d g g') : DP d (fun x => f x + g x) fun x => f' x + g' x :=
  poly_cg (IsPoly.add h h') fun _ => by grind
theorem DP.sub {f f' g g' : E → E} (h : DP d f f') (h' : DP d g g') : DP d (fun x => f x - g x) fun x => f' x - g' x :=
  poly_cg (IsPoly.sub h h') fun _ => by grind
theorem DP.sum {κ : Type} {l : List κ} {f f' : κ → E → E} (h : ∀ k ∈ l, DP d (f k) (f' k)) :
    DP d (fun x => lsum l fun k => f k x) fun x => lsum l fun k => f' k x :=
  poly_cg (IsPoly.lsum (g := fun k x => f' k x - f k x) h) fun _ => (lsum_sub _ _ _).symm
theorem DP.aff {φ : Aff E} {n : Nat} (hφ : φ.below n) {a a' : Nat → E → E} (h : ∀ k, k < n → DP d (a k) (a' k)) :
    DP d (φ.fn a) (φ.fn a') :=
  DP.add (DP.sum (f := fun p x => p.1 * a p.2 x) (f' := fun p x => p.1 * a' p.2 x) fun p hp => (h _ (hφ p hp)).smul p.1)
    (DP.refl fun _ => φ.const)
theorem DP.interp {κ : Type} [DecidableEq κ] (e : κ → E) (l : List κ) {v v' : E → κ → E}
    (h : ∀ i ∈ l, DP d (v · i) (v' · i)) (x : E) : DP d (fun p => interp e l (v p) x) fun p => interp e l (v' p) x :=
  poly_cg (interp_fam e l (v := fun p i => v' p i - v p i) h x) fun _ => (interp_sub _ _ _ _ _).symm
theorem DP.ite (c : Prop) [Decidable c] {f f' g g' : E → E} (h : DP d f f') (h' : DP d g g') :
    DP d (fun x => if c then f x else g x) fun x => if c then f' x else g' x := by
  by_cases e : c <;> simp only [e, if_true, if_false] <;> assumption

inductive Rel2 (d : Nat) : Pairs E → Pairs E → Prop
  | nil : Rel2 d [] []
  | cons {p p' l l'} : DP d p.1 p'.1 → DP d p.2 p'.2 → Rel2 d l l' → Rel2 d (p :: l) (p' :: l')
theorem Rel2.append {l l' m m' : Pairs E} (h : Rel2 d l l') (h' : Rel2 d m m') : Rel2 d (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact h'
  | cons a b _ ih => exact .cons a b ih
theorem Rel2.map {α : Type} (l : List α) {f f' : α → (E → E) × (E → E)}
    (h : ∀ x ∈ l, DP d (f x).1 (f' x).1 ∧ DP d (f x).2 (f' x).2) : Rel2 d (l.map f) (l.map f') := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (h x List.mem_cons_self).1 (h x List.mem_cons_self).2 (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
theorem Rel2.flatMap {α : Type} (l : List α) {f f' : α → Pairs E} (h : ∀ x ∈ l, Rel2 d (f x) (f' x)) :
    Rel2 d (l.flatMap f) (l.flatMap f') := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
theorem Rel2.ent {v v' : Pairs E} (h : Rel2 d v v') :
    ∀ t, DP d (ent1 v · t) (ent1 v' · t) ∧ DP d (ent2 v · t) (ent2 v' · t) := by
  induction h with
  | nil => exact fun _ => ⟨DP.refl _, DP.refl _⟩
  | cons a b _ ih => intro t; cases t with
    | zero => exact ⟨a, b⟩
    | succ t => exact ih t

section
variable {Φ : Fold E}
theorem DP.lst {a0 a0' : E → E} {a a' : E → Nat → E} (h0 : DP d a0 a0') (h : ∀ t, DP d (a · t) (a' · t)) (γ1 γ2 : E) :
    DP d (Φ.lst a0 a γ1 γ2) (Φ.lst a0' a' γ1 γ2) :=
  DP.interp Φ.e2 _ (v := fun p j => if j = 0 then a0 p else Φ.f1 (a p) γ1 (j - 1))
    (v' := fun p j => if j = 0 then a0' p else Φ.f1 (a' p) γ1 (j - 1))
    (fun j _ => DP.ite _ h0 (DP.interp Φ.e1 _ (v := fun p i => a p (Φ.M2 * i + (j - 1)))
      (v' := fun p i => a' p (Φ.M2 * i + (j - 1))) (fun _ _ => h _) γ1)) γ2
theorem DP.z1 {z z' : E → E} {v v' : E → Nat → E} (h0 : DP d z z') (h : ∀ t, DP d (v · t) (v' · t)) (γ : E) :
    DP d (fun p => Φ.z1 (z p) (v p) γ) fun p => Φ.z1 (z' p) (v' p) γ :=
  DP.interp Φ.e1 _ (v := fun p j => if j = 0 then z p - lsum (List.range (Φ.M1 - 1)) (fun i => v p (i + 1)) else v p j)
    (v' := fun p j => if j = 0 then z' p - lsum (List.range (Φ.M1 - 1)) (fun i => v' p (i + 1)) else v' p j)
    (fun _ _ => DP.ite _ (h0.sub (DP.sum fun _ _ => h _)) (h _)) γ
theorem DP.z2 {z z' : E → E} {v v' : E → Nat → E} (h0 : DP d z z') (h : ∀ t, DP d (v · t) (v' · t)) (γ : E) :
    DP d (fun p => Φ.z2 (z p) (v p) γ) fun p => Φ.z2 (z' p) (v' p) γ :=
  DP.interp Φ.e2 _ (v := fun p j => if j = 1 then z p - lsum (List.range (Φ.M2 - 1)) (fun i => v p (i + 2)) else v p j)
    (v' := fun p j => if j = 1 then z' p - lsum (List.range (Φ.M2 - 1)) (fun i => v' p (i + 2)) else v' p j)
    (fun _ _ => DP.ite _ (h0.sub (DP.sum fun _ _ => h _)) (h _)) γ
variable {P : Prog E} (h : P.Ok Φ) {a a' b b' : Nat → E → E}
include h
theorem first_rel (ha : ∀ k, k < P.nS → DP d (a k) (a' k)) (γ ς : E) : Rel2 d ((P.log a b).first γ ς) ((P.log a' b').first γ ς) := by
  refine Rel2.append (Rel2.append (Rel2.flatMap _ fun k _ => ?_) (.cons ?_ (DP.refl _) .nil)) (Rel2.map _ fun r _ => ⟨?_, DP.refl _⟩)
  · simp only [Prog.log, List.map_map]
    exact Rel2.map _ fun p hp => ⟨(DP.aff (h.rp k p hp).1 ha).smul _, DP.aff (h.rp k p hp).2 ha⟩
  · exact DP.sum (f := fun k x => γ ^ (k + 1) * (P.lin k).fn a x) (f' := fun k x => γ ^ (k + 1) * (P.lin k).fn a' x)
      fun k _ => (DP.aff (h.rl k).1 ha).smul _
  · exact DP.smul _ (DP.sum (f := fun u x => γ ^ (P.c * u) * (P.mixed (P.c * u + r)).fn a x)
      (f' := fun u x => γ ^ (P.c * u) * (P.mixed (P.c * u + r)).fn a' x) fun u _ => (DP.aff (h.rl _).2 ha).smul _)
theorem second_rel (hb : ∀ k, k < P.nW → DP d (b k) (b' k)) (γ : E) : Rel2 d ((P.log a b).second γ) ((P.log a' b').second γ) := by
  refine Rel2.flatMap _ fun k _ => ?_
  simp only [Prog.log, List.map_map]
  exact Rel2.map _ fun p hp => ⟨(DP.aff (h.rp' k p hp).1 hb).smul _, DP.aff (h.rp' k p hp).2 hb⟩
theorem lxy_dp (ha : ∀ k, k < P.nS → DP d (a k) (a' k)) (ς γ γ1 γ2 : E) :
    DP d (P.lx Φ a b ς γ γ1 γ2) (P.lx Φ a' b' ς γ γ1 γ2) ∧ DP d (P.ly Φ a b ς γ γ1 γ2) (P.ly Φ a' b' ς γ γ1 γ2) :=
  ⟨DP.lst (DP.aff h.r0.1 ha) (fun t => ((first_rel h ha γ ς).ent t).1) γ1 γ2,
   DP.lst (DP.aff h.r0.2 ha) (fun t => ((first_rel h ha γ ς).ent t).2) γ1 γ2⟩
theorem lw_dp (hb : ∀ k, k < P.nW → DP d (b k) (b' k)) (ς γ γ1 γ2 : E) (s1 s2 : Nat → E) :
    DP d (P.lx' Φ a b γ γ1 γ2) (P.lx' Φ a' b' γ γ1 γ2) ∧ DP d (P.ly' Φ a b γ γ1 γ2) (P.ly' Φ a' b' γ γ1 γ2) ∧
      DP d (P.lz Φ a b ς γ γ1 γ2 s1 s2) (P.lz Φ a' b' ς γ γ1 γ2 s1 s2) := by
  refine ⟨DP.lst (DP.aff h.r0'.1 hb) (fun t => ((second_rel h hb γ).ent t).1) γ1 γ2,
    DP.lst (DP.aff h.r0'.2 hb) (fun t => ((second_rel h hb γ).ent t).2) γ1 γ2,
    DP.z2 (DP.z1 ?_ (fun t => (DP.aff (h.ru t).2.1 hb).add (DP.refl fun _ => s1 t)) γ1)
      (fun t => (DP.aff (h.ru t).2.2 hb).add (DP.refl fun _ => s2 t)) γ2⟩
  exact DP.add (DP.sum (f := fun t x => γ ^ (P.n1 + (t + 1)) * (P.up t).fn b x) (f' := fun t x => γ ^ (P.n1 + (t + 1)) * (P.up t).fn b' x)
      fun t _ => (DP.aff (h.ru t).1 hb).smul _)
    (DP.sum (f := fun g x => ς ^ (g + 1) * (γ ^ P.nA * lsum (List.range (P.c * P.U)) (fun p => γ ^ (p + 1) * (P.nc p g).fn b x)
        + γ ^ P.nB * lsum (List.range P.J) fun j => γ ^ (j + 1) * (P.td j g).fn b x))
      (f' := fun g x => ς ^ (g + 1) * (γ ^ P.nA * lsum (List.range (P.c * P.U)) (fun p => γ ^ (p + 1) * (P.nc p g).fn b' x)
        + γ ^ P.nB * lsum (List.range P.J) fun j => γ ^ (j + 1) * (P.td j g).fn b' x))
      fun g _ => DP.smul _ (DP.add
        (DP.smul _ (DP.sum (f := fun p x => γ ^ (p + 1) * (P.nc p g).fn b x) (f' := fun p x => γ ^ (p + 1) * (P.nc p g).fn b' x)
          fun p _ => (DP.aff (h.rn p g).1 hb).smul _))
        (DP.smul _ (DP.sum (f := fun j x => γ ^ (j + 1) * (P.td j g).fn b x) (f' := fun j x => γ ^ (j + 1) * (P.td j g).fn b' x)
          fun j _ => (DP.aff (h.rn j g).2 hb).smul _))))
end

theorem DP.eq {ι : Type} [DecidableEq ι] {pt : ι → E} {sl : Nat → E} {C : List ι} {κ k : Nat} (hs : Packed.Sep pt sl C κ)
    (hC : C.Nodup) (hk : k ≤ κ) {f f' : E → E} (h : DP (C.length + k) f f') (e1 : ∀ i ∈ C, f' (pt i) = f (pt i))
    (e2 : ∀ g, g < k → f' (sl g) = f (sl g)) (x : E) : f' x = f x := by
  have := eq_of_party_slot hs hC (fun _ y => y) hk h (IsPoly.zero _) (Nat.le_refl _)
    (fun i hi => by simp only [e1 i hi]; grind) (fun g hg => by simp only [e2 g hg]; grind) x
  grind

end E2E.PP
