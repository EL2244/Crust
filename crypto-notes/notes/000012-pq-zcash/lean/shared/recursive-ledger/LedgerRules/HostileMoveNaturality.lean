import LedgerRules.FactHomomorphism
import LedgerRules.StaticEquivalence
/-! Hostile moves: the relation R is natural under injective, order-keeping maps of words; related pairs of two
    equivalent frames form a word type with two such maps. So equal recipes satisfy R in both worlds or in neither. -/
namespace LedgerRules.Priv
open LedgerRules.ChainCircuits
variable {W W' : Type}
structure OH (o : Ops W) (o' : Ops W') (f : W → W') : Prop where
  inj : ∀ a b, f a = f b → a = b
  H : ∀ t xs, f (o.H t xs) = o'.H t (xs.map f)
  num : ∀ k, f (o.num k) = o'.num k
  lt : ∀ a b, o.lt a b = o'.lt (f a) (f b)
abbrev fn (f : W → W') : Fn W U Bool W' U Bool := ⟨f, id, id⟩
variable {o : Ops W} {o' : Ops W'} {f : W → W'}
theorem OH.hom (h : OH o o' f) : Hom (fn f) (val o) (val o') := by
  constructor <;> intros <;> simp only [val, id, h.H, h.num, h.lt, List.map_id] <;> split <;> simp [*]
def mapF (f : W → W') : Fact W → Fact W' | .v x => .v (x.map (fn f)) | .s x => .s (x.map (fn f)) | .d i l => .d i (l.map f)
def mapW (f : W → W') : Wit W → Wit W' | .v ls w => .v (ls.map (·.map (fn f))) (w.map (fn f)) | .s w => .s (w.map (fn f)) | .d => .d
variable [DecidableEq W] [DecidableEq W'] (h : OH o o' f) {P : Par} {Hs : Hist} {Au : Auth}
include h
theorem beq_map (a b : W) : (f a == f b) = (a == b) := by
  by_cases e : a = b
  · simp [e]
  · rw [beq_false_of_ne e, beq_false_of_ne fun q => e (h.inj _ _ q)]
theorem ok_map (l : Cks W U Bool) : P.ok (mapC (fn f) l) = P.ok l := by
  simp only [Par.ok, mapC, List.all_map]; congr 1; funext c
  rcases c with ⟨n, c⟩; cases c <;> simp [Chk.map, Chk.ok, beq_map h]
theorem unlift_nat (ls : List (LWit W U Bool)) : ∀ a, unlift o' P (f a) (ls.map (·.map (fn f))) = (unlift o P a ls).map f := by
  induction ls with
  | nil => intro a; rfl
  | cons l r ih =>
    intro a
    have := Lift_hom (P := P) h.hom a l
    simp only [List.map_cons, unlift, this, ok_map h, show (l.map (fn f)).path.length = l.path.length by simp [LWit.map, mapP]]
    split
    · exact ih l.low
    · rfl
theorem R_nat (hH : Hs.Nat) (hA : Au.Nat) (hV : P.vt.Nat) (x : Fact W) (w : Wit W) :
    R o' P Hs Au (mapF f x) (mapW f w) = (R o P Hs Au x w).map (·.map (Prod.map f f)) := by
  cases x <;> cases w <;> try rfl
  · rename_i x ls w
    have u := unlift_nat (P := P) h ls x.anc
    simp only [mapF, mapW, R, show (x.map (fn f)).anc = f x.anc from rfl, u]
    cases unlift o P x.anc ls with
    | none => rfl
    | some a =>
      have := V_hom (P := P) (x := { x with anc := a }) (w := w) h.hom hH hV
      have e : ({ x.map (fn f) with anc := f a } : VPub W' U Bool) = ({ x with anc := a } : VPub W U Bool).map (fn f) := rfl
      simp only [Option.map_some, Option.bind_some, e, this, ok_map h, VWit.shape_map, show (x.map (fn f)).g.length = x.g.length by simp [VPub.map]]
      split <;> rfl
  · rename_i x w
    have p := hA.ports h.hom w.au (w.msg (val o) P x) w.auth
    simp only [mapF, mapW, R, S_hom (P := P) h.hom hA, ok_map h, ← smsg_hom h.hom, show (w.map (fn f)).blinds.length = w.blinds.length by simp [SWit.map],
      show (w.map (fn f)).auth.map Row.shape = w.auth.map Row.shape from rows_shape _ _]
    split
    · split
      · rfl
      · exact congrArg some p
    · rfl

omit h
variable {ι : Type} {φ ψ : ι → Term}
/-- words that one recipe yields in the two frames -/
def W2 (φ ψ : ι → Term) := {p : Term × Term // Rel φ ψ p.1 p.2}
instance : DecidableEq (W2 φ ψ) := inferInstanceAs (DecidableEq (Subtype _))
theorem all2_W2 : ∀ xs : List (W2 φ ψ), All2 (Rel φ ψ) (xs.map (·.1.1)) (xs.map (·.1.2))
  | [] => .nil | x :: r => .cons x.2 (all2_W2 r)
def ops2 (lt : Term → Term → Bool) : Ops (W2 φ ψ) where
  H t xs := ⟨(H t (xs.map (·.1.1)), H t (xs.map (·.1.2))), (blt_H t (all2_W2 xs)).rel⟩
  num k := ⟨(.num k, .num k), rel_num k⟩
  lt a b := lt a.1.1 b.1.1
theorem W2.eq_iff (E : SE φ ψ) (a b : W2 φ ψ) : a.1.1 = b.1.1 ↔ a.1.2 = b.1.2 := by
  obtain ⟨r, r1, r2⟩ := a.2; obtain ⟨s, s1, s2⟩ := b.2; rw [← r1, ← r2, ← s1, ← s2]; exact E r s
theorem oh_fst (E : SE φ ψ) (lt) : OH (ops2 (φ := φ) (ψ := ψ) lt) (symOps lt) (·.1.1) :=
  ⟨fun a b e => Subtype.ext (Prod.ext e ((W2.eq_iff E a b).1 e)), fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem oh_snd (E : SE φ ψ) {lt lt'} (O : ∀ a b : W2 φ ψ, lt a.1.1 b.1.1 = lt' a.1.2 b.1.2) :
    OH (ops2 (φ := φ) (ψ := ψ) lt) (symOps lt') (·.1.2) :=
  ⟨fun a b e => Subtype.ext (Prod.ext ((W2.eq_iff E a b).2 e) e), fun _ _ => rfl, fun _ => rfl, O⟩
/-- Equal recipes: R holds in both worlds or in neither, and asks for matched signatures. -/
theorem R_both (E : SE φ ψ) {lt lt'} (O : ∀ a b : W2 φ ψ, lt a.1.1 b.1.1 = lt' a.1.2 b.1.2) (hH : Hs.Nat) (hA : Au.Nat) (hV : P.vt.Nat)
    (x : Fact (W2 φ ψ)) (w : Wit (W2 φ ψ)) : ∃ s : Option (List (W2 φ ψ × W2 φ ψ)),
      R (symOps lt) P Hs Au (mapF (·.1.1) x) (mapW (·.1.1) w) = s.map (·.map (Prod.map (·.1.1) (·.1.1))) ∧
      R (symOps lt') P Hs Au (mapF (·.1.2) x) (mapW (·.1.2) w) = s.map (·.map (Prod.map (·.1.2) (·.1.2))) :=
  ⟨_, R_nat (oh_fst E lt) hH hA hV x w, R_nat (oh_snd E O) hH hA hV x w⟩
end LedgerRules.Priv
