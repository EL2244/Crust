import NistP.Small.Check.ExtraUnits
import NistP.Small.Extra.AnyBound
import NistP.Small.X86.Settled
/-! # Units added to those that are proved -/
namespace NistP.Small
open Isa Isa.Core Isa.X86

theorem Done.units_append {J : Type} {test : J → Sym.Trie Fn → Fn → Option (List Lane × Fn)} {p : Program} :
    ∀ {a b : List (Sym.Job × List ℕ × J)} {d e f : Done}, d.units test p a = some e → e.units test p b = some f → d.units test p (a ++ b) = some f
  | [], _, _, _, _, h, k => by cases h; exact k
  | u :: r, _, d, _, _, h, k => by
    simp only [Done.units, List.cons_append, Option.bind_eq_some_iff] at h ⊢
    exact h.imp fun _ h => ⟨h.1, Done.units_append h.2 k⟩

theorem Done.units_map {J J' : Type} {test : J → Sym.Trie Fn → Fn → Option (List Lane × Fn)} {test' : J' → Sym.Trie Fn → Fn → Option (List Lane × Fn)} {p : Program} (φ : J → J') (h : ∀ j t f, test' (φ j) t f = test j t f) :
    ∀ {a : List (Sym.Job × List ℕ × J)} {d : Done}, d.units test' p (a.map fun u => (u.1, u.2.1, φ u.2.2)) = d.units test p a
  | [], _ => rfl
  | u :: r, d => by simp only [List.map, Done.units, Done.unit, h, Done.units_map φ h (a := r)]

variable [Routines] in
theorem X86.Planned.bounds {env : Env} {p : Program} {C : Curve} {R : C.S} {X : Format C.p} {F : X86.Field} {t rs l d l' e} (hl : Loaded env p) (h : X86.wideUnits p F C.p C.n t rs l = some d)
    (k : d.units (firstTest (orBound (F.test C.p C.n t))) p l' = some e) (ok : e.ok) (f : p.forSecrets (X86.call p F { prog := [], consts := [], secret := true }).entry) (s : X86.Sound C R X F t)
    (hr : ∀ r ∈ rs, r.Ok X (ideal C R) env p) : X86.Planned env p C R X F e :=
  ⟨plan_sound hl (Done.units_append ((Done.units_map (test := firstTest (F.test C.p C.n t)) (fun j : ℕ × Judge => (j.1, Sum.inl j.2)) fun _ _ _ => rfl).trans h) k) ok hr
    fun G g _ tr _ _ i e => firstTest_sound (fun f r => orBound_sound i fun j => s G g j tr f r i) e, fun r h => by simpa only [X86.call, h, Bool.not_true, Bool.false_and] using f⟩

end NistP.Small
