import Frm.ArrScript
import Frm.ArrMain
namespace Frm.Arr
variable {a : Arr} (w : World a)

theorem few_lt (hv : a.valid = true) : a.f < a.T ∧ ∀ v, a.form = .quorum v → a.f < v := by
  obtain ⟨⟨h1, h2⟩, -, -, -, -, h3⟩ := (valid_split a).1 hv
  cases e : a.form <;> simp only [e, Arr.Opens] at h2 h3 <;> refine ⟨by grind, fun v k => ?_⟩ <;> cases k
  omega
theorem honest_len {V : List (Fin a.N)} (h : V.Nodup) : V.length ≤ (honest (cor a w) V).length + a.f :=
  Nat.le_trans (honest_count (p := cor a w) (l := w.bad) h fun _ k => of_decide_eq_true k) (Nat.add_le_add_left w.few _)
/-- Each allowed set and each quorum has an honest member. -/
theorem has_honest (hv : a.valid = true) {W : List (Fin a.N)} :
    (Big a W → honest (cor a w) W ≠ []) ∧ ∀ v V, a.form = .quorum v → Quo.atLeast v W V → honest (cor a w) V ≠ [] :=
  ⟨fun h e => by have := honest_len w h.1; have := h.2; have := (few_lt hv).1; simp only [e, List.length_nil] at *; omega,
   fun v V k h e => by have := honest_len w h.1; have := h.2.2; have := (few_lt hv).2 v k; simp only [e, List.length_nil] at *; omega⟩
end Frm.Arr

namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Frm.Std
variable {Pt Pb X : Type} {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n : Nat}
/-- Read the public key, give the key to the parties V, draw slot g for the set H, and hand it to V. -/
def prepare (mk : List Pt → Pb) (g : Nat) (H V : List Pt) : Prog (SA Pt) (Pb ⊕ Bool) (List Pb) :=
  .ask .pub fun k => match k with
    | .inl k => (askAll .give V).bind fun _ => .ask (.new g H) fun _ => (askAll (.hand g) V).map fun _ => [k, mk H]
    | _ => Prog.fail
theorem run_give (V : List Pt) (s : SSt Pt X) (F) : ((askAll .give V).run (stdSrc gen pub D mk n).adv s).E F =
    F ((), { s with given := V.reverse ++ s.given }) := by
  induction V generalizing s with
  | nil => exact E_ret ..
  | cons i V ih =>
    refine (E_ask ..).trans ((E_pure ..).trans ((ih _).trans ?_))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem run_hand (g : Nat) {H : List Pt} {x : X} (V : List Pt) (h : V ⊆ H) (s : SSt Pt X) (hs : s.slot g = some (H, x)) (F) :
    ((askAll (.hand g) V).run (stdSrc gen pub D mk n).adv s).E F = F ((), { s with handed := (V.map (g, ·)).reverse ++ s.handed }) := by
  induction V generalizing s with
  | nil => exact E_ret ..
  | cons i V ih =>
    refine (E_ask ..).trans ?_
    simp only [stdSrc]
    rw [if_pos ⟨_, hs, h List.mem_cons_self⟩]
    refine (E_pure ..).trans ((ih (fun _ m => h (List.mem_cons_of_mem _ m)) { s with handed := (g, i) :: s.handed } hs).trans ?_)
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]; rfl
/-- The state after prepare, with key k and slot value x. -/
noncomputable def prepared (g : Nat) (H V : List Pt) (k x : X) : SSt Pt X :=
  ⟨k, V.reverse ++ [], put (fun _ => none) g (some (H, x)), (V.map (g, ·)).reverse ++ []⟩
theorem run_prepare {g : Nat} (hg : g < n) {H V : List Pt} (h : V ⊆ H) :
    Eqv ((stdSrc gen pub D mk n).init.bind ((prepare mk g H V).run (stdSrc gen pub D mk n).adv))
      (gen.bind fun k => (D k).map fun x => ([pub k, mk H], prepared g H V k x)) := fun F => by
  refine (E_bind ..).trans ((E_map (fun k => ({ k := k } : SSt Pt X)) gen _).trans (Eq.trans ?_ (E_bind ..).symm))
  refine E_congr _ fun k => (E_ask ..).trans ((E_pure ..).trans ((E_run_bind ..).trans ((run_give ..).trans ((E_ask ..).trans ?_))))
  simp only [stdSrc]
  rw [if_pos ⟨hg, trivial⟩]
  refine (E_map ..).trans (Eq.trans ?_ (E_map ..).symm)
  exact E_congr _ fun x => (E_run_map ..).trans (run_hand (gen := gen) (mk := mk) (x := x) g V h _ (put_self (fun _ => none) g (some (H, x))) _)

end Frm.Arr
