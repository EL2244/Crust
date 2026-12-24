import Gyre.Async.Proof.Fallback.ActsMem
import Gyre.Async.Proof.Keys.Guess
import Gyre.Async.Proof.Keys.MapDef
import Gyre.Async.Quantum.Proof.Hashed.Keyed
import Gyre.Async.Quantum.Proof.Hashed.MapRun
open Gyre.Async.Base.Luck Gyre.Async.Coupling Gyre.Async.Digests Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Map
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
open Gyre.Async.Base.Luck (IsChain)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {T : Finset (In (V L))} (E : Coupling.Env L)

def written (S : Scene L) (ω : Ω I) : Ω I :=
  ((fun x => if Luck.IsChain x.1 then S.τN x.1 else (shifted E ω).1.1 x, ω.1.2.1, ω.1.2.2.1, fun x => S.υN x.1, ω.1.2.2.2.2), ω.2)
variable (w : Wide I T)
abbrev HidS (x : Place (V L)) : Prop := Coupling.Hid E (shifted E w.1) (.old (.hash x))
def build (ω' : Ω I) (M : In (V L) → In (V L)) : Wide I T :=
  (((fun x => if Luck.IsChain x.1 then w.1.1.1 x else if HidS E w x.1 then w.2.2.2 x else ω'.1.1 x,
      ω'.1.2.1, ω'.1.2.2.1, w.1.1.2.2.2.1, ω'.1.2.2.2.2), ω'.2),
    fun x => if Hid E w (.hash x.1) then w.2.2.1 x else w.2.1 x,
    push M T fun x => if Hid E w (.hash x.1) then w.2.1 x else w.2.2.1 x,
    fun x => if HidS E w x.1 then ω'.1.1 x else w.2.2.2 x)
variable (a : Coin.Prog (Call (V L)) Call.Reply Forgery) (d : Forgery)
def playedScene : Scene L := scene E w (trace (maskK E w) a (.init, []))
def pre : Pairing I :=
  let S := playedScene E w a; let f := (evalQ (maskK E w) d a (.init, [])).1; let E' : Coupling.Env L := ⟨S.q, S.u, E.dims⟩
  let b : Foe L := script f (S.acts S.l.length); let m := (S.acts S.l.length).length
  ⟨S, E.dims, f, written E S w.1, Φ E' b m (written E S w.1), E'.chg b m (written E S w.1), 0, 0, 0⟩
def psi : Wide I T := build E w (pre E w a d).ω' (pre E w a d).moved
def pair : Pairing I := { pre E w a d with g := (psi E w a d).h, g' := (psi E w a d).h', τ := (psi E w a d).1.τ }

variable {E w} {ω ω' : Ω I} {M : In (V L) → In (V L)} {S : Scene L}
theorem over_tau {x} (hx : ¬ Luck.IsChain x) : (written E S ω).τ x = (shifted E ω).τ x := by
  refine inField_congr sidOf ?_
  simp only [Ω.raw, table, written, hx, if_false]
theorem shifted_tau {x : Place (V L)} (hx : ∀ s b i l, x ≠ .key s b i l) : (shifted E ω).τ x = ω.τ x := by
  refine inField_congr sidOf ?_
  cases x <;> first | rfl | exact absurd rfl (hx _ _ _ _)
theorem build_tau {x} (hx : ¬ Luck.IsChain x) : (build E w ω' M).1.τ x =
    if HidS E w x then inField sidOf (table I.S w.2.2.2) x else ω'.τ x := by
  split_ifs with h <;> refine inField_congr sidOf ?_ <;> simp only [Ω.raw, table, build, hx, h, if_true, if_false]
theorem build_h (x) : (build E w ω' M).h x = if Hid E w (.hash x) then w.h' x else w.h x := by
  simp only [Wide.h, Wide.h', table, build]
  split_ifs <;> rfl
theorem phi_raw {E' b m} (x : I.S) (hx : ∀ s b i l k u, x.1 ≠ .stream s b i l k u) : (Φ E' b m ω).1.1 x = ω.1.1 x := by
  obtain ⟨x, h⟩ := x
  cases x <;> first | exact absurd rfl (hx _ _ _ _ _ _) | exact dif_pos h
theorem phi_tau {E' b m x} (hx : ∀ s b i l k u, x ≠ .stream s b i l k u) : (Φ E' b m ω).τ x = ω.τ x := by
  refine inField_congr sidOf ?_
  simp only [Ω.raw, table]
  split_ifs with h
  exacts [phi_raw ⟨x, h⟩ hx, rfl]
theorem psi_alike : KeysAlike (shifted E w.1).τ (psi E w a d).1.τ :=
  ⟨fun _ _ _ _ => (build_tau id).trans ((if_neg id).trans ((phi_tau (by simp)).trans (over_tau id))),
    fun _ _ _ _ => (build_tau id).trans ((if_neg id).trans ((phi_tau (by simp)).trans (over_tau id)))⟩
theorem psi_hid : Coupling.Hid E (psi E w a d).1 = Coupling.Hid E (shifted E w.1) := hid_env (psi_alike a d) rfl
theorem t_other {l} {x : Place (V L)} (hx : ¬ Luck.IsChain x) : (scene E w l).t.τ x = w.1.τ x := by
  cases x <;> first | exact absurd trivial hx | exact congrFun (inField_idem sidOf w.1.raw) _
theorem field_table {X : Type} {sid : X → Sd L} {S : Finset X} {τ : X → V L} (h : Lies sid τ) {x} (hx : x ∈ S) :
    inField sid (table S fun y => τ y.1) x = τ x := (inField_congr sid (dif_pos hx)).trans (congrFun h.fixed x)
theorem over_tabs {l} : (∀ x ∈ I.S, (written E (scene E w l) w.1).τ x = (scene E w l).τN x) ∧
    ∀ x ∈ I.M, (written E (scene E w l) w.1).υ x = (scene E w l).υN x := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h : Luck.IsChain x
    · refine Eq.trans (inField_congr sidOf ?_) (congrFun Keyed.lies_tN.fixed x)
      simp only [Ω.raw, table, written, hx, h, if_true, dif_pos]
    · rw [over_tau h]
      cases x with
      | key s b i l' =>
        have e : (shifted E w.1).τ (.key s b i l') = inField sidOf (retable E.p w.1.τ w.1.raw) (.key s b i l') :=
          inField_congr sidOf (dif_pos hx)
        rw [e, field_retable E.p w.1.τ (lies_inField _ w.1.raw)]
        simp only [Scene.τN, retable, t_other (x := .key s b i l') id, t_other (x := .offset s b i l') id]
        rfl
      | stream => exact (shifted_tau (by simp)).trans (t_other h).symm
      | offset => exact (shifted_tau (by simp)).trans (t_other h).symm
      | _ => exact absurd trivial h
  · exact field_table (S := I.M) (Keyed.lies_uN (S := scene E w l)) hx
theorem moved_inj (Z : Pairing I) : Function.Injective Z.moved := by
  intro x y e
  cases x <;> cases y <;> simp only [Pairing.moved, reduceCtorEq, In.leaf.injEq, In.vec.injEq] at e <;> try exact e
  · exact congrArg₂ _ (leaf_inj e.1) e.2
  · obtain ⟨rfl, e⟩ := e
    exact congrArg _ (Both.Move₂.entry_inj _ _ _ _ _ e)
theorem mask_stage {l} : (∀ x j, oracle x → (maskK E w x ((scene E w l).at' j)).2 = (scene E w l).at' j) ∧
    ∀ j y, l[j]? = some y → maskK E w (.act y.1 y.2) ((scene E w l).at' j) =
      ((reply E.p E.u I.H w.h w.1.τ w.1.ς w.1.π (.act y.1 y.2) ((scene E w l).at' j).1).1, (scene E w l).at' (j + 1)) := by
  refine ⟨fun x j hx => ?_, fun j y hy => (if_neg id).trans (Prod.ext rfl ?_)⟩
  · unfold maskK
    split_ifs
    · rfl
    · cases x <;> first | rfl | cases hx
  · exact (Scene.at_succ (scene E w l) hy).symm
theorem mask_end (hp : Base.Plain a) : (evalQ (maskK E w) d a (.init, [])).2 = (playedScene E w a).at' (playedScene E w a).l.length :=
  (twin (k' := maskK E w) (z := (playedScene E w a).at') (z' := (playedScene E w a).at')
    (fun x j hx => ⟨mask_stage.1 x j hx, Prod.ext rfl (mask_stage.1 x j hx)⟩)
    (fun j y hy => have e := congrArg Prod.snd ((mask_stage (E := E) (w := w)).2 j y hy); ⟨e, Prod.ext rfl e⟩)
    d a hp 0 (Nat.zero_le _) rfl).2.1
end Gyre.Async.Hashed.Map
