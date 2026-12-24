import Refine.PingoHelped.Statement.Whole
import Refine.PingoHelped.Proof.Keys
import Refine.PingoHelped.Proof.Store
import Refine.PingoHelped.Proof.Draws
import Refine.PingoHelped.Proof.Low.Engine
import Refine.Pingo.Proof.Rules
/-! # From load to the steps -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (Proposes Matrices Prompt own Outside IsRotation)

/-- A call that gave a value ran on some value of its text. -/
theorem ran {α β : Type} {x : Result α} {a} {o : Option β} {R : α → β → Prop} (h : Runs x o R) (e : x = ok a) : ∃ y, o = some y ∧ R a y := by
  subst e
  rcases o with _ | y
  · exact absurd (show (ok a : Result α) = div from h) (by simp)
  · exact ⟨y, rfl, (spec_ok a).1 (show ok a ⦃ r => R r y ⦄ from h)⟩
theorem named_calls [Ext] [Nonempty Scores.KeptWords] (hp : Proposes) (hm : Matrices) (hq : Prompt) (hw : Words64)
    (Γ : Family) (key : key.Key) (K : Signer Γ) (k A S) (hk : IsKey key K) (hs : Steered key.group.val k) (hd : Drawing key Γ.row A S) :
    ∃ O₀ T live, (∀ tr b n p, ∀ w ∈ O₀.twist tr b n p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w)) ∧
      Meets key (own O₀ Γ.row T S (Fips204.toMat A)) live := by
  obtain ⟨start, step, verdict, live, h1, -⟩ := Eng.ownEngine hw Γ _ _ _ hk.parts
  obtain ⟨twist, void, matrix, steer, toW, h2, h3, -⟩ := ownRest hp hm hw key Γ.row k hk.group.row.1 hs
  let O : Outside := ⟨start, step, verdict, fun _ _ => none, twist, void, matrix, fun _ _ _ _ => none, fun _ _ _ _ => none, steer⟩
  exact ⟨O, fun w => Scores.vectors (toW w).2, live, fun tr b k p w m => ⟨(h3 tr b k p w m).1, (h3 tr b k p w m).2.1⟩,
    joined_draws hq hw key Γ.row O live (fun w => Scores.vectors (toW w).2) S A hk.group.row.1 (h2 O live (h1 O))
    (fun tr b k p w m => ⟨(h3 tr b k p w m).1, (h3 tr b k p w m).2.1⟩) hd⟩
theorem loaded_did (C desc kid i cert) : Refine.Pingo.Yields (loaded C desc kid i cert) fun r => r.1.did = Refine.Pingo.didOf desc := by
  have need {c : Prop} {e} : Refine.Pingo.Yields (Refine.Pingo.need c e) fun _ => c := fun s r h => by
    rw [Refine.Pingo.run_need] at h; by_contra n; rw [if_neg n] at h; cases h
  unfold loaded Refine.Pingo.underKid verified
  refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .then (R := fun y => y.2.did = Refine.Pingo.didOf desc)
    (.bind fun _ => .bind fun ⟨_, _⟩ => .bind fun _ => .bind fun _ => .bind fun _ => .then need fun _ h => .pure h) ?_
  rintro ⟨x, y⟩ h
  exact .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .pure h
theorem composes : Composes := by
  intro X _ C hC h1 h2 h3 hw desc stored cert kid i s e
  obtain ⟨a | ⟨⟨y, k⟩, t⟩, q, st⟩ := ran ((Kg.loads C hC hw desc stored cert).2 kid i) e
  · exact st.elim
  have st : IsStore s y k := st
  refine ⟨y, k, t, q, st, st.group.1.did.trans (loaded_did _ _ _ _ _ _ _ q), fun Γ hπ hr ho set active z ek => ?_⟩
  obtain ⟨no, yes⟩ := stores hw s y k set active st
  by_cases c : k.x.Admits (nats set.val) (nats active.val) ∧ k.i ∈ nats set.val
  swap
  · rw [no c] at ek; simp at ek
  obtain ⟨S, j, e1, e2, run⟩ := yes Γ hπ hr ho c.1 c.2
  obtain ⟨_, -, run⟩ := ran run ek
  split_ifs at run
  obtain ⟨key', ⟨⟩, eg, hk, hs⟩ := run
  obtain ⟨g1, g2, -, g4⟩ := glues hw _ _ _ st.group.1 ho
  refine ⟨eg, S, j, e1, e2, hk, ?_⟩
  intro A
  refine @named_calls { toPingo := X.toExt } _ h1 h2 h3 hw Γ z _ _ (matrix y.rho)
    (fun n => shapeOf Γ.row k.x.line.scale (k.rest (A n)) ((k.kappa (A n)).toOption.getD 0)) hk
    ⟨eg ▸ g4 default, eg ▸ st.group.1.steering⟩ fun n t ht => ⟨eg ▸ g2, ?_⟩
  obtain ⟨κ, eκ, h⟩ := hs n t ht
  simpa only [A, eκ, Except.toOption, Option.getD_some] using h

end Refine.PingoHelped
