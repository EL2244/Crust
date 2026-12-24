import Refine.RangeKeys.Proof.Signed.Plan
import Refine.RangeKeys.Proof.Game.Win
/-! # The game's verifier on the card and the signature of the run -/
noncomputable section
namespace Refine.RangeKeys.Signed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label terms)
open Refine.Nilas.Code (value value_ok sigOf)
open Witness (start)
open Honest (Published ok_of facts)
variable {P : Published} {grp : shape.Group}

theorem under_based (hw : Wide) (S : Setup P) (hg : GroupIs grp (g P)) :
    Under (quad.X (based quad P.a)) (based quad P.a) grp (g P) := ⟨hw, S.ok.runs _ (plain_based.lengths S.ok), hg⟩
theorem nil_bytes : bytes u.ctx.val = [] ∧ bytes u.M.val = [] := ⟨rfl, rfl⟩
/-- The model's verifier on the table H takes what FIPS 204's Verify takes. -/
theorem accepted {σ : Bytes} (h : Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used (R P).pk [] σ [] = some (some true)) :
    σ.length = 3309 ∧ (Fips204.sigDecode Fips204.ml65 σ).2.2.isSome ∧ Common.fixed (fun x => (T P (.h x) : Out))
      (accepts call 55 (Refine.Nilas.Code.keyOf (based quad P.a).mat (R P).pk) (Nilas.formatted [] []) (sigOf σ)) = PMF.pure True := by
  rw [Fips204.verify, if_neg (by simp)] at h
  obtain ⟨v, a, e⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : v = true := Option.some.inj e
  obtain ⟨-, -, -, ball⟩ := Refine.Nilas.Witness.of_accepted a
  obtain ⟨A, hA, eA⟩ := P.expands
  have rho : (Fips204.pkDecode Fips204.ml65 (R P).pk).1 = List.ofFn P.a.1 := by
    refine (show ∀ p b, (Fips204.pkDecode p b).1 = Fips204.part b 0 32 from fun _ _ => by rw [Fips204.pkDecode_form]) _ _ |>.trans ?_
    rw [Honest.Run.pk, PK.encode_form]
    exact List.take_left' List.length_ofFn
  have fx : fix 32 (R P).pk = P.a.1 := by
    have all : ∀ {n : ℕ} (f : Fin n → Fin 256) (y : Bytes), fix n (List.ofFn f ++ y) = f := fun f y => funext fun i => by
      rw [fix, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]; simp
    rw [Honest.Run.pk, PK.encode_form]; exact all _ _
  rw [← show ∀ b, (Fips204.sigDecode Fips204.ml65 b).1 = Fips204.part b 0 48 from fun _ => by rw [Fips204.sigDecode_form]; rfl] at ball
  obtain ⟨len, ct, z, hint, d, acc⟩ := (Fips204.Main.agrees Fips204.real Refine.Mldsa.used _ _ σ A (by decide) (Honest.pk_length _)
    (rho ▸ hA) ball).1 a
  refine ⟨len, by rw [d]; rfl, ?_⟩
  have key : Refine.Nilas.Code.keyOf (based quad P.a).mat (R P).pk = Fips204.toPK (R P).pk A := by
    have mt : (based quad P.a).mat (fix 32 (R P).pk) = Fips204.toMat A := by rw [fx, ← eA]; exact if_pos rfl
    generalize (R P).pk = pk at mt ⊢
    rw [Refine.Nilas.Code.keyOf, mt]; rfl
  rw [key, sigOf, d]
  exact acc

theorem judged (hw : Wide) (S : Setup P) (hg : GroupIs grp (g P)) : Judged P grp := by
  rintro c σ s hc hv ⟨x, hx, b, at'⟩
  have V := (facts (R P)).cards S.vouches
  have len : c.val.length < 2 ^ 61 := by rw [← bytes_length, hc]; exact V.check.2
  obtain ⟨d, ed, bd, -⟩ := ok_of ((cards (based quad P.a) (g P)).1 (X := quad.X (based quad P.a)) grp
    (under_based hw S hg) c len) (by rw [hc]; exact V.check.1)
  obtain ⟨pk, τ⟩ := Prod.mk.inj bd
  have acc := accepted hv
  constructor
  · refine .inr ⟨len, ?_⟩
    rw [value_ok ed]
    refine ⟨List.nodup_singleton _, .inl ?_, fun s hs => ?_⟩
    · have none : ∀ pk m, approved (start quad) pk m = ∅ := fun pk m =>
        Finset.filter_eq_empty_iff.2 fun e _ ⟨l, _, y, hy, _⟩ => nomatch hy
      rw [none]; exact Nat.one_pos
    · rw [List.mem_singleton.1 hs, pk, ← bytes_length]; exact acc
  · rintro (w | ⟨-, w⟩)
    · exact b.whole w
    rw [value_ok ed] at w
    obtain ⟨-, w | ⟨i, hi, -, w⟩, -⟩ := w
    · have honest : ∀ j : Fin 4, j ∉ quad.C → j ≠ 3 := fun j hj e => hj (Finset.mem_singleton.2 e)
      obtain ⟨y, hy, ey⟩ := read_signer (at' 0 (by decide)).1
      refine absurd w (not_lt.2 (Finset.card_pos.2 ⟨(κ, 0), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_univ _, Finset.mem_range.2 Nat.one_pos⟩, 0, by decide, y, hy, ?_, _,
        (at' 0 (by decide)).2.2.2, rfl, ?_⟩⟩))
      · rw [pk]; exact (congrArg Signer.pk ey).trans (hx _)
      · refine quorum_mono (P := fun _ => True) (by
          unfold _root_.RangeKeys.Quorum
          refine le_trans (by decide) (Nat.add_le_add_right (Finset.card_le_card (s := {0, 1, 2}) fun j hj => ?_) _)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          revert j; decide) fun j hj _ => ?_
        exact ⟨_, (at' j (honest j hj)).2.2.2, rfl⟩
    · exact w κ (by rw [pk, τ]; exact (at' i fun e => hi (Finset.mem_singleton.2 e)).2.1)

end Refine.RangeKeys.Signed
