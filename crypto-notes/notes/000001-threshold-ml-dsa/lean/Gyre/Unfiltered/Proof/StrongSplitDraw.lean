import Gyre.Unfiltered.Proof.EndMass
import Gyre.Unfiltered.Proof.EndTries
import Gyre.Unfiltered.Proof.Key
import Gyre.Unfiltered.Proof.Signs
import Gyre.Unfiltered.Proof.ViewArith
import Gyre.Unfiltered.StrongStatement
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongSplit
open Classical Finset Gyre.Unfiltered.Ending Gyre.Unfiltered.Signs

def resid (A : Mat) (t : Vec 6 Fq) (z : Vec 5 Fq) (o : Out) : Vec 6 Fq :=
  A.app z - scale (sampleInBall o) fun i => (high (t i) * 2 ^ 13 : Fq)

def triple (A : Mat) (t : Vec 6 Fq) (m : Bytes) (w1 : Vec 6 (ZMod 16)) (z : Vec 5 Fq) (o1 o2 : Out) : Forgery :=
  ⟨m, take 48 o1, z, fun k => decide (useHint false (resid A t z o2 k) ≠ w1 k)⟩

def Near (A : Mat) (t : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) (z : Vec 5 Fq) (o : Out) : Prop :=
  infNorm z ≤ 523596 ∧ ∀ k, ∃ e : ℤ, -470652 ≤ e ∧ e ≤ 470652 ∧ resid A t z o k = 523776 * ((w1 k).val : Fq) + e

theorem length_w1Encode (w : Vec 6 (ZMod 16)) : (w1Encode w).length = 768 := by
  rw [w1Encode_form, bitPack, List.length_ofFn]

theorem drawFree_eq (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop)
    (s : St) (r : Ready Fq) (mu : Bytes) : drawFree A s1 s2 t b swap s r mu =
    draw A s1 s2 t b swap s r mu >>= fun e => ahead s.hash e.1 >>= fun a =>
      pure (e.1, if a.2.2 = [] ∧ swap s.msgs.length then s else e.2) := rfl

theorem ahead_shown (H : Bytes → Coin.P Out) (d : Vec 6 Fq) (v : View) (lam : Vec 5 Fq) (ok : Prop) :
    ahead H (shown d v lam ok) = pure (List.ofFn (pack 308 5 16 (digits d v.1)), List.ofFn v.2.1,
      if ok then List.ofFn (pack 320 4 32 (lam + const 16)) else []) := by
  by_cases h : ok
  · simp only [shown, if_pos h]; rfl
  · simp only [shown, if_neg h]; rfl

theorem w1_of_digits (d : Vec 6 Fq) (w : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) :
    ((((List.ofFn (pack 308 5 16 (digits d w))).getD (k / 5) 0).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) : ZMod 16)
      + 1 - (d k).val = w k := by
  have h := w1_back d w k
  rw [add_sub_cancel_right] at h
  rw [getD_ofFn]; exact h

theorem signature_eq (A : Mat) (t d : Vec 6 Fq) (m mu : Bytes) (v : View) (lam : Vec 5 Fq)
    (hl : ∀ i, ∃ m : ℤ, -16 ≤ m ∧ m ≤ 15 ∧ lam i = m) (o o' : Out) :
    signature (fun x => if x.length = 48 then o' else o) A t d m mu (List.ofFn (pack 308 5 16 (digits d v.1)))
      (List.ofFn v.2.1) (List.ofFn (pack 320 4 32 (lam + const 16))) = triple A t m v.1 (zOf v.2.1 lam) o o' := by
  have hz : (fun i : Fin (5 * 256) => ((((List.ofFn v.2.1).getD i 0).val / 8 : ℕ) : Fq) - 523776 -
      ((((List.ofFn (pack 320 4 32 (lam + const 16))).getD (i / 4) 0).val / 32 ^ (i % 4 : ℕ) % 32 : ℕ) - 16)) =
      zOf v.2.1 lam := by
    funext i; rw [getD_ofFn, getD_ofFn, lam_back hl, nth, dif_pos i.2]; rfl
  have h1 : (mu ++ w1Encode v.1).length ≠ 48 := by rw [List.length_append, length_w1Encode]; omega
  have h2 : (take 48 o).length = 48 := length_take (by norm_num) o
  unfold signature
  simp only [w1_of_digits, hz, h1, h2, if_false, if_true, triple, resid]
  congr 1

theorem gives_shown (H : Bytes → Coin.P Out) (A : Mat) (t d : Vec 6 Fq) (m mu : Bytes) (v : View) (lam : Vec 5 Fq)
    (ok : Prop) (hl : ∀ i, ∃ m : ℤ, -16 ≤ m ∧ m ≤ 15 ∧ lam i = m) :
    gives H A t d m mu (shown d v lam ok) = if ok then (H (mu ++ w1Encode v.1) >>= fun o1 =>
      H (take 48 o1) >>= fun o2 => pure [triple A t m v.1 (zOf v.2.1 lam) o1 o2]) else pure [] := by
  unfold gives
  rw [ahead_shown]
  by_cases h : ok
  · simp only [if_pos h, pure_bind, List.ofFn_eq_nil_iff, OfNat.ofNat_ne_zero, if_false, w1_of_digits,
      signature_eq A t d m mu v lam hl]
  · simp only [if_neg h, pure_bind, if_true]

theorem leaf_masks {lam : Vec 5 Fq} {lam' : Vec 6 Fq} {xi : Vec 5 Fq} {u : Vec 6 (ZMod 16)}
    (hm : Leaf masks (lam, lam', xi, u)) :
    (∀ i, ∃ m : ℤ, -16 ≤ m ∧ m ≤ 15 ∧ lam i = m) ∧ ∀ k, ∃ m : ℤ, -64 ≤ m ∧ m ≤ 63 ∧ lam' k = m := by
  obtain ⟨a, ha, hm⟩ := leaf_bind.1 hm
  obtain ⟨b, hb, hm⟩ := leaf_bind.1 hm
  obtain ⟨c, -, hm⟩ := leaf_bind.1 hm
  obtain ⟨d, -, hm⟩ := leaf_bind.1 hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ : lam = a ∧ lam' = b ∧ xi = c ∧ u = d := by simpa using leaf_pure.1 hm
  exact ⟨fun i => by simpa using leaf_box ha i, fun k => by simpa using leaf_box hb k⟩

def Ends (A : Mat) (t d : Vec 6 Fq) (s : St) (mu : Bytes) (out o : Out) (e : Attempt × St) : Prop :=
  (e.2 = s ∧ ∀ H m, gives H A t d m mu e.1 = pure []) ∨
  ∃ w1 z, e.2 = { s with set := Function.update s.set (mu ++ w1Encode w1) (some out) } ∧ Near A t w1 z o ∧
    ∀ H m, gives H A t d m mu e.1 =
      H (mu ++ w1Encode w1) >>= fun o1 => H (take 48 o1) >>= fun o2 => pure [triple A t m w1 z o1 o2]

theorem drawFree_shape (happ : AppScale) (hs : ScaleShort) {A : Mat} {s1 : Vec 5 Fq} {t : Vec 6 Fq}
    (k1 : infNorm s1 ≤ 4) (k2 : infNorm (t - A.app s1) ≤ 4) (s : St) (r : Ready Fq) (mu : Bytes) :
    ∃ rest : Out → Out → Coin.P (Attempt × St),
      drawFree A s1 (t - A.app s1) 0 (fun _ => none) (fun _ => True) s r mu =
        (Coin.unif Out >>= fun out => s.hash (take 48 out) >>= fun o => rest out o) ∧
      ∀ out o, NoAsk (rest out o) ∧ ∀ e, Leaf (rest out o) e → NoHash e.1 ∧ Ends A t r.d s mu out o e := by
  rw [drawFree_eq, draw_eq]
  simp only [bind_assoc, pure_bind, ahead_shown, Option.getD_none, Views.scale_zero, add_zero, and_true]
  refine ⟨_, rfl, fun out o => ⟨?_, fun e he => ?_⟩⟩
  · refine NoAsk.masks.bind fun x => NoAsk.bind ?_ fun _ => NoAsk.pure _
    split
    · exact (NoAsk.unif _).map _
    · exact NoAsk.pure _
  · obtain ⟨⟨lam, lam', xi, u⟩, hm, he⟩ := leaf_bind.1 he
    obtain ⟨hl, hl'⟩ := leaf_masks hm
    obtain ⟨v, hv, he⟩ := leaf_bind.1 he
    obtain rfl := leaf_pure.1 he
    refine ⟨NoHash.shown .., ?_⟩
    dsimp only at hv ⊢
    by_cases ok : accepts r.d (xi + 8 • scale (sampleInBall o) s1)
      (xOf A xi (A.app lam - lam') u - 16 • scale (sampleInBall o) (t - A.app s1))
    · rw [if_neg (not_not.2 ok)] at hv
      obtain rfl := leaf_pure.1 hv
      refine .inr ⟨w1Of r.d (xOf A xi (A.app lam - lam') u) u, zOf (xi + 8 • scale (sampleInBall o) s1) lam, ?_,
        ⟨z_short ok hl, fun k => ?_⟩, fun H m => ?_⟩
      · simp only [if_pos ok, List.ofFn_eq_nil_iff, OfNat.ofNat_ne_zero, if_false]
      · exact near_w1 (r := ⟨xi, lam, xOf A xi (A.app lam - lam') u, 0, r.d⟩) happ hs k1 k2 hl' rfl ok k
      · rw [gives_shown H A t r.d m mu _ lam _ hl, if_pos ok]
    · refine .inl ⟨?_, fun H m => ?_⟩
      · simp only [if_neg ok, if_true]
      · rw [gives_shown H A t r.d m mu _ lam _ hl, if_neg ok]

theorem path_of_leaf {α : Type} {H : Bytes → Out} {p : Coin.P α} {a : α} (h : Leaf p a) (hp : NoAsk p) : Unfiltered.Signs.Path H p a := by
  induction h with
  | ret a => exact .ret a
  | coin i _ ih => exact .coin i (ih (hp i))
  | ask r _ ih => exact absurd hp.1 (by simp)

attribute [local irreducible] setup in
theorem key_of_leaf {A : Mat} {o : List (List Fq)} {s1 : Vec 5 Fq} {t : Vec 6 Fq}
    (h : Leaf (setup A) (o, some (s1, t))) : infNorm s1 ≤ 4 ∧ infNorm (t - A.app s1) ≤ 4 := by
  have u : Unfiltered.Signs.Path (fun _ => 0) (setup A) (o, some (s1, t)) := path_of_leaf h (NoAsk.setup A)
  obtain ⟨r, -, l⟩ := leaf_bind.1 (u.leaf_of_eqv (keyLaw A))
  obtain ⟨o', _ | key⟩ := r
  · cases leaf_pure.1 l
  · obtain ⟨a, ha, l⟩ := leaf_bind.1 l
    obtain ⟨b, hb, l⟩ := leaf_bind.1 l
    obtain ⟨-, e⟩ := Prod.mk.inj (leaf_pure.1 l)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rw [add_sub_cancel_left]
    exact ⟨Views.infNorm_box ha, Views.infNorm_box hb⟩

end Gyre.Unfiltered.StrongSplit
