import Refine.Nunatak.Proof.Party.Parts
import Refine.Nunatak.Proof.Party.Marks
import Refine.Nunatak.Proof.Gf
/-! # The pair keys in an approval -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust Classical

theorem made_eq (x : nunatak.party.Party) (a : nunatak.party.Approval) : nunatak.party.Party.impl.made x a = ok (decide (Owns x a)) := by
  have run (b : Bool) : nunatak.party.Party.impl.made_loop ⟨0#usize, 3#usize⟩ x.number x.secret a.maker b ⦃ r =>
      (r = true ↔ b = true ∧ ∀ j < 3, j ≠ x.number.val → a.maker.pair.val[j]! = x.secret.pair.val[j]!) ⦄ := by
    unfold nunatak.party.Party.impl.made_loop
    refine index_loop (fun y : Span × Bool => nunatak.party.Party.impl.made_loop.body x.number x.secret a.maker y.1 y.2)
      (fun k s => s = true ↔ b = true ∧ ∀ j < k, j ≠ x.number.val → a.maker.pair.val[j]! = x.secret.pair.val[j]!) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · intro i it it' s hi en hs
      have hi : i.val < 3 := hi
      simp only [nunatak.party.Party.impl.made_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, index3 _ _ hi, Std.lift, equal_eq,
        Array.val_to_slice]
      split
      · rename_i c
        have c : i.val ≠ x.number.val := fun e => by simp [UScalar.eq_of_val_eq e] at c
        refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
        simp only [Bool.and_eq_true, hs, decide_eq_true_iff, Nat.forall_lt_succ_right, and_assoc, forall_prop_of_true c]
        exact and_congr_right fun _ => and_congr_right fun _ => (Std.Array.eq_iff _ _).symm
      · rename_i c
        have c : i.val = x.number.val := by simpa using c
        exact (WP.spec_ok _).2 ⟨_, rfl, by rw [hs, Nat.forall_lt_succ_right]; simp [c]⟩
    · intro it it' s en hs
      simp only [nunatak.party.Party.impl.made_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (run (decide (a.tr.val = x.public.tr.val)))
  simp only [nunatak.party.Party.impl.made, Std.lift, bind_tc_ok, equal_eq, Array.val_to_slice, e, ct.open]
  congr 1
  exact Bool.eq_iff_iff.2 (h.trans ((and_congr_left fun _ => decide_eq_true_iff.trans (Std.Array.eq_iff _ _).symm).trans
    (decide_eq_true_iff (p := Owns x a)).symm))
theorem maker_eq (x : nunatak.party.Party) : nunatak.party.Party.maker x = ok ⟨x.secret.pair⟩ := by
  have inner (m : nunatak.party.Maker) (i : Usize) (hi : i.val < 3) :
      nunatak.party.Party.maker_loop0_loop0 ⟨0#usize, 32#usize⟩ x m i ⦃ y m' => y = x ∧
        ∀ j < 3, m'.pair.val[j]! = if j = i.val then x.secret.pair.val[j]! else m.pair.val[j]! ⦄ := by
    unfold nunatak.party.Party.maker_loop0_loop0
    refine index_loop (fun y : Span × nunatak.party.Maker => nunatak.party.Party.maker_loop0_loop0.body x i y.1 y.2)
      (fun k s => (∀ j < 3, j ≠ i.val → s.pair.val[j]! = m.pair.val[j]!) ∧
        ∀ t < k, (s.pair.val[i.val]!).val[t]! = (x.secret.pair.val[i.val]!).val[t]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro t it it' s ht en ⟨h₁, h₂⟩
      have ht : t.val < 32 := ht
      simp only [nunatak.party.Party.maker_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, index3 _ _ hi]
      step as ⟨v, hv⟩
      step as ⟨a, back, ha, hb⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, fun j _ ne => ?_, fun u hu => ?_⟩ <;> simp only [hb, Gf.set_bang _ _ _ _ (show i.val < (3#usize : Usize).val from hi)]
      · rw [if_neg ne, h₁ j ‹_› ne]
      · rw [if_pos trivial, ha', Gf.set_bang _ _ _ _ (show t.val < (32#usize : Usize).val from ht)]
        split
        · subst u; rw [hv, Gf.bang]
        · rw [ha, Gf.bang, h₂ u (by omega)]
    · intro it it' s en ⟨h₁, h₂⟩
      simp only [nunatak.party.Party.maker_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      refine (WP.spec_ok _).2 ⟨_, rfl, rfl, fun j hj => ?_⟩
      split
      · subst j
        exact (Std.Array.eq_iff _ _).2 (List.ext_getElem (by simp) fun t a b => by rw [Gf.bang, Gf.bang]; exact h₂ t (by simpa using a))
      · exact h₁ j hj ‹_›
  obtain ⟨m, e, h⟩ := WP.spec_imp_exists (show nunatak.party.Party.maker x ⦃ m => ∀ j < 3, m.pair.val[j]! = x.secret.pair.val[j]! ⦄ by
    unfold nunatak.party.Party.maker nunatak.party.Party.maker_loop0
    refine index_loop (fun y : Span × nunatak.party.Party × nunatak.party.Maker => nunatak.party.Party.maker_loop0.body y.1 y.2.1 y.2.2)
      (fun k s => s.1 = x ∧ ∀ j < k, s.2.pair.val[j]! = x.secret.pair.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨y, s⟩ hi en ⟨rfl, hs⟩
      simp only [nunatak.party.Party.maker_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      refine WP.spec_bind (inner s i hi) ?_
      rintro ⟨_, s'⟩ ⟨rfl, h⟩
      refine (WP.spec_ok _).2 ⟨_, rfl, rfl, fun j hj => ?_⟩
      have hi : i.val < 3 := hi
      rw [h j (by omega)]
      split
      exacts [rfl, hs j (by omega)]
    · rintro it it' ⟨y, s⟩ en ⟨-, hs⟩
      simp only [nunatak.party.Party.maker_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩)
  rw [e]
  obtain ⟨m⟩ := m
  rw [(Std.Array.eq_iff m x.secret.pair).2 (List.ext_getElem (by simp) fun t a b => by rw [Gf.bang, Gf.bang]; exact h t (by simpa using a))]

end Refine.Nunatak
