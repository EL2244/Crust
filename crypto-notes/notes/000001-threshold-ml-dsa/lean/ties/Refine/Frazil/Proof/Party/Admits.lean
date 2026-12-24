import Refine.Frazil.Statement.Forms
import Refine.SeedEngine.Proof.Name
/-! # The tests on a request, on seeded keys -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

theorem fits_seeded (r : name.Request) (k : keys.Keys) (s : name.Salt) (h : Frazil.Seeded k) :
    name.Request.fits r k s ⦃ x => x = orOrder (Fits r k s) ⦄ := by
  obtain ⟨⟨-, h1, h2, -⟩, h3, -⟩ := h
  unfold name.Request.fits
  step as ⟨t, ht⟩
  simp only [array_eq, bind_tc_ok]
  apply spec_bind (Pₘ := fun g : Bool => (g = true ↔ Fits r k s))
  · rw [Fits, targets_eq, Naming.members_disjoint, Naming.members_below, Naming.members_mem _ _ (by omega)]
    have ht : r.preparers ||| r.outsiders = t := UScalar.eq_of_val_eq (by rw [ht])
    rw [ht]
    split
    swap; · simp_all
    split
    swap; · simp_all
    split
    swap; · simp_all
    step as ⟨i, hi⟩
    rw [← hi]
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd (UScalar.eq_of_val_eq c.2.2.2.1) ‹_›⟩
    step as ⟨i1, hi1⟩
    rw [← hi1]
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd (UScalar.eq_of_val_eq c.2.2.2.2.1) ‹_›⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have e3 : i2.val &&& 1 = i3.val := by rw [hi3, UScalar.val_and]; rfl
    rw [← hi2, e3]
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd (UScalar.eq_of_val_eq c.2.2.2.2.2.1) ‹_›⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have e5 : (members r.preparers.val).card = i5.val := by rw [hi5, ← hi4]; scalar_tac
    rw [e5, ← hi6]
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd c.2.2.2.2.2.2.1 ‹_›⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    have e9 : (members t.val).card = i9.val := by rw [hi9, ← hi8]; scalar_tac
    rw [e9, ← vec_len_val, decide_eq_true_iff]
    refine ⟨fun c => ⟨of_decide_eq_true ‹_›, of_decide_eq_true ‹_›, of_decide_eq_true ‹_›, congrArg _ ‹i = _›, congrArg _ ‹i1 = _›,
      congrArg _ ‹i3 = _›, ‹i5 > i6›, congrArg _ c⟩, fun c => UScalar.eq_of_val_eq c.2.2.2.2.2.2.2⟩
  · intro g hg
    cases g <;> simp_all [orOrder]
theorem admits_seeded (r : name.Request) (k : keys.Keys) (s : name.Salt) (h : Frazil.Seeded k) :
    name.Request.admits r k s ⦃ x => x = orOrder (Admits r k s) ⦄ := by
  unfold name.Request.admits
  step with fits_seeded r k s h as ⟨x, hx⟩
  obtain ⟨⟨-, -, h2, -⟩, h3, -⟩ := h
  by_cases f : Fits r k s
  swap
  · simp [hx, orOrder, f, Admits, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [hx, orOrder, f, Admits, if_true, true_and, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨t, ht⟩
  step as ⟨i1, h1⟩
  have p : 2 ^ k.me.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : i1.val = 2 ^ k.me.val := by
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by scalar_tac)]
  have := Nat.two_pow_pos k.me.val
  step as ⟨i2, h2⟩
  step as ⟨before, hb⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have e : i4.val = place r k.me.val := by
    rw [place, targets_eq, ← Naming.members_low, ← ht, ← h1, ← h2, ← UScalar.val_and, ← hb, ← h3, h4]; scalar_tac
  have lt : place r k.me.val < r.salts.val.length := by
    rw [f.2.2.2.2.2.2.2]
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨_, f.2.2.2.2.2.1, lt_irrefl _⟩)
  step as ⟨a, ha⟩
  rw [array_eq, List.getElem?_eq_getElem lt]
  simp only [e] at ha
  by_cases c : a = s.bytes <;> simp [c, ← ha]


end Refine.SeedEngine.Proof
