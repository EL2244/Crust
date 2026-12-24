import Refine.SeedEngine.Statement.Family
import Refine.SeedEngine.Proof.Keys.Covers
import Refine.SeedEngine.Proof.Keys.Terms
import Refine.SeedEngine.Proof.Name
/-! # The calls on a family -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Kin

theorem span_spec (W : Words64) (n d : Usize) (h : d.val < n.val) (hn : n.val ≤ 32) : family.wide n d ⦃ r => r.val = span n.val d.val ⦄ := by
  have := usize_max W
  unfold family.wide span
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  split
  · step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    scalar_tac
  · step as ⟨y, hy⟩
    scalar_tac

theorem members_eq_empty {U : ℕ} (h : U < 2 ^ 32) : (members U).card = 0 ↔ U = 0 := by
  rw [Finset.card_eq_zero]
  exact ⟨fun e => members_inj h (by norm_num) (e.trans (by ext; simp)), fun e => by subst e; ext; simp⟩

theorem family_fits_spec (W : Words64) (F : family.Family) (t : keys.Terms) : family.Family.fits F t ⦃ r => (r = true ↔ Serves t (some F)) ⦄ := by
  have := usize_max W
  unfold family.Family.fits Serves
  dsimp only
  step with valid_spec W t as ⟨b, hb⟩
  split
  swap
  · exact (spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd (hb.2 c.1) ‹_›⟩
  have V := hb.1 ‹_›
  have ⟨h1, h2, h3, _⟩ := V
  split
  · exact (spec_ok _).2 ⟨fun c => by simp at c, fun c => by have := c.2.1; simp_all⟩
  have e : t.n = F.n := UScalar.eq_of_val_eq (by simpa using ‹¬ (t.n != F.n) = true›)
  step with count_members_spec F.signers as ⟨c, hc⟩
  simp only [lift, bind_tc_ok]
  have ec : (UScalar.cast .Usize c).val = (members F.signers.val).card := by rw [U32.cast_Usize_val_eq, hc]
  have z := members_eq_empty F.signers.hBounds
  split
  · have : F.signers.val = 0 := z.1 (by scalar_tac)
    simp [V, e, this]
  · have : ¬ F.signers.val = 0 := fun c => by have := z.2 c; scalar_tac
    rw [if_neg this]
    step as ⟨x, hx⟩
    split
    · step with span_spec W F.n t.f (by rw [← e]; omega) (by rw [← e]; omega) as ⟨y, hy⟩
      rw [decide_eq_true_iff, e, ← hy]
      exact ⟨fun c => ⟨V, rfl, by scalar_tac, by rw [c]⟩, fun c => UScalar.eq_of_val_eq c.2.2.2⟩
    · exact (spec_ok _).2 ⟨fun c => by simp at c, fun c => by have := c.2.2.1; scalar_tac⟩

theorem family_covers_spec (W : Words64) (F : family.Family) (t : keys.Terms) (K : Ok F) (h : Serves t (some F)) :
    family.Family.covers F t ⦃ r => nats r.val = crewsOn t (some F) ⦄ := by
  unfold family.Family.covers crewsOn
  dsimp only
  obtain ⟨⟨h1, h2, h3, -, h5, h6, h7⟩, e, s⟩ := h
  split
  · have z : F.signers.val = 0 := by scalar_tac
    rw [if_pos z] at s ⊢
    have := K.sizes
    refine covers_beside_spec W t F.f ⟨?_, h3⟩
    rw [s] at this
    dsimp only
    omega
  · rw [if_neg (by scalar_tac)]
    simp [nats]

theorem held_spec (F : family.Family) (me : Usize) (hm : me.val < 32)
    (hs : F.signed.val.length = if F.signers.val = 0 then 0 else F.sets.val.length) : family.Family.held F me ⦃ s g =>
    nats s.val = (nats F.sets.val).filter (fun V => !V.testBit me.val) ∧
    nats g.val = (((nats F.sets.val).zip (nats F.signed.val)).filter fun x => !x.1.testBit me.val).map (·.2) ⦄ := by
  unfold family.Family.held family.Family.held_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    nats r.1.val = ((nats F.sets.val).take k).filter (fun V => !V.testBit me.val) ∧
    nats r.2.val = ((((nats F.sets.val).zip (nats F.signed.val)).take k).filter fun x => !x.1.testBit me.val).map (·.2)) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨a, b⟩ lt e ⟨ha, hb⟩
    have lt : i.val < F.sets.val.length := by simpa using lt
    dsimp only at ha hb
    have la : a.val.length ≤ i.val := by
      rw [← nats_length, ha]; exact (List.length_filter_le ..).trans (List.length_take_le ..)
    have lb : b.val.length ≤ i.val := by
      rw [← nats_length, hb, List.length_map]; exact (List.length_filter_le ..).trans (List.length_take_le ..)
    have := F.sets.property
    simp only [family.Family.held_loop.body, e, bind_tc_ok, lift]
    step as ⟨p, hp⟩
    step as ⟨y, hy⟩
    have bit := Covers.bit_of p me.val y hy
    have n1 : (nats F.sets.val).take (i.val + 1) = (nats F.sets.val).take i.val ++ [p.val] := by
      rw [List.take_succ_eq_append_getElem (by simpa using lt)]; simp [nats, hp]
    split
    · have off : p.val.testBit me.val = false := by
        have : (y &&& 1#u32).val = 0 := congrArg UScalar.val ‹_›
        rw [this] at bit
        cases c : p.val.testBit me.val <;> simp_all
      step as ⟨q, hq⟩
      step as ⟨w, hw⟩
      have e1 : nats w.val = ((nats F.sets.val).take (i.val + 1)).filter (fun V => !V.testBit me.val) := by
        rw [hw, n1, List.filter_append, ← ha, nats_append, hq, ← hp]; simp [nats, off]
      split
      · have z : ¬ F.signers.val = 0 := by scalar_tac
        rw [if_neg z] at hs
        step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        refine ⟨_, rfl, e1, ?_⟩
        rw [hv, List.take_succ_eq_append_getElem (by simp; omega), List.filter_append, List.map_append, ← hb, nats_append]
        simp [nats, ← hp, off, hu]
      · have z : F.signers.val = 0 := by scalar_tac
        rw [if_pos z, List.length_eq_zero_iff] at hs
        refine (spec_ok _).2 ⟨_, rfl, e1, ?_⟩
        rw [hb, hs]; simp [nats]
    · have on : p.val.testBit me.val = true := by
        cases c : p.val.testBit me.val
        · rw [c] at bit; exact absurd (UScalar.eq_of_val_eq bit) ‹_›
        · rfl
      refine (spec_ok _).2 ⟨_, rfl, by rw [n1, List.filter_append, ← ha]; simp [on], ?_⟩
      by_cases c : i.val < F.signed.val.length
      · rw [List.take_succ_eq_append_getElem (by simp; omega), List.filter_append, List.map_append, ← hb]
        simp [nats, ← hp, on]
      · rw [hb, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
  · rintro it it' ⟨a, b⟩ e ⟨ha, hb⟩
    simp only [family.Family.held_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ha, by rwa [List.take_of_length_le (by simp)] at hb⟩

theorem onFamily_holds : OnFamily := fun W => ⟨span_spec W, fun F K => ⟨by simp [family.Family.impl.sets], rfl, rfl, rfl, rfl,
  fun t => ⟨family_fits_spec W F t, family_covers_spec W F t K⟩⟩⟩

end Refine.SeedEngine.Proof
