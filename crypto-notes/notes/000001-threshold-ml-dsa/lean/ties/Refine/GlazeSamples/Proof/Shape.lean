import Refine.GlazeSamples.Proof.Shape.Counts
import Refine.GlazeSamples.Proof.Wide
import Refine.GlazeLasting.Proof.Setup.Request
import Refine.GlazeLasting.Proof.Setup.Layout
/-! # Layout and fields of a set-up -/
noncomputable section
namespace Refine.GlazeSamples.Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical
open GlazeLasting.Setup (Ask big32 groups_le pairs_fine pairs_length single_new single_pairs parties_fine size_spec)
variable {s : setup.shape.Shape} {a : Ask}

section
open MoulinUnaided.Prog MoulinUnaided.Prog.Pl
theorem layout_spec [Ext] (hs : ShapeIs s a) : s.layout ⦃ L => LayoutIs L a.ciphertexts a.pairs a.shown ∧ L.tosses.val = 3 ∧ L.attempts.val = 8 ⦄ := by
  have sv := Pl.slots_val; have qv := squared_val; have := usize_big; obtain ⟨g1, g2⟩ := groups_le hs.2.2.2; have n4 := hs.2.2.2.2.2.1; have hn := hs.2.2.1
  unfold setup.shape.Shape.layout
  step with first_group_spec hs as ⟨first, hf⟩
  simp only [lift, bind_tc_ok]
  step with single_new (m := Array.to_slice (Array.make 1#usize [1#usize])) rfl as ⟨S, hS⟩
  step with single_pairs hS as ⟨p1, h1⟩
  step as ⟨i, hi⟩
  have m1 : s.parties.val * i.val = a.N * (a.N - 1) := by rw [hi, hn]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have per : setup.shape.PER_PAIR ⦃ r => r.val = 54 ⦄ := by
    have : params.BASE.val = 216 := by simp [params.BASE]
    unfold setup.shape.PER_PAIR; step*
  step with per as ⟨i3, hi3⟩
  have m2 : i2.val * i3.val = a.N * (a.N - 1) / 2 * 54 := by rw [hi2, hi1, m1, hi3]
  step as ⟨i4, hi4⟩
  step as ⟨g, hg⟩
  replace hg : g.val = a.groups := by rw [hg, sv, hi4, m2]; rfl
  unfold setup.shape.Shape.layout_loop0
  refine spec_bind (range_loop _ 14 (fun c (p : alloc.vec.Vec _) => 4 ≤ c ∧ twos p.val = [(0, 3), (1, 3), (2, 3)] ++ (List.range' 4 (c - 4)).map fun c => (c, c))
    (fun p => twos p.val = [(0, 3), (1, 3), (2, 3)] ++ (List.range' 4 10).map fun c => (c, c)) _ _ hf (by simp [qv]) ⟨by simp [qv], by simp [qv, h1]⟩ ?_ ?_) fun p2 h2 => ?_
  · rintro c it it' p hc e ⟨lo, hp⟩
    have len : p.val.length = 3 + (c.val - 4) := by have := congrArg List.length hp; simp [twos] at this; omega
    simp only [setup.shape.Shape.layout_loop0.body, e, bind_tc_ok]
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hp', twos_push _ (a := c) (b := c) rfl, hp, show c.val + 1 - 4 = c.val - 4 + 1 by omega, List.range'_concat, List.map_append, List.append_assoc,
      show 4 + 1 * (c.val - 4) = c.val by omega]; rfl
  · rintro it p e ⟨_, hp⟩
    simp only [setup.shape.Shape.layout_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp⟩
  step as ⟨i5, hi5⟩
  unfold setup.shape.Shape.layout_loop1
  refine spec_bind (range_loop _ (20 * a.groups) (fun c (p : alloc.vec.Vec _) => twos p.val = twos p2.val ++
    (List.range c).map fun x => (14 + 9 * (x / 20) + x % 20 / 5, 14 + 9 * (x / 20) + 4 + x % 5)) (fun p => twos p.val = a.pairs) _ _ (by rw [← hg]; exact hi5) (by simp)
    (by simp) ?_ ?_) fun p3 h3 => ?_
  · rintro x it it' p hx e hp
    have len : p.val.length = 13 + x.val := by have := congrArg List.length hp; rw [h2] at this; simp [twos] at this; omega
    have wv : setup.shape.WIDE.val = 5 := by simp [setup.shape.WIDE]
    simp only [setup.shape.Shape.layout_loop1.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    step as ⟨t, ht⟩
    step as ⟨j2, hj2⟩
    step as ⟨j3, hj3⟩
    rw [wv] at hj3
    step as ⟨j4, hj4⟩
    step as ⟨j5, hj5⟩
    step as ⟨j6, hj6⟩
    rw [wv] at hj6
    step as ⟨j7, hj7⟩
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hp', twos_push _ (a := j4) (b := j7) rfl, hp, List.range_succ, List.map_append, List.append_assoc,
      show j4.val = 14 + 9 * (x.val / 20) + x.val % 20 / 5 by omega, show j7.val = 14 + 9 * (x.val / 20) + 4 + x.val % 5 by omega]; rfl
  · rintro it p e hp
    simp only [setup.shape.Shape.layout_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hp, h2]; rfl⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  rw [hs.1]
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step with triangle_spec hs as ⟨t, ht⟩
  step as ⟨u, hu⟩
  obtain ⟨f1, f2, f3⟩ := pairs_fine g2
  have pl : placesOf a.ciphertexts (Array.to_slice (Array.make 1#usize [(3#usize, ({ start := 0#usize, «end» := i9 } : core.ops.range.Range Usize))])).val = a.shown := by
    simp [placesOf, Ask.shown, show i9.val = 16384 by omega]
  refine spec_mono (layout_new (cts := a.ciphertexts) (pairs := a.pairs) (by unfold Ask.ciphertexts; omega)
    (by rw [pairs_length]; unfold Ask.ciphertexts; omega) (by rw [Rust.deref_val]; exact h3) f1 f2 ?_ (by rw [pl]; exact List.pairwise_lt_range' ..)) fun L ⟨l1, l2, l3⟩ =>
      ⟨pl ▸ l1, by rw [l2]; rfl, by rw [l3]; omega⟩
  intro x hx
  obtain rfl : x = (3#usize, ⟨0#usize, i9⟩) := by simpa using hx
  exact ⟨⟨4, f3⟩, by simp; omega, by simp; omega⟩
end
open _root_.Refine.MoulinUnaided _root_.Refine.MoulinUnaided.Wire
variable [X : Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L}
theorem listed_one {ps} (n : Usize) (h : n.val ≤ 151830) : setup.shape.listed n ⦃ f => One ps f (plain .listed [.bytes n.val] .signers .signers) ⦄ := by
  unfold setup.shape.listed
  refine spec_bind (vector_bytes n) fun v hv => ?_
  simp only [lift, bind_tc_ok]
  exact new_one .Listed nofun nofun (by simp [formsOf, hv]) (by simp) (by simpa using (sane_small (by omega)).1)
theorem fields_spec (w : Wide) (B : Box I L En σ) (sg : σ.signers = a.indices) (hs : ShapeIs s a) (r : Usize) :
    s.fields I r L ⦃ v => FieldsAre v.val a.parties (fields a En r.val) ⦄ := by
  have hp := parties_fine hs.2.2.2
  have hN := hs.2.2.1
  have hm : s.parties.val = σ.signers.length ∧ a.parties.signers.length = s.parties.val := by simp [sg, Ask.parties, Ask.indices, hN]
  have none : FieldsAre [] a.parties [] := ⟨rfl, by simp, nofun, nofun⟩
  have kc := (check_fields w hp (e := .KeyCommit) (a := "key-commit") rfl nofun).1
  have ko := (check_fields w hp (e := .KeyOpen) (a := "key-open") rfl nofun).2
  have big := big32
  unfold setup.shape.Shape.fields setup.shape.TAGGED fields Ask.fields
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i hi => spec_bind (vector_bytes i) fun v hv => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (new_one (ps := a.parties) (entry := [.bytes 96]) .Handed nofun nofun (by simp [formsOf, hv, hi]) (by simp)
    (by simpa using (sane_small (by omega)).1)) fun hashes hh => ?_
  split <;> rename_i e
  · rw [e]; exact nonces_spec w hp .Signers
  · rw [e, ← hN]; exact spec_bind (commitments_one (ps := a.parties) _ (by simp)) fun f hf => around_spec w hp B hm (listed_val _ _) rfl hf none (by simp; rfl)
  · rw [e, ← hN]; exact spec_bind (toss_one (ps := a.parties) _ (by simp)) fun f hf => around_spec w hp B hm (listed_val _ _) rfl hf none (by simp; rfl)
  · rw [e, ← hN]; exact B.fields .Multiply _ _ hm.1 hm.2 hp
  · rw [e, hs.1]; unfold setup.shape.Shape.masks; rw [hs.1]
    have := tie_lanes_val
    step as ⟨i1, h1⟩; step as ⟨k, hk⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
    refine spec_bind (values_one (ps := a.parties) (by omega)) fun f hf => (spec_ok _).2 ?_
    rw [listed_val, show 143360 + 3 * 8203 = i5.val by omega]; exact hf
  · rw [e, hs.1]
    step as ⟨i1, h1⟩
    refine spec_bind (values_one (ps := a.parties) (by omega)) fun f hf => spec_bind (commitments_one (ps := a.parties) _ (by simp)) fun g hg => (spec_ok _).2 ?_
    rw [listed_val, ← h1]; exact hf.join hg (by simp)
  · rw [e]
    refine spec_bind (places_spec hs) fun i1 h1 => spec_bind (Pₘ := fun n : Usize => n.val = 151830) ?_ fun n hn =>
      spec_bind (listed_one (ps := a.parties) n hn.le) fun f hf => (spec_ok _).2 (by rw [listed_val]; rw [hn] at hf; exact hf)
    unfold samples.bytes
    refine spec_bind (Wide.Own.bits_spec modQ.CUT (c := 28) ((spec_ok _).2 (by simp [global_simps])) (by omega)) fun b hb => ?_
    simp only [lift, bind_tc_ok]
    have c : (UScalar.cast .Usize b).val = 148 := by scalar_tac
    have m : i1.val * (UScalar.cast .Usize b).val = 8207 * 148 := by rw [h1, c]
    step as ⟨x, hx⟩; step as ⟨y, hy⟩
    omega
  · rename_i n0 n1 n2 n3 n4 n10
    simp only [imp_false] at *
    rw [if_neg e, if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n10]
    by_cases c10 : r.val < 10
    · rw [if_pos (by scalar_tac), if_pos (by scalar_tac), if_neg (by omega), if_neg (by omega), if_pos c10]
      step as ⟨i1, h1⟩
      rw [← hN, show r.val - 5 = i1.val by scalar_tac]; exact final_check_fields w hp B hm
    rw [if_pos (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac), if_neg c10]
    by_cases c19 : r.val < 19
    · rw [if_pos (by scalar_tac), if_neg (by omega), if_neg (by omega), if_pos c19]; exact (spec_ok _).2 none
    rw [if_neg (by scalar_tac), if_neg c19]
    split <;> rename_i e
    · rw [e]; exact spec_bind (toss_one (ps := a.parties) _ (by simp)) fun f hf => (spec_ok _).2 (by rw [listed_val]; exact hf)
    · rw [e]
      have := tie_lanes_val
      refine spec_bind (Pₘ := fun n : Usize => n.val = 121) ?_ fun n hn => spec_bind (listed_one (ps := a.parties) n (by omega)) fun f hf => ?_
      · unfold setup.shape.OPENED params.TOSSED
        refine spec_bind four_wide fun x hx => spec_bind (size_spec _ (by simp)) fun y hy => ?_
        step; simp_all
      step as ⟨i1, h1⟩
      simp only [moulin_core.pack.Vector.integers, bind_tc_ok]
      refine spec_bind (new_one (ps := a.parties) (entry := [⟨36, 44, 0⟩]) .Summed nofun nofun (by simp [formsOf, formOf, h1, this]) (by simp)
        (by simp [Form.Sane])) fun g hg => (spec_ok _).2 ?_
      rw [listed_val]; rw [hn] at hf; exact (hf.join (hg.join hh (by simp)) (by simp) :)
    · rw [e]; exact spec_bind (toss_one (ps := a.parties) _ (by simp)) fun f hf => (spec_ok _).2 (by rw [listed_val]; exact hf)
    · rw [e]
      refine spec_bind kc fun f hf => spec_bind (size_spec _ (by simp)) fun i1 h1 => spec_bind (listed_one (ps := a.parties) _ (by simp at h1; omega)) fun g hg => (spec_ok _).2 ?_
      rw [listed_val]; rw [h1] at hg; exact (hf.join (hg.join hh (by simp)) (by simp) :)
    · rename_i n19 n20 n21
      simp only [imp_false] at *
      rw [if_neg n20, if_neg e, if_neg n19, if_neg n20, if_neg n21, if_neg e]
      exact spec_bind ko fun f hf => (spec_ok _).2 (by rw [listed_val]; exact hf)

end Refine.GlazeSamples.Shape.Own
open Aeneas.Std.WP Refine.GlazeSamples.Shape.Own in
theorem Refine.GlazeSamples.Shape.claim : Refine.GlazeSamples.Shape.Claim :=
  ⟨⟨fun h => ⟨triangle_spec h, masks_spec h, transfers_spec h, places_spec h, spec_mono (trees_spec h) fun _ x => x.2.2, differences_spec h, keys_spec h, sums_spec h,
      bound_spec h⟩, fun _ => source_spec, fun j h t c hs a b n => grouped_spec hs j h t c a b fun e => n (Aeneas.Std.UScalar.eq_of_val_eq e), fun _ => shape_grows,
    fun _ => handed_for_spec, fun h hs => handed_spec hs h, fun d j hs => near_spec hs d j, fun d hs => dealt_by_spec hs d, fun _ => proves_spec,
    fun r g hs => turn_spec hs r g, fun r x y hs => linked_spec hs r x y, fun r x y b i hs => span_spec hs r x y b i, fun _ => common_spec⟩,
  fun _ _ hs => ⟨spec_mono (layout_spec hs) fun _ h => ⟨h.1.cts_eq, h.1.pairs_eq, h.1.ranges, h.2⟩, fun w _ _ _ _ _ _ _ B sg => fields_spec w B sg hs⟩⟩
