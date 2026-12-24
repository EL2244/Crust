import Refine.GyreHelpedBatch.Proof.LinkSteps
/-! # Step 3 of the links -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable [Wide] [X : Streams] {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256} (hX : Outside X O K raw)
theorem second_bytes_spec (n : Usize) (h : 1 ≤ n.val) (h' : n.val ≤ 2048) : links.second_bytes n ⦃ r => r.val = (n.val - 1) * 1600 ⦄ := by
  have := Wide.max
  have := c_ct
  unfold links.second_bytes
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, ha, hb, c_ct]
include hX

theorem link_third {x y} (h : IsLinking x y) (b : Slice U8) : x.third b ⦃ r _ => Gives (IsLinks y.n) r (y.third O K (bytes b.val)) ⦄ := by
  have := Wide.max
  have := c_ct
  obtain ⟨r1, r2, r3⟩ := h.range
  have kl := cells_len h.keys.1
  have fl := cells_len h.freshKey.1
  have ll := cells_len h.lasting
  have sl := cells_len h.freshSent
  have len : x.keys.len.val = y.n := by simpa using kl
  unfold links.Linking.third Linking.third
  step with second_bytes_spec x.keys.len (by omega) (by omega) as ⟨n, hn⟩
  rw [len] at hn
  split
  · exact (spec_ok _).2 (by rw [if_pos (by rw [bytes_length]; scalar_tac)]; rfl)
  have bl : b.val.length = (y.n - 1) * 1600 := by scalar_tac
  rw [if_neg (by rw [bytes_length]; omega)]
  have l0 : links.Linking.third_loop0 ⟨0#usize, x.keys.len⟩ x.me x.name x.fresh_keys x.lasting b true ⦃ o => o = true ↔ ∀ p ∈ y.peers,
      y.part (bytes b.val) 1600 1568 32 p =
        y.mac O (y.lasting p) p y.me (y.freshKey p) (y.freshKey y.me) (y.part (bytes b.val) 1600 0 1568 p) ⦄ := by
    unfold links.Linking.third_loop0
    refine spec_mono (all_loop _ (fun p => p ≠ y.me → y.part (bytes b.val) 1600 1568 32 p =
      y.mac O (y.lasting p) p y.me (y.freshKey p) (y.freshKey y.me) (y.part (bytes b.val) 1600 0 1568 p)) _ _ true (by simp) ?_ ?_)
      fun o g => g.trans ⟨fun g p hp => g.2 p (by simp) (len ▸ (mem_before.1 hp).1) (mem_before.1 hp).2,
        fun g => ⟨rfl, fun p _ hp ne => g p (mem_before.2 ⟨len ▸ hp, ne⟩)⟩⟩
    · intro i it it' o _ hi e
      have hi : i.val < y.n := by omega
      simp only [links.Linking.third_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, full_vec, Std.lift]
      change (if (i != x.me) = true then _ else _) ⦃ _ ⦄
      by_cases ne : i.val = y.me
      · rw [if_neg (show ¬ (i != x.me) = true by scalar_tac)]
        exact (spec_ok _).2 ⟨_, rfl, (and_iff_left fun g => absurd ne g).symm⟩
      rw [if_pos (show (i != x.me) = true by scalar_tac)]
      step with link_place_spec y x.me i r3 r1 hi ne as ⟨k, k1, k2⟩
      step as ⟨w, hw⟩
      have w' : w.val = 1600 := by omega
      step as ⟨a, ha⟩
      rw [w'] at ha
      step as ⟨a1, ha1⟩
      step with part_spec y b a a1 (w := 1600) (a := 0) (len := 1568) (p := i.val) (by omega) (by omega) (by omega) as ⟨c, c1, c2⟩
      step with vec_get x.fresh_keys i (by omega) as ⟨e1, he1⟩
      step with vec_get x.fresh_keys x.me (by omega) as ⟨e2, he2⟩
      step with vec_get x.lasting i (by omega) as ⟨l, hl⟩
      have f1 : bytes e1.slice.val = y.freshKey i.val := he1 ▸ cells_get h.freshKey.1 hi
      have f2 : bytes e2.slice.val = y.freshKey y.me := he2 ▸ r3 ▸ cells_get h.freshKey.1 (r3 ▸ r1)
      have f3 : bytes l.val = y.lasting i.val := hl ▸ cells_get h.lasting hi
      step with link_mac_spec hX.toPlays y l x.name i x.me e1.slice e2.slice c h.run (by omega) (by omega)
        (by rw [← bytes_length, f1]; exact h.freshKey.2 _ hi) (by rw [← bytes_length, f2]; exact h.freshKey.2 _ r1) (by omega) as ⟨m, hm⟩
      rw [f1, f2, f3, c1, r3] at hm
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      step as ⟨a4, ha4⟩
      step with part_spec y b a2 a4 (w := 1600) (a := 1568) (len := 32) (p := i.val) (by omega) (by omega) (by omega) as ⟨t, t1, _⟩
      step with same_spec m.to_slice t as ⟨d, hd⟩
      rw [to_slice_val, ← bytes_inj, hm, t1] at hd
      split
      · rename_i g
        exact (spec_ok _).2 ⟨_, rfl, (and_iff_left fun _ => (hd.1 g).symm).symm⟩
      · rename_i g
        exact (spec_ok _).2 ⟨_, rfl, ⟨fun g => absurd g (by simp), fun g' => absurd (hd.2 (g'.2 ne).symm) g⟩⟩
    · intro it it' o e
      simp [links.Linking.third_loop0.body, e]
  step with l0 as ⟨o, ho⟩
  split
  swap
  · rename_i g
    exact (spec_ok _).2 (by rw [if_pos fun g' => g (ho.2 g')]; rfl)
  rename_i g
  rw [if_neg (not_not.2 (ho.1 g)), clone_vec _ array_clone]
  simp only [bind_tc_ok]
  step with zeros x.keys.len as ⟨z, hz⟩
  rw [len] at hz
  let d (p : ℕ) := K.dec y.fresh (y.part (bytes b.val) 1600 0 1568 p)
  let k (p : ℕ) := y.ordered O "run" p (y.freshSent p) ((d p).getD [])
  have l1 : links.Linking.third_loop1 ⟨0#usize, x.keys.len⟩ x.me x.name x.fresh x.fresh_sent b z true ⦃ v o =>
      (o = true ↔ ∀ p ∈ y.peers, (d p).isSome) ∧
        (o = true → Strings v.val ((List.range y.n).map (upTo y.me y.n (fun _ => List.replicate 32 0) k))) ⦄ := by
    unfold links.Linking.third_loop1
    refine index_loop _ (fun n (s : alloc.vec.Vec _ × Bool) => (s.2 = true ↔ ∀ p ∈ before y.me n, (d p).isSome) ∧
      (s.2 = true → Strings s.1.val ((List.range y.n).map (upTo y.me n (fun _ => List.replicate 32 0) k)))) _ _ _ _ (by simp)
      ⟨by simp [before], fun _ => cells_congr hz fun j _ => if_neg (by simp)⟩ ?_ ?_
    · rintro i it it' ⟨v, o⟩ hi e ⟨h1, h2⟩
      dsimp only at h1 h2
      simp only [links.Linking.third_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
        Std.lift, wipe_bytes]
      change (if (i != x.me) = true then _ else _) ⦃ _ ⦄
      by_cases ne : i.val = y.me
      · rw [if_neg (show ¬ (i != x.me) = true by scalar_tac)]
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [before_succ, if_pos ne, ne, upTo_me]
        exact ⟨ne ▸ h1, ne ▸ h2⟩
      rw [if_pos (show (i != x.me) = true by scalar_tac)]
      have more (g : ¬ ∀ p ∈ before y.me (i.val + 1), (d p).isSome) : (false = true ↔ ∀ p ∈ before y.me (i.val + 1), (d p).isSome) :=
        ⟨fun g => absurd g (by simp), fun g' => absurd g' g⟩
      by_cases g : o = true
      swap
      · rw [if_neg g]
        exact (spec_ok _).2 ⟨_, rfl, more fun g' => g (h1.2 fun p hp => g' p (mem_before.2 ⟨by have := (mem_before.1 hp).1; omega,
          (mem_before.1 hp).2⟩)), fun g => absurd g (by simp)⟩
      rw [if_pos g]
      have g3 := h2 g
      have hi : i.val < y.n := by omega
      step with link_place_spec y x.me i r3 r1 hi ne as ⟨j, k1, k2⟩
      step as ⟨w, hw⟩
      have w' : w.val = 1600 := by omega
      step as ⟨a, ha⟩
      rw [w'] at ha
      step as ⟨a1, ha1⟩
      step with part_spec y b a a1 (w := 1600) (a := 0) (len := 1568) (p := i.val) (by omega) (by omega) (by omega) as ⟨c, c1, c2⟩
      unfold ext.decapsulate
      step with hX.dec x.fresh c as ⟨r, hr⟩
      rw [h.seeds.2.1, c1] at hr
      have hr : _ = d i.val := hr
      rcases r with _ | s
      · exact (spec_ok _).2 ⟨_, rfl, more fun g' => map_none hr (g' _ (mem_before.2 ⟨by omega, ne⟩)), fun g => absurd g (by simp)⟩
      have vl := cells_len g3
      dsimp only
      step with vec_get x.fresh_sent i (by omega) as ⟨f, hf⟩
      refine WP.spec_bind (ordered_spec hX.toPlays y _ "run" x.name x.me i f s (named "run" rfl (by simp)).1 (named "run" rfl (by simp)).2 h.run r3
        (by omega) (by omega)) fun m hm => ?_
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, ?_, fun _ => ?_⟩
      · rw [before_succ, if_neg ne]
        simp only [true_iff, List.mem_append, List.mem_singleton]
        rintro p (hp | rfl)
        · exact h1.1 g p hp
        · rw [← hr]; rfl
      · rw [hb, alloc.vec.Vec.set_val_eq]
        refine upTo_set g3 ne ?_
        rw [hm, hf, cells_get h.freshSent hi]
        simp only [k, ← hr]
        rfl
    · rintro it it' ⟨v, o⟩ e ⟨h1, h2⟩
      simp only [links.Linking.third_loop1.body, e, bind_tc_ok]
      rw [len] at h1 h2
      exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  step with l1 as ⟨v, o, h1, h2⟩
  split
  swap
  · rename_i g
    exact (spec_ok _).2 (by rw [if_neg fun g' => g (h1.2 g')]; rfl)
  rename_i g
  have g3 := h2 g
  have vl := cells_len g3
  rw [if_pos (h1.1 g)]
  simp only [Std.lift, bind_tc_ok, full_array, wipe_bytes, alloc.vec.Vec.index_mut_slice_index]
  refine WP.spec_bind (short_parts hX.toPlays _ (P := [y.run, y.own]) (named "run-self" rfl (by simp)).1 (named "run-self" rfl (by simp)).2
    (by simp only [parts, List.map_cons, List.map_nil, to_slice_val, h.run, h.seeds.1]) (by simp [← h.run, ← h.seeds.1])) fun m hm => ?_
  step as ⟨_, back, _, hb⟩
  refine ⟨h.lasting, ?_⟩
  show Strings (back m).val _
  rw [hb, alloc.vec.Vec.set_val_eq, r3, ← upTo_all]
  exact cells_set g3 _ _ (hm.trans (if_neg (by simp)).symm) fun j hj ne =>
    (if_pos (And.intro hj ne)).trans (if_pos (And.intro hj ne)).symm
end Refine.GyreHelpedBatch
