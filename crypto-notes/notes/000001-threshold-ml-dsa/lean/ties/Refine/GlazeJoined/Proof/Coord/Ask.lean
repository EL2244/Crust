import Refine.GlazeJoined.Proof.Coord.Start
/-! # The loops of the requests -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze (Vec unpack pack nats_get range_get list_set_get)
namespace Coord

theorem picks_get (p : List (Option steer.Pick)) {k : ℕ} (h : k < p.length) : (p.map (Option.map pickOf))[k]! = p[k].map pickOf := Base.map_at _ _ _ h
theorem window_spec [glaze_joined.Ext] {g : keys.Group} {A Φ} (h : Made g A Φ) (p : Slice (Option steer.Pick)) (s : Slice (Vec Fp)) (hl : s.val.length ≤ p.val.length) (hw : ∀ y ∈ s.val, Words y.val) :
    coordinator.in_window g p s ⦃ r => nats r.val = (List.range s.val.length).filter fun k =>
      (p.val.map (Option.map pickOf))[k]!.isSome ∧ InWindow (setting g A Φ) (s.val.map fun y : Vec Fp => y.val.map fp)[k]! ⦄ := by
  have := s.property
  unfold coordinator.in_window coordinator.in_window_loop
  refine index_loop _ (fun j (v : Vec Usize) => v.val.length ≤ j ∧ nats v.val = (List.range j).filter fun k =>
    (p.val.map (Option.map pickOf))[k]!.isSome ∧ InWindow (setting g A Φ) (s.val.map fun y : Vec Fp => y.val.map fp)[k]!) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro k it it' v hk e ⟨h0, h1⟩
    have hk : k.val < s.val.length := by simpa using hk
    simp only [coordinator.in_window_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    rw [List.range_succ, List.filter_append, ← h1, List.filter_singleton, picks_get _ (by omega), Base.map_at _ _ _ hk, ← eo]
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, by omega, by simp⟩
    | some y =>
      simp only [core.option.Option.is_some, Option.isSome_some, if_true]
      step as ⟨u, eu⟩
      step with in_window_spec h u.deref (by rw [deref_val, eu]; exact hw _ (List.getElem_mem hk)) as ⟨b, hb⟩
      rw [deref_val, eu] at hb
      split
      · rename_i c
        step as ⟨w, ew⟩
        exact ⟨_, rfl, by rw [ew]; simp; omega, by rw [ew]; simp [hb.1 c, nats]⟩
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [mt hb.2 c]⟩
  · intro it it' v e hv
    simp only [coordinator.in_window_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv.2⟩
theorem first_least_spec (p : Slice (Option steer.Pick)) (x : Slice Usize) (hx : ∀ k ∈ x.val, ∃ h : k.val < p.val.length, p.val[k.val].isSome) :
    coordinator.first_least p x ⦃ r => r.map (·.val) = (nats x.val).argmin fun k => (p.val.map (Option.map pickOf))[k]!.elim 0 (·.score) ⦄ := by
  generalize hf : (fun k => (p.val.map (Option.map pickOf))[k]!.elim 0 (·.score) : ℕ → ℕ) = f
  unfold coordinator.first_least coordinator.first_least_loop
  refine index_loop _ (fun j (s : Option Usize × U64) => s.1.map (·.val) = (nats (x.val.take j)).argmin f ∧ ∀ k ∈ s.1, s.2.val = f k.val) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨best, least⟩ hi e ⟨h1, h2⟩
    have hi : i.val < x.val.length := by simpa using hi
    dsimp only at h1 h2
    simp only [coordinator.first_least_loop.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    obtain ⟨b, s⟩ := hx k (ek ▸ List.getElem_mem hi)
    step as ⟨o, eo⟩
    rw [← eo] at s
    have nx : nats (x.val.take (i.val + 1)) = nats (x.val.take i.val) ++ [k.val] := by rw [List.take_succ_eq_append_getElem hi, nats_append, ← ek]; rfl
    rw [nx, List.argmin_concat, ← h1]
    cases o with
    | none => cases s
    | some y =>
      have ef : f k.val = y.score.val := by rw [← hf]; dsimp only; rw [picks_get _ b, ← eo]; rfl
      cases best with
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        step as ⟨k', ek'⟩
        exact ⟨_, rfl, by simp [ek', ek], by rintro _ ⟨⟩; rw [ek', ← ek, ef]⟩
      | some c =>
        have := h2 c rfl
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, Option.map_some]
        split
        · step as ⟨k', ek'⟩
          exact ⟨_, rfl, by rw [if_pos (by scalar_tac), ek', ← ek]; rfl, by rintro _ ⟨⟩; rw [ek', ← ek, ef]⟩
        · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac)]; rfl, h2⟩
  · rintro it it' ⟨best, least⟩ e hv
    simp only [coordinator.first_least_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv.1⟩
theorem add_path_spec (w64 : Words64) (out : Vec U8) (ho : out.val.length < 2 ^ 32) (t : Slice (Vec Digest)) (k : Usize) (d : ℕ) (hd : d ≤ 16)
    (ht : t.val.length = d + 1 ∧ ∀ j ≤ d, (t.val.map (strs ·.val))[j]!.length = 2 ^ (d - j)) (hk : k.val < 2 ^ d) :
    coordinator.add_path out t k ⦃ r => text r = text out ++ (Glaze.path (t.val.map (strs ·.val)) k.val).flatten ∧ r.val.length ≤ out.val.length + 1024 ⦄ := by
  have big := w64.max; have nb : System.Platform.numBits = 64 := w64
  unfold coordinator.add_path
  step as ⟨n, hn⟩
  have hn : n.val = d := by scalar_tac
  unfold coordinator.add_path_loop
  refine index_loop _ (fun j (v : Vec U8) => text v = text out ++ ((List.range j).map fun j => ((t.val.map (strs ·.val))[j]!)[(k.val / 2 ^ j) ^^^ 1]!).flatten ∧
    v.val.length = out.val.length + 64 * j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' v hj e ⟨h1, h2⟩
    simp only [coordinator.add_path_loop.body, e, bind_tc_ok]
    step as ⟨u, eu⟩; step as ⟨i, ei⟩; step as ⟨i1, e1⟩
    have at' : (t.val.map (strs ·.val))[j.val]! = strs u.val := by rw [Base.map_at _ _ _ (by omega), eu]
    have lu : u.val.length = 2 ^ (d - j.val) := by rw [← ht.2 _ (by omega), at']; simp [strs]
    have e1' : i1.val = (k.val / 2 ^ j.val) ^^^ 1 := by rw [e1, UScalar.val_xor, ei, Nat.shiftRight_eq_div_pow]; rfl
    have : i1.val < u.val.length := by
      rw [e1', lu]
      exact Nat.xor_lt_two_pow (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact hk) (Nat.one_lt_two_pow (by omega))
    step as ⟨a, ea⟩; step as ⟨s, es⟩; step as ⟨w, ew⟩
    refine ⟨_, rfl, ?_, by rw [ew, es]; simp; omega⟩
    rw [text, ew, bytes_append, ← text, h1, List.range_succ, List.map_append, List.flatten_append, List.append_assoc, List.map_singleton, at', ← e1',
      Glaze.strs_index _ _ this, ← ea, es]; simp
  · intro it it' v e ⟨h1, h2⟩
    simp only [coordinator.add_path_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, Glaze.path, List.length_map, ht.1, hn]; rfl, by omega⟩
theorem framed_spec (x : Replies) : coordinator.framed x ⦃ b => b = true ↔ ∀ y ∈ owned x.val, 22 ≤ y.length ∧ y.length - 22 < 2 ^ 16 ⦄ := by
  have l : wire.LINK.val = 22 := by simp [wire.LINK]
  unfold coordinator.framed coordinator.framed_loop
  refine spec_mono (all_loop _ (fun j => 22 ≤ x.val[j]!.val.length ∧ x.val[j]!.val.length - 22 < 2 ^ 16) _ _ _ (by simp) ?_ ?_) fun b hb => by
    rw [hb, owned_all (p := fun n => 22 ≤ n ∧ n - 22 < 2 ^ 16)]; simp
  · intro i it it' o _ hi e
    simp only [coordinator.framed_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    rw [getElem!_pos _ _ (by simpa using hi), ← hv]
    refine spec_bind (Pₘ := fun b => b = true ↔ 22 ≤ v.val.length ∧ v.val.length - 22 < 2 ^ 16) ?_ fun b hb => (spec_ok _).2 ⟨_, rfl, by simp [hb]⟩
    split
    · step as ⟨v1, hv1⟩
      obtain rfl : v1 = v := hv1.trans hv.symm
      step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
      have : i3.val = 65535 := by rw [e3]; simp [core.num.U16.MAX, U16.rMax]
      simp only [decide_eq_true_eq]; scalar_tac
    · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
  · intro it it' o e; simp [coordinator.framed_loop.body, e]
theorem requests_spec (w64 : Words64) (f : Vec U8) (hf : f.val.length = 12) (x : Replies) (T : Usize) (hT : 1 ≤ T.val ∧ T.val ≤ x.val.length ∧ x.val.length ≤ 25)
    (hx : ∀ y ∈ owned x.val, 22 ≤ y.length ∧ y.length - 22 < 2 ^ 16) : coordinator.requests f x T ⦃ r => owned r.val = (List.range x.val.length).map fun place =>
      text f ++ (owned x.val).flatMap (·.take 22) ++ (verified place x.val.length T.val).flatMap fun l =>
        two ((owned x.val)[l]!.length - 22) ++ (owned x.val)[l]!.drop 22 ⦄ := by
  have big := w64.max; have l : wire.LINK.val = 22 := by simp [wire.LINK]
  have len (j : ℕ) (hj : j < x.val.length) : 22 ≤ x.val[j].val.length ∧ x.val[j].val.length - 22 < 2 ^ 16 :=
    getElem!_pos x.val j hj ▸ (owned_all (p := fun n => 22 ≤ n ∧ n - 22 < 2 ^ 16)).1 hx j (Nat.zero_le _) hj
  unfold coordinator.requests
  refine spec_bind (Pₘ := fun v => text v = text f ++ (owned x.val).flatMap (·.take 22) ∧ v.val.length ≤ 12 + 22 * 25) ?_ fun f1 ⟨h1, h2⟩ => ?_
  · unfold coordinator.requests_loop0
    refine index_loop _ (fun j (v : Vec U8) => text v = text f ++ ((owned x.val).take j).flatMap (·.take 22) ∧ v.val.length = 12 + 22 * j) _ _ _ _ (by simp)
      (by simp [hf]) ?_ ?_
    · intro j it it' v hj e ⟨k1, k2⟩
      have hj : j.val < x.val.length := by simpa using hj
      have := len _ hj
      simp only [coordinator.requests_loop0.body, e, bind_tc_ok]
      step as ⟨y, ey⟩; rw [← ey] at this
      step as ⟨s, s1, s2⟩; step as ⟨w, ew⟩
      refine ⟨_, rfl, ?_, by rw [ew]; simp; scalar_tac⟩
      rw [text, ew, bytes_append, ← text, k1, owned_take _ hj, List.flatMap_append, ← ey, s1, l]; simp [List.slice, text, bytes_take]
    · intro it it' v e ⟨k1, k2⟩
      simp only [coordinator.requests_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [owned])] at k1, by scalar_tac⟩
  rw [← h1]
  unfold coordinator.requests_loop1
  refine index_loop _ (fun j (v : Vec (Vec U8)) => owned v.val = (List.range j).map fun place => text f1 ++ (verified place x.val.length T.val).flatMap fun l =>
    two ((owned x.val)[l]!.length - 22) ++ (owned x.val)[l]!.drop 22) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · intro p it it' v hp e k1
    have hp : p.val < x.val.length := by simpa using hp
    have lv : v.val.length = p.val := by simpa [owned] using congrArg List.length k1
    simp only [coordinator.requests_loop1.body, e, vec_clone, bind_tc_ok]
    step with verified_spec p x.len T (by scalar_tac) as ⟨pl, hpl⟩
    rw [show x.len.val = x.val.length by simp] at hpl
    have lp : pl.val.length ≤ 25 := by have := congrArg List.length hpl; simp [verified] at this; omega
    refine spec_bind (Pₘ := fun w => text w = text f1 ++ (nats pl.val).flatMap fun l => two ((owned x.val)[l]!.length - 22) ++ (owned x.val)[l]!.drop 22) ?_ fun w hw => ?_
    · unfold coordinator.requests_loop1_loop0
      refine index_loop _ (fun j (w : Vec U8) => (text w = text f1 ++ (nats (pl.val.take j)).flatMap fun l =>
        two ((owned x.val)[l]!.length - 22) ++ (owned x.val)[l]!.drop 22) ∧ w.val.length ≤ 562 + 70000 * j) _ _ _ _ (by simp) (by simp [nats]; omega) ?_ ?_
      · intro j it it' w hj e ⟨m1, m2⟩
        have hj : j.val < pl.val.length := by simpa using hj
        simp only [coordinator.requests_loop1_loop0.body, e, bind_tc_ok, lift]
        step as ⟨i, ei⟩
        have hi : i.val < x.val.length := verified_lt (by omega) (by rw [← hpl]; exact List.mem_map.2 ⟨i, ei ▸ List.getElem_mem hj, rfl⟩)
        have := len _ hi
        step as ⟨y, ey⟩; rw [← ey] at this
        step as ⟨s, s1, s2⟩
        have ls : s.val.length = y.val.length - 22 := by rw [s1, l]; simp
        step as ⟨w1, e1⟩
        have : w1.val.length + s.val.length ≤ Usize.max := by rw [e1]; simp; omega
        step as ⟨w2, e2⟩
        refine ⟨_, rfl, ?_, by rw [e2, e1]; simp; omega⟩
        rw [text, e2, e1, bytes_append, bytes_append, ← text, m1, List.take_succ_eq_append_getElem hj, nats_append, List.flatMap_append, ← ei, to_slice_val,
          Glaze.two_bytes, show s.len.val = y.val.length - 22 from ls, s1, l, bytes_drop]
        simp [nats, owned, hi, ey]
      · intro it it' w e ⟨m1, _⟩
        simp only [coordinator.requests_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa using m1⟩
    · step as ⟨u, eu⟩
      exact ⟨_, rfl, by rw [List.range_succ, List.map_append, ← k1, List.map_singleton, ← hpl, ← hw, eu]; simp [owned, text]⟩
  · intro it it' v e k1
    simp only [coordinator.requests_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using k1⟩

end Coord
end Refine.GlazeJoined
