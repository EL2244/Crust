import Refine.GlazeJoined.Proof.Keys.Adds
/-! # pairs_agree -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff)
open glaze.dealer (Member)
open List (Forall₂)
variable {r : rows.Row} {f : rows.Follows}

instance : Inhabited Member := ⟨⟨0#usize, alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#i64, alloc.vec.Vec.new _⟩⟩
abbrev Pair := Std.Array U8 32#usize
/-- The list holds these keys, and the places count them. -/
def Counts (l : List Bytes) (n : ℕ) (x : Vec Pair × Vec Usize) : Prop := strs x.1.val = l ∧ nats x.2.val = List.range l.length ∧ l.length ≤ n
theorem outside_spec (hw : Words64) (M : Slice Member) (set : Slice Usize) (hs : nats set.val = ids M.val) (h25 : M.val.length ≤ 25)
    (hp : ∀ a ∈ M.val, a.pairs.val.length ≤ 25) (all places) (l : List Bytes) (h : Counts l 625 (all, places)) :
    keys.add_outside M set all places ⦃ Counts (l ++ outside M.val) 1250 ⦄ := by
  have big := hw.max
  let one (a : Member) (j : ℕ) : List Bytes := ((List.range j).filter (· ∉ ids M.val)).map ((strs a.pairs.val)[·]!)
  let O (i : ℕ) : List Bytes := (M.val.take i).flatMap fun a => one a a.pairs.length
  unfold keys.add_outside keys.add_outside_loop0
  refine index_loop _ (fun i => Counts (l ++ O i) (625 + 25 * i)) _ _ _ _ (by simp) (by simpa [O] using h) ?_ ?_
  · rintro i it it' ⟨all, places⟩ hi e h
    have hi : i.val < M.val.length := by simpa using hi
    simp only [keys.add_outside_loop0.body, e, bind_tc_ok]
    step with slice_read M i hi as ⟨a, ea⟩
    have la := hp a (by rw [ea, getElem!_pos M.val _ hi]; exact List.getElem_mem _)
    unfold keys.add_outside_loop0_loop0
    refine spec_bind (index_loop _ (fun j => Counts (l ++ O i ++ one a j) (625 + 25 * i + j)) (Counts (l ++ O (i + 1)) (625 + 25 * (i + 1))) _ _ _
      (by simp) (by simpa [one] using h) ?_ ?_) fun ⟨all, places⟩ h => (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro j it it' ⟨all, places⟩ hj e ⟨h1, h2, h3⟩
      have hj : j.val < a.pairs.val.length := by simpa using hj
      dsimp only at h1 h2
      have la : all.val.length = places.val.length ∧ places.val.length ≤ 625 + 25 * i + j := by
        have a := congrArg List.length h1; have b := congrArg List.length h2
        rw [strs, List.length_map] at a; rw [nats_length, List.length_range] at b; omega
      have cs : core.slice.Slice.contains core.cmp.PartialEqUsize set j = ok (decide (j ∈ set.val)) := by
        convert contains_eq core.cmp.PartialEqUsize (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq]) set j
      simp only [keys.add_outside_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, cs, alloc.vec.Vec.index_slice_index, decide_eq_true_eq]
      split <;> rename_i c <;> rw [mem_nats, hs] at c
      · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [show one a (j + 1) = one a j by simp [one, List.range_succ, List.filter_append, c]]
        exact ⟨h1, h2, by omega⟩
      step as ⟨pl, ep⟩
      step with slice_read M i hi as ⟨a', ea'⟩
      obtain rfl : a = a' := ea.trans ea'.symm
      step as ⟨x, ex⟩
      step as ⟨v, ev⟩
      refine ⟨_, rfl, ?_⟩
      rw [show one a (j + 1) = one a j ++ [(strs a.pairs.val)[j.val]!] by simp [one, List.range_succ, List.filter_append, c], ← List.append_assoc]
      refine ⟨?_, ?_, by rw [List.length_append, List.length_singleton]; omega⟩
      · dsimp only; rw [← h1, ev, Glaze.strs_index _ _ hj, ← ex]; simp [strs]
      · dsimp only; rw [List.length_append, List.length_singleton, List.range_succ, ← h2, ep, ← h1]; simp [nats, strs]
    · rintro it it' ⟨all, places⟩ e ⟨h1, h2, h3⟩
      simp only [keys.add_outside_loop0_loop0.body, e, bind_tc_ok]
      have nx : O (i + 1) = O i ++ one a a.pairs.len.val := by
        simp only [O]
        rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, ea, getElem!_pos M.val _ hi]; simp
      rw [List.append_assoc, ← nx] at h1 h2 h3
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3.trans (by simp only [alloc.vec.Vec.len_val]; change _ + a.pairs.val.length ≤ _; omega)⟩
  · rintro it it' ⟨all, places⟩ e ⟨h1, h2, h3⟩
    simp only [keys.add_outside_loop0.body, e, bind_tc_ok]
    have fin : O M.len.val = outside M.val := by simp only [O, one, outside]; rw [List.take_of_length_le (by simp)]
    rw [fin] at h1 h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3.trans (by simp only [Slice.len_val]; change 625 + 25 * M.val.length ≤ _; omega)⟩
theorem agree_spec (hw : Words64) (M : Slice Member) (set : Slice Usize) (n : Usize) (hs : nats set.val = ids M.val) (h25 : M.val.length ≤ 25) (hn : n.val ≤ 25)
    (hp : ∀ a ∈ M.val, a.pairs.val.length ≤ 25) (hM : ∀ a ∈ M.val, ∀ b ∈ M.val, b.id.val < a.pairs.val.length) :
    keys.pairs_agree M set n ⦃ b => b = true ↔ Agree M.val ⦄ := by
  have big := hw.max
  obtain ⟨key, hk⟩ : ∃ key : Member → Member → Bytes, ∀ a b, key a b = (strs a.pairs.val)[b.id.val]! := ⟨_, fun _ _ => rfl⟩
  let L (i : ℕ) : List Bytes := (M.val.zipIdx.take i).flatMap fun (a, i) => (M.val.drop i).map (key a)
  let I (l : List Bytes) (n : ℕ) (Q : Prop) (x : zeroize.Zeroizing (Vec Pair) × Vec Usize × U8) : Prop :=
    strs x.1.val.val = l ∧ nats x.2.1.val = List.range l.length ∧ l.length ≤ n ∧ (x.2.2.val = 0 ↔ Q)
  have outer (v : Vec Pair) (hv : v.val = []) : keys.pairs_agree_loop0 ⟨0#usize, M.len⟩ M ⟨v⟩ (alloc.vec.Vec.new Usize) 0#u8 ⦃
      I (L M.val.length) (25 * 25) (∀ a ∈ M.val, ∀ b ∈ M.val, key a b = key b a) ⦄ := by
    unfold keys.pairs_agree_loop0
    refine index_loop _ (fun i => I (L i) (25 * i) (∀ a < i, ∀ b < M.val.length, a ≤ b → key M.val[a]! M.val[b]! = key M.val[b]! M.val[a]!)) _ _ _ _ (by simp)
      ⟨by simp [L, hv, strs], by simp [L, nats], by simp [L], by simp⟩ ?_ ?_
    · rintro i it it' ⟨all, places, d⟩ hi e h
      have hi : i.val < M.val.length := by simpa using hi
      simp only [keys.pairs_agree_loop0.body, e, bind_tc_ok]
      unfold keys.pairs_agree_loop0_loop0
      refine spec_bind (span_loop stepsSize _ (fun j => I (L i ++ ((M.val.drop i).take (j - i)).map (key M.val[i.val]!)) (25 * i + (j - i))
        ((∀ a < i.val, ∀ b < M.val.length, a ≤ b → key M.val[a]! M.val[b]! = key M.val[b]! M.val[a]!) ∧
          ∀ b < j, i.val ≤ b → key M.val[i.val]! M.val[b]! = key M.val[b]! M.val[i.val]!))
        (I (L (i + 1)) (25 * (i + 1)) (∀ a < i.val + 1, ∀ b < M.val.length, a ≤ b → key M.val[a]! M.val[b]! = key M.val[b]! M.val[a]!)) _ _ _ ?_ ?_ ?_)
        fun ⟨all, places, d⟩ h => (spec_ok _).2 ⟨_, rfl, h⟩
      · obtain ⟨h1, h2, h3, h4⟩ := h
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, h4.trans (and_iff_left fun b x y => by omega).symm⟩
      · rintro j it it' ⟨all, places, d⟩ ij hj e ⟨h1, h2, h3, h4⟩
        have hj : j.val < M.val.length := by simpa using hj
        dsimp only at h1 h2 h4
        have la : all.val.val.length = places.val.length ∧ places.val.length ≤ 25 * i + (j - i) := by
          have a := congrArg List.length h1; have b := congrArg List.length h2
          rw [strs, List.length_map] at a; rw [nats_length, List.length_range] at b; omega
        simp only [keys.pairs_agree_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.index_slice_index, uncurry_apply_pair]
        step as ⟨pl, ep⟩
        step with slice_read M i hi as ⟨a, ea⟩
        step with slice_read M j hj as ⟨b, eb⟩
        have ma : a ∈ M.val := by rw [ea, getElem!_pos M.val _ hi]; exact List.getElem_mem _
        have mb : b ∈ M.val := by rw [eb, getElem!_pos M.val _ hj]; exact List.getElem_mem _
        have ab := hM a ma b mb
        have ba := hM b mb a ma
        step as ⟨x, ex⟩
        step as ⟨v, ev⟩
        have inner : keys.pairs_agree_loop0_loop0_loop0 ⟨0#usize, 32#usize⟩ M d i j ⦃ z => z.val = 0 ↔ d.val = 0 ∧ key a b = key b a ⦄ := by
          unfold keys.pairs_agree_loop0_loop0_loop0
          refine index_loop _ (fun u (z : U8) => z.val = 0 ↔ d.val = 0 ∧ ∀ t < u, a.pairs.val[b.id.val].val[t]! = b.pairs.val[a.id.val].val[t]!) _ _ _ _ (by simp) (by simp) ?_ ?_
          · intro t it it' o ht e g
            have ht : t.val < 32 := ht
            simp only [keys.pairs_agree_loop0_loop0_loop0.body, e, bind_tc_ok, lift, ok_of (slice_read M i hi), ok_of (slice_read M j hj), ← ea, ← eb,
              alloc.vec.Vec.index_slice_index]
            step as ⟨p, ep⟩; step with read_spec p t ht as ⟨y, ey⟩; step as ⟨q, eq⟩; step with read_spec q t ht as ⟨z, ez⟩
            refine ⟨_, rfl, ?_⟩
            rw [UScalar.val_or, Nat.or_eq_zero_iff, g, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right, ← UScalar.eq_equiv, ey, ez, ep, eq, and_assoc]
          · intro it it' o e g
            simp only [keys.pairs_agree_loop0_loop0_loop0.body, e, bind_tc_ok]
            refine (spec_ok _).2 ⟨_, rfl, g.trans (and_congr_right fun _ => ?_)⟩
            rw [hk, hk, Glaze.strs_index _ _ ab, Glaze.strs_index _ _ ba, bytes_inj]
            refine ⟨fun g => List.ext_getElem (by simp) fun t h1 h2 => ?_, fun g t _ => by rw [g]⟩
            have := g t (by simpa using h1)
            rwa [getElem!_pos _ t h1, getElem!_pos _ t h2] at this
        refine spec_bind inner fun z hz => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
        have nx : ((M.val.drop i).take (j + 1 - i)).map (key M.val[i.val]!) = ((M.val.drop i).take (j - i)).map (key M.val[i.val]!) ++ [key a b] := by
          rw [show j.val + 1 - i = j - i + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega), List.map_append, List.getElem_drop]
          simp only [List.map_cons, List.map_nil, show i.val + (j.val - i) = j by omega, ea, eb, getElem!_pos M.val j.val hj]
        rw [nx, ← List.append_assoc]
        refine ⟨?_, ?_, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
        · dsimp only; rw [← h1, ev, hk, Glaze.strs_index _ _ ab, ← ex]; simp [strs]
        · dsimp only; rw [List.length_append, List.length_singleton, List.range_succ, ← h2, ep, ← h1]; simp [nats, strs]
        · dsimp only; rw [hz, h4, Nat.forall_lt_succ_right, ← ea, ← eb, imp_iff_right ij, and_assoc]
      · rintro it it' ⟨all, places, d⟩ e ⟨h1, h2, h3, h4⟩
        simp only [keys.pairs_agree_loop0_loop0.body, e, bind_tc_ok]
        have mx : max i.val M.len.val = M.val.length := by simp; omega
        have nx : L (i + 1) = L i ++ ((M.val.drop i).take (M.val.length - i)).map (key M.val[i.val]!) := by
          simp only [L]
          rw [List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, List.take_of_length_le (l := M.val.drop i) (by simp), getElem!_pos M.val _ hi]; simp
        rw [mx, ← nx] at h1 h2 h3
        rw [mx] at h4
        exact (spec_ok _).2 ⟨_, rfl, h1, h2, by omega, by rw [Nat.forall_lt_succ_right]; exact h4⟩
    · rintro it it' ⟨all, places, d⟩ e ⟨h1, h2, h3, h4⟩
      simp only [keys.pairs_agree_loop0.body, e, bind_tc_ok]
      simp only [Slice.len_val] at h1 h2 h3 h4
      refine (spec_ok _).2 ⟨_, rfl, h1, h2, h3.trans (by change 25 * M.val.length ≤ _; omega), h4.trans ⟨fun g a ha b hb => ?_, fun g a ha b hb _ => ?_⟩⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        rw [← getElem!_pos M.val i hi, ← getElem!_pos M.val j hj]
        exact (le_total i j).elim (g i hi j hj) fun c => (g j hj i hi c).symm
      · rw [getElem!_pos M.val a ha, getElem!_pos M.val b hb]; exact g _ (List.getElem_mem _) _ (List.getElem_mem _)
  unfold keys.pairs_agree
  have : M.len.val * n.val ≤ 25 * 25 := Nat.mul_le_mul (by simpa using h25) hn
  step as ⟨c, ec⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (outer _ rfl) ?_
  rintro ⟨all, places, d⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h4
  simp only [uncurry_apply_pair, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
  refine spec_bind (outside_spec hw M set hs h25 hp all.val places _ ⟨h1, h2, h3⟩) ?_
  rintro ⟨all, places⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2
  simp only [uncurry_apply_pair, ct.open, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Agree, ← hk, ← h4]
  split <;> rename_i z
  · have z : d.val = 0 := by simpa [UScalar.eq_equiv] using z
    refine spec_mono (Glaze.Start.pairs_apart_spec _ _ _) fun y hy => ?_
    have : Glaze.others (strs all.val) (nats places.val) core.num.Usize.MAX.val = L M.val.length ++ outside M.val := by
      rw [Glaze.others, h1, h2, List.filter_eq_self.2 fun j hj => ?_]
      · exact List.ext_getElem (by simp) fun j a b => by rw [List.getElem_map, List.getElem_range, getElem!_pos (L M.val.length ++ outside M.val) j b]
      · have := List.mem_range.1 hj
        have : core.num.Usize.MAX.val = Usize.max := by simp
        exact decide_eq_true ⟨by omega, by omega⟩
    rw [hy, deref_val, deref_val, this, and_iff_right z]
    simp only [L]; rw [List.take_of_length_le (by simp)]; rfl
  · exact (spec_ok _).2 ⟨nofun, fun y => absurd (by simpa [UScalar.eq_equiv] using y.1) z⟩

end Refine.GlazeJoined.Held
