import Refine.MoulinHelped.Proof.Decode.WitMath
import Refine.MoulinHelped.Proof.Select.All
open Common MoulinMajority MoulinHelped
/-! # Misfits that meet the premises -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_core Polynomial

theorem partiesOf_inj {G : Setup} {ρ n t : ℕ} {σ : ℕ → Party G} (R : Committee G ρ n t σ) : ∀ {a b : List U8}, Indexed n a → Indexed n b →
    partiesOf σ a = partiesOf σ b → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [partiesOf] at h
  | x :: a, y :: b, ha, hb, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [(R.same (ha x (by simp)) (hb y (by simp))).1 h1,
      partiesOf_inj R (ha.sub (List.subset_cons_self _ _)) (hb.sub (List.subset_cons_self _ _)) h2]
theorem formed_two : Formed 7 (seven.f 0) twoLies :=
  ⟨by unfold Rising; decide, by unfold Indexed; decide, rfl, fun c hc => by
    rcases List.mem_pair.1 hc with rfl | rfl <;> exact ⟨rfl, by decide⟩⟩
theorem formed_one : Formed 7 (seven.f 0) oneLie :=
  ⟨by unfold Rising; decide, by unfold Indexed; decide, rfl, fun c hc => by
    rcases List.mem_pair.1 hc with rfl | rfl <;> exact ⟨rfl, by decide⟩⟩
theorem lied_two : Lied twoLies {partyAt 1, partyAt 2} := ⟨formed_two, reads_pointsOf seven_committee formed_two,
  fair_of (fun i hi k => two_honest i k (fun h => (mem_sdiff.1 hi).2 (h.1 ▸ by decide)) fun h => (mem_sdiff.1 hi).2 (h.1 ▸ by decide))
    two_misfits⟩
theorem fair_one {L K : Finset (Party seven)} (h : partyAt 1 ∈ L) :
    Finding.Fair 0 L K (partiesOf partyAt oneLie.parties.val) { misfit := some (pointsOf oneLie) } :=
  fair_of (fun i hi k => one_honest i (List.mem_toFinset.1 (mem_sdiff.1 hi).1) k fun e => (mem_sdiff.1 hi).2 (e.1 ▸ h)) one_misfits
theorem gives {m : decode.Misfit} {pairs narrow names suspects value} (hF : Formed 7 (seven.f 0) m) (hp : Plain 7 pairs.val)
    (hd : pairs.val.Nodup) (h1 : Indexed 7 names) (h2 : Indexed 7 suspects)
    (hj : blameByDecoding 0 { matched := pairsOf partyAt pairs.val } (partiesOf partyAt m.parties.val) (pointsOf m) ((partiesOf partyAt m.parties.val).length + 1) [] =
      (partiesOf partyAt names, value))
    (hs : partiesOf partyAt suspects = if narrow = true ∧ names = [] then (value.bind fun v =>
      (decode 0 v (partiesOf partyAt m.parties.val)).map (off 0 v · (partiesOf partyAt m.parties.val))).getD [] else []) :
    Gives m pairs narrow names value.isSome suspects := by
  obtain ⟨r, e, a, b, c, d⟩ := spec_imp_exists (judge_plan_all.1 seven 0 7 5 partyAt m _ (sliceOf []) pairs narrow
    { matched := pairsOf partyAt pairs.val } seven_committee hF (reads_pointsOf seven_committee hF) (by simp [sliceOf, Indexed])
    (by simp [sliceOf]) hp hd rfl)
  rw [show partiesOf partyAt (sliceOf ([] : List U8)).val = [] from rfl, hj] at b c
  rw [show partiesOf partyAt (sliceOf ([] : List U8)).val = [] from rfl, hj] at a
  obtain rfl := partiesOf_inj seven_committee d.1 h1 a
  exact ⟨r, e, rfl, b, partiesOf_inj seven_committee d.2 h2 (c.trans hs.symm)⟩

theorem decodes_one {xs ys : Slice U32} (hx : xs = sliceOf [1#u32, 2#u32, 3#u32, 6#u32, 7#u32])
    (hy : ys = sliceOf [5#u32, 4#u32, 9#u32, 36#u32, 49#u32]) :
    decode.decode field.Fq.Insts.Moulin_coreFieldScalar xs ys 2#usize 1#usize = ok (some (vecOf [0#u32, 0#u32, 1#u32])) ∧
    decode.decode field.Fq.Insts.Moulin_coreFieldScalar xs ys 2#usize 0#usize = ok none := by
  have gx : fields.Q.Good xs.val := fun a ha => (fields.goodQ a).2 (by revert a; rw [hx]; decide)
  have gy : fields.Q.Good ys.val := fun a ha => (fields.goodQ a).2 (by revert a; rw [hy]; decide)
  have pts : fields.Q.pts xs.val ys.val = [(1, 5), (2, 4), (3, 9), (6, 36), (7, 49)] := by rw [hx, hy]; rfl
  have nd : (xs.val.map fields.Q.val).Nodup := by rw [hx]; decide
  have sq : MoulinMajority.Judge.misses (X ^ 2 : Fq[X]) (fields.Q.pts xs.val ys.val) = 1 := by
    rw [pts, MoulinMajority.Judge.misses]
    simp only [eval_pow, eval_X, List.filter_cons, List.filter_nil]
    rw [if_pos (decide_eq_true (by decide))]
    iterate 4 rw [if_neg (by rw [decide_eq_true_eq]; decide)]
    rfl
  have lx : xs.val.length = 5 := by rw [hx]; rfl
  have ly : ys.val.length = 5 := by rw [hy]; rfl
  have key (a : alloc.vec.Vec U32) (l : a.val.length = 3) (m : MoulinMajority.Judge.misses (fields.Q.poly a.val) (fields.Q.pts xs.val ys.val) ≤ 1) :
      fields.Q.poly a.val = X ^ 2 := by
    refine Judge.within_unique (f := 2) (pts := fields.Q.pts xs.val ys.val) (by rw [pts]; decide) (by rw [pts]; decide) ?_ (by simp)
      (m.trans (by rw [pts]; decide)) (sq.le.trans (by rw [pts]; decide))
    exact natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hk; omega)
  constructor
  · obtain ⟨_ | a, e, h⟩ := spec_imp_exists (decode_spec fields.Q xs ys 2#usize 1#usize gx gy nd (by scalar_tac))
    · rcases h with h | h | h
      exacts [absurd (ly.trans lx.symm) h, absurd h (by simp [lx]), absurd (h (X ^ 2) (by simp)) (by simp [sq])]
    obtain ⟨g, l, -, -, m⟩ := h
    have k := key a l m
    obtain ⟨a0, a1, a2, ea⟩ := List.length_eq_three.1 (show a.val.length = 3 from l)
    have c (i : ℕ) := congrArg (coeff · i) k
    have c0 := c 0
    have c1 := c 1
    have c2 := c 2
    simp [Arith.poly, ea, sum_range_succ, coeff_X_pow, coeff_X, coeff_C] at c0 c1 c2
    have in3 {b z : U32} (hb : b ∈ a.val) (hz : z.val < q) (h : fields.Q.val b = (z.val : ℕ)) : b = z :=
      fields.Q.inj (g b hb) ((fields.goodQ z).2 hz) h
    obtain rfl := in3 (z := 0#u32) (b := a0) (by simp [ea]) (by decide) c0
    obtain rfl := in3 (z := 0#u32) (b := a1) (by simp [ea]) (by decide) c1
    obtain rfl := in3 (z := 1#u32) (b := a2) (by simp [ea]) (by decide) c2
    exact e.trans (congrArg (ok ∘ some) (alloc.vec.Vec.ext _ _ ea))
  · obtain ⟨_ | a, e, h⟩ := spec_imp_exists (decode_spec fields.Q xs ys 2#usize 0#usize gx gy nd (by scalar_tac))
    · exact e
    obtain ⟨-, l, -, -, m⟩ := h
    rw [key a l (m.trans (by simp)), sq] at m
    simp at m

theorem judge_met : JudgeMet := by
  obtain ⟨c, d0, o0⟩ := one_decodes
  have nil : Indexed 7 [] := by simp [Indexed]
  have one : Indexed 7 [1#u8] := by simp [Indexed]
  have none : Plain 7 (sliceOf ([] : List (U8 × U8))).val := by simp [Plain, sliceOf]
  refine ⟨seven_committee, ⟨lied_two, formed_one, reads_pointsOf seven_committee formed_one, fair_one (by simp)⟩,
    gives (value := .none) formed_two none (by simp [sliceOf]) (by simp [Indexed]) nil (judge_two _ rfl) (by simp [partiesOf]),
    ⟨gives formed_one none (by simp [sliceOf]) nil one (judge_one _ rfl) ?_,
      gives formed_one none (by simp [sliceOf]) nil nil (judge_one _ rfl) (by simp [partiesOf])⟩,
    gives (value := .none) formed_one (by simp [Plain, sliceOf]) (by simp [sliceOf]) one nil (judge_pair _ rfl) (by simp [partiesOf]),
    fun m hm => ?_, fun _ _ => decodes_one⟩
  · rw [if_pos ⟨rfl, rfl⟩, Option.bind_some, show partiesOf partyAt oneLie.parties.val = [0, 1, 2, 5, 6] from rfl, d0]
    exact o0.symm
  · have h : ¬ Rising m.parties.val ∨ ∃ c ∈ m.values.val, decode.Column.len c ≠ ok (alloc.vec.Vec.len m.parties) := by
      rcases List.mem_pair.1 hm with rfl | rfl
      · exact .inl (by unfold Rising; decide)
      · refine .inr ⟨_, List.mem_singleton_self _, fun e => ?_⟩
        simp only [decode.Column.len, Result.ok.injEq] at e
        exact absurd (congrArg UScalar.val e) (by simp [vecOf, oneLie])
    exact ⟨h, spec_imp_exists (judge_refuses m _ _ _ h)⟩
end Refine.Helped.Plan
