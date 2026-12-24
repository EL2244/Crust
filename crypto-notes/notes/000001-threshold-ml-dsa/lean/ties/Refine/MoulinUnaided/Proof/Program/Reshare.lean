import Refine.MoulinUnaided.Proof.Program.Staged
/-! # src/reshare/program.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable [Ext]

/-- The stage's state before round n. -/
structure Resharing (V : View) (n : ℕ) (s : reshare.program.ReshareProgram) (p : program.Program) : Prop where
  round : s.round.val + 4 = n
  sets : AllCarried V s.sets.val (before V n)
  loading : LoadingIs V p s.loading
  sums : Names V p s.sum_masks 6 fun l => V.k.base (.inr (.ofNat _ l))
variable {V : View} {R : Run} {s : reshare.program.ReshareProgram} {p : program.Program}
theorem Resharing.mono {n p'} (a : Resharing V n s p) (l : Later R p p') : Resharing V n s p' :=
  ⟨a.round, a.sets, a.loading.mono l, a.sums.mono l⟩
theorem reshare_dealt (hk : V.k = .reshare) {n} (a : Resharing V n s p) (i : Usize) (g : Good R p) (one : oneAt p = oneOf V.k)
    (room : Room p 8847) : reshare.program.ReshareProgram.dealt { s with round := i } p ⦃ y => Listed R p y.2 8847 ∧
      Names V y.2 y.1 5895 fun i => V.k.base (.inl (spotAt (.ofNat _ i))) ⦄ :=
  loading_masks (hk ▸ trivial) g one a.loading (ss := s.sets.deref) (by rw [deref_val]; exact a.sets) room
theorem before_five (hk : V.k = .reshare) : before V 5 = [] ++ sums ++ links V.k ++ convTies ++ (keyTies 3 ++ tagTies) := by
  simp [before, round, hk, reshareRound]
theorem before_six (hk : V.k = .reshare) : before V 6 = before V 5 ++ keyTies 6 := by
  simp [before, round, hk, reshareRound, List.range'_succ]
theorem plan_hand (hk : V.k = .reshare) : plan V = before V 6 := by rw [plan, hk]; rfl
/-- Once all labels of the plan have returned, all rows are settled. -/
theorem settled_all (hk : V.k.Valid) (n ρ) : Settled V n ρ ((plan V).take (plan V).length) := by
  rw [List.take_length]
  exact fun _ _ => ⟨fun _ h => (mem_plan hk _).2 h, fun _ _ h => (mem_plan hk _).2 h⟩
theorem round_then {β : Type} {Q : β → Prop} {f : Usize → Result β} {n : ℕ} (h : s.round.val + 4 = n) (hn : n ≤ 6)
    (hf : ∀ i : Usize, i.val = n - 3 → f i ⦃ y => Q y ⦄) : (s.round + 1#usize >>= f) ⦃ y => Q y ⦄ := by
  step as ⟨i, hi⟩
  exact hf i (by omega)

theorem reshare_staged : ∃ Inv : View → Run → ℕ → reshare.program.ReshareProgram → program.Program → Prop,
    ∀ V, V.k = .reshare →
      (∀ R pl p, PlacementIs V.k pl → Good R p → oneAt p = oneOf V.k → Room p (2 ^ 12) →
        reshare.program.ReshareProgram.new p pl ⦃ y => Listed R p y.2 (2 ^ 12) ∧ ∀ R', Inv V R' 4 y.1 y.2 ⦄) ∧
      (∀ R s p, Inv V R 4 s p → Good R p → oneAt p = oneOf V.k → Room p 8847 →
        reshare.program.ReshareProgram.dealt s p ⦃ y => Listed R p y.2 8847 ∧
          Names V y.2 y.1 5895 fun i => V.k.base (.inl (spotAt (.ofNat _ i))) ⦄) ∧
      (∀ R s p₀ p toss, Inv V R 4 s p₀ → Later R p₀ p → Good R p → oneAt p = oneOf V.k → Room p 8847 → Short toss →
        reshare.program.ReshareProgram.stage s p toss ⦃ y => y.1 = .Err .Draw ⦄) ∧
      ∀ R (least : Bool) toss g, Told V R → R.σ (oneOf V.k) = least.toNat → Tossed toss g → (V.g = fun l x => g l (spotNo x)) →
        Staged V R (fun s p => reshare.program.ReshareProgram.stage s p toss) (fun _ => .OpenedValue)
          (fun s p => reshare.program.ReshareProgram.keep s p ⦃ y =>
            Stores y.conversion least (rowsAt V R 7 1283 fun r => .tie (.ofNat _ r)) ∧
            Stores y.seed least (rowsAt V R 4 3 fun r => .omega (.ofNat _ r)) ∧ LoadedAt V R least y.loaded ⦄)
          (Inv V R) := by
  refine ⟨fun V _ => Resharing V, fun V hk => ⟨fun R pl p hl g one room => ?_, fun R s p a g one room => reshare_dealt hk a _ g one room,
    fun R s p₀ p toss a l g one room short => ?_, fun R least toss g T hl ht hg => ⟨fun _ _ _ _ a l => a.mono l, ?_, ?_⟩⟩⟩
  · have valid : V.k.Valid := hk ▸ trivial
    have len : pl.sets.val.length = 4 := by rw [hl.sets.length_eq, hk]; rfl
    unfold reshare.program.ReshareProgram.new
    refine spec_bind (sum_masks_spec valid hl g one (.inr hk) (by unfold Room at room ⊢; omega)) ?_
    rintro ⟨u, p1⟩ ⟨l1, n1⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (mac_masks_spec valid hl l1.good (l1.oneAt.trans one) (by simp [hk])
      (l1.room (by unfold Room at room ⊢; omega))) ?_
    rintro ⟨mt, p2⟩ ⟨l2, n2⟩
    simp only [Std.uncurry_apply_pair, rows_spec hl, bind_tc_ok, load.Loading.new]
    refine spec_bind (Usize.sub_spec (by simp [len])) fun i hi => spec.ret ⟨(l1.trans l2).weaken (by omega), fun _ =>
      ⟨rfl, hl.carried ⟨by simp [before], by simp [before]⟩, ⟨by simp [hk], ?_, ?_, n2⟩, n1.mono l2.later⟩⟩
    · rw [keySet, if_pos hk]; unfold placement.RESHARED_KEY; rfl
    · rw [hk]; show i.val = 3; rw [hi.1]; simp [len]
  · unfold reshare.program.ReshareProgram.stage
    refine round_then a.round (by omega) fun i hi => ?_
    rw [hi]
    refine spec_bind (reshare_dealt hk (a.mono l) _ g one room) ?_
    rintro ⟨d, p1⟩ -
    simp only [Std.uncurry_apply_pair, keygen.program.open_dealing_sums, (dealingWeights toss).2 short, break_off, pass_on, bind_tc_ok]
    exact spec.ret rfl
  · intro n s p h4 h5 st _ a
    have last : V.k.last = 5 := by rw [hk]; rfl
    have pass : Pass V (n - 1) := ⟨fun e => by omega, fun e => by omega⟩
    have p6 : before V 5 ++ keyTies 6 <+: plan V := by rw [plan_hand hk, before_six hk]
    have p5 : before V 5 <+: plan V := (List.prefix_append _ _).trans p6
    simp only [if_pos pass]
    unfold reshare.program.ReshareProgram.stage
    refine round_then a.round (by omega) fun i hi => ?_
    obtain rfl | rfl : n = 4 ∨ n = 5 := by omega
    · have b4 : before V 4 = [] := rfl
      have sets := a.sets
      rw [b4] at st sets ⊢
      rw [before_five hk] at p5
      have q4 := (List.prefix_append _ _).trans p5
      have q3 := (List.prefix_append _ _).trans q4
      have q2 := (List.prefix_append _ _).trans q3
      rw [hi]
      refine spec_bind (reshare_dealt hk a _ st.good st.oneAt (st.room (by norm_num))) ?_
      rintro ⟨d, p1⟩ ⟨l1, n1⟩
      have g1 := st.quiet l1.quiet
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (dealing_sums T g1.st0 ht hg n1 (a.sums.mono l1.later) q2 (by norm_num)) ?_
      rintro ⟨r, p2⟩ ⟨er, g2⟩
      obtain rfl : r = _ := er
      simp only [Std.uncurry_apply_pair, go_on, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (link_keys_spec T g2.st (ss := s.sets.slice) (AllCarried.frame sets ⟨by simp [sums], by simp [sums]⟩) q3
        (by norm_num)) ?_
      rintro ⟨p3, s1⟩ ⟨g3, a3⟩
      have conv : placement.CONVERSION.val = 0 := by unfold placement.CONVERSION; rfl
      have e0 : (setsOf V.k)[placement.CONVERSION.val]? = some (7, 1283, fun r => .tie (.ofNat _ r)) := by rw [conv, hk]; rfl
      obtain ⟨lt, c0⟩ := a3.get e0
      simp only [Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind (alloc.vec.Vec.index_mut_usize_spec _ _ lt) ?_
      rintro ⟨x, back⟩ ⟨hx, hb⟩
      have hx : x = s1.val[placement.CONVERSION.val]! := by rw [getElem!_pos s1.val _ lt]; exact hx
      have l13 := g2.later.trans g3.later
      obtain ⟨m1, r1⟩ := (n1.mono l13).means T g3.st
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (convert_carry T g3.st (hx ▸ c0) m1 (by omega) r1 (fun j i hi => ?_) q4 (by norm_num)) ?_
      · rw [base_at a.loading.kind (by omega), if_pos (by omega), View.masked, if_neg a.loading.kind, MoulinUnaided.Box.nth, dif_pos hi]
        show MoulinUnaided.Box.KeyVec.at masks i = _
        rw [MoulinUnaided.Box.KeyVec.at, MoulinUnaided.Box.nth, dif_pos (by omega), Ord.ofNat_eq (n := 982) (a := i / 3) ⟨i / 3, by omega⟩ (by dsimp only; omega)]
        exact congrArg (fun z => MoulinUnaided.Layout.cell (.mask (.key _) z)) (Fin.ext (by show i % 3 = i % 3 % 9; omega))
      rintro ⟨p4, S4⟩ ⟨g4, c4⟩
      have a4 := a3.set T.valid e0 c4 fun _ hl => let ⟨i, hi, e⟩ := Ord.mem_ties.1 hl; ⟨i / 1280, by omega, _, e⟩
      have l4 := (l1.later.trans l13).trans g4.later
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (loading_first T g4.st (a.loading.mono l4) (ss := (back S4).slice)
        (by
          rw [show back = _ from hb, show (alloc.vec.Vec.set ⟨s1⟩ placement.CONVERSION S4).slice.val = _ from
            alloc.vec.Vec.set_val_eq ⟨s1⟩ _ S4]
          exact a4) p5 (by norm_num)) ?_
      rintro ⟨p5', s3⟩ ⟨g5, a5⟩
      have l5 := l4.trans g5.later
      exact spec.ret ⟨rfl, by rw [before_five hk]; exact g5.st.weaken (by norm_num),
        ⟨rfl, by rw [before_five hk]; exact a5, a.loading.mono l5, a.sums.mono l5⟩, l5.layout⟩
    · rw [hi]
      simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (loading_second T st a.loading (ss := s.sets.slice) a.sets p6 ?_ (by norm_num)) ?_
      · rw [List.take_length, before_five hk]
        refine fun _ _ => ⟨fun j _ => ?_, fun u l h => ?_⟩
        · exact List.mem_append_right _ (List.mem_append_right _ (Ord.mem_tag.2 ⟨j, rfl⟩))
        · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            ((Ord.mem_links T.valid).2 ⟨.tag, u, l, trivial, Nat.pos_of_ne_zero fun z => h.2.1 ?_, h.1.2, rfl⟩)))
          simp only [Mask.round, if_pos z]
      rintro ⟨p1, s1⟩ ⟨g1, a1⟩
      exact spec.ret ⟨rfl, by rw [before_six hk]; exact g1.st.weaken (by norm_num),
        ⟨rfl, by rw [before_six hk]; exact a1, a.loading.mono g1.later, a.sums.mono g1.later⟩, g1.later.layout⟩
  · intro s p st a
    have last : V.k.last = 5 := by rw [hk]; rfl
    have sets : AllCarried V s.sets.val (plan V) := a.sets
    unfold reshare.program.ReshareProgram.stage
    refine round_then a.round (by omega) fun i hi => ?_
    rw [hi, last]
    refine spec.ret ⟨rfl, rfl, ?_⟩
    have e0 : (setsOf V.k)[placement.CONVERSION.val]? = some (7, 1283, fun r => .tie (.ofNat _ r)) := by
      unfold placement.CONVERSION; rw [hk]; rfl
    have e1 : (setsOf V.k)[placement.SEED.val]? = some (4, 3, fun r => .omega (.ofNat _ r)) := by
      unfold placement.SEED; rw [hk]; rfl
    unfold reshare.program.ReshareProgram.keep
    refine spec_bind (loading_keep T st a.loading (ss := s.sets.deref) (by rw [deref_val]; exact sets) List.prefix_rfl
      (settled_all T.valid _ _) hl) fun y hy => ?_
    dsimp only
    rw [vec_at s.sets (sets.get e0).1, bind_tc_ok]
    refine spec_bind (placed_keep T st (sets.get e0).2 List.prefix_rfl (settled_all T.valid _ _) hl) fun r hr => ?_
    rw [vec_at s.sets (sets.get e1).1, bind_tc_ok]
    exact spec_bind (placed_keep T st (sets.get e1).2 List.prefix_rfl (settled_all T.valid _ _) hl) fun r1 h1 => spec.ret ⟨hr, h1, hy⟩
end Refine.MoulinUnaided.Prog
