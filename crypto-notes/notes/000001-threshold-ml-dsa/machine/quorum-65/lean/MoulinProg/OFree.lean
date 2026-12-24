import MoulinProg.OFreeA
/-! The entry free follows the specification. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem j_free.some {o : Ops} (T : Tied O o) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U o P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_free.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U o) .free (pub.toList, sec.toList) (call o U P .free inp.toList msg.toList) tr := by
  obtain ⟨rp, p0⟩ := state_rep h
  by_cases h4 : rd pub 0 = 4
  case neg =>
    rw [(h.still4 h4 _ _).2.2]
    exact free_idle O (find_other O h4) (.inl rfl) (acts_still rp)
  obtain ⟨s4, hs⟩ := h.four h4
  have sz := s4.sizes
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, -⟩ := id sz
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  have ok := s4.base.adm.ok
  have nb : ∀ pk, ¬ (wr pub 0 6).toList.take 1953 = 5 :: pk := not_born (by rw [rd_wr_same p0]; decide)
  have n4 : ∀ {a : Vec}, rd a 0 = rd pub 0 → ∀ pk, ¬ a.toList.take 1953 = 5 :: pk := fun g => not_born (by rw [g, h4]; decide)
  rcases hs with ⟨lv, rid, ky, rdy⟩ | ⟨dd, al, -, V, un, sh⟩
  case inr =>
    rw [over_of_dead dd]
    exact free_idle O (find_spec O sh z1 ⟨by omega, bp⟩ h4 bi) (.inl (by split <;> rfl)) (acts_still rp)
  obtain ⟨_, cs, k, ec, lc, ek, sh, -⟩ := rdy.batch
  have f := find_spec O sh z1 ⟨by omega, bp⟩ h4 bi
  have ce : call o U P .free inp.toList msg.toList = match phaseAt P (inp.toList.headD 255), valsRead 10 (inp.toList.drop 3) with
      | Option.some y, Option.some x => if rd inp 2 ≤ 1 then Spec.free o P y.2 y.1 (rd inp 1) (rd inp 2 = 1) x else Spec.still P
      | _, _ => Spec.still P := by
    unfold call; dsimp only; rw [if_neg (by rw [lv.alive.1]; nofun), getD_toList, getD_toList]
    cases phaseAt P (inp.toList.headD 255) <;> cases valsRead 10 (inp.toList.drop 3) <;> rfl
  rw [ce]
  by_cases i48 : inp.size = 48
  case neg =>
    refine free_idle O f (.inr i48) ?_
    split
    · next y x _ hx =>
      have := valsRead_len hx
      rw [List.length_drop, length_toList', show lenP 10 = 45 from rfl] at this
      omega
    · exact acts_still rp
  rw [if_pos (by omega)] at f
  rw [show inp.toList.headD 255 = rd inp 0 from headD_drop (n := 0) (by omega)]
  cases e : phaseAt P (rd inp 0) with
  | none => rw [e] at f; exact free_idle O f (.inl rfl) (acts_still rp)
  | some y =>
  rw [e] at f
  obtain ⟨φ, t⟩ := y
  obtain ⟨hφ, ov⟩ : P.phases[t]? = Option.some φ ∧ φ.over = false := (phaseAt_some e).1
  refine free_core O T sh sz (s4.fctx lv ky rdy) bp bs bi ⟨hφ, ov⟩ (rdy.held (by omega) ec ⟨hφ, ov⟩).1 i48 f _ (fun g => ?_) fun x hx b1 => ?_
  · cases hx : valsRead 10 (inp.toList.drop 3) with
    | none => exact acts_still rp
    | some x =>
      dsimp only
      split
      · next b1 =>
        have := g x hx b1
        rw [Spec.free, if_neg (by omega), if_pos this.2]; exact acts_still rp
      · exact acts_still rp
  rw [hx]
  dsimp only
  rw [if_pos b1]
  have en := (sh.place z1 ⟨by omega, bp⟩ hφ).2.2.2.2
  have ap := (sh.apart.shape φ (List.mem_of_getElem? hφ)).2.2.2.2.2.2 ov
  unfold Spec.free
  dsimp only
  refine ⟨fun pub' sec' hj a => ?_, fun z hz hj r3 ne => ?_, fun pub' sec' m rv hj r3 ex em pr a => ?_⟩
  · rw [if_pos hj]
    refine acts_of [] List.nil_prefix rfl nofun (s4.live (o := o) lv ky _ P.unused P.psk a.hp a.hs (fun z _ _ => a.head z (by omega)) a.keys
      (a.room ok s4.batch.1 sz en.small.1 en.small.2.1 fun n hn => List.mem_singleton.1 hn ▸ en.small.2.2)
      (ready_set (un := P.unused) rdy ok sz ec ⟨hφ, ov⟩ ⟨rfl, nofun⟩ (fun _ g => .inl g)
        (fun x g => ⟨g, rfl, fun c hc l e => ap c hc l (e ▸ g)⟩) ⟨fun _ g => g, fun _ g => List.mem_singleton.1 g, .inr (.inl rfl)⟩ a)) nofun
      fun pk c => absurd c (n4 (a.head 0 (by omega)) pk)
  · rw [if_neg (by omega), if_neg (not_not_intro r3), if_neg ne]
    exact acts_of [[0]] (List.prefix_refl _) rfl nofun (killed rfl p0 hz) nofun fun pk c => absurd c (nb pk)
  · rw [if_neg (by omega), if_neg (not_not_intro r3), if_pos ex]
    have eo : outOf (.msg {} [] (if decide (rd inp 2 = 1) = true then
        [evalH o.H (shut P.out P.share.sec φ.I (.encResp (rd inp 1) (φ.picks.getD (rd inp 1) 0)))] else [])) = m := by
      rw [out_extra, em]
      by_cases c : rd inp 2 = 1
      · rw [if_pos (decide_eq_true c), if_pos c]; exact List.append_nil _
      · rw [if_neg (by simpa using c), if_neg c]; rfl
    have bn : ∀ x ∈ burnt P φ.I (rd inp 1), x ∈ nonces φ.I ∧ ∀ c ∈ returns (used P) P.unused φ.I (rd inp 1), c < 1024 → c % 32 ≠ x :=
      fun x g => ⟨(List.mem_filter.1 g).1, of_decide_eq_true (List.mem_filter.1 g).2⟩
    refine acts_of rv (show rv <+: [[1], outOf _] by rw [eo]; exact pr) (congrArg (·, []) eo.symm) nofun (s4.live (o := o) lv ky _ _ P.psk a.hp a.hs (fun z _ _ => a.head z (by omega)) a.keys
      (a.room ok s4.batch.1 sz (fun x g => en.small.1 x (bn x g).1) (fun _ g => absurd g List.not_mem_nil) fun _ g => absurd g List.not_mem_nil)
      (ready_set rdy ok sz ec ⟨hφ, ov⟩ ⟨rfl, nofun⟩ (fun c g => ?_) (fun x g => ⟨(bn x g).1, rfl, (bn x g).2⟩) ⟨fun _ g => absurd g List.not_mem_nil, fun _ g => absurd g List.not_mem_nil, .inl ⟨rfl, rfl⟩⟩ a)) nofun
      fun pk c => absurd c (n4 (a.head 0 (by omega)) pk)
    refine (List.mem_append.1 g).imp id fun g => ?_
    obtain ⟨g1, g2⟩ := List.mem_filter.1 (List.mem_filter.1 g).1
    obtain ⟨u, u1, rfl⟩ := List.mem_map.1 g1
    exact ⟨of_decide_eq_true g2, List.mem_map.2 ⟨u, List.mem_of_mem_drop u1, by omega⟩⟩
end Threshold.JPf
