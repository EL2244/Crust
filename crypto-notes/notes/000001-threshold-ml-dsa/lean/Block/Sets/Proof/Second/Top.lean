import Block.Proof.Second.Top
import Block.Sets.Statement
import Block.Sets.Proof.Second.Match
import Block.Sets.Proof.First.Top
import Common.Threshold.Refused.Proof.Bearing
/-! # The two steps joined, and the lift from fixed tables to random oracles -/
noncomputable section
namespace Block.Sets.Middle.OnCore
open Block.Middle Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {g : Table} {Q : Caps}

/-- The state at the start, for the key `s`. -/
def start (Q : Caps) (C : Finset ℕ) (s : Pair) : Both Q :=
  (⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩, .init, ⟨s, default, default, 0⟩)
theorem fine_start (C : Finset ℕ) (s : Pair) : Fine g (start Q C s).1.log.Corrupt (start Q C s) := by
  have none i n c : ¬ (down g (start Q C s).1.log).Started i n c := by
    rw [down_started]; rintro ⟨o, l, h⟩; obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
  have quiet i n y : ¬ (down g (start Q C s).1.log).Noted i n y := by
    rintro ⟨x, o, l, h, -⟩
    obtain ⟨_, h, e⟩ := List.mem_map.1 h
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
    cases e
  refine ⟨⟨down_corrupt, fun _ _ _ _ h => absurd h (none _ _ _), fun _ _ _ h => absurd h (quiet _ _ _), fun _ _ _ _ _ h => absurd h (none _ _ _),
    fun _ _ _ _ h => absurd h (none _ _ _)⟩, ⟨⟨nofun, nofun, nofun, nofun, fun _ _ _ _ _ _ _ ⟨_, _, h⟩ => nomatch h⟩,
    ⟨fun _ _ ⟨_, h⟩ => (nomatch h), nofun, nofun, fun _ _ _ _ ⟨_, h⟩ => (nomatch h), fun _ _ _ ⟨_, h⟩ => (nomatch h), nofun, nofun,
      ⟨∅, ∅, fun _ _ ⟨_, h⟩ => (nomatch h), le_rfl, le_rfl, Nat.zero_le _, Nat.zero_le _⟩, fun _ _ h => (nomatch h.2),
      fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, nofun, ⟨∅, rfl, nofun⟩, ?_, rfl, fun _ _ ⟨_, h⟩ => (nomatch h), nofun⟩,
    fun _ _ h => (nomatch h.2), fun _ _ _ _ _ h => (nomatch h.2), fun _ _ => .inl ⟨rfl, fun _ => rfl⟩, fun _ => rfl⟩,
    fun _ _ => ⟨nofun, nofun, nofun, nofun, fun _ _ _ _ ⟨_, _, h⟩ => nomatch h⟩⟩
  rw [show (said (down g (start Q C s).1.log)).tried = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, h, _⟩ => none _ _ _ h, Set.encard_empty]
  exact zero_le

theorem second : Second := fun g Q C A hQ => by
  unfold wins Core.game
  rw [Hop.play_on]
  refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
  suffices ∀ p : Prog (Move (scheme Q)) Move.Reply (Forgery τ), fixed g ((p.via (toMiddle g Q)).serve (model g Q).answer
      ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨s, default, default, 0⟩), .init _⟩ >>= fun r => (model g Q).bearing.unanswered 4 r.1 r.2) True ≤
    fixed g (((fun r : Forgery τ × _ => (r.1.msg, r.1.sig)) <$> (p.via (toShadow Q)).serve (capped (shadow Q) Q).answer (start Q C s).1).serve
      (Core.answer Q) (start Q C s).2 >>= fun r => Core.wins r.1 r.2.1) true from this _
  intro p
  obtain ⟨a, b⟩ := match_run (g := g) hQ p (fine_start (Q := Q) C s)
  have e : (start Q C s).mid g = ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨s, default, default, 0⟩), .init _⟩ := by
    simp only [Both.mid, start, down, List.map_map]; rfl
  rw [e] at a
  rw [fix_bind, ← a, fix_bind, PMF.bind_map]
  change _ ≤ ((srv g Q _ _).bind _) true
  rw [srv_map, PMF.bind_map]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases c : srv g Q ((p.via (toShadow Q)).serve (capped (shadow Q) Q).answer (start Q C s).1) (start Q C s).2 r = 0
  · simp only [c, zero_mul, le_refl]
  refine mul_le_mul_right ?_ _
  have F := b r c
  by_cases ok : (down g r.1.2.log).Born r.1.1.origin ∧ (model g Q).New (down g r.1.2.log) (down g r.1.2.log).Answered true 4 r.1.1
  · obtain ⟨key, new⟩ := fresh_of F.log F.inv ok.1 ok.2
    simp only [comp_apply, Model.unanswered, Model.forged, Model.valid, Core.wins, show r.2.1.key = _ from key, Option.elim, fix_bind, fix_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _) _
    simp only [PMF.pure_apply]
    split_ifs with x y
    · rfl
    · exact absurd (decide_eq_true ⟨(of_eq_true x.symm).1.1, new⟩).symm y
    all_goals exact zero_le
  · simp only [comp_apply, Model.unanswered, Model.forged, Model.valid, fix_bind, fix_pure, PMF.bind_bind, PMF.pure_bind]
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun v => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun u =>
      mul_eq_zero_of_right _ ?_)) zero_le
    exact (PMF.pure_apply ..).trans (if_neg fun x => ok ⟨(of_eq_true x.symm).1.2.1, Common.Threshold.Refused.Proof.new_bearing.1 (of_eq_true x.symm).2⟩)
end Block.Sets.Middle.OnCore

namespace Block.Sets
open Common Common.Threshold Moulin Classical
attribute [local instance] MoulinTracked.Signer.lines18
theorem toCore_holds : ToCore := fun Q C A hQ => by
  have (z : IdealSigner.Oracle) : Countable z.Answer := by cases z <;> infer_instance
  let p := (model Q).game C ((model Q).bearing.unanswered 4) A
  have flip {P : PMF Prop} : (P.map fun x => decide x) true = P True := by
    rw [PMF.map_apply]
    exact (tsum_eq_single True fun x n => if_neg fun (e : true = decide x) => n (eq_true (of_decide_eq_true e.symm))).trans (by simp)
  have h := Hop.lazy_le IdealSigner.Oracle.law ((fun x => decide x) <$> p) ((Core.game Q).play (toCore Q C A)) (pure false) 1 0 fun g => by
    rw [Middle.OnCore.fix_map, flip, one_mul, add_zero]
    exact ((Middle.first g Q C A).trans (Middle.OnCore.second g Q C A hQ)).trans le_self_add
  have m : lazy IdealSigner.Oracle.law ((fun x => decide x) <$> p) (fun _ => none) =
      (lazy IdealSigner.Oracle.law p fun _ => none).map fun x => decide x := by rw [← Env.law_random, ← Env.law_random, Env.law_map]
  have z : lazy IdealSigner.Oracle.law (pure false : Prog _ _ Bool) (fun _ => none) true = 0 := by
    show PMF.pure false true = 0
    simp
  rw [m, flip, z, one_mul, add_zero, add_zero] at h
  rw [Hop.chance_law _ _ rfl, forgery, Model.adv, Env.Pr, Env.law_random]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
end Block.Sets
