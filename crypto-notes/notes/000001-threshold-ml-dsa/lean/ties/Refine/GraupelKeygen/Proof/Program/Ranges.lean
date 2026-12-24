import Refine.GraupelKeygen.Proof.Program.Rows
import Refine.GraupelKeygen.Proof.Program.Gadgets
import Refine.GraupelKeygen.Proof.Program.Points
import Refine.GraupelKeygen.Proof.Program.Start
/-! # Rounds 9 and 10, and the last call -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable [graupel_keygen.Ext] (R : Prog.Run)
/-- From round 9 on the steps on the keys only count the round. -/
theorem no_key_steps {s : graupel_keygen.program.Secrets} {p} (h : 5 < s.round.val) :
    graupel_keygen.program.Secrets.key_steps s p = ok (.Ok (), s, p) := by
  unfold graupel_keygen.program.Secrets.key_steps
  obtain ⟨k, e⟩ : ∃ k, s.round.val = k + 6 := ⟨s.round.val - 6, by omega⟩
  have n : ¬ s.round ≤ 3#usize := by scalar_tac
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair, if_neg n]
theorem stage_last {s p} (a : Inv R p 18 s) :
    graupel_keygen.program.Secrets.stage s p ⦃ y => y.1 = .Ok false ∧ y.2.2 = p ∧ y.2.1.sets = s.sets ⦄ := by
  have r := a.round
  unfold graupel_keygen.program.Secrets.stage
  refine spec_bind (Pl.add_is (n := 15) (by simp; omega) (by norm_num)) fun i hi => ?_
  rw [no_key_steps (by simp [hi])]
  have c1 : 2#usize ≤ i := by scalar_tac
  have c2 : ¬ i ≤ 6#usize := by scalar_tac
  have c3 : 9#usize ≤ i := by scalar_tac
  have c4 : ¬ i ≤ 13#usize := by scalar_tac
  simp only [bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hi, if_pos c1, if_neg c2, if_pos c3, if_neg c4]
  exact spec.ret ⟨rfl, rfl, rfl⟩
theorem stage9 : Stage R 9 := fun s p st w a => by
  have r := a.round
  have hp : before 9 ++ [.range 4] <+: order := before_prefix (n := 10) (by omega)
  unfold graupel_keygen.program.Secrets.stage
  refine spec_bind (Pl.add_is (n := 6) (by simp; omega) (by norm_num)) fun i hi => ?_
  rw [no_key_steps (by simp [hi])]
  have c1 : 2#usize ≤ i := by scalar_tac
  have c2 : i ≤ 6#usize := by scalar_tac
  have c3 : ¬ i = 2#usize := by scalar_tac
  simp only [bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hi, if_pos c1, if_pos c2, if_neg c3]
  refine spec_bind (round_spec st hp rfl (a.ranges.ready (w (by omega))) (J := 1) (by omega) ?_ (by simp) rfl ?_ a.squares
    (blind_eq hp) (by decide +kernel) (by norm_num)) ?_
  · simp only [Nat.reduceLeDiff, if_false, List.forall_mem_map]
    exact fun c _ => segments_length _ _ _ (by simp [digits]) (by omega)
  · intro i hi
    have : i < 6 := hi
    simp [value, joins, this]
  rintro ⟨C, q, m⟩ ⟨g, hC, hm⟩
  have b := a.mono g.later
  refine spec.ret ⟨rfl, g.weaken (by norm_num), { b with
    round := by simp [hi], sets := b.sets.frame (ms := [.range 4]) (by simp), squares := hm, start := nofun, trits := by omega
    cubes := nofun, locks := nofun, mirror := nofun, points := nofun, good := nofun, chosen := by omega, ranges := ?_
    pairs := fun _ => b.pairs (by omega), gram := fun _ => b.gram (by omega), norm := fun _ => b.norm (by omega) }⟩
  exact hC
theorem stage10 : Stage R 10 := fun s p st w a => by
  have r := a.round
  have hp : before 10 ++ [.good] <+: order := before_prefix (n := 11) (by omega)
  have cv : graupel_keygen.program.CANDIDATES.val = 6 := by unfold graupel_keygen.program.CANDIDATES; rfl
  have rs := a.ranges.ready (w (by omega))
  unfold graupel_keygen.program.Secrets.stage
  refine spec_bind (Pl.add_is (n := 7) (by simp; omega) (by norm_num)) fun i hi => ?_
  rw [no_key_steps (by simp [hi])]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hi]
  unfold graupel_keygen.program.Tests.open_ranges graupel_keygen.program.Tests.open_ranges_loop
  simp only [bind_assoc]
  refine spec_bind (index_loop _ (fun t (v : alloc.vec.Vec U32) => v.val.length = t ∧ ∀ c < t,
      Is R p v.val[c]! (value R.vals .good c) ∧ Rdy p v.val[c]!.val)
    (fun y => y.1 = s.tests ∧ y.2.val.length = 6 ∧ ∀ c < 6, Is R p y.2.val[c]! (value R.vals .good c) ∧ Rdy p y.2.val[c]!.val)
    _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro t it it' v ht e ⟨h1, h2⟩
    have ht : t.val < 6 := cv ▸ ht
    simp only [graupel_keygen.program.Tests.open_ranges_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (result_spec rs (x := ranges R.vals t 5) (by simp [ht]) (segments_length _ _ _ (by simp [digits]) le_rfl)) fun x hx => ?_
    refine spec_bind (Pl.push_is _ _ (by omega)) fun v' hv => spec.ret ⟨v', rfl, by simp [hv, h1], fun c hc => ?_⟩
    rw [hv, Pl.bang_push, h1]
    split_ifs with q
    · subst q; exact ⟨hx.1, hx.2 trivial⟩
    · exact h2 c (by omega)
  · rintro it it' v e ⟨h1, h2⟩
    simp only [graupel_keygen.program.Tests.open_ranges_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, rfl, cv ▸ h1, cv ▸ h2⟩
  rintro ⟨t, v⟩ ⟨rfl, h1, h2⟩
  change _root_.Bind.bind (_root_.Bind.bind _ _) _ ⦃ _ ⦄
  rw [LawfulMonad.bind_assoc]
  refine spec_bind (list_at st.good (l := v.deref) (n := 6) (a := fun c => v.val[c]!.val) (by simpa using h1) (fun i _ => by simp)
    (fun c hc => (h2 c hc).1.1) (st.room (by norm_num))) ?_
  rintro ⟨u, q⟩ ⟨l, hu⟩
  have g := st.quiet l.quiet
  change _root_.Bind.bind (_root_.Bind.bind _ _) _ ⦃ _ ⦄
  rw [LawfulMonad.bind_assoc]
  refine spec_bind (show_line g.st0 hp (fun _ => rfl) (hu.has fun c hc => ((h2 c hc).1.mono g.later).2)
    (fun c hc => by rw [hu.len] at hc; rw [hu.wire c hc]; exact g.later.rdy _ (h2 c hc).1.1 (h2 c hc).2) (by norm_num [Line.len])) ?_
  rintro ⟨o, q'⟩ ⟨g', f, -⟩
  have G : Go R p q' (before 10) [.good] (total (before 10)) (2 ^ 26 * 10) (7 + 7) := g.trans (ms := []) (by rw [List.append_nil]; exact g')
  have b := a.mono G.later
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  exact spec.ret ⟨rfl, G.weaken (by norm_num), { b with
    round := by simp [hi], sets := b.sets.frame (ms := [.good]) (by simp), squares := b.squares, start := nofun, trits := by omega
    cubes := nofun, locks := nofun, mirror := nofun, points := nofun, good := fun _ => f, chosen := by omega, ranges := b.ranges
    pairs := fun _ => b.pairs (by omega), gram := fun _ => b.gram (by omega), norm := fun _ => b.norm (by omega) }⟩
end Refine.GraupelKeygen.Program
