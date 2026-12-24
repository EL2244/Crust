import Refine.MoulinHelpedSealed.ChosenMoves.Roles
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Named
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Says
import Refine.MoulinHelpedSealed.Proof.Roles
/-! # The other role, another sharing and another request are refused at each seat -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.Helped.Sign Aeneas.Std.WP
variable {G : Setup}
/-- At each seat that the mirror of the proof relates to the game on bytes, the call of the other role refuses a ready batch. -/
theorem seated_role (M : Machine G) (b : Wallet G) (At Mv) (e : MoulinHelpedSealed.Seat G) {kept} (a) (h : M.Seated b At Mv (.using e kept) a) (bt phases) (hs : e.stands = .ready bt phases)
    (u m : Slice U8) (l1 : u.val.length < 2 ^ 60) (l2 : m.val.length < 2 ^ 60) :
    (if decide (M.i ∉ e.t.signers) then moulin_helped.deposit.Ready.sign_long (X := M.X.ext) else moulin_helped.deposit.Ready.help_long (X := M.X.ext)) bt u m = .ok (.Err .Task, bt) := by
  obtain ⟨d, -⟩ | ⟨S, key, K, nm, z, -, -, -, -, -, v, -⟩ := h
  · rw [hs] at d; cases d
  obtain ⟨s1, -, -, hr⟩ := v
  rw [hs] at hr
  obtain ⟨H, c, pp, h, -⟩ | ⟨-, gone⟩ := hr
  · obtain ⟨cc, ecc, hcc⟩ := Refine.Helped.Short.wraps.among h.code
    have role : decide (M.i ∈ a.proc.t.signers) = cc := Bool.eq_iff_iff.2 (by rw [hcc, h.party.2, h.task.2, Online.after_signers]; simp [Machine.under])
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (by_role (X := M.X) (Q := fun r => r = (.Err .Task, bt)) u m (decide (M.i ∉ e.t.signers)) cc ecc
      (let ⟨_, r, _⟩ := h.code; r.batch.toLoaded.party) (fun z => absurd (z.trans role.symm) (by rw [s1]; simp)) fun _ => rfl)
    exact hv ▸ ev
  · obtain ⟨v, ev, hv⟩ := spec_imp_exists ((erased_spec (X := M.X) gone).1 u m (decide (M.i ∉ e.t.signers)) l1 l2)
    exact hv ▸ ev
theorem role_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : OneRole := fun G α X e e' seed hedge spare A hT => by
  intro pk state
  let u : (z : Spare G) → Spare.Ans G z := fun | .inl x => e x | .inr x => e' x
  obtain ⟨At, Mv, l₁, l₂, all⟩ := parts_at us mk mv hT u seed hedge spare
  rw [Keys.outer_avg, Keys.outer_avg, lift_eq, show spared X e e' = tab X u from funext fun z => by rcases z with _ | _ | _ | _ <;> rfl]
  refine le_of_eq_of_le (congrArg (fun u => avg (lawWith _ (A u) _) _) (funext fun i => ?_))
    (simulates (At := At) (Mv := Mv) wp l₁ l₂ (fun i n k m => (all i n k m).1) (fun i n k m => (all i n k m).2) _ (fun y => ?_) (fun a c t => ?_)
      (fun a w c h => ?_) _ _ ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i m => ?_⟩, ?_, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩)
  · dsimp only; split_ifs <;> rfl
  · split_ifs <;> simp
  · exact (if_pos t).ge
  · refine (if_neg fun ⟨i, p, s, _, b, phases, y, m, hp, hs, l₃, l₄, ne⟩ => ne ?_).trans_le zero_le
    have at0 := (h.desks i).procs p
    rw [show (w.bench i).procs p = _ from hp] at at0
    generalize (c.state i).1.1.2.procs p = q at at0
    cases at0 with
    | some v => exact seated_role _ _ _ _ s _ v b phases hs y m l₃ l₄
  · simpa [Log.Corrupt] using m
  · simp [seen, asRead, RealKem.plain, List.map_map, Function.comp_def]
/-- At each such seat, the calls on key files act only on a share and a request that fit the batch. -/
theorem seated_files (M : Machine G) (b : Wallet G) (At Mv) (e : MoulinHelpedSealed.Seat G) {share} (a) (h : M.Seated b At Mv (.using e (some share)) a) (bt phases)
    (hs : e.stands = .ready bt phases) (x : committee.Share) (y old : Slice U8) (ly : y.val.length < 2 ^ 60) : letI := M.X.ext
    ¬ (Handles bt (moulin_helped.deposit.Ready.sign_own_file bt y x old) ∧ ¬ Suited M.X bt share x y old 1 ∨
      (Handles bt (moulin_helped.long_file.Ready.sign_own_file_long bt y x old) ∨ Handles bt (moulin_helped.long_file.Ready.help_own_file_long bt y x old)) ∧
        ¬ Suited M.X bt share x y old 2 ∨ bt.dropped = false ∧
      Handles bt ((if M.i ∈ e.t.signers then moulin_helped.long_file.Ready.help_own_file_long else moulin_helped.long_file.Ready.sign_own_file_long) bt y x old)) := by
  obtain ⟨d, -⟩ | ⟨S, key, K, nm, z, ht, -, -, -, g, v, ⟨_, ⟨⟩, hx⟩, -, -, -, pg, pn⟩ := h
  · rw [hs] at d; cases d
  have hr := v.2.2.2
  rw [hs] at hr pn
  have mx : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, g.suits.wide]
  obtain ⟨t, gr, wide⟩ : ∃ t : MoulinHelped.Task G, Refine.Helped.GroupIs bt.batch.ch.group t ∧ 2 * bt.batch.ch.group.f.val < bt.batch.ch.group.old.val.length := by
    obtain ⟨H, c, pp, h, -⟩ | ⟨-, gone⟩ := hr
    · obtain ⟨_, r, -⟩ := h.code; exact ⟨_, r.batch.ch.group, r.batch.toLoaded.wide⟩
    · exact ⟨_, pg _ _ hs gone.1, gone.2.2.1.2.2⟩
  have low : 1 ≤ bt.batch.ch.group.f.val := gr.f ▸ gr.sound.olds_pos.2
  obtain ⟨_, own, rfl⟩ := spec_imp_exists ((hx.shared.2.1.indexed g.suits.laid).hash_spec M.X)
  have fits {k u} := fits_of (X := M.X) (r := bt) (x := x) (old := old) (k := k) (u := u) mx ly (by omega) own
    (pn.trans (Prod.ext (Refine.Helped.bytes_arr64 _).symm hx.shared.1.symm))
  have long {z} (e : moulin_helped.long_file.Ready.own_long (X := M.X.ext) bt y x old = .ok z) (n : z ≠ (.Err .Task, bt)) : Suited M.X bt share x y old 2 :=
    let ⟨⟨_, a⟩, s⟩ := (own_long_cases e).resolve_left n; (show byte moulin_helped.deposit.LONG = 2 by unfold moulin_helped.deposit.LONG; rfl) ▸ fits a s
  rintro (⟨⟨z, e, n⟩, no⟩ | ⟨⟨z, e, n⟩ | ⟨z, e, n⟩, no⟩ | ⟨live, z, ez, n⟩)
  rotate_left 3
  · obtain ⟨H, c, pp, h, -⟩ | ⟨-, gone⟩ := hr
    swap; · rw [gone.1] at live; cases live
    obtain ⟨cc, ecc, hcc⟩ := Refine.Helped.Short.wraps.among h.code
    have role : M.i ∈ e.t.signers ↔ cc = true := by rw [hcc, h.party.2, h.task.2, Online.after_signers, v.1]; simp [Machine.under]
    refine n (Result.ok_injective (ez.symm.trans ?_))
    split
    · obtain rfl := role.1 ‹_›
      simp only [moulin_helped.long_file.Ready.help_own_file_long, ecc, bind_tc_ok, not_true_eq_false, decide_false, req_false, try_err, try_back]
    · obtain rfl : cc = false := Bool.eq_false_iff.2 (mt role.2 ‹_›)
      simp only [moulin_helped.long_file.Ready.sign_own_file_long, ecc, bind_tc_ok, req_false, try_err, try_back]
  all_goals refine no ?_
  · obtain ⟨_, a, f⟩ := (own_cases e).resolve_left n
    exact (show byte moulin_helped.deposit.SHORT = 1 by unfold moulin_helped.deposit.SHORT; rfl) ▸ fits a ((filed_cases f).resolve_left n)
  · unfold moulin_helped.long_file.Ready.sign_own_file_long at e
    obtain ⟨c, -, e⟩ := Refine.HelpedLayer.of_bind e
    cases c <;> simp only [req_true, req_false, try_ok, try_err, try_back, bind_tc_ok] at e
    exacts [absurd (Result.ok_injective e).symm n, long e n]
  · unfold moulin_helped.long_file.Ready.help_own_file_long at e
    obtain ⟨c, -, e⟩ := Refine.HelpedLayer.of_bind e
    cases c <;> simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, decide_true, decide_false, req_true, req_false, try_ok, try_err, try_back, bind_tc_ok] at e
    exacts [long e n, absurd (Result.ok_injective e).symm n]
theorem sharing_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : OneSharing := fun G α X e e' seed hedge spare A hT => by
  intro pk state
  let u : (z : Spare G) → Spare.Ans G z := fun | .inl x => e x | .inr x => e' x
  obtain ⟨At, Mv, l₁, l₂, all⟩ := parts_at us mk mv hT u seed hedge spare
  rw [Keys.outer_avg, Keys.outer_avg, lift_eq, show spared X e e' = tab X u from funext fun z => by rcases z with _ | _ | _ | _ <;> rfl]
  refine le_of_eq_of_le (congrArg (fun u => avg (lawWith _ (A u) _) _) (funext fun i => ?_))
    (simulates (At := At) (Mv := Mv) wp l₁ l₂ (fun i n k m => (all i n k m).1) (fun i n k m => (all i n k m).2) _ (fun y => ?_) (fun a c t => ?_)
      (fun a w c h => ?_) _ _ ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i m => ?_⟩, ?_, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩)
  · dsimp only; split_ifs <;> rfl
  · split_ifs <;> simp
  · exact (if_pos t).ge
  · refine (if_neg fun ⟨i, p, s, share, b, phases, x, y, old, hp, hs, ly, bad⟩ => ?_).trans_le zero_le
    have at0 := (h.desks i).procs p
    rw [show (w.bench i).procs p = _ from hp] at at0
    generalize (c.state i).1.1.2.procs p = q at at0
    cases at0 with
    | some v => exact seated_files _ _ _ _ s _ v b phases hs x y old ly bad
  · simpa [Log.Corrupt] using m
  · simp [seen, asRead, RealKem.plain, List.map_map, Function.comp_def]
end Refine.MoulinHelpedSealed.ChosenMoves
