import Rime.BoundSessions.Witness.Run
import Rime.BoundSessions.Witness.Same
import Rime.BoundSessions.Witness.Sessions.All
import Rime.Proof.Bound.Fit
open Rime.Bound Shared.Games.Lifted.OneH.Live
namespace Rime.BoundSessions.Live
export Rime.Live (group0 honest mem_map take_zero vk0)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model
export Rime.Model (Tests setting Log)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Wit
export Rime.Witness (Rowed W0 at' counts encoded group0 hinted_none hinted_one honest mu out pts shift_small u vk0 zero_small)
end Rime.BoundSessions.Model.Wit
namespace Rime.BoundSessions.Model.Wit

end Rime.BoundSessions.Model.Wit
namespace Rime.BoundSessions.Bound
export Rime.Bound (after_caps layered layered_shadow mass_one one opened pos_counted script_calls)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos tally_in tally_out)
open Rime.Live.Sign (chal byte msgOf)
open Rime.Live.Sign.M (F)
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {x : Tests} (S : SignerSet (setting ρ (W0 C h)))
def moves (c : Act ρ (W0 C h)) : Moves ρ (W0 C h) := (members S).map fun i => asMove c (at' C i)
def opened (b : Bool) : Moves ρ (W0 C h) := moves S (offers 0) ++ (moves S (commits 0 1 S) ++ moves S (reveals 0 S b 0))
theorem within (hh : h ∉ C) {K} {L : Log ρ (W0 C h)} (least) (a : L.countP (isOffer ·.2.2) ≤ 2 * ρ.t)
    (b : L.countP (isCommit ·.2.2) ≤ ρ.t) (c : ∀ gid j S con m, (gid, j, .bind S con m) ∈ L → con = 0) :
    Within (counts ρ) least (now K L) := by
  refine ⟨by simpa [now, keyState, st, _root_.Rime.BoundSessions.Model.Wit.stage, counts, honest] using (List.length_filter_le _ _).trans List.length_finRange.le,
    ⟨h, hh, .inr rfl, ?_⟩,
    (List.countP_congr fun ⟨_, _, n⟩ _ => by cases n <;> exact Iff.rfl).trans_le a, fun gid => ⟨?_, ?_⟩⟩
  · have := List.nodup_iff_count_le_one.1 ((List.nodup_finRange ρ.n).filter (· ∉ C)) h
    simpa [now, keyState, st, _root_.Rime.BoundSessions.Model.Wit.stage, counts, honest, List.countP_map, comp_def, List.count, BEq.beq] using this
  · refine le_trans ?_ b
    rw [under, List.countP_map]
    exact (List.Sublist.countP_le List.filter_sublist).trans_eq (List.countP_congr fun ⟨_, _, n⟩ _ => by cases n <;> exact Iff.rfl)
  · refine card_le_one.2 fun u m v m' => ?_
    have z (u) (m : u ∈ sessionIds (under (G := setting ρ _) L gid)) : u = 0 := by
      obtain ⟨⟨j, n⟩, d, e⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 m)
      cases n <;> cases e
      exact c _ _ _ _ _ (mem_under.1 d)
    exact (z u m).trans (z v m').symm
theorem within_bound (hh : h ∉ C) {K} (least b) : Within (counts ρ) least (now K (bound S b)) ∧
    Within (counts ρ) least (now K (notes S (signs 0 b 0) ++ bound S b)) := by
  have := members_le S
  have a (c) : (notes S c).countP (fun e : Dig × Fin ρ.n × Note (setting ρ (W0 C h)) => isOffer e.2.2) = _ := count_notes S c isOffer
  have a' (c) : (notes S c).countP (fun e : Dig × Fin ρ.n × Note (setting ρ (W0 C h)) => isCommit e.2.2) = _ := count_notes S c isCommit
  have b₁ : (bound S b).countP (isOffer ·.2.2) ≤ 2 * ρ.t := by
    rw [bound, List.countP_append, List.countP_append, List.countP_append, a, a, a]
    simp [offers, commits, reveals, List.countP_cons, isOffer]; omega
  have b₂ : (bound S b).countP (isCommit ·.2.2) ≤ ρ.t := by
    rw [bound, List.countP_append, List.countP_append, List.countP_append, a', a', a']
    simp [offers, commits, reveals, List.countP_cons, isCommit]; omega
  refine ⟨within hh least b₁ b₂ ?_, within hh least ?_ ?_ ?_⟩
  · simp +contextual [bound, mem_notes, offers, commits, reveals]
  · rw [List.countP_append, a]; simpa [signs, isOffer] using b₁
  · rw [List.countP_append, a']; simpa [signs, isCommit] using b₂
  · simp +contextual [bound, mem_notes, offers, commits, reveals, signs]
theorem go_session (hρ : Rowed ρ) (b) : ∃ K K', Go x (keyState C h _) (opened S b) (now K (bound S b)) ∧
    Go x (keyState C h _) (opened S b ++ moves S (signs 0 b 0)) (now K' (notes S (signs 0 b 0) ++ bound S b)) := by
  have n := members_nodup S; have m := fun i => (mem_members S (i := i)).1
  obtain ⟨K₁, g₁, e₁, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2, step_offer i empty 0⟩) (fun _ => empty) [] fun _ _ => rfl
  obtain ⟨K₂, g₂, e₂, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2, step_commit i hρ 1 (update_self ..) (m i hi).1⟩) K₁ _ e₁
  obtain ⟨K₃, g₃, e₃, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2,
    step_reveal i b 0 (update_self ..) (m i hi).1 rfl⟩) K₂ _ e₂
  obtain ⟨K₄, g₄, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2,
    step_sign i hρ 0 (update_self ..) fun _ _ => take_zero ..⟩) K₃ _ e₃
  exact ⟨K₃, K₄, g₁.append (g₂.append g₃), (g₁.append (g₂.append g₃)).append g₄⟩
theorem mem_moves {c i} (hi : i ∈ members S) : asMove c (at' C i) ∈ moves S c := List.mem_map.2 ⟨i, hi, rfl⟩
theorem is_opened {K L b l} {P : (Fin ρ.n → Fin ρ.n → B 80) → Fin ρ.n → ℕ → Dig → Prop}
    (e : ∀ j ∈ members S, P 0 j (at' C j) (u 0)) :
    Opened (keyPlay C h _ ++ (opened S b ++ l)) (now K L) (group0 C h _) S [] (msgOf b) P := by
  refine ⟨fun _ => u 0, 0, 0, 0, fun j a n => ?_⟩
  have m := (mem_members S).2 ⟨a, n⟩
  have k {c} (q : c ∈ opened S b) : c ∈ keyPlay C h _ ++ (opened S b ++ l) := List.mem_append_right _ (List.mem_append_left _ q)
  refine ⟨at' C j, _, 0, u 1, 0, _root_.Rime.BoundSessions.Model.Wit.proc0 n, rfl, k (List.mem_append_left _ (mem_moves S m)),
    k (List.mem_append_right _ (List.mem_append_left _ (mem_moves S m))), ?_, e j m⟩
  rw [show ∑ i ∈ S.1, (0 : Fin ρ.n → Masked.Wraps ρ) i = 0 from sum_const_zero]
  exact k (List.mem_append_right _ (List.mem_append_right _ (mem_moves S m)))
theorem is_answered {K L b} (k) : Answered (keyPlay C h _ ++ (opened S b ++ moves S (signs 0 b 0))) (now K L) (group0 C h _) S [] (msgOf b) k 0 :=
  is_opened S fun j m => ⟨_, 0, _, fun _ _ _ => (take_tag (ρ := ρ) j).symm, List.mem_append_right _ (List.mem_append_right _ (mem_moves S m)), rfl⟩
theorem in_signed {K b b' gid j n} (a : (j, n) ∈ under (G := setting ρ _) (now K (notes S (signs 0 b' 0) ++ bound S b)).log gid) :
    n = .answer 0 (pts ρ b') ∨ n = .bind S 0 (format [] (msgOf b)) ∨ n = .offer ∨ n = .commit :=
  (List.mem_append.1 (mem_under.1 a)).imp (fun a => List.mem_singleton.1 ((mem_notes S).1 a).2.2) (in_bound S)
variable (few : #C < ρ.t)
include few
theorem is_bound {K b L y z} : ¬ Unbound (now K (L ++ bound S b)) (group0 C h _) (out C h b y) z := fun n =>
  let ⟨j, m⟩ := members_some S few
  n j S 0 (mem_under.2 (List.mem_append_right _ (List.mem_append_left _ ((mem_notes S).2 ⟨rfl, m, List.mem_singleton.2 rfl⟩))))
theorem released (hρ : Rowed ρ) {K b f y} : Unreleased (now K (notes S (signs 0 b 0) ++ bound S b)) (group0 C h _) f y ↔ y ≠ mu b ++ w1Encode 0 := by
  obtain ⟨i, m⟩ := members_some S few
  refine not_congr ⟨fun ⟨S', con, k, ⟨j, msg, a⟩, e⟩ => ?_, ?_⟩
  · obtain rfl : S' = S := by rcases in_signed S a with e | e | e | e <;> cases e; rfl
    obtain ⟨p, a, e⟩ := e i ((mem_members _).1 m).1 ((mem_members _).1 m).2
    rcases in_signed _ a with a | a | a | a <;> cases a
    obtain ⟨_, -, e⟩ := List.mem_map.1 e; exact (Prod.mk.inj e).2.symm
  · rintro rfl
    refine ⟨S, 0, 0, ⟨i, _, mem_under.2 (List.mem_append_right _ (List.mem_append_left _ ((mem_notes S).2 ⟨rfl, m, List.mem_singleton.2 rfl⟩)))⟩,
      fun j a n => ⟨_, mem_under.2 (List.mem_append_left _ ((mem_notes S).2 ⟨rfl, (mem_members S).2 ⟨a, n⟩, List.mem_singleton.2 rfl⟩)),
        List.mem_map.2 ⟨⟨0, hρ.pos⟩, List.mem_finRange _, rfl⟩⟩⟩
theorem unsigned {K b f y} : Unreleased (now K (bound S b)) (group0 C h _) f y := fun ⟨S', con, k, ⟨j, msg, a⟩, e⟩ => by
  obtain ⟨i, m⟩ := members_some S few
  obtain rfl : S' = S := by rcases in_bound S (mem_under.1 a) with e | e | e <;> cases e; rfl
  obtain ⟨p, a, -⟩ := e i ((mem_members _).1 m).1 ((mem_members _).1 m).2
  rcases in_bound _ (mem_under.1 a) with a | a | a <;> cases a
omit few
theorem lives : Lives := each_of fun ρ hρ C h few hh Φ g fo x S least => by
  obtain ⟨-, K, -, go⟩ := go_session (x := x) S hρ false
  obtain ⟨y, d⟩ := encoded false shift_small (η := fun _ => false) (by simp)
  exact ⟨_, _, reach_pos hρ fo go d shift_small ⟨keyed_key rfl, ⟨⟨0, hρ.pos⟩, 0, 0, _, is_answered S _, d, by simp⟩, is_bound S few,
    by rw [released S few hρ, hinted_none]; simp⟩ (within_bound S hh least false).2⟩
theorem wins : Wins := each_of fun ρ hρ C h few hh Φ g fo x S => by
  obtain ⟨K', K, go', go⟩ := go_session (x := x) S hρ false
  obtain ⟨y, d⟩ := encoded true zero_small (η := fun _ => false) (by simp)
  obtain ⟨y', d'⟩ := encoded false zero_small (η := fun _ => false) (by simp)
  obtain ⟨y'', d''⟩ := encoded false zero_small (η := fun i => i = 0) (by simp [filter_eq'])
  refine ⟨fun least => ⟨_, _, reach_pos hρ fo go d zero_small ⟨keyed_key rfl, ⟨_, _, ⟨0, hρ.pos⟩, _, is_answered S _⟩, ?_, ?_⟩
      (within_bound S hh least false).2⟩,
    fun least => ⟨_, _, reach_pos hρ fo go' d' zero_small ⟨keyed_key rfl, ?_, ?_, is_bound S few (L := []), unsigned S few⟩
      (within_bound S hh least false).1⟩,
    fun least => ⟨_, _, reach_pos hρ fo go d'' zero_small ⟨keyed_key rfl, ⟨⟨0, hρ.pos⟩, _, is_answered S _⟩, is_bound S few, ?_,
      mu false ++ w1Encode 0, by simp [-List.reduceReplicate], by rw [released S few hρ]; simp⟩ (within_bound S hh least false).2⟩⟩
  · intro j S' con a
    rcases in_signed S a with e | e | e | e <;> cases e
  · rw [released S few hρ]; exact fun e => absurd (congrArg (·.headD 0) e) (by decide)
  · simpa [out] using is_opened S (l := []) fun _ _ => trivial
  · intro m hd sds t r a
    simp [key_bare, opened, moves, asMove, offers, commits, reveals] at a
  · rw [released S few hρ]; exact fun e => hinted_one (encodings.2.1 (List.append_cancel_left e))
theorem met : Met := by
  refine ⟨⟨⟨2, 2, 1⟩, le_rfl, le_rfl, by norm_num, le_rfl⟩, fun _ _ => ⟨⟨false, true⟩, .inl rfl⟩, .inr rfl,
    each_of fun ρ hρ C h few hh Φ g fo x least weak => ?_⟩
  obtain ⟨y, d⟩ := encoded false zero_small (η := fun _ => false) (by simp)
  obtain ⟨o, a, c⟩ := fo.call
  let l := keyPlay C h (F ρ) ++ []; let p := player Φ l (out C h false y) (vk0 C h _)
  have e (i) : (layered (.inl o) p : QuantumAdversary Φ).shadow i = .ask (.inl o) fun _ => p := layered_shadow _ p i
  have z : p.Calls Sum.isLeft 0 := sender_calls _ _
  have law {Q α : Type} {R : Q → Type} {m : Q → Bool} {q : Prog Q R α} {n} (k : q.Calls m n) : Law.Calls m q n := by
    induction q generalizing n with
    | ret a => trivial
    | draw q f ih => exact fun b _ => ih b (k b)
    | ask x f ih => exact ⟨k.1, fun r => ih r (k.2 r)⟩
  have one (i) : ((layered (.inl o) p : QuantumAdversary Φ).shadow i).Calls Sum.isLeft 1 := e i ▸ ⟨le_rfl, fun _ => z⟩
  have sends : Law.Calls (!Sum.isLeft ·) p (sent Φ l).length := by
    have back {Q α β γ : Type} {R : Q → Type} {m : Q → Bool} (f : α → β) (f' : α → γ) (q : Prog Q R α) (n) :
        Law.Calls m (f <$> q) n → Law.Calls m (f' <$> q) n := by
      induction q generalizing n with
      | ret a => exact id
      | draw q f ih => exact fun k b m => ih b _ (k b m)
      | ask x f ih => exact fun k => ⟨k.1, fun r => ih r _ (k.2 r)⟩
    exact back _ _ _ _ (script_calls (!Sum.isLeft ·) () (sent Φ l))
  obtain ⟨go, t⟩ := face_goes (x := x) (K := fun _ => empty) (L := []) hρ fo (.nil _)
  have run : Lifted.OneH.Live.Path g (((layered (.inl o) p : QuantumAdversary Φ).shadow (vk0 C h _)).serve (host x Φ) (st0 C h _))
      (out C h false y, now (fun _ => empty) []) :=
    e _ ▸ path_bind (a := (a, st0 C h _)) (path_map c) (sender_path _ _ (vk0 C h _) (goes_host go))
  have last (n) (q : n ≤ 1) : Lifted.OneH.Live.Path g ((final (counts ρ) least weak (out C h false y, n) (now (fun _ => empty) [])).via Φ.text) true := by
    rw [final_eq]
    refine t _ _ _ _ _ _root_.Rime.BoundSessions.Model.Wit.plain_zero (tested_path d zero_small ?_ (within hh least (by simp) (by simp) (by simp)) q)
    cases weak
    · rintro ⟨_, _, _, ⟨_, _, m⟩, -⟩; cases m
    · intro _ _ _ m; cases m
  refine ⟨layered (.inl o) p, (sent Φ l).length,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (law z)⟩⟩,
    fun i => e i ▸ ⟨Nat.zero_le _, fun _ => sends⟩, fun i => law (one i), ⟨pos_counted 1,
      (tools.meets _ _ _ _ _).1 _ 1 fun i => law (one i)⟩, ?_, ?_⟩
  · refine chance_pos fo.support ⟨_, (_, _), fo.first _ first_path, ?_, last 0 (Nat.zero_le _)⟩
    rw [serve_map]; exact path_map_iff.2 ⟨_, run, rfl⟩
  · obtain ⟨n, q⟩ := tally_in (c := Sum.isLeft) run 0
    exact chance_pos fo.support ⟨_, _, fo.first _ first_path, q, last n (by simpa using (tally_out q).2 1 (one _))⟩
theorem claims : Claims := ⟨same, lives, wins, met⟩
end Rime.BoundSessions.Model.Wit
