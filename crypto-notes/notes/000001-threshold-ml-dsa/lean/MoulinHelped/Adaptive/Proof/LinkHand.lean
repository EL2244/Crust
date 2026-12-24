import MoulinHelped.Adaptive.Proof.LinkHandLaw
/-! # The first commit of a resharing -/
open Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open MoulinHelped.Adaptive.Tags (Elt Barred gained)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {a : PrepRun G} {κ : PrepResult G} {l : List KeyState}
  {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

theorem opening_hand (ht : a.transcript.task = .reshare S key ρ) (k) (c : Coins G) :
    Sim.opening w a κ k c = pure ⟨k, a.transcript.task.holders, 0, 0, 0, 0⟩ := by
  unfold Sim.opening
  simp only [ht]
  split <;> rfl
theorem plain_gained (ht : a.transcript.task = .reshare S key ρ) {j : Party G} (hj : j ∉ S) (no of : ℕ) (v ε : Party G → OutputShares) (k : Vals) :
    ((w.due a κ s).plain no of (v + ε)).E j = ((w.due a κ s).plain no of v).E j + fill a.transcript.task j k (ε j) := by
  have e : fill a.transcript.task j k (ε j) = fill a.transcript.task j 0 (ε j) := by
    funext x; rw [ht]; cases x <;> simp only [fill, hj, decide_false]
  rw [e]
  show fill a.transcript.task j _ (_ + (v j + ε j)) = fill a.transcript.task j _ _ + _
  rw [← Tags.fill_add, add_zero, add_assoc]
/-- The sum of an old party stays when its pads carry the change of its weighted point. -/
theorem old_sum (ht : a.transcript.task = .reshare S key ρ) (ok : a.transcript.task.Ok) {j : Party G} (hj : j ∈ S) {K R τ : Vals} {c : Table G}
    (h : padOn (S \ G.corrupt) c j = cut (2 ^ 21, 2 ^ 21) ((if a.transcript.task.IsLeader j then R else 0) - weightIn a.transcript.task.parties j • K)) :
    let φ := fill a.transcript.task j K (gained w a.transcript (Pi.single .keyMask (cat (5912, 2608) R τ)) c j)
    cut (5912, 2608) (weightIn a.transcript.task.parties j • φ .key + φ .pad) = 0 := by
  intro φ
  have new : a.transcript.task.receivers = G.members ρ := by rw [ht]; rfl
  have e : cut (5912, 2608) (if a.transcript.task.IsLeader j then cat (5912, 2608) R τ else 0) = cut (5912, 2608) (if a.transcript.task.IsLeader j then R else 0) := by
    split_ifs
    exacts [cut_cat .., rfl]
  simp only [φ, (fill_gained ht _ _ _ j).2 hj, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (show Output.key ≠ .pad from nofun),
    Pi.single_eq_of_ne (show Output.pad ≠ .key from nofun), add_zero, zero_add]
  rw [World.pads_old _ (new ▸ disjoint_left.1 (hand_seats ok ht).2 hj), show a.transcript.task.holders = S by rw [ht]; rfl, h, cut_plus, cut_cut, min_self, min_self,
    ← cutL_apply _ (_ - _), map_sub, cutL_apply, cutL_apply, e, cut_big (by decide) (by decide), ← cutL_apply _ (_ - _), map_sub, cutL_apply, cutL_apply,
    sub_sub_cancel_left, add_neg_cancel]
variable [Side]
theorem hides_open {C₀ C : Crowd G} {γ : Party G → OutputShares} {δ σ} (hG : G.Ok) (ok : C₀.t.Ok) (ht : C₀.t = .reshare S key ρ) (e : C.t = C₀.t)
    (H : Moves C₀ ρ (fullKey l key.keyNo) (fun r => combineBy r (shareBlock (boxKey l key.keyNo))) δ γ σ)
    (up : ∀ j ∈ G.members ρ \ G.corrupt, C.E j = C₀.E j + γ j)
    (olds : ∀ j ∈ C.t.parties \ G.corrupt, Barred C.base w j ∨ cut (5912, 2608) (weightIn C.t.parties j • γ j .key + γ j .pad) = 0)
    (pin : Side.pin C.no = some δ) (quiet : ∀ j d, s.Tagged j d → ¬ C.Under d) : HidesHand w s C γ key ρ l := by
  obtain ⟨t, fit⟩ := test_shift hG ok ht e (σ := σ) fun j hj => by rw [up j hj, Pi.add_apply, (H.test j hj).1]
  obtain ⟨p0, p1, p3, p4, p7⟩ := H.parts
  obtain ⟨-, -, new, -, r₁⟩ := testers_hand (C := C) (e ▸ ok) (e.trans ht)
  have r : C.r = C₀.r := by rw [r₁, (testers_hand ok ht).2.2.2.2, t, p7, add_zero]
  refine ⟨olds, fun j hj => .inr ?_, σ, fun j hj => ?_, p7, .inr ⟨fun j hj => ?_, p0, by rw [r]; exact p1, by rw [r]; exact H.row, ?_⟩⟩
  · rw [new] at hj
    rw [up j hj, add_sub_cancel_right, e]
    exact (H.first j hj).symm
  · rw [new] at hj; exact (H.test j hj).1
  · rw [new] at hj
    rw [(H.test j hj).2, ← cutL_apply, map_smul, cutL_apply]
    exact congrArg _ (cut_tagsOn_all (cut_boxKey ..))
  · rw [pin]
    refine ⟨fun j d tg u => absurd u (quiet j d tg), ⟨p3, p4⟩, fun f => ?_⟩
    obtain ⟨h2, h5⟩ := H.prod (fit f)
    rw [t, t, t, p0, p3, p4, add_zero, h5]
    exact ⟨h2, by ring⟩
theorem hides_stuck {C : Crowd G} {γ : Party G → OutputShares} (ok : C.t.Ok) (ht : C.t = .reshare S key ρ) (st : Stuck w C)
    (olds : ∀ j ∈ C.t.parties \ G.corrupt, Barred C.base w j ∨ cut (5912, 2608) (weightIn C.t.parties j • γ j .key + γ j .pad) = 0)
    (h : ∀ j ∈ G.members ρ \ G.corrupt, γ j .tagTest = 0 ∧ γ j .pad = 0) : HidesHand w s C γ key ρ l := by
  obtain ⟨-, -, new, -⟩ := testers_hand ok ht
  refine ⟨olds, fun j hj => .inr ?_, 0, fun j hj => ?_, element_zero _, .inl st⟩
  · have out : j ∉ C.t.parties := disjoint_right.1 (disjoint_old_new ok) (mem_sdiff.1 hj).1
    rw [new] at hj
    simp only [handSum, triples, Pi.sub_apply, (h j hj).1, (h j hj).2, sub_zero, if_neg out]
  · rw [new] at hj; rw [(h j hj).1, smul_zero]
theorem hand_law (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (hr : (w.due a κ s).base.sid = a.transcript.sid)
    {no : ℕ} (of : ℕ) (pin : Side.pin no ≠ none) (quiet : ∀ v j d, s.Tagged j d → ¬ ((w.due a κ s).plain no of v).Under d) :
    ∃ (M : OutputShares → Vals) (c : OutputShares → Table G),
    (∀ F : OutputShares → Table G → ℝ≥0∞, avg (w.handed a κ) (fun y => avg (unif (Table G)) (F y)) =
      avg (w.handed a κ) fun y => avg (unif (Table G)) fun π => F (y + Pi.single .keyMask (M y)) (π + c y)) ∧
    ∀ y π, HidesHand w s ((w.due a κ s).plain no of (w.added a κ y π + gained w a.transcript (Pi.single .keyMask (M y)) (c y)))
      (fun j => fill a.transcript.task j (vanishing a.transcript.task.committee j • fullKey l key.keyNo)
        (gained w a.transcript (Pi.single .keyMask (M y)) (c y) j)) key ρ l := by
  obtain ⟨ne, dj⟩ := hand_seats ok ht
  have old : a.transcript.task.parties = S := by rw [ht]; rfl
  have new : a.transcript.task.receivers = G.members ρ := by rw [ht]; rfl
  have out {j} (hj : j ∈ G.members ρ \ G.corrupt) : j ∉ S := fun c => disjoint_left.1 dj c (mem_sdiff.1 hj).1
  have hX : cut (5912, 2608) (fullKey l key.keyNo) = fullKey l key.keyNo := cut_tagsOn_all (cut_boxKey ..)
  obtain ⟨R, hR⟩ : ∃ R, R = if w.Doomed a.transcript then 0 else fullKey l key.keyNo := ⟨_, rfl⟩
  obtain ⟨co, co0, hco⟩ := Tags.table_of (S := S \ G.corrupt) sdiff_disjoint (old ▸ honest_nonempty hG ok) (Barred (w.due a κ s).base w)
    (fun j => (if a.transcript.task.IsLeader j then R else 0) -
      weightIn a.transcript.task.parties j • vanishing a.transcript.task.committee j • fullKey l key.keyNo) (by
      by_cases h : w.Doomed a.transcript
      · exact .inl (doomed_barred ok ht hr h).2
      · simpa only [hR, if_neg h, one_smul, old] using Or.inr (split_sum hG ok subset_rfl (f_lt hG ok).2 1 (fullKey l key.keyNo)))
  have olds {τ c} (e : ∀ j, padOn (S \ G.corrupt) c j = padOn (S \ G.corrupt) co j) (j) (hj : j ∈ a.transcript.task.parties \ G.corrupt) :=
    (Classical.em (Barred (w.due a κ s).base w j)).imp_right fun nb => by
      rw [old] at hj
      exact old_sum (w := w) (τ := τ) ht ok (mem_sdiff.1 hj).1 ((e j).trans (hco j hj nb))
  by_cases st : ∃ j ∈ G.members ρ \ G.corrupt, Barred (w.due a κ s).base w j
  · refine ⟨fun _ => cat (5912, 2608) R 0, fun _ => co, fun F => ?_, fun y π => hides_stuck ok ht ?_ (olds fun _ => rfl) fun j hj => ?_⟩
    · simp only [fun y' => Up.mean_unif_add co (F y'), hR]
      split_ifs with dm
      · simp only [cat_zero, Pi.single_zero, add_zero]
      · have : w.ideal a κ = w.handed a κ := by unfold World.ideal World.idealOn; rw [ht]
        rw [← this]
        exact Tags.hand_shift ht dm (Tags.cut_tail _ _ (map_zero (cutL _))) _
    · rw [← new] at st; exact st
    · obtain ⟨-, h1, h2⟩ := (fill_gained (w := w) ht (cat (5912, 2608) R 0) (vanishing a.transcript.task.committee j • fullKey l key.keyNo) co j).1 (out hj)
      rw [skip_cat, smul_zero] at h1
      rw [padOn_congr (π' := 0) fun _ i _ => ⟨co0 _ _ fun c => out hj (mem_sdiff.1 c.1).1, co0 _ _ fun c => out hj (mem_sdiff.1 c.2).1⟩, Tags.padOn_none] at h2
      exact ⟨h1, h2⟩
  obtain ⟨δ, hδ⟩ := Option.ne_none_iff_exists'.1 pin
  obtain ⟨σ, c, law, h⟩ := shear hG ok ht hr st hX (fun r => combineBy r (shareBlock (boxKey l key.keyNo))) δ co0
  rw [if_neg fun c => st (doomed_barred ok ht hr c).1] at hR
  subst hR
  exact ⟨fun y => cat (5912, 2608) (fullKey l key.keyNo) (σ y), c, law, fun y π => hides_open (C₀ := (w.due a κ s).plain no of (w.added a κ y π)) hG ok ht rfl
    ((h y).2 π no of _) (fun j hj => plain_gained ht (out hj) ..) (olds (h y).1) hδ (quiet _)⟩
theorem drawn_hand (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) {v x : Party G → OutputShares} (y : Moved G) (ω : Coins G)
    (h : Drew g w s a κ l l v x) : Drawn g w s l a κ l v x y ω := by
  have new : a.transcript.task.afterCommit.receivers ≠ ∅ := by rw [Task.after_new]; exact new_of_hand ok ht
  refine ⟨?_, fun hb => ?_⟩
  · have : (fun j => x j + y.added ω a.transcript.task.afterCommit j) = x := funext fun j => by rw [Moved.added, if_pos new, add_zero]
    rwa [this]
  · rw [ht] at hb; cases hb

omit [Side] in
theorem firstHand : FirstHand := by
  intro G g hG Ξ w₀ w s ds p q γ n l a κ I W _ _ ps hn sd kind _ pin ready F F' h
  obtain ⟨ok, rid, -⟩ := first_facts firsts_holds hG W ps hn
  obtain ⟨S, key, ρ, ht⟩ : ∃ S key ρ, a.transcript.task = .reshare S key ρ := by
    rcases e : a.transcript.task with _ | _ | _ <;> rw [e] at kind
    · cases kind
    · cases kind
    · exact ⟨_, _, _, rfl⟩
  have hp := ps.grows.passed
  have pl := Task.plain_of_hand ht
  have quiet := quiet_of W (ready 0 0 0).well (crowd_plain (w := w) (κ := κ) (s := s) pl ▸ crowd_mem (I := I) (a := a) (κ := κ) W hp _) (hp ▸ W.owes.length.symm)
  obtain ⟨M, c, law, H⟩ := hand_law (l := l) hG ok ht (rid.trans ps.run.2.2.symm) (w.of w.committed.length) pin fun _ => quiet
  have same : Ξ.set l.length (Side.tk l.length) = Ξ := by rw [Side.set, update_eq_self]
  rw [mid_hand ht, law fun y π => F (w.added a κ y π), freeMean, mean_firstLate]
  simp only [if_pos (new_of_hand ok ht), opening_hand ht, onBox_pure, Up.mean_pure]
  refine (Up.mean_const _ _).symm.trans_le (Up.mean_mono _ fun π₀ _ => ?_)
  refine (Up.mean_const _ _).symm.trans_le (Up.mean_mono _ fun u₀ _ => ?_)
  refine (Up.mean_const _ _).symm.trans_le (Up.mean_mono _ fun R _ => ?_)
  refine Up.mean_mono _ fun y _ => Up.mean_mono _ fun π _ => h _ _ _ _ _ (Side.tk l.length) rfl ?_
  rw [same]
  refine drawn_hand ok ht _ _ (drew_of_plain pl ⟨⟨_, _, 0, by simp only [Pi.zero_apply, Pi.single_zero]; exact (add_zero _).symm⟩, by unfold Widens; rw [ht],
    fun j => fill a.transcript.task j (vanishing a.transcript.task.committee j • fullKey l key.keyNo) (gained w a.transcript (Pi.single .keyMask (M y)) (c y) j),
    ?_, fun j _ => ?_⟩)
  · unfold Hides
    rw [show ((w.due a κ s).plain _ _ _).t = _ from ht, Tags.added_add]
    exact H y π
  · show fill a.transcript.task j (_ - vanishing a.transcript.task.committee j • a.transcript.task.fullKey l) _ = fill a.transcript.task j _ _ - _
    rw [show a.transcript.task.fullKey l = fullKey l key.keyNo by rw [ht]; rfl, fill_sub _ _ _ _ _ (w.added a κ (y + Pi.single .keyMask (M y)) (π + c y) j),
      Tags.added_add, added_with w q, Pi.add_apply, add_sub_cancel_left]
end MoulinHelped.Adaptive.Link
