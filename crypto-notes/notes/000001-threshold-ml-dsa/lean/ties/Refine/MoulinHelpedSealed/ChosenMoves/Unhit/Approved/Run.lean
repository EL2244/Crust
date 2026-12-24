import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved.Proof
import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved.Witness
import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Run
/-! # The approvals come first, and each start finds its own -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sessions (types)
open Refine.Helped (Tables part)
variable {G : Setup}

abbrev Steps (G : Setup) := List (Party G × (Command (types G Unit) ⊕ Bid))
def needs : Party G × (Command (types G Unit) ⊕ Bid) → Option (Party G × Bytes)
  | (i, .inr (.open _ task ..)) => if part task 1 ∈ [[1], [3]] then some (i, task) else none | _ => none
def asking : Words G → Steps G → Prog (Ask G) Ask.Reply Unit
  | y :: w, l => .ask (.inr y) fun _ => asking w l
  | [], x :: l => .ask (.inl (.step x.1 0 x.2)) fun _ => asking [] l
  | [], [] => .ret ()
theorem needs_spends {x : Party G × (Command (types G Unit) ⊕ Bid)} {l : Steps G} {s : Words G} (h : ((x :: l).filterMap needs).Subperm s) :
    (l.filterMap needs).Subperm s ∧ ∃ s', spends s x.1 x.2 = some s' ∧ (l.filterMap needs).Subperm s' := by
  refine ⟨((List.sublist_cons_self ..).filterMap _).subperm.trans h, ?_⟩
  rcases x with ⟨i, _ | ⟨p, task, _⟩ | _ | _ | _⟩
  case inr.open =>
    rw [List.filterMap_cons, needs] at h; rw [spends]
    split_ifs at h ⊢ with a b
    · exact ⟨_, rfl, by simpa using h.erase (i, task)⟩
    · exact (b (h.subset List.mem_cons_self)).elim
    · exact ⟨_, rfl, h⟩
  all_goals exact ⟨_, rfl, h⟩
theorem passes : ∀ (w : Words G) (l : Steps G) (s : Words G), (l.filterMap needs).Subperm (w ++ s) → Prod.fst <$> (asking w l).serve gated s = calling l
  | y :: w, l, s, h => by rw [asking]; exact passes w l (y :: s) (h.trans List.perm_middle.symm.subperm)
  | [], x :: l, s, h => by
    obtain ⟨h₀, s', e, h⟩ := needs_spends h
    simp only [asking, Prog.serve, gated]
    erw [e]
    exact congrArg (Prog.ask _) (funext fun y => passes [] l (if Option.any greeted y then s' else s) (by split; exacts [h, h₀]))
  | [], [], _, _ => by rw [asking]; rfl
theorem asking_calls (o : Ask G → Bool) : ∀ (w : Words G) (l : Steps G) n, w.countP (fun y => o (.inr y)) + l.countP (fun x => o (.inl (.step x.1 0 x.2))) ≤ n → Law.Calls o (asking w l) n
  | y :: w, l, n, h => by
    rw [asking]; rw [List.countP_cons] at h
    refine ⟨?_, fun _ => asking_calls o w l _ ?_⟩ <;> revert h <;> cases o (.inr y) <;> simp <;> omega
  | [], x :: l, n, h => by
    rw [asking]; rw [List.countP_cons] at h
    refine ⟨?_, fun _ => asking_calls o [] l _ ?_⟩ <;> revert h <;> cases o (.inl (.step x.1 0 x.2)) <;> simp <;> omega
  | [], [], _, _ => by rw [asking]; trivial
theorem count_le (o : Call G → Bool) : ∀ (l : Steps G) n, Law.Calls o (calling l) n → l.countP (fun x => o (.step x.1 0 x.2)) ≤ n
  | [], _, _ => Nat.zero_le _
  | x :: l, n, h => by
    have a := h.1; have b := count_le o l _ (h.2 none)
    rw [List.countP_cons]; revert a b; cases o (.step x.1 0 x.2) <;> simp; omega
theorem needs_length : ∀ l : Steps G, (l.filterMap needs).length = l.countP fun x => Call.makes (.step x.1 0 x.2)
  | [] => rfl
  | (i, x) :: l => by
    rw [List.filterMap_cons, List.countP_cons, ← needs_length l]
    rcases x with _ | ⟨p, task, _⟩ | _ | _ | _
    case inr.open => by_cases a : part task 1 ∈ [[1], [3]] <;> simp only [needs, Call.makes, a, if_true, if_false, decide_true, decide_false] <;> rfl
    all_goals rfl
theorem careless {K : MoulinHelped.Kem} (X : Tables) : ∀ (l : Steps G) (w : World K G), (∀ x ∈ l, ∀ p task period u key old new, x.2 ≠ .inr (.open p task period u (some key) old new)) →
    lawWith (fun x w => .pure (Careful.move X x w)) (calling l) w = lawWith (fun x w => .pure (World.move X x w)) (calling l) w
  | [], _, _ => rfl
  | (i, x) :: l, w, h => by
    have e : Careful.move X (.step i 0 x) w = World.move X (.step i 0 x) w := by
      rcases x with _ | ⟨p, task, period, u, _ | key, old, new⟩ | _ | _ | _
      case inr.open.some => exact (h _ List.mem_cons_self _ _ _ _ _ _ _ rfl).elim
      all_goals rfl
    rw [calling, Careful.law_ask, Careful.law_ask, e]
    exact careless X l _ fun y m => h y (List.mem_cons_of_mem _ m)
theorem signs : Signs := fun wide => by
  obtain ⟨G, X, l, key, msg, rid, σ, seed, hedge, cl, ⟨pa, s₁, s₂, nj⟩, hT, fits, all, n3, t2, c0, e, me, e₁, bu, ca, e₂, -, e₃, e₄, e₅, msg', e₆⟩ := signs_clean wide
  have pass := passes (l.filterMap needs) l [] (by rw [List.append_nil])
  have three : (l.filterMap needs).length ≤ 3 := (needs_length l).trans_le (count_le _ l _ (pa.2 fun _ => none))
  have long := count_le _ l _ (pa.1 fun _ => none)
  rw [← careless X l _ nj, ← pass, ← same_law, PMF.mem_support_map_iff] at me
  obtain ⟨e, me, rfl⟩ := me
  refine ⟨G, X, asking (l.filterMap needs) l, key, msg, rid, σ, seed, hedge, ⟨fun _ => asking_calls _ _ _ _ ((add_le_add (List.countP_le_length.trans three) long).trans (by norm_num)),
    fun _ => asking_calls _ _ _ _ ((add_le_add (List.countP_le_length.trans three) (List.countP_eq_zero.2 fun _ _ => Bool.false_ne_true).le).trans (le_min s₁ s₂)), fun _ => by rw [gate_eq, pass]; exact ⟨pa.2 fun _ => none, cl⟩⟩,
    asking_calls _ _ _ _ (add_le_add (List.countP_eq_zero.2 fun _ _ => Bool.false_ne_true).le (List.countP_eq_zero.2 fun _ _ => Bool.false_ne_true).le), hT, fun T ρ ⟨i, a⟩ ρ' ⟨j, b⟩ _ => ?_, fits, all, n3, t2, c0,
    e, me, e₁, e₂, e₃, e₄, e₅, msg', ?_⟩
  · have at' (i : Party G) : G.committee i = key.committee := (mem_filter.1 (show i ∈ G.members key.committee from all ▸ mem_univ i)).2
    exact ((mem_filter.1 a).2.symm.trans (at' i)).trans ((at' j).symm.trans (mem_filter.1 b).2)
  · simpa only [forged, forgedPlain, show Budget e.2.1.read.log from bu, show Capped e.2.1.read.log from ca, and_true] using e₆
theorem refuses : Refuses := fun G K X w i run p task period u joins old new l a b =>
  ⟨by simp only [move, spends, if_pos a, if_neg b, Option.elim], by simp only [move, spends, if_pos a, List.mem_cons_self, if_true, Option.elim, List.erase_cons_head]; rfl⟩
end Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved
