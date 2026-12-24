import MoulinMajority.Threshold.Proof.Course
import MoulinMajority.Threshold.Witness
import MoulinMajority.Witness.Runs.MoreSigAll
open Common.Threshold MoulinMajority.Approvals MoulinMajority.ByteMove.Tie
noncomputable section
namespace MoulinMajority.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Mch MoulinMajority.Approvals.Core
open MoulinMajority.ByteMove.Tie (Plain)
open MoulinMajority.Approvals (Does Flew Moved)
open MoulinMajority.Linking (passAt)
variable {G : Setup} {z z' : GameState G}

theorem line_reach {w : Log (scheme G)} {h h'} (u : (model G).Line w true h h') : (model G).Reach w true h h' := by
  induction u with
  | first => exact .first
  | next _ a _ _ ih => exact .next ih a
theorem fresh_bytes (w : Log (scheme G)) : ∃ m : Bytes, ∀ i n r, w.Started i n (.sign r) → r.msg ≠ m := by
  obtain ⟨m, u⟩ := Infinite.exists_notMem_finset
    (w.events.map fun e : Event (scheme G) => match e with | .step _ _ (.inl (.sign r)) .. => (r.msg : Bytes) | _ => []).toFinset
  exact ⟨m, fun i n r ⟨_, _, v⟩ e => u (List.mem_toFinset.2 (List.mem_map.2 ⟨_, v, e⟩))⟩
open MoulinMajority.Witness MoulinMajority.Witness.More in
theorem winnable : Winnable := by
  obtain ⟨T, δ, n, w, s, xs, own, M, hp, hw, hl, hr, hs⟩ := quad_course
  have pd (n : ℕ) : ByteMove.Tie.Plain (Witness.D mkq T δ (firstReplies mkq) n) := by
    induction n with
    | zero => nofun
    | succ n ih =>
      intro r m
      rw [Witness.D, L_succ, List.reverse_append] at m
      rcases List.mem_cons.1 m with rfl | m
      · show (firstReplies mkq n).request.1 = []
        unfold firstReplies; split_ifs <;> rfl
      · exact ih r m
  have dl (k) : ByteMove.Tie.Plain (Dl Chain.table mkq (hon mkq) own (Witness.D mkq T δ (firstReplies mkq) (n + 1))
      (keyQ mkq (Witness.D mkq T δ (firstReplies mkq) (n + 1))) k) := by
    induction k with
    | zero => exact pd _
    | succ k ih => exact List.forall_mem_cons.2 ⟨rfl, ih⟩
  have place (i) (h : i < #(hon mkq)) : ∃ j ∈ hon mkq, ((hon mkq).sort (· ≤ ·)).idxOf j = i :=
    have l : i < ((hon mkq).sort (· ≤ ·)).length := by rwa [length_sort]
    ⟨_, (mem_sort _).1 (List.getElem_mem l), (sort_nodup _ _).idxOf_getElem i l⟩
  obtain ⟨few, back⟩ := path_plays quad_ok hp Lineage.inv_init.duty fun _ => ⟨le_rfl, nofun⟩
  have early (a) (m : a ∈ Approvals.early (w, s)) : a.2 = Witness.D mkq T δ (firstReplies mkq) (n + 1) := by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mb
    obtain ⟨j, mj, e⟩ := place i (hi.trans_eq hl)
    have := hw.runs j mj
    rw [numberedC, Nat.zero_add, e, List.getElem?_eq_getElem hi, if_pos mj] at this
    exact (congrArg (·.transcript) (Option.some.inj this)).trans (runAt_dg ..)
  have len : s.runs.length ≤ #(hon mkq) := by
    have := (few fun a m => by rw [early a m]; rfl).1.trans List.countP_le_length
    simpa [late, Approvals.early, hl] using this
  have play := (back ⟨fun a m => early a m ▸ pd _, fun a m => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mb
    obtain ⟨j, mj, e⟩ := place i (hi.trans_le len)
    have := hs.runs j mj
    rw [e, List.getElem?_eq_getElem hi] at this
    rw [Option.some.inj this, (lrun_seat ..).2.2]; exact dl _⟩).2 .init
  obtain ⟨c, rc, e, keys⟩ := converse _ _ (w, s) quad_ok play
  obtain ⟨x, mx⟩ := List.exists_mem_of_ne_nil _ hr
  obtain ⟨h, p, -⟩ := keys x mx
  obtain ⟨m, new⟩ := fresh_bytes c.log
  have J := rc.inv quad_ok
  have com : h.com = committee quad 0 := by
    obtain ⟨j, mj, i, -, k, aux, st, nt⟩ := p.1.resolve_left id
    obtain ⟨key, wr, -⟩ := J.noted _ _ _ nt
    obtain ⟨-, t, st', -⟩ := J.wrote _ _ _ wr
    have e := J.once _ _ _ _ st st'
    cases t with
    | keygen ρ =>
      have e₁ := (Command.keygen.inj e).1
      rw [e₁] at mj ⊢
      exact congrArg _ (by_contra fun u => notMem_empty j (quad_onne u ▸ (show j ∈ quad.members ρ from mj)))
    | _ => cases e
  refine ⟨quad, _, c, ⟨h, m, ⟨take 48 Chain.full, 0, fun _ => false⟩⟩, quad_ok, rc, by rw [com]; decide, ?_, ?_⟩
  · show #(h.com.parties ∩ quad.corrupt) = quad.f h.com.label
    rw [com]; show #(quad.members 0 ∩ quad.corrupt) = _
    rw [quad_on0, univ_inter]; rfl
  have ok := verify_short ⟨h.key.1, 0, h.key.2⟩ m (z := 0) (by simp [size, centred])
  show PMF.pure (((Hop.eval Chain.table (verify hash ⟨h.key.1, 0, h.key.2⟩ m _) ∧ _) ∧ _) ∧ _) = _
  refine congrArg _ (eq_true ⟨⟨⟨ok, by simp [KeyOnly.weight]⟩, p⟩, fun h' u ⟨r, nm, en, _⟩ => ?_⟩)
  have fit := p.2 h' (line_reach u)
  obtain ⟨j, mj, v⟩ := exists_mem_notMem_of_card_lt_card (fit.1.trans_le en)
  obtain ⟨i, -, k, st⟩ := (mem_filter.1 mj).2.resolve_right fun a => v (mem_filter.2 ⟨(mem_filter.1 mj).1, a⟩)
  exact new i k r st nm.2
end MoulinMajority.Threshold
