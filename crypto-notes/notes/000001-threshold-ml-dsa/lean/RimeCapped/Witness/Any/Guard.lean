import RimeCapped.Witness.Any.GuardBase
import RimeCapped.Witness.Any.GuardCalls
import RimeCapped.Witness.Any.Controls
/-! # With all rules, the callers of the controls fail -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {α : Type} {D : Draws G} {O : Ora D} {key : Key G} {P : Plan G} {W W' : World G} {msg : Bytes}

/-! ## One mask -/
theorem reach_neg (u : Masked) : reach (-u) = reach u := by simp only [reach, size, Pi.neg_apply, ZMod.natAbs_valMinAbs_neg]
theorem reach_sub (u v : Masked) : reach (u - v) ≤ reach u + reach v := size_le_iff.2 fun p => by
  rw [← reach_neg v, sub_eq_add_neg]
  exact ((ZMod.natAbs_valMinAbs_add_le (u p) ((-v) p)).trans (Int.natAbs_add_le _ _)).trans
    (add_le_add (natAbs_le_size (fun p => (u p).valMinAbs) p) (natAbs_le_size (fun p => ((-v) p).valMinAbs) p))
theorem reach_zero : reach 0 = 0 := Nat.le_zero.1 (size_le_iff.2 fun p => by simp)
/-- Beside one other holder, the masks of a holder are one mask with a sign. -/
theorem masks_two {S : Signers G} (two : #S.honest = 2) {i} (h : i ∈ S.honest) : ∃ l ∈ S.honest.erase i, ∀ (O : Ora D) label,
    O.masks i S label = if i < l then O.mask (min i l) (max i l) label else -O.mask (min i l) (max i l) label := by
  obtain ⟨l, e⟩ := card_eq_one.1 (show #(S.honest.erase i) = 1 by rw [card_erase_of_mem h, two])
  refine ⟨l, e ▸ mem_singleton_self l, fun O label => ?_⟩
  rw [Ora.masks, e, sum_eq_single l (fun k _ ne => by simp [ne]) (by simp), if_pos (mem_singleton_self l)]
/-- A session that gives responses. -/
theorem gathered (S : Start key P W) {j o z} (c : Crewed O key P (gather D P msg fun _ => some j).run W o W') (e : o.map (·.2.2) = some z) :
    ∃ (B : Begun O P) (rd : _), Flagged key B msg W W' ∧ Answered key B msg j rd W W' ∧ z = fun n => B.response key (muOf O P msg) j n (rd n) := by
  rcases gather_ends S c with ⟨rfl, -⟩ | ⟨B, fl, ⟨rfl, -⟩ | ⟨_, ⟨⟩, rd, A, rfl⟩⟩
  iterate 2 cases e
  exact ⟨B, rd, fl, A, (Option.some.inj e).symm⟩
theorem response_holder {B : Begun O P} {mu j n r} (h : P.S.at n ∉ G.C.1) :
    B.response key mu j n r = plain key (P.S.at n) P.S r.1 + O.masks (P.S.at n) P.S (O.C (B.label mu j n r)) := by
  rw [Begun.response, Ora.side, if_neg h]
/-- The response of a holder lies far from the response with no mask. -/
theorem far (long : Long O) {gid j} {S : Signers G} (two : #S.honest = 2) {v z} (e : Ends O (answer D) (sessions D gid j [(S, msg)]) v)
    (o : v.out = [some z]) {n} (h : S.at n ∉ G.C.1) : ∃ (B : Begun O (v.plan gid S 0)) (mu : _) (x : _) (I : _) (r : _), let y := plain v.key (S.at n) S (B.set mu j x I r n).1
      v.clear S 0 n j = some y ∧ 2 ^ 17 < reach (z n - y) := by
  obtain ⟨o', W', c, out, c', e₁⟩ := can_turns (x := v.input) e.sessions
  obtain ⟨rfl, e₂⟩ := Prod.mk.inj (can_turns_nil (x := v.input) c')
  obtain ⟨B, rd, -, A, rfl⟩ := gathered (P := v.plan gid S 0) (start_fresh rfl rfl) c (List.cons.inj (e₁.symm.trans o)).1
  obtain ⟨x, I, r, -, rfl, -⟩ := A.lives n.pos
  refine ⟨B, muOf O (v.plan gid S 0) msg, x, I, r, ?_, ?_⟩
  · exact (congrArg (·.sessions[number S 0 n]?.bind (clear v.key j)) e₂).trans (A.clear' h)
  obtain ⟨l, hl, k⟩ := masks_two (D := D) two (mem_honest.2 h)
  have := long _ _ _ ((A.read n h).2 l hl)
  refine lt_of_lt_of_eq ?_ (congrArg reach (((congrArg (· - _) (response_holder (P := v.plan gid S 0) h)).trans (add_sub_cancel_left ..)).trans (k O _))).symm
  split_ifs
  exacts [this, (reach_neg _).symm ▸ this]

/-! ## Two sessions on two messages -/
theorem uncancelled (d : Distinct O) {gid j msg'} {S : Signers G} (two : #S.honest = 2) {v z z'}
    (e : Ends O (answer D) (sessions D gid j [(S, msg), (S, msg')]) v) (o : v.out = [some z, some z']) {n} (h : S.at n ∉ G.C.1) {y y'}
    (hy : v.clear S 0 n j = some y) (hy' : v.clear S 2 n j = some y') (diff : z n - z' n = y - y') : msg = msg' := by
  obtain ⟨o₁, W, c₁, out, c, e₁⟩ := can_turns (x := v.input) e.sessions
  rw [zero_add, two] at c
  obtain ⟨o₂, W', c₂, out', c₃, e₂⟩ := can_turns (x := v.input) c
  obtain ⟨rfl, e₃⟩ := Prod.mk.inj (can_turns_nil (x := v.input) c₃)
  obtain ⟨k₁, k₂⟩ := List.cons.inj (e₁.symm.trans o)
  obtain ⟨B, rd, fl, A, rfl⟩ := gathered (P := v.plan gid S 0) (start_fresh rfl rfl) c₁ k₁
  obtain ⟨B', rd', fl', A', rfl⟩ := gathered (P := v.plan gid S 2) (W := (W.1, keyed _ gid))
    ⟨rfl, fl.frame.key, fl.frame.gid, fl.length.trans ((zero_add _).trans two), rfl⟩ c₂ (List.cons.inj (e₂.symm.trans k₂)).1
  have old : v.state.sessions[number S 0 n]? = W.1.sessions[number S 0 n]? :=
    (congrArg (·.sessions[number S 0 n]?) e₃).trans (fl'.frame.old _ ((number_lt h).trans_eq ((zero_add _).trans two)))
  have a : v.clear S 0 n j = _ := (congrArg (·.bind (clear v.key j)) old).trans (A.clear' h)
  have a' : v.clear S 2 n j = _ := (congrArg (fun s : State G => s.sessions[number S 2 n]?.bind (clear v.key j)) e₃).trans (A'.clear' h)
  cases Option.some.inj (hy.symm.trans a)
  cases Option.some.inj (hy'.symm.trans a')
  obtain ⟨l, hl, k⟩ := masks_two (D := D) two (mem_honest.2 h)
  replace diff := (congrArg₂ (· - ·) (response_holder (P := v.plan gid S 0) h) (response_holder (P := v.plan gid S 2) h)).symm.trans diff
  rw [add_sub_add_comm, add_eq_left, sub_eq_zero] at diff
  replace diff := (k O _).symm.trans (diff.trans (k O _))
  have vw := d.masks (A.read n h).1 (A'.read n h).1 ((A.read n h).2 l hl) ((A'.read n h).2 l hl) (by
    split_ifs at diff
    exacts [diff, neg_injective diff])
  exact List.append_cancel_left (d.hash (fl.read n h).1 (fl'.read n h).1 (d.view (fl.read n h).2 (fl'.read n h).2 vw).1)

/-! ## The split view -/
theorem tags_at (B : Begun O P) (mu mute) {m n} (hm : P.S.at m ∉ G.C.1) (hn : P.S.at n ∈ P.S.honest.erase (P.S.at m)) :
    ∑ k with P.S.at k = P.S.at m, B.tags mu mute k (P.S.at n) = O.tagOf (B.last mu mute m) (P.S.at m) (P.S.at n) := by
  rw [sum_eq_single_of_mem m (by simp) fun m' h ne' => absurd (at_injective _ (mem_filter.1 h).2) ne']
  simp only [Begun.tags, Ora.side, Ora.sent, if_neg hm, if_pos hn]
theorem unflagged (d : Distinct O) (S : Start key P W) (none : W.1.flags = []) {l} (hl : l ∈ P.S.honest) {o}
    (c : Crewed O key P (do signs D P {l} (← reveals D P msg {l}) : OptionT (Crew D) _).run W o W') : W'.1.flags = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun f hf => ?_
  rcases c.obind with ⟨c₁, rfl⟩ | ⟨r, T, c₁, c⟩ <;> rcases reveals_ends S c₁ with ⟨e, st⟩ | ⟨B, e, sh⟩ <;> cases e
  · simpa [none] using (st.frame.flags f).1 hf
  obtain ⟨v, c₂, rfl⟩ := c.olift
  let mu := muOf O P msg
  let ok n := P.S.at n ∈ ({l} : Finset _) ∨ B.Tagged mu {l} n
  have A n : Acts O key P n (if P.S.at n ∈ ({l} : Finset _) then pure .none else send D P n (.sign (P.number n) B.sd'
      fun k => ∑ m with P.S.at m = k, B.tags mu {l} m (P.S.at n))) (.revealed (B.revealed (W.books P n).next mu {l} n)) (afterOpen (W.books P n))
      (if P.S.at n ∉ ({l} : Finset _) ∧ ok n then some fun j => (B.ready mu {l} n key j).isSome else .none)
      (if ok n then B.signed key mu {l} {l} (W.books P n) n else
        ⟨.gone, (afterOpen (W.books P n)).closed (Ico (W.books P n).next ((W.books P n).next + G.ρ.ns)), [], []⟩) := by
    unfold Begun.signed
    by_cases k : P.S.at n ∈ ({l} : Finset _)
    · simp only [ok, k, true_or, if_true, not_true, false_and, if_false]
      exact acts_pure _
    simp only [ok, k, false_or, if_false, not_false_eq_true, true_and]
    refine acts_send (fun _ => rfl) fun s H => ?_
    split_ifs with t
    · have := is_sign (O.side P n) P.a (keyOf P key n) H (sds := B.sd') (pads := B.p') (by unfold Ora.highs; rw [side_C]; exact B.highs) t
      rwa [ready_side S.shown] at this
    · exact is_untagged H t
  obtain ⟨rfl, M⟩ := c₂.round sh.has A
  obtain ⟨n, hn, hf⟩ : ∃ n, _ := by simpa [none] using ((sh.frame.trans M.frame).flags f).1 hf
  have skip : P.S.at n ∉ ({l} : Finset _) := fun k => by
    rw [if_pos (.inl k), Begun.signed, if_pos k] at hf; cases hf
  have t : B.Tagged mu {l} n := by_contra fun k => by rw [if_neg fun c => c.elim skip k] at hf; cases hf
  rw [if_pos (.inr t), Begun.signed, if_neg skip] at hf
  obtain ⟨j, x, e, -⟩ := mem_flagsOf.1 hf
  obtain ⟨-, _, _, _, L⟩ := Begun.lives_of_ready e
  obtain ⟨m, rfl, hm⟩ := exists_at_honest hl
  have ne := notMem_singleton.1 skip
  have nm : P.S.at n ∈ P.S.honest.erase (P.S.at m) := mem_erase.2 ⟨ne, mem_honest.2 hn⟩
  have mn : P.S.at m ∈ P.S.honest.erase (P.S.at n) := mem_erase.2 ⟨Ne.symm ne, hl⟩
  have read := c₂.asks sh.has A (Q := fun n => P.S.at n ∉ G.C.1 → P.S.at n ∉ ({P.S.at m} : Finset _) →
      ∀ k ∈ P.S.honest.erase (P.S.at n), TagRead O (B.last mu {P.S.at m} n) k (P.S.at n))
    (fun n _ _ _ H c h k i hi => by
      rw [if_neg k] at c
      exact (sign_reads (c.holder H h).1 (c.holder H h).2 i hi).2) n (by rw [if_pos ⟨skip, .inr t⟩]; rfl) hn skip _ mn
  have := t _ mn
  rw [tags_at B _ _ hm nm, Ora.side, if_neg hn] at this
  have vw := d.view (sh.read m hm).2.1 (sh.read n hn).2.1 (d.tags ((sh.read m hm).2.2 _ nm) read this)
  have := congrFun vw.2 j
  rw [Begun.told, Begun.told, if_pos (mem_singleton_self _), if_neg skip, L.live] at this
  cases this

theorem guarded : Guarded := fun G D gid msg msg' j S hN hK two => by
  refine ⟨odds_rare (calls_sessions hN hK (by simp) _) fun O _ long v e ⟨z, o, n, h, k⟩ => ?_,
    fun η γ1 γ2 γ β Sh hb => odds_rare (calls_sessions hN hK (by simp) _) fun O _ long v e ⟨z, o, n, h, k⟩ => ?_,
    fun ne => odds_apart (calls_sessions hN hK (by simp) _) fun O _ d v e ⟨z, z', o, n, h, y, hy, y', hy', k⟩ => ne (uncancelled d two e o h hy hy' k),
    fun l hl => odds_apart (calls_split hN hK _) fun O _ d v e k => k (unflagged d e.run.1 rfl hl e.run.2),
    fun St => odds_one fun O F v e b c => ?_⟩
  · obtain ⟨B, mu, x, I, r, a, big⟩ := far long two e o h
    rw [← Option.some.inj (k.symm.trans a), sub_self, reach_zero] at big
    exact Nat.not_lt_zero _ big
  · obtain ⟨B, mu, x, I, r, -, big⟩ := far long two e o h
    have : reach (plain v.key (S.at n) S (B.set mu j x I r n).1) ≤ γ1 + 49 * (G.N.choose (G.ρ.T - 1) * η) := by
      refine (size_centre_cast _).trans ((size_add_le _ _).trans (add_le_add (Sh.draws _ _ _ (B.hY n j)).1 ?_))
      simp only [Begun.set, Ora.ch]
      exact size_scale_challenge_int _ (size_answering (fun U => Sh.piece _ (mem_key e.1 U)) (S.at n) S)
    have := big.trans_le ((reach_sub _ _).trans (add_le_add k this))
    omega
  · obtain ⟨B, B', rd, rd', o, -⟩ := two_sessions St F e
    exact can_pure.1 c ▸ ⟨_, _, o⟩
end RimeCapped.Any.Wit
