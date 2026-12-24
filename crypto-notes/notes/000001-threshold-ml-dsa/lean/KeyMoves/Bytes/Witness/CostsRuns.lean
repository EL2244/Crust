import KeyMoves.Bytes.Witness.CostsState

/-! # The calls of one short act: lists, key runs, set-ups and resharing -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
variable {T : Sorts} {F : Frame T} {M : Meter F} {a ν : ℕ} {st : State (On T)} {P : Public} {C : Picks (On T)} {k : ℕ → T.V} {β : Type}

/-- A bound on the calls of one act that are not for an encapsulation. -/
def work (a ν : ℕ) : ℕ := 4 * (a + 1) ^ 3 + 16 * (a + 1) * (a + ν + 2)
theorem Pays.dealing {R s f f' l n post} {g : _ → Code F β} (h : Up f a) (h' : Up f' a) (hg : ∀ x, Up x.1.length (a + 1) → Pays M (g x) n post) :
    Pays M (dealt R s f f' l >>= g) ((a + 1) * (a + 3) * (2 * M.u) + n) post := (pays_dealt R s h h' l).bind hg
theorem Pays.guarded {p : Prop} {i : Decidable p} {n post} {g : Unit → Code F β} (hg : p → Pays M (g ()) n post) : Pays M (_root_.guard p >>= g) n post :=
  .after (.guard p) fun _ => hg
theorem costs_dealt {R s f f' l} (h : Up f a) (h' : Up f' a) : Costs M (dealt R s f f' l) ((a + 1) * (a + 3) * (2 * M.u)) := (pays_dealt R s h h' l).costs
theorem up_cells {c : Prop} [Decidable c] {X : Type} {l : List X} {p} (h : Up l.length a) : Up (if c then l.filter p else []).length a := by
  split; exacts [up_filter h, Nat.zero_le _]
theorem mem_cells {c : Prop} [Decidable c] {X : Type} {l : List X} {p x} (h : x ∈ if c then l.filter p else []) : x ∈ l := by
  split at h; exacts [List.mem_of_mem_filter h, nomatch h]
theorem pays_namedPoints (hC : ∀ K, C.plus K ⊆ K.all) {K} (hK : Up K.N a) (G row) : Costs M (namedPoints P C st K G row) (a * (a + 1) * (3 * M.u)) := by
  unfold namedPoints; dsimp only; split
  · exact (costs_pure _).le (Nat.zero_le _)
  · refine .seq (n' := 0) (costs_mapM ?_ fun _ _ => .seq (n' := 0) (costs_saltOf ..) fun _ => costs_pure _) fun _ => costs_pure _
    rename_i s _
    have : #(least (K.f + 1) (s.set \ C.plus K)) ≤ a + 1 := (List.toFinset_card_le _).trans ((List.length_take_le ..).trans (up_succ (up_f hK)))
    simp only [Up, List.length_flatMap, List.length_map, length_rising, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul ((card_le_card (hC K)).trans (up_all hK)) this

theorem up_one {r : Run (On T)} (h : RunOk a r.invite r.task) : Up #r.sets.1 a := h.one
theorem up_two {r : Run (On T)} (h : RunOk a r.invite r.task) : Up #r.sets.2 a := h.two
theorem up_others {r : Run (On T)} (h : RunOk a r.invite r.task) : Up r.others.length (a + 0) := up_filter (up_roles h.one up_empty)
theorem up_peers {v : Invite (On T)} {me n} (h : Up v.invited.length n) : Up (v.peers me).length n := up_filter h
theorem up_keys {l : List ℕ} {part : ℕ → Wrap (On T)} {y : Layout} {L x z} (g : ∀ g ∈ l, (part g).keys.length = (y.part L g x).length) (m : z ∈ l) (h : Flat y ν) :
    Up (part z).keys.length ν := (g z m).trans_le (up_part h)
theorem up_load (h : Small a st.place) {p n l} (e : (st.place p).loads n = some l) : Up l.order.preparers.length a := (h p).loads n l e
theorem Small.readmit (h : Small a st.place) {p su s} (e : (st.place p).setups su = some s) :
    Small a (st.put p { st.place p with setups := update (st.place p).setups su (some { s with admitted := true }) }).place := h.setup ((h p).setups su s e :)
theorem Small.seat (W : Within F a ν) (h : Small a st.place) {p K j} {A B D E : Prop} (g : A ∧ B ∧ D ∧ E ∧ Admissible P F K) :
    Small a (st.put p { st.place p with seat := some (K, j) }).place := h.put ⟨by rintro _ ⟨⟩; exact W.ok g.2.2.2.2.1, (h _).2, (h _).3, (h _).4, (h _).5⟩
theorem Within.invite (W : Within F a ν) {v : Invite (On T)} {A B E : Prop} (g : A ∧ B ∧ Admissible P F (v.side false) ∧ Admissible P F (v.side true) ∧ E) :
    RunOk a v none := ⟨fun | false => W.ok g.2.2.1.1 | true => W.ok g.2.2.2.1.1, Nat.zero_le _, Nat.zero_le _⟩

/-- The acts of this file. -/
def early : Act (On T) → Bool
  | .enter .. | .keepFirst .. | .badPoint .. | .publish .. | .invite .. | .hear .. | .openCoins .. | .takeTask .. | .disclose .. | .complain .. | .send ..
  | .roots .. | .accept .. | .admit .. | .deal .. | .bind .. | .openCoin .. | .combine .. | .commit .. | .openShare .. | .echoShare .. | .passOffset ..
  | .confirm .. | .store .. => true
  | _ => false
section
attribute [local irreducible] Pays Small
set_option linter.unusedTactic false in
set_option maxHeartbeats 1000000 in
theorem pays_early (W : Within F a ν) (h : Small a st.place) {x} (hx : shortAct a x = true) (e : early x = true) (ev) :
    Pays M (step P C k x ev st) (M.u * work a ν + (2 * a + 1)) fun r => Small a r.2.2.place := by
  have := Nat.zero_le (M.u * a); have := Nat.zero_le (M.u * a * a); have := Nat.zero_le (M.u * a * a * a)
  have := Nat.zero_le (M.u * ν); have := Nat.zero_le (M.u * a * ν)
  cases x <;> cases e
  all_goals
    simp only [shortAct, decide_eq_true_eq, ← Up.eq_1] at hx
    apply Pays.le
    case h =>
      simp only [step, enter, keepFirst, badPoint, publish, invite, hear, openCoins, takeTask, disclose, complain, send, roots, accept, Bytes.admit, deal,
        Bytes.bind, openCoin, combine, commit, openShare, echoShare, passOffset, confirm, store]
      repeat' first
        | (with_reducible show Up _ _
           first
            | with_reducible first
              | assumption | apply up_succ | apply up_filter | apply up_map | apply up_append | apply up_rising | apply up_listed | apply up_roles
              | apply up_empty | apply up_erase | apply up_all | apply up_f | apply up_nodes | apply up_part | apply up_width | apply Flat.members
              | apply up_one | apply up_two | apply up_others | apply up_peers
            | (apply up_keys <;> assumption))
        | (with_reducible first | show Flat _ _ | show RunOk _ _ _
           assumption)
        | (with_reducible first | apply Pays.after (pays_rowsRun h _) | apply Pays.after (.orElse (pays_rowsRun h _) (pays_rowsRun h _))
                                | apply Pays.after (pays_setupRun W h _)
           rintro _ ⟨_, _, _⟩)
        | with_reducible first
          | intro _ | apply Pays.after (pays_run h _) | apply Pays.after (.orElse (pays_run h _) (pays_run h _)) | apply Pays.after (pays_seat h)
          | apply Pays.guarded | apply Pays.after (.need _) | apply Pays.dealing | apply Pays.loop | apply Pays.seq | apply Pays.ite
          | apply pays_keepRow h.drop | apply Pays.failure | apply costs_pure | apply costs_str | apply costs_hash | apply costs_nonce
          | apply costs_decaps | apply costs_encaps | apply costs_coins | apply costs_signed | apply costs_cover | apply costs_fresh | apply costs_saltOf
          | apply costs_tags | apply costs_hears | apply costs_pairKey | apply costs_stream | apply costs_nodeKey | apply costs_entry | apply costs_suOf
          | apply costs_kid | apply costs_dealt | apply costs_pads | apply costs_seedHash | apply costs_sealOf | apply costs_sign | apply costs_halves
          | apply costs_sentLeaf | apply costs_need | apply costs_map | apply costs_mapM | apply costs_all
        | (with_reducible apply Pays.pure
           first
            | with_reducible first | apply Small.run h | apply Small.drop h | apply Small.seat W h ‹_›
            | exact h | exact h.drop | exact h.same rfl | exact h.readmit ‹_› | exact Small.setup h.drop ⟨‹_›, RunOk.one ‹_›⟩
            | exact Small.run (h.same (by rfl)) (by first | assumption | exact W.invite ‹_›))
        | exact ⟨RunOk.side ‹_›, hx.1, hx.2⟩
        | (split <;> [apply Pays.left; apply Pays.right])
        | (split <;> [apply Pays.left; apply Pays.right; apply Pays.refuse])
    case l =>
      simp only [work, max_def]
      first | linarith | (split_ifs <;> linarith)
end

end KeyMoves.Bytes.Witness
