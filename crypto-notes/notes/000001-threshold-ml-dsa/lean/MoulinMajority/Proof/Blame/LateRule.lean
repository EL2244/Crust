import MoulinMajority.Proof.Blame.Glob
import MoulinMajority.Proof.Blame.LateDoor
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β : Type} (t : Task G) (i : Party G) (S : Finset (Party G))

theorem late_fly (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G β) (v x new opens c due) :
    coordAfterCommit t i S (.send s k) v x new opens c due = gather t v opens x >>= fun y =>
      let b := bodies y.2.1; let c := if new then fun j => (y.2.2 j).2 else c
      let names := t.sortedParties.filter fun j => ∃ d ∈ due, shownAt s b j ≠ codeword t.f d (G.point j)
      if (sortMessages t y.2.1 Sends S).Nonempty then pure (.inl (sortMessages t y.2.1 Sends S)) else
      if names ≠ [] then pure (.inl { blamed := names }) else
      (tested t s b).elim (pure (.inl { misfit := some (shownAt s b) })) fun f =>
        if s.echo = ∅ then pure (.inr (none, c)) else
          let v := formReply t s.spread y.1 b {}
          coordAfterCommit t i S (k v.broadcast (hubEntries s v i)) v (fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) false false c
            (if s.spread then some (f 0) else none) := by
  rw [coordAfterCommit]
  congr 1
  funext ⟨a, w, at'⟩
  dsimp only
  refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)
  change (match tested t s (bodies w) with | some f => _ | _ => _) = _
  cases tested t s (bodies w) <;> rfl
def lastReply (b : Option β) (v : View G) (x : Party G → Coordinator G (Response G)) (c : Party G → ℕ) : Coordinator G (Finding G ⊕ Option β × (Party G → ℕ)) :=
  gather t v false x >>= fun y =>
    pure (if (sortMessages t y.2.1 (fun _ => True) S).disputes ≠ [] then .inl { disputes := (sortMessages t y.2.1 (fun _ => True) S).disputes } else .inr (b, c))
theorem late_done (b : β) (v x new opens c due) : coordAfterCommit t i S (.done b) v x new opens c due = lastReply t S (some b) v x c := by
  rw [coordAfterCommit]; rfl
theorem late_fail (v x new opens c due) : coordAfterCommit t i S (.fail : PostCommit G β) v x new opens c due = lastReply t S none v x c := by
  rw [coordAfterCommit] <;> first | rfl | nofun

variable {t i S} {g : Oracles} {m : CoordRuns G} {z : St (later G g)} {o : Party G → OutputShares} {key : KeyInfo} {u : ℕ → Vals}
def Finding.HoldsIn (t : Task G) (S : Finset (Party G)) (y : Finding G) (m : CoordRuns G) : Prop :=
  y.Sound t.committee G.corrupt (G.corrupt ∪ m.missed) (if y.misfit.isSome then t.sortedParties else S.sort (· ≤ ·))
def LateEnd (t : Task G) (S : Finset (Party G)) (o : Party G → OutputShares) (φ : β → Option ReadyBatch) (t₀ : Task G) (fr : Frame G) (P : Prop) (m : CoordRuns G)
    (s : State G) : Finding G ⊕ Option β × (Party G → ℕ) → Prop
  | .inl y => y.HoldsIn t S m
  | .inr (b, c) => P ∧ (∀ j ∈ t.parties \ G.corrupt, Framed o j fr m s) ∧
      ∀ b' ∈ b, ∃ d : Transcript G, d.task = t₀ ∧ ∀ j ∈ t.parties \ G.corrupt, Idle o d j (c j) (φ b') m s
theorem settled_word {d j c p x s} (h : Settled o d j c p x m s) (i : Party G) : x ≠ .complaint i := by
  obtain ⟨-, a, -, -, -, -, h⟩ := h
  cases p <;> rw [h.1] <;> nofun
theorem last_rule (hG : G.Ok) (ok : t.Ok) (hS : t.parties ⊆ S) {φ : β → Option ReadyBatch} {b : Option β} {v x c d q fr P}
    (door : Door t g o d key u v x false false c fr P q m z S) (done : P → ∀ b' ∈ b, ∀ j ∈ t.parties \ G.corrupt, (q j).run g = .done (φ b')) :
    Gives (strict G g) (lastReply t S b v x c) m z fun y m' z' => Bad g key u z' ∨ m.Le m' ∧ LateEnd t S o φ d.task fr P m' z'.2.1 y := by
  refine Gives.bind (door.mono fun y m' z' ⟨le, h⟩ => Gives.pure (h.imp_right fun ⟨said, hd, raw⟩ => ⟨le, ?_⟩))
  split_ifs
  · refine ⟨nofun, pairs_true (due := fun _ => True) hd (fun j hj i e => ?_) hS, ⟨List.nodup_nil, nofun⟩, nofun⟩
    rcases raw j hj with h | ⟨⟨i', hi, h⟩, -⟩ | h
    · cases h.1
    · rw [e] at h; cases h; exact (mem_inter.1 hi).2
    · exact absurd e (settled_word h.2.2 i)
  · have both (j) (hj : j ∈ t.parties \ G.corrupt) : P ∧ Framed o j fr m' z'.2.1 ∧ ∀ b' ∈ b, Idle o d j (c j) (φ b') m' z'.2.1 := by
      rcases raw j hj with h | ⟨-, h⟩ | h
      · cases h.1
      · exact ⟨(h rfl).1, (h rfl).2.1, fun _ _ => .inl (h rfl).2.2⟩
      · obtain ⟨h1, h2, hc, a, ha, h3, h4, h5, h6⟩ := h
        refine ⟨h1, h2, fun b' hb => .inr ⟨hc, a, ha, h3, h4, h5, ?_⟩⟩
        rw [done h1 b' hb j hj] at h6
        rw [h6.2]
        cases φ b' <;> simp
    obtain ⟨j, hj⟩ := honest_nonempty hG ok
    exact ⟨(both j hj).1, fun j hj => (both j hj).2.1, fun b' hb => ⟨d, rfl, fun j hj => (both j hj).2.2 b' hb⟩⟩

theorem ite_gives {α : Type} {U : Above G} {μ : Mode G (Laws U)} {z : St U} {c : Prop} [Decidable c] {p p' : Coordinator G α} {Q}
    (h : c → Gives μ p m z Q) (h' : ¬ c → Gives μ p' m z Q) : Gives μ (if c then p else p') m z Q := by
  split_ifs with e
  exacts [h e, h' e]

theorem late_rule (hG : G.Ok) (ok : t.Ok) (hS : t.parties ⊆ S) (φ : β → Option ReadyBatch) (p : PostCommit G β) : ∀ {v x new opens c due d q fr P m z},
    Door t g o d key u v x new opens c fr P q m z S → (P → Alike t g i o φ p q due) →
    ((new = false ∧ opens = false) ∨ ∃ s k, p.run g = .send s k) → (∀ y ∈ fr, y.2.1.past.length < d.past.length) →
    Gives (strict G g) (coordAfterCommit t i S p v x new opens c due) m z fun y m' z' =>
      Bad g key u z' ∨ m.Le m' ∧ LateEnd t S o φ d.task fr P m' z'.2.1 y := by
  induction p with
  | done b =>
    rintro v x new opens c due d q fr P m z door alike (⟨rfl, rfl⟩ | ⟨s, k, e⟩) -
    · rw [late_done]; exact last_rule hG ok hS door fun h b' hb => by cases hb; exact alike h
    · cases e
  | fail =>
    rintro v x new opens c due d q fr P m z door alike (⟨rfl, rfl⟩ | ⟨s, k, e⟩) -
    · rw [late_fail]; exact last_rule hG ok hS door nofun
    · cases e
  | ask y k ih =>
    intro v x new opens c due d q fr P m z door alike first short
    rw [coordAfterCommit]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ door alike first short
  | send s k ih =>
    intro v x new opens c due d q fr P m z door alike _ short
    rw [late_fly]
    refine Gives.bind (door.mono fun y m₁ z₁ ⟨le, h⟩ => ?_)
    rcases h with bad | ⟨said, hd, raw⟩
    · exact Gives.steady (bad_steady key u) bad fun _ _ _ h => .inl h
    dsimp only
    by_cases h0 : (sortMessages t y.2.1 Sends S).Nonempty
    · rw [if_pos h0]
      refine Gives.pure (.inr ⟨le, taken_holds hd (fun j hj => (raw j hj).imp_right (Or.imp (·.1) fun h => ?_)) hS⟩)
      obtain ⟨-, s', k', h', -⟩ := alike h.1
      obtain ⟨-, -, -, a, -, -, -, -, h⟩ := h
      rw [(h' j hj).1] at h
      rw [h.1]; exact ⟨rfl, nofun, nofun⟩
    rw [if_neg h0]
    have on (j) (hj : j ∈ t.parties \ G.corrupt) := ((raw j hj).resolve_left fun h => (taken_none hd h0 hj).2.1 h.2).resolve_left
      fun h => (taken_none hd h0 hj).2.2.1 h.1
    obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
    have hP := (on j₀ hj₀).1
    obtain ⟨sub, s', k', h', rest⟩ := alike hP
    have flown (j) (hj : j ∈ t.parties \ G.corrupt) := (h' j hj).1 ▸ (on j hj).2.2
    have hb (j) (hj : j ∈ t.parties \ G.corrupt) : bodies y.2.1 j = (s' j).body (o j) := by
      obtain ⟨-, a, -, -, -, -, h, -⟩ := flown j hj
      rw [bodies, (taken_none hd h0 hj).1, h]; rfl
    obtain ⟨due', fits, next⟩ := rest _ hb
    refine ite_gives (fun _ => Gives.pure (.inr ⟨le, fun j hj => ?_, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩)) fun _ => ?_
    · obtain ⟨hj, hn⟩ := List.mem_filter.1 hj
      obtain ⟨d', hd', hn⟩ := of_decide_eq_true hn
      exact ⟨(mem_sort _).2 (hS (mem_list.1 hj)), by_contra fun hc => hn (due' j (mem_sdiff.2 ⟨mem_list.1 hj, hc⟩) d' hd')⟩
    rcases e : tested t s (bodies y.2.1) with _ | f
    · refine Gives.pure (.inr ⟨le, nofun, nofun, ⟨List.nodup_nil, nofun⟩, fun x hx => ?_⟩)
      cases hx
      rw [tested] at e
      split_ifs at e with hl
      rw [if_pos (by rfl), list_toFinset]
      exact ⟨fits hl, e⟩
    refine ite_gives (fun _ => Gives.pure (.inr ⟨le, hP, fun j hj => (on j hj).2.1, nofun⟩)) fun h2 => ?_
    refine (ih _ _ (door_next (c := if new then fun j => (y.2.2 j).2 else c) y.1 sub hP (fun j hj => (h' j hj).2) hb short
      (fun j hj => ⟨(on j hj).2.1, said j, ?_⟩) hS) (fun _ => next y.1 f e h2) (.inl ⟨rfl, rfl⟩)
      fun y hy => (short y hy).trans (Nat.lt_succ_self _)).mono fun y' m' z' h => h.imp_right fun h => ⟨le.trans h.1, h.2⟩
    cases new <;> exact flown j hj
end MoulinMajority
