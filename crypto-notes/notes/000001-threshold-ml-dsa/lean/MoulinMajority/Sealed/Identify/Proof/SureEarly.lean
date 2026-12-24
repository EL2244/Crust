import MoulinMajority.Sealed.Identify.Proof.SureNext
/-! # The rounds up to the commit point, all together -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
open MoulinMajority.Packed (heardOf)
theorem only_only {γ : Type} [Zero γ] (s : Finset (Party G)) (x : Party G → γ) : only s (only s x) = only s x := by
  funext j; unfold only; split_ifs <;> rfl
theorem ite_rule {o : Table G} {q : Prop} [Decidable q] {p p' : Coordinator D α} {f : α → Coordinator D β} {Q} (u : Gives o ((if q then p else p') >>= f) m z Q) :
    Gives o (if q then p >>= f else p' >>= f) m z Q := by split_ifs at u ⊢ <;> exact u
theorem early_rule (hG : G.Ok) (hb : t.Batch) (reads : Reads D dec) (key : KeyInfo) {i} (hi : i ∈ t.signers) (p : PreCommit G (PrepResult G)) :
    ∀ (h : Record G) (e : Seat G) x m (z : St D), Base w z → p = (t.plan.party t i).after h.log.gots →
      (Fresh w t h e c x m z ∨ Tied w t h e c m z ∧ ∀ j ∈ taggers t h.log.rounds.length \ G.corrupt, Valid w t h e j (x j)) →
      Gives w.o (early (D := D) dec t key c p h x) m z fun y m' z' => Clashed w m' ∨ (Traced w m z → Traced w m' z') ∧ match y with
        | .inl f => True' t f m'
        | .inr (κ, h', x') => ∃ e', Tied w t h' e' c m' z' ∧ (∀ j ∈ t.signers \ G.corrupt, Valid w t h' e' j (x' j)) ∧
            (t.plan.party t i).after h'.log.gots = .done κ ∧ h'.log.rounds.length = lock t + 1 := by
  have pi := signers_sub hi
  have tied' {h e x m z} (st : Fresh w t h e c x m z ∨ Tied w t h e c m z ∧ ∀ j ∈ taggers t h.log.rounds.length \ G.corrupt, Valid w t h e j (x j))
      (n : ∀ s k, (t.plan.party t i).after h.log.gots ≠ .send s k) : 3 ≤ h.log.rounds.length ∧ (Tied w t h e c m z ∧
        ∀ j ∈ taggers t h.log.rounds.length \ G.corrupt, Valid w t h e j (x j)) ∧ ∃ s k r, (t.plan.party t i).after h.log.gots.dropLast = .send s k ∧
          (t.plan.party t i).after h.log.gots = k r r.list := by
    have three : 3 ≤ h.log.rounds.length := by
      by_contra u
      obtain ⟨s, k, v, -⟩ := member_short (P := t.plan) (t := t) (i := i) (γ := h.log.gots) (by rw [length_gots]; omega)
      exact n s k v
    have st := st.resolve_left fun ⟨_, u, _⟩ => by simp [u] at three
    obtain ⟨j, hj⟩ : (taggers t h.log.rounds.length \ G.corrupt).Nonempty := by
      have := honest_nonempty hG (hb.1.after hG)
      rw [after_parties (batched hb)] at this
      exact this.mono (sdiff_subset_sdiff (by unfold taggers; split_ifs; exacts [Subset.refl _, signers_sub]) (Subset.refl _))
    obtain ⟨a, -, wa⟩ := (st.1.procs j hj).2
    obtain ⟨_, u, k, -, -, -, -, was, -⟩ := wa.batch
    obtain ⟨s', k', was'⟩ := follows hG hb (gots_drop h ▸ was) i
    obtain ⟨l, y, el⟩ := (List.eq_nil_or_concat' h.log.rounds).resolve_left fun u => by simp [u] at three
    refine ⟨three, st, s', k', y.2.broadcast, gots_drop h ▸ was', ?_⟩
    have : h.log.gots = h.log.gots.dropLast ++ [(y.2.broadcast, y.2.broadcast.list)] := by simp [RoundLog.gots, el]
    rw [this, PartySteps.after_append, gots_drop, was']; exact PartySteps.after_nil _
  induction p with
  | ask x k => exact x.elim
  | done κ =>
    intro h e x m z _ q st
    obtain ⟨three, st, s, k, r, was, now⟩ := tied' st (by rw [← q]; nofun)
    have len := done_length hb pi (g := (r, r.list)) was (now.symm.trans q.symm)
    rw [List.length_dropLast, length_gots] at len
    exact Gives.pure (.inr ⟨id, e, st.1, fun j hj => st.2 j (sdiff_subset_sdiff (by unfold taggers; split_ifs; exacts [Subset.refl _, signers_sub]) (Subset.refl _) hj),
      q.symm, by omega⟩)
  | fail =>
    intro h e x m z b q st
    obtain ⟨three, st, s, k, r, was, now⟩ := tied' st (by rw [← q]; nofun)
    have le := (shape hb pi was).2.2.2.1
    rw [List.length_dropLast, length_gots] at le
    refine Gives.map (disclose_rule hG hb b st.1 three (by
      by_contra n
      obtain ⟨κ, d⟩ := lock_done hG hb hi (gots_drop h ▸ was) (by simp; omega) r
      rw [← q, d] at now; cases now) |>.mono fun y m' z' u => u.imp_right fun u => ⟨u.2, u.1⟩)
  | send s k ih =>
    intro h e x m z b q st
    have few : h.log.rounds.length ≤ lock t := length_gots h ▸ (shape hb pi q.symm).2.2.2.1
    rw [early_send, ← LawfulMonad.bind_assoc]
    refine Gives.bind ((st.elim (first_rule hG hb b) fun st => next_rule hG hb reads hi q.symm b st.1 st.2).mono fun r m₁ z₁ ⟨b₁, u⟩ => ?_)
    rcases r with f | ⟨h₁, y⟩
    · exact Gives.pure u
    rcases u with u | ⟨tr, lg, op⟩
    · exact (spares_closing m₁ z₁ b₁).mono fun _ _ _ v => .inl (u.mono v.2.1)
    dsimp only at lg op ⊢
    rw [← lg] at q few ⊢
    have one : h₁.log.rounds ≠ [] := by
      rw [lg]; rcases st with ⟨_, u, _⟩ | st
      · simp [u]
      · intro u; simpa [u] using st.1.two
    generalize ho : h₁.log.rounds.getLast?.elim ({} : Broadcast G) (·.2.broadcast) = old
    refine Gives.bind (further_rule hG hb fun r fm => ?_)
    set v := viewOf t h₁ (fun j => (y j).1.1) r h₁.log.rounds.length
    obtain ⟨names, rd, nm⟩ : ∃ names, Reading w.o (if h₁.log.rounds.length = 3 then h₁.unbound (D := D) t old.audited y else pure []) names ∧
        ∀ j ∈ names, j ∈ t.sortedParties ∧ j ∈ G.corrupt := by
      split_ifs with three
      · obtain ⟨l, y₀, el⟩ := (List.eq_nil_or_concat' h₁.log.rounds).resolve_left one
        obtain ⟨a₁, a₂, a₃⟩ := op.shown three y₀ (by simp [el])
        rw [el, List.getLast?_concat] at ho
        subst ho
        exact unbound_rule a₁ a₂ a₃
      · exact ⟨[], .pure _, nofun⟩
    refine ite_rule (Gives.bind (rd _ _ _ ?_))
    dsimp only
    by_cases nn : names ≠ []
    · rw [if_pos nn]
      exact Gives.pure (.inr ⟨tr, true_early ⟨nm, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩ rfl⟩)
    rw [if_neg nn, taggers_early few]
    refine Gives.bind (wrap_reading _ _ _ _ _ _ ?_)
    dsimp only
    set list := only t.parties fun j => (w.o (.inr (.hash (.part (v.priv j).received (fun i => (y i).1.2.2 j) (y j).2))) : Dig)
    set h₂ : Record G := { h₁ with th := w.o (.inr (.hash (.view h₁.th v.broadcast list))), log.rounds := h₁.log.rounds ++ [(fun j => (y j).1.1, v)] }
    have st₂ : Step h₁ h₂ e { e with old := h₁.th } (fun j => (y j).1.1, v) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have td := op.tied h₂ v st₂ fm
    have n₂ : h₂.log.rounds.length = h₁.log.rounds.length + 1 := by simp [st₂.rounds]
    split_ifs with bad
    · refine Gives.map ((disclose_rule hG hb b₁ td (by omega) (by unfold lock; split_ifs <;> omega)).mono fun _ _ _ u => u.imp_right fun u => ⟨u.2 ∘ tr, u.1⟩)
    refine (ih _ _ h₂ _ _ m₁ z₁ b₁ (by rw [st₂.gots.2, PartySteps.after_append, ← q]; exact (PartySteps.after_nil _).symm) (.inr ⟨td, fun j hj => ?_⟩)).mono
      fun _ _ _ u => u.imp_right fun u => ⟨u.1 ∘ tr, u.2⟩
    have hj' : j ∈ t.parties \ G.corrupt := sdiff_subset_sdiff (by unfold taggers; split_ifs; exacts [signers_sub, Subset.refl _]) (Subset.refl _) hj
    have tg : taggers t (h₂.log.rounds.length - 1) = t.parties := by rw [n₂, Nat.add_sub_cancel]; exact taggers_early few
    refine ⟨(fun j => (y j).1.1, v), by simp [st₂.rounds], _, _, list, rfl, if_pos (mem_sdiff.1 hj').1, ?_, ?_, fun i hi' u κ g ec hs => ?_⟩
    · rw [op.sums j hj', tg, n₂]; simp only [Nat.add_right_cancel_iff (n := 1) (k := 1)]
    · rw [tg, only_only]
    · exact op.tags i hi' u κ (st₂.gots.1 ▸ g) ec j hs
end MoulinMajority.Sealed.Identify.Sure
