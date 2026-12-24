import Pingo.Game.Inner.Attempts.Keep

/-! # Pingo: a call that changes one attempt, and the toss -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation Ledger
open JointTest (Test)
variable {Γ : Family} {G : Setting Γ} {l : Ledger Γ} {s : St Γ} {u : Sim Γ} {c : G.T.Core} {a r : ℕ}
  {L : Layout Γ} {pid : Dig} {b k : Serial} {x : Inner Γ} {y : x.Ans} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge}

/-- Two values of one draw. -/
theorem coupled_maps {α β γ : Type} {Rel : β → γ → Prop} (p : PMF α) {f : α → β} {g : α → γ} (h : ∀ v, Rel (f v) (g v)) :
    Coupled Rel 1 0 (p.map f) (p.map g) := ((Coupled.refl p).mono (fun v _ e => e ▸ h v) le_rfl le_rfl).map
/-- The relation after a toss or a score on attempt `k` of block `b`, where stage 14 changes the secrets of this attempt alone. -/
theorem Link.one (K : Link G l s u c a r) (ok : l.Allows G.C T pick x) (e : l.layout pid = some L) (hb : b < L.blocks)
    (hk : k < L.size) (hx : (∃ v, x = .toss pid b k v) ∨ ∃ j v, x = .score pid b k j v) {late}
    (other : ∀ p b' k' j, (p, b', k') ≠ (pid, b, k) → late p b' k' j = s.late p b' k' j)
    (nonce : ∀ j, (late pid b k j).elim 0 (·.nonce) = (s.late pid b k j).elim 0 (·.nonce)) {z : G.T.Clean}
    (M : Match G (⟨x, y⟩ :: l) { s with late := late } L pid b k z) :
    Link G (⟨x, y⟩ :: l) { s with late := late } u (update c.1 (number u L pid b k) (some z), c.2.1, c.2.2) a r := by
  have ans : isAnswer x = false := by rcases hx with ⟨v, rfl⟩ | ⟨j, v, rfl⟩ <;> rfl
  refine Link.next (s := s) (u := u) (c := c) (by rw [ans]; exact K) ok (by rcases hx with ⟨v, rfl⟩ | ⟨j, v, rfl⟩ <;> simp)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ K.pick K.key K.lock K.good K.msgs ⟨rfl, rfl⟩ (fun n h => ?_) (fun p L' b' k' e' hb' hk' => ?_)
    (fun _ => .inl) K.count (fun vw j w p b' L' _ _ _ => ⟨rfl, ?_⟩) (by rcases hx with ⟨v, rfl⟩ | ⟨j, v, rfl⟩ <;> simp)
  · have := (K.number_lt e hb hk).1
    show update c.1 _ _ n = none
    rw [update_of_ne (by omega), K.fresh n h]
  · rw [slot_update]; split_ifs with q
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := K.number_inj e' hb' hk' e hb hk q; exact M
    · have n : (p, b', k') ≠ (pid, b, k) := fun w => q (by cases w; cases e.symm.trans e'; rfl)
      refine (K.slots p L' b' k' e' hb' hk').keep K.legal ok ⟨fun v w => ?_, fun ct j z L w => ?_, fun j v w => ?_, fun _ => ?_, rfl,
        fun j => other _ _ _ j n⟩ rfl fun _ => id
      · rcases hx with ⟨v, rfl⟩ | ⟨j, v, rfl⟩ <;> cases w; exact n rfl
      · rcases hx with ⟨v, rfl⟩ | ⟨j, v, rfl⟩ <;> cases w
      · rcases hx with ⟨v, rfl⟩ | ⟨j, v, rfl⟩ <;> cases w; exact n rfl
      · rcases hx with ⟨v, rfl⟩ | ⟨j, v, rfl⟩ <;> exact got_skip (by simp)
  · simp only [St.nonce, show ¬ 14 < 7 by omega, if_false]
    by_cases n : (p, b', w.k) = (pid, b, k)
    · cases n; exact nonce j
    · rw [other _ _ _ j n]

theorem joined_toss (G : Setting Γ) (pid : Dig) (b k : Serial) (v : Place Γ → Fixed) : Joined G (.toss pid b k v) := by
  intro l s u c a r t K ok
  obtain ⟨fresh, ⟨L, e, hb, hk⟩, shut⟩ := id ok
  replace e : l.layout pid = some L := e
  have M := K.slots pid L b k e hb hk
  have cl : ¬ Closed l pid b := fun h =>
    let ⟨p, ac, hp⟩ := exists_honest_active G.facts.row G.facts.few L b; shut p (h.opened K.legal e hp ac)
  have allow : (c.slot (number u L pid b k) (G.team L b)).Allows (.toss (entries u.tapes L pid b v)) :=
    ⟨by rw [M.tossed, fresh]; rfl, by rw [M.closed, if_neg cl]⟩
  have run := run_onAttempt (K.number_lt e hb hk).2 (.toss (entries u.tapes L pid b v)) t allow (by simp [Test.Act.isRelease])
  have left : G.left l (.toss pid b k v) s t = (Common.unif (Party Γ → Γ.tw.W)).map fun ω => ((ω, s), t) := by
    simp only [Setting.left, stage, base, truth, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  rw [left]
  simp only [Setting.right, fake, e, Option.elim_some, lawWith_map]
  erw [run]
  simp only [Test.cleanAct, lawWith_map, lawWith_sample, PMF.map_comp]
  refine coupled_maps _ fun ω => ⟨rfl, rfl, ?_⟩
  refine Link.one (late := s.late) K ok e hb hk (.inl ⟨v, rfl⟩) (fun _ _ _ _ _ => rfl) (fun _ => rfl) ?_
  have op j : Opened (⟨.toss pid b k v, ω⟩ :: l) pid b j ↔ l.Opened pid b j := by simp [ok.opened_iff K.legal]
  have cl' : Closed (⟨.toss pid b k v, ω⟩ :: l) pid b ↔ Closed l pid b := by simp [closed_iff ok K.legal]
  refine ⟨M.team, by simp [K.tapes], fun j => (M.images j).trans (op j).symm, M.closed.trans (by simp only [cl']),
    fun j => M.scored j, fun j o => M.late j ((op j).1 o), fun all => ?_, fun h => ?_⟩
  · rw [got_skip (by simp)]; exact M.shown all
  · obtain ⟨vw, w, e, f, g⟩ := M.released h
    exact ⟨vw, w, ok.scene e, ok.place f, g⟩
end Pingo.Game.Attempts
