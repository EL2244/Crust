import Block.Proof.Second.Base
/-! # The core gives the true check values -/
noncomputable section
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J J' : Joint} {s : Said}

/-- A look at the board changes the memo and the core's public state alone, and keeps the facts. -/
structure After (g : Table) (bad : ℕ → Prop) (Q : Caps) (s : Said) (J J' : Joint) : Prop where
  same : Same J J'
  inv : J'.Inv g bad Q s
  kept : ∀ o, J.p.Kept o → J'.p.Kept o
  key : ∀ k, J.p.key = some k → J'.p.key = some k
theorem After.refl (F : J.Inv g bad Q s) : After g bad Q s J J := ⟨⟨rfl, rfl, rfl, fun _ _ => id⟩, F, fun _ => id, fun _ => id⟩
theorem After.trans {J'' : Joint} (a : After g bad Q s J J') (b : After g bad Q s J' J'') : After g bad Q s J J'' :=
  ⟨⟨b.same.b.trans a.same.b, b.same.B.trans a.same.B, b.same.u.trans a.same.u, fun c δ h => b.same.check c δ (a.same.check c δ h)⟩,
    b.inv, fun o h => b.kept o (a.kept o h), fun k h => b.key k (a.key k h)⟩
theorem cancels_iff (hQ : Q.names = 1) (τ δ : F) : Core.Cancels Q {τ} δ ↔ τ + δ = 0 := by simp [Core.Cancels, hQ]
theorem batch_of {t : Task} (h : t.receivers = none) : ∃ old x S k, t = .batch old x S k := by
  cases t <;> simp [Task.receivers] at h ⊢
/-- A complete check whose value is noted was asked at this place. -/
theorem Joint.Inv.asked (F : J.Inv g bad Q s) {a : Place} (n : J.Named a.sid a.task) (h : (J.B.check bad a.at).isSome)
    (c : J.n.check (a.sid, a.view.length) ≠ none) : J.Asked g bad a := by
  obtain ⟨-, ⟨d, -, -, sh⟩, -⟩ := F.board.vowed a.at _ (F.board.vowed_of h (Task.Fit.honest (F.started.fit _ _ n)))
  have same {a' : Place} (k : J.Asked g bad a') (e : a.sid = a'.sid) (l : a.view.length = a'.view.length) : J.Asked g bad a :=
    F.place_eq n k.1.1 h k.2.1 e l ▸ k
  rcases sh with ⟨r, ⟨sd, D, x, db, e⟩ | ⟨Xi, bits, t', y, sd, D, x, db, e, q⟩⟩ | ⟨r, D, dw, e⟩
  · have l : a.view.length = 2 := congrArg List.length e
    rcases (F.keyed _ _ d r).stage with k | ⟨_, _, _, _, k, -⟩
    · exact absurd (l ▸ k.1) c
    · exact same k rfl l
  · have l : a.view.length = 5 := congrArg List.length e
    rcases (F.keyed _ _ d r).stage with k | ⟨sd', D', x', db', k, m⟩
    · exact absurd (l ▸ k.2.1) c
    · have e' := F.place_eq q.1.1.1 k.1.1 q.1.2.1 k.2.1 rfl rfl
      rcases m with m | ⟨-, m | ⟨_, _, _, _, m, -⟩⟩
      · exact absurd (e' ▸ q.2) m
      · exact absurd (l ▸ m.1) c
      · exact same m rfl l
  · have l : a.view.length = 1 := congrArg List.length e
    obtain ⟨old, x, S, k, e'⟩ := batch_of r
    have d' : J.Drawn a.sid (.batch old x S k) := e' ▸ d
    rcases (F.batched _ _ _ _ _ d').stage with k | ⟨_, _, k, -⟩
    · exact absurd (l ▸ k.1) c
    · exact same k rfl l

/-- The facts last when one check of the session `sid` is noted, if they hold for that session. -/
theorem Joint.Inv.noted (F : J.Inv g bad Q s) {sid l : ℕ} {t : Task} (d : J.Drawn sid t) {δ : Moulin.F} {n' : Memo} {p' : Public}
    (was : J.n.check (sid, l) = none) (chk : n'.check = update J.n.check (sid, l) (some δ)) (first : n'.first = J.n.first)
    (round : n'.round = J.n.round) (second : ∀ x ≠ sid, n'.second x = J.n.second x)
    (rest : p'.made = J.p.made ∧ p'.count = J.p.count ∧ p'.signed = J.p.signed ∧ p'.tries = J.p.tries ∧ p'.coins = J.p.coins)
    (keying : ∀ x ≠ sid, p'.keying x = J.p.keying x) (began : (p'.keying sid).isSome → (J.p.keying sid).isSome)
    (kept : J.p.Kept sid → p'.Kept sid) (batch : ∀ x ≠ sid, p'.batch x = J.p.batch x)
    (key : p'.key = J.p.key ∨ J.p.key = none ∧ t.gen ∧ l = 5)
    (keyed : t.receivers.isSome → (⟨J.b, n', J.B, p', J.u⟩ : Joint).Keyed g bad sid t)
    (batched : ∀ old h S k, t = .batch old h S k → (⟨J.b, n', J.B, p', J.u⟩ : Joint).Batched g bad sid old t) :
    After g bad Q s J ⟨J.b, n', J.B, p', J.u⟩ := by
  have e : Same J ⟨J.b, n', J.B, p', J.u⟩ := ⟨rfl, rfl, rfl, fun c x h => by
    show n'.check c = _
    rw [chk, update_of_ne (fun e => by rw [e, was] at h; cases h)]; exact h⟩
  have other {x : ℕ} (ne : x ≠ sid) (l') : n'.check (x, l') = J.n.check (x, l') := by
    rw [chk, update_of_ne fun e => ne (congrArg Prod.fst e)]
  have kp o : J.p.Kept o → p'.Kept o := fun h => by
    by_cases c : o = sid
    · exact c ▸ kept (c ▸ h)
    · exact h.imp fun _ q => (keying o c).trans q
  have ky k : J.p.key = some k → p'.key = some k := fun h => key.elim (·.trans h) fun c => by rw [c.1] at h; cases h
  refine ⟨e, ⟨e.boarded F.board, { F.started with
    gen := fun h => F.started.gen (rest.1 ▸ h), began := fun x h => ?_, room := ?_, old := fun x t' d' o h c => ?_
    fresh := fun x h => ?_, signed := fun m hm => F.started.signed m (rest.2.2.1 ▸ hm)
    opened := by simp only [rest.2.2.1, rest.2.2.2.1]; exact F.started.opened
    coins := rest.2.2.2.2.trans F.started.coins
    joined := fun x h => let ⟨k, hk⟩ := Option.isSome_iff_exists.1 (F.started.joined x h); Option.isSome_iff_exists.2 ⟨k, ky k hk⟩ }, fun x t' d' r => ?_,
    fun x old h S k d' => ?_, fun x k => ?_, fun h => ?_⟩, kp, ky⟩
  · show p'.made = true
    rw [rest.1]
    by_cases c : x = sid
    · exact F.started.began sid (began (c ▸ h))
    · exact F.started.began x (keying x c ▸ h)
  · show ∃ R Z : Finset ℕ, _ ∧ p'.count.1 + _ ≤ _ ∧ p'.count.2 + _ ≤ _ ∧ _
    rw [rest.2.1]; exact F.started.room
  · obtain ⟨a, b, c⟩ := F.started.old x t' d' o h c; exact ⟨a, ky _ b, kp _ c⟩
  · have ne : x ≠ sid := fun c => by have := d.2; rw [← c, show J.b.drawn x = none from h] at this; cases this
    obtain ⟨a, b, c⟩ := F.started.fresh x h
    exact ⟨(keying x ne).trans a, (batch x ne).trans b, fun l' => (other ne l').trans (c l')⟩
  · by_cases c : x = sid
    · subst c; obtain rfl := d.1.unique d'.1; exact keyed r
    · obtain ⟨a, b⟩ := F.keyed x t' d' r
      refine ⟨first ▸ a, b.imp (fun h => ⟨(other c 2).trans h.1, (other c 5).trans h.2.1, (keying x c).trans h.2.2⟩) ?_⟩
      rintro ⟨sd, D, y, db, k, m⟩
      refine ⟨sd, D, y, db, e.asked k, m.imp id fun m => ⟨(second x c).trans m.1, m.2.imp
        (fun h => ⟨(other c 5).trans h.1, (keying x c).trans h.2⟩) ?_⟩⟩
      rintro ⟨Xi, bits, t'', y', k', m'⟩
      exact ⟨Xi, bits, t'', y', e.asked k', fun a b => ⟨kp _ (m' a b).1, fun c => ky _ ((m' a b).2 c)⟩⟩
  · by_cases c : x = sid
    · subst c; obtain rfl := d.1.unique d'.1; exact batched _ _ _ _ rfl
    · obtain ⟨a, b⟩ := F.batched x old h S k d'
      refine ⟨first ▸ a, b.imp (fun h => ⟨(other c 1).trans h.1, (batch x c).trans h.2⟩) ?_⟩
      rintro ⟨D, dw, k', m⟩
      exact ⟨D, dw, e.asked k', fun a => (batch x c).trans (m a)⟩
  · have := F.tried x k
    unfold Joint.Tried at this ⊢
    simp only [round, rest.2.2.2.1]; exact this
  · rcases key with key | ⟨-, gen, rfl⟩
    · refine key.trans (F.unset fun x c n => ?_)
      by_contra ne
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ne
      have := e.check _ _ hy
      rw [h x c n] at this; cases this
    · cases t with
      | keygen c => have := h sid c d.1; rw [show _ = n'.check (sid, 5) from rfl, chk, update_self] at this; cases this
      | _ => cases gen
end Block.Middle.OnCore
