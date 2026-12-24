import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreNumbersD
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Numbers
open Classical Finset Function Common Common.Hop MoulinMajority
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}
open List (Forall₂)
variable {K : KeyRel} {w w' : World G} {a a' : PrepRun G} {s s' : State G} {L L' : ℕ → Option (ℕ × ℕ)}
  {T : Low G (Table G)} {D : Row → Low G (ℕ → Pair)} {wide : Low G Vals}

theorem WR.at (h : WR K w w') {c : ℕ} (e : w.runs[c]? = some a) : ∃ a', w'.runs[c]? = some a' ∧ Er K a a' := by
  have := rel_get h.runs c; rw [e] at this; revert this; cases w'.runs[c]? <;> rintro ⟨⟩; exact ⟨_, rfl, by assumption⟩
theorem Er.heard (F : Fair K) (v : Er K a a') (r p x) : Er K (heard a r p x) (heard a' r p x) := by
  have tw := v.2.1.twins F
  obtain ⟨j, ⟨t, past⟩, own, log, wt, res⟩ := a; obtain ⟨j', ⟨t', past'⟩, own', log', wt', res'⟩ := a'
  obtain ⟨⟨⟩, v, ⟨⟩⟩ := v
  refine ⟨?_, v, rfl⟩
  unfold MoulinHelped.heard; dsimp only at *
  rw [← tw.atReceives, ← tw.atReceivers]
  cases v <;> rfl
theorem lock_reply (ds : Dist (ids w')) (h : WR (Kr (ids w')) w w') (u : SR (Kr (ids w')) L s s') {c r r₁} (p) (e : w.runs[c]? = some a)
    (g : ¬ Mute a → (r :: a.transcript.past).getLast? = some r₁)
    (fresh : ¬ Mute a → ∀ I ∈ (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid, ∀ J ∈ ids w, J.2.2 = I.2.2 → J = I) (old : ∀ n < s.runs.length, L' n = L n)
    (new : L' s.runs.length = some (code r₁.sid, (keyIn a.transcript.task).elim (code r₁.sid) (·.keyNo))) :
    Lock (Replied w w' s L L' c r) (answer Task.plan (coded (modeOf T D wide)) (.reply c r p) w s) (answer Task.plan (modeOf T D wide) (.reply c r p) w' s') := by
  have F := ds.fair
  obtain ⟨a', e', v⟩ := h.at e
  obtain ⟨q, mu⟩ := h.hears F (r := r) (p := p) e e' v
  rcases y : w.hears c r p with _ | x | k
  · rw [answer_reply_none _ _ _ y, answer_reply_none _ _ _ (q ▸ y)]
    exact .ret ⟨rfl, ds, le_rfl, ⟨[], by simp⟩, h, ⟨rfl, fun _ _ => rfl, fun b m => ⟨b, m, rfl, .inr ⟨rfl, by cases e.symm.trans m; exact mu.1 y⟩⟩, fun _ => .inl⟩, .inl ⟨u, rfl⟩⟩
  · rw [answer_reply_word _ _ _ e y, answer_reply_word _ _ _ e' (q ▸ y)]
    exact .ret ⟨rfl, ds, le_rfl, ⟨[], by simp⟩, h.set c v.halt, .set e (b := { a with wait := none }) rfl (.inr ⟨rfl, .inl rfl⟩) rfl fun _ => .inl, .inl ⟨u, rfl⟩⟩
  have nm : ¬ Mute a := fun m => by rw [mu.2 m] at y; cases y
  rw [answer_reply _ _ _ e y, answer_reply _ _ _ e' (q ▸ y)]
  have dr := v.2.cons r
  refine Lock.bind (P := fun y y' => y.2 = s ∧ y'.2 = s' ∧ WR (Kr (ids w')) y.1 y'.1 ∧ y.1.runs = w.runs ∧ y.1.committed = w.committed ∧ y'.1.committed = w'.committed) ?_ ?_
  · have := dr.sid F; revert this; unfold World.drawn
    cases Transcript.sid ⟨a.transcript.task, _⟩ <;> cases Transcript.sid ⟨a'.transcript.task, _⟩ <;> rintro ⟨⟩
    · exact .ret ⟨rfl, rfl, h, rfl, rfl, rfl⟩
    rename_i ir; dsimp only; rw [rel_lookup h.tables fun _ _ x => ir.iff F x]; split_ifs
    · exact .ret ⟨rfl, rfl, h, rfl, rfl, rfl⟩
    · exact Lock.bind (P := fun y y' => y.1 = y'.1 ∧ y.2 = s ∧ y'.2 = s') ((Lock.refl T).map fun _ _ z => ⟨z, rfl, rfl⟩) fun _ _ z =>
        .ret ⟨z.2.1, z.2.2, ⟨h.1, h.2, .cons ⟨ir, z.1⟩ h.3, h.4⟩, rfl, rfl, rfl⟩
  rintro ⟨w₁, s₁⟩ ⟨w₁', s₁'⟩ ⟨e₁, e₂, h₁, rs, cm, cm'⟩
  dsimp only at e₁ e₂ h₁ rs cm cm'; subst s₁ s₁'
  have i₁ : ids w₁' = ids w' := congrArg (List.map Prod.fst) cm'; have i₂ : ids w₁ = ids w := congrArg (List.map Prod.fst) cm
  have tw := v.2.1.twins F
  refine Lock.bind (P := fun y y' => y.1 = y'.1 ∧ y.2 = s ∧ y'.2 = s') ?_ ?_
  · have dw : Draws a ↔ Draws a' := by rw [Draws, Draws, v.2.2, tw.atRounders, tw.atAttempts, show a'.party = a.party by rw [v.1]]
    by_cases z : Draws a
    · rw [if_pos z, if_pos (dw.1 z)]
      show Lock _ (_ <$> D a.transcript.task.roundingRow) (_ <$> D a'.transcript.task.roundingRow)
      rw [tw.atRoundingRow]; exact (Lock.refl _).map fun _ _ z => ⟨z, rfl, rfl⟩
    · rw [if_neg z, if_neg (mt dw.2 z)]; exact .ret ⟨by rw [v.1], rfl, rfl⟩
  rintro ⟨x, s₁⟩ ⟨x', s₁'⟩ ⟨e₁, e₂, e₃⟩
  dsimp only at e₁ e₂ e₃; subst x' s₁ s₁'
  have v₁ := v.heard F r p x
  have hd {b : PrepRun G} {w₀ : World G} (rs' : w₀.runs = w₁.runs.set c b) (t : b.transcript = (heard a r p x).transcript)
      (q : ∀ I ∈ ids w₀, I ∈ ids w ∨ (heard a r p x).transcript.sid = some I) : Heard w w₀ c r :=
    .set e (b := b) (by rw [t]; rfl) (.inl ⟨by rw [t]; rfl, nm⟩) (rs ▸ rs') fun I m => (q I m).imp_right fun z => ⟨nm, z⟩
  cases k with
  | ask x _ => exact x.elim
  | fail =>
    exact .ret ⟨rfl, i₁ ▸ ds, (congrArg Kr i₁).ge, ⟨[], by simpa using i₁⟩, i₁ ▸ h₁.set c v₁, hd rfl rfl fun _ m => .inl (i₂ ▸ m), .inl ⟨i₁ ▸ u, rfl⟩⟩
  | send m k =>
    have ow := h₁.own F v₁
    refine .ret ⟨congrArg (fun o => Response.sent (m.body o)) ow, i₁ ▸ ds, (congrArg Kr i₁).ge, ⟨[], by simpa using i₁⟩, ?_, hd (w₀ := w₁.flown c _ m k) rfl rfl
      fun _ m => .inl (i₂ ▸ m), .inl ⟨i₁ ▸ u, rfl⟩⟩
    show WR (Kr (ids w₁')) (w₁.flown c _ m k) (w₁'.flown c _ m k)
    rw [i₁]; unfold World.flown; rw [ow]
    refine ⟨rel_set h₁.1 (by exact ⟨by rw [v₁.1], v₁.2⟩) c, ?_, h₁.3, h₁.4⟩
    rw [show (heard a' r p x).party = (heard a r p x).party by rw [v₁.1]]; dsimp only; split_ifs
    exacts [.cons ⟨rfl, v₁.2, rfl⟩ h₁.2, h₁.2]
  | done κ =>
    have v₂ : Er (Kr (ids w')) { heard a r p x with result := some κ } { heard a' r p x with result := some κ } := ⟨by rw [v₁.1], v₁.2⟩
    refine (lock_commit (a := { heard a r p x with result := some κ }) (a' := { heard a' r p x with result := some κ }) (w := { w₁ with runs := w₁.runs.set c _ }) (w' := { w₁' with runs := w₁'.runs.set c _ }) (i₁ ▸ ds) (i₁ ▸ h₁.set c v₂) (i₁ ▸ u) (i₁ ▸ v₂)
      (g nm) (fun I m J m' => fresh nm I m J (i₂ ▸ m')) old new κ).imp fun y y' ⟨z₁, z₂, ⟨E, z₃⟩, z₄, z₅, z₆, z₇⟩ => ?_
    have z₃ : ids y'.1.2 = ids w' ++ E := i₁ ▸ z₃
    exact ⟨z₁, z₂, z₃ ▸ Kr.grow E, ⟨E, z₃⟩, z₄, hd z₅ rfl fun I m => (z₆ I m).imp_left (i₂ ▸ ·), .inr z₇⟩
theorem lock_start (F : Fair K) (h : WR K w w') (u : SR K L s s') {t t'} (tr : Tr K t t') (j) :
    Lock (fun y y' => y.2 = s ∧ y'.2 = s' ∧ WR K y.1.2 y'.1.2 ∧ y'.1.2.committed = w'.committed ∧ (y.1.2 = w ∨ y.1.2 = w.begun Task.plan j t))
      (answer Task.plan (coded (modeOf T D wide)) (.start j t) w s) (answer Task.plan (modeOf T D wide) (.start j t') w' s') := by
  have tw := tr.twins F
  rw [answer_start, answer_start]
  have e : w.Starts j t (s.share t j).isSome ↔ w'.Starts j t' (s'.share t' j).isSome := by
    rw [World.Starts, World.Starts, u.share F tr, tw.ok, tw.atParties, tw.atReceivers, tw.atIsLeader, tw.atCap, h.runs.length_eq,
      rel_count h.runs fun a a' v => ?_]
    have := v.2.1.twins F; rw [this.atIsLeader, this.atCap, show a'.party = a.party by rw [v.1]]
  show Lock _ (.ret (if w.Starts j t (s.share t j).isSome then _ else _, s)) (.ret (if w'.Starts j t' (s'.share t' j).isSome then _ else _, s'))
  by_cases c : w.Starts j t (s.share t j).isSome
  · rw [if_pos c, if_pos (e.1 c)]
    exact .ret ⟨rfl, rfl, ⟨rel_snoc h.1 ⟨by rw [tw.party], tr, rfl⟩, h.2, h.3, h.4⟩, rfl, .inr rfl⟩
  · rw [if_neg c, if_neg (mt e.2 c)]; exact .ret ⟨rfl, rfl, h, rfl, .inl rfl⟩
theorem lock_abort (F : Fair K) (h : WR K w w') (c) :
    Lock (fun y y' => y.1.1 = y'.1.1 ∧ y.2 = s ∧ y'.2 = s' ∧ WR K y.1.2 y'.1.2 ∧ y'.1.2.committed = w'.committed ∧
        (y.1.2 = w ∨ ∃ a ∈ w.runs[c]?, y.1.2 = { w with runs := w.runs.set c { a with wait := none } }))
      (answer Task.plan (coded (modeOf T D wide)) (.abort c) w s) (answer Task.plan (modeOf T D wide) (.abort c) w' s') := by
  rw [answer_stop, answer_stop]
  have := rel_get h.runs c; revert this
  cases w.runs[c]? <;> cases w'.runs[c]? <;> rintro ⟨⟩
  · exact .ret ⟨rfl, rfl, rfl, h, rfl, .inl rfl⟩
  rename_i a a' v
  refine .ret ⟨?_, rfl, rfl, h.set c v.halt, rfl, .inr ⟨a, rfl, rfl⟩⟩
  dsimp only
  rw [h.own F v, (v.2.1.twins F).atAttempts, v.2.2, show a'.wait = a.wait by rw [v.1], show a'.log = a.log by rw [v.1], show a'.own = a.own by rw [v.1]]
theorem verdict_eq (F : Fair K) (u : SR K L s s') (n m σ) : KeyOnly.stock false false (.forged n m σ) s = KeyOnly.stock false false (.forged n m σ) s' := by
  unfold KeyOnly.stock adversaryWins; congr 1; dsimp only
  have := rel_get u.stored n; revert this
  rcases s.stored[n]? with _ | ⟨j, k, x⟩ <;> rcases s'.stored[n]? with _ | ⟨j', k', x'⟩ <;> rintro ⟨⟩
  · rfl
  rename_i v; have hk : K k k' := v.2.1; obtain ⟨-, e₁, e₂⟩ := F.same _ _ hk
  have e (mu : Bytes) : (∀ y ∈ s.sessions, y.1 = k.keyNo → s.Signed y.2.1 → if false then y.2.2.2 ≠ mu else y.2.2.1 ≠ m) ↔
      ∀ y ∈ s'.sessions, y.1 = k'.keyNo → s'.Signed y.2.1 → if false then y.2.2.2 ≠ mu else y.2.2.1 ≠ m := rel_forall u.sessions fun y y' ⟨⟨l, l', p₁, p₂, p₃⟩, p₄, p₅⟩ => by
    rw [p₂, p₃, (F.iff _ _ _ _ p₁ hk).2, p₅, State.Signed, State.Signed, (p₄.1.twins F).atSigners]
    exact imp_congr_right fun _ => imp_congr_left (forall₂_congr fun j _ => or_congr (rel_exists u.tags fun τ τ' z => by rw [z.1, z.2.1.iff F p₄]) (by
      rw [List.mem_map, List.mem_map]; exact rel_exists u.fast.marks fun τ τ' z => by rw [Prod.ext_iff, Prod.ext_iff, z.1.1, z.1.2.iff F p₄]))
  obtain ⟨_, _, _, rho, v⟩ := k; obtain ⟨_, _, _, rho', v'⟩ := k'; cases e₁; cases e₂
  simp only [Option.elim, KeyInfo.pk]
  congr 1; funext A; congr 1; funext ok; congr 1; funext mu; congr 1
  exact decide_eq_decide.2 (and_congr_right fun _ => e mu)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Numbers
