import MoulinHelped.Witness.Bytes.RunKeyLateTag
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove.Wit

variable {tab : ByteMove.Wit.Tab ByteMove.Run.kit} {o : Oracles} {h : Bytes → Dig}
  {Lo : ByteMove.Run.Low ByteMove.Run.Below o h} {α β : Type}

variable (Lo) in
def KlEnd (p : W ByteMove.Run.Tri β) (P : β → Wires ByteMove.Run.Tri → Prop) : Prop :=
  ∀ w m b w' m', Approvals.Path Lo.act (p w) m (some b, w') m' → P b w'
theorem kl_end_bind {p : W ByteMove.Run.Tri α} {f : α → W ByteMove.Run.Tri β} {P : β → Wires ByteMove.Run.Tri → Prop}
    (v : ∀ a, KlEnd Lo (f a) P) : KlEnd Lo (p >>= f) P := by
  intro w m b w' m' hp
  rw [Byte.wc_bind_eq] at hp
  obtain ⟨⟨r, w₁⟩, m₁, -, p2⟩ := path_bind.1 hp
  rcases r with _ | a
  · obtain ⟨e, -⟩ := p2; cases e
  · exact v a w₁ m₁ b w' m' p2
theorem kl_end_pure_bind {a : α} {f : α → W ByteMove.Run.Tri β} {P : β → Wires ByteMove.Run.Tri → Prop}
    (v : KlEnd Lo (f a) P) : KlEnd Lo (pure a >>= f) P := v
theorem kl_end_of_all {p : W ByteMove.Run.Tri β} {P : β → Wires ByteMove.Run.Tri → Prop}
    (u : KlAll Lo p fun _ b w' => P b w') : KlEnd Lo p P := u
theorem kl_end_failure {P : β → Wires ByteMove.Run.Tri → Prop} : KlEnd Lo (failure : W ByteMove.Run.Tri β) P := by
  rintro w m b w' m' ⟨e, -⟩; cases e

theorem kl_fields27 (L : Link ByteMove.Run.Tri) (ht : L.task = ByteMove.Run.OnBytes.tK) (hn : L.n = 31) (htr : L.attempts = 0) :
    L.fields = [.echo "stored" L.task.partyList L.task.partyList] := by
  rw [Link.fields, if_pos htr, hn, ht]
  rfl

theorem kl_end_reply (u : ByteMove.Run.OnBytes.Sound tab Lo) {l : Link ByteMove.Run.Tri} (c : ℕ) (a b : Bytes)
    (ht : l.task = ByteMove.Run.OnBytes.tK) (hn : l.n = 30) (htr : l.attempts = 0) (hs : l.party ∈ l.task.partyList)
    (h3 : l.task.partyList.length = 3) :
    KlEnd Lo (l.reply ByteMove.Run.kit c a b) fun y w' => (∃ l', w'.links[c]? = some l' ∧ l'.isOpen) → 64 ≤ y.length := by
  unfold Link.reply
  dsimp only
  simp only [hn, htr, ht, reduceIte, Nat.reduceAdd, Nat.reduceEqDiff, Link.facts, ne_eq, not_true_eq_false, and_false]
  refine kl_end_bind fun s => ?_
  refine kl_end_bind fun _ => ?_
  refine kl_end_bind fun _ => ?_
  split
  all_goals try exact kl_end_failure
  rename_i x _
  split
  · refine kl_end_bind fun _ => ?_
    refine kl_end_bind fun _ => ?_
    refine kl_end_bind fun bad => ?_
    refine kl_end_pure_bind ?_
    refine kl_end_pure_bind ?_
    refine kl_end_bind fun dg => ?_
    refine kl_end_pure_bind ?_
    simp only [reduceIte, Nat.reduceEqDiff, false_and]
    refine kl_end_pure_bind ?_
    rw [Link.owing, if_neg fun v => (by decide : (31 : ℕ) ≠ 19) v.1, if_neg fun v => v.2 rfl]
    refine kl_end_pure_bind ?_
    refine kl_end_bind fun before => ?_
    refine kl_end_bind fun said => ?_
    refine kl_end_bind fun now => ?_
    simp only [show ByteMove.Run.OnBytes.tK.slots = 0 from rfl, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    split
    · refine kl_end_bind fun _ => ?_
      exact kl_end_of_all (kl_all_put u c _ (kl_fields27 _ rfl rfl rfl) (by simpa [ht] using hs) (by simpa [ht] using h3))
    · exact kl_end_of_all (kl_all_put u c _ (kl_fields27 _ rfl rfl rfl) (by simpa [ht] using hs) (by simpa [ht] using h3))
  · refine kl_end_bind fun bad => ?_
    refine kl_end_pure_bind ?_
    refine kl_end_pure_bind ?_
    refine kl_end_bind fun dg => ?_
    refine kl_end_pure_bind ?_
    simp only [reduceIte, Nat.reduceEqDiff, false_and]
    refine kl_end_pure_bind ?_
    rw [Link.owing, if_neg fun v => (by decide : (31 : ℕ) ≠ 19) v.1, if_neg fun v => v.2 rfl]
    refine kl_end_pure_bind ?_
    refine kl_end_bind fun before => ?_
    refine kl_end_bind fun said => ?_
    refine kl_end_bind fun now => ?_
    simp only [show ByteMove.Run.OnBytes.tK.slots = 0 from rfl, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    split
    · refine kl_end_bind fun _ => ?_
      exact kl_end_of_all (kl_all_put u c _ (kl_fields27 _ rfl rfl rfl) (by simpa [ht] using hs) (by simpa [ht] using h3))
    · exact kl_end_of_all (kl_all_put u c _ (kl_fields27 _ rfl rfl rfl) (by simpa [ht] using hs) (by simpa [ht] using h3))

theorem kl_long (u : ByteMove.Run.OnBytes.Sound tab Lo) {w : Wires ByteMove.Run.Tri} {c : ℕ} {l : Link ByteMove.Run.Tri}
    (hl : w.links[c]? = some l) (ht : l.task = ByteMove.Run.OnBytes.tK) (hn : l.n = 30) (htr : l.attempts = 0)
    (hs : l.party ∈ l.task.partyList) (h3 : l.task.partyList.length = 3) {a b : Bytes} {m : ByteMove.Run.Below} {y : Bytes}
    {w' : Wires ByteMove.Run.Tri} {m' : ByteMove.Run.Below} (hp : Lo.Makes (.reply c a b) (w, m) (some y) (w', m'))
    (op : ∃ l', w'.links[c]? = some l' ∧ l'.isOpen) : 64 ≤ y.length := by
  have hp₀ : Approvals.Path Lo.act (act ByteMove.Run.kit (.reply c a b) w) m (some y, w') m' := hp
  simp only [act] at hp₀
  rw [Byte.wc_bind_eq] at hp₀
  obtain ⟨⟨r, w₁⟩, m₁, ⟨e1, e2⟩, p2⟩ := path_bind.1 hp₀
  cases e1
  rw [e2] at p2
  have hp' : Approvals.Path Lo.act (l.reply ByteMove.Run.kit c a b w) m (some y, w') m' := by
    simpa [hl] using p2
  exact kl_end_reply u c a b ht hn htr hs h3 w m y w' m' hp' op
end MoulinHelped.OnBytes.Witness
