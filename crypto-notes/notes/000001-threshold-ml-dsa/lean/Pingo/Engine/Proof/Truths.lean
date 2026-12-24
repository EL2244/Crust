import Pingo.Engine.Proof.Struct
/-! The sums in the log stay true, or stay the bits of the masked coins. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


/-- A complete label after a send: it was complete before, on an entry that is kept or cut, or it is the new label. -/
theorem Ready.drawn_after {s : Mid G} {i i' : G.Party} {ν ν' : G.Nonce} {h h' : Entry G} (hs : Inv s) (hr : Ready s i ν h)
    {ρ : Rules G} {o : G.Out × G.Log} (ho : o ∈ (ρ.send s.table s.log h.L h.j h.v).support)
    (hh : (s.after i ν h o.2).hist i' ν' = some h') {r : ℕ} (le : r ≤ h'.v.len) {τ : G.Msg}
    (hd : o.2.drawn (r + 1) (h'.v.digest r) = some τ) :
    (∃ i₁ ν₁ h₁, s.hist i₁ ν₁ = some h₁ ∧ r ≤ h₁.v.len ∧ h₁.L = h'.L ∧ cut h₁.v r = cut h'.v r ∧
      s.log.drawn (r + 1) (h₁.v.digest r) = some τ) ∨
    (r = h.v.len ∧ h'.L = h.L ∧ cut h'.v r = h.v ∧ h.v.len < last h.L ∧ τ ∈ (ρ.sum s.table s.log h.L h.v).support ∧
      Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) := by
  have hs' := hs.after hr ho
  have c' := ((hs'.entry _ _ _ hh).2.2.2.1).cut r
  have old : s.log.drawn (r + 1) (h'.v.digest r) = some τ → ∃ i₁ ν₁ h₁, s.hist i₁ ν₁ = some h₁ ∧ r ≤ h₁.v.len ∧ h₁.L = h'.L ∧
      cut h₁.v r = cut h'.v r ∧ s.log.drawn (r + 1) (h₁.v.digest r) = some τ := fun e => by
    obtain ⟨i₁, ν₁, h₁, a, b, -⟩ := (hs.sums (r + 1) (h'.v.digest r)).1 (by simp [e])
    rw [← cut_now le] at b
    obtain ⟨-, d, f⟩ := hs.same_label a c' b.label.1 b.label.2
    exact ⟨i₁, ν₁, h₁, a, b.label.1, d, f, by rwa [b.label.2, cut_now le]⟩
  rcases send_log ho with ⟨a, b, m, τ', hτ, e⟩ | ⟨a, -, m, e⟩ | ⟨a, m, e⟩ <;> rw [e] at hd
  · simp only [Log.fix, Log.note] at hd
    split_ifs at hd with k
    · obtain rfl := Option.some.inj hd
      obtain ⟨-, d, f⟩ := c'.unique hs.clean hr.chain ((cut_now le).trans k.2)
      exact .inr ⟨by omega, d, f, a, hτ, b⟩
    · exact .inl (old hd)
  · exact .inl (old hd)
  · exact .inl (old hd)

/-- A send does not change whether the view up to a complete round agrees with the drawn sums. -/
theorem Ready.agrees_after {s : Mid G} {i : G.Party} {ν : G.Nonce} {h : Entry G} (hs : Inv s) (hr : Ready s i ν h)
    {ρ : Rules G} {o : G.Out × G.Log} (ho : o ∈ (ρ.send s.table s.log h.L h.j h.v).support) {x : G.Name} {L : G.Lay}
    {v : G.View} (c : Chain s.tab x L v) (le : v.pid = h.v.pid → v.len ≤ h.v.len) : o.2.Agrees v ↔ s.log.Agrees v := by
  refine forall₃_congr fun r h1 h2 => ?_
  rcases send_log ho with ⟨a, b, m, τ', hτ, e⟩ | ⟨a, -, m, e⟩ | ⟨a, m, e⟩ <;> rw [e]
  · simp only [Log.fix, Log.note]
    rw [if_neg]
    rintro ⟨rfl, k⟩
    have := ((c.cut h.v.len).unique hs.clean hr.chain ((cut_now (by omega)).trans k)).2.2
    have := le ((congrArg View.pid this :))
    omega
  · rfl
  · rfl

theorem Truths.step {s : Mid G} {hid : G.Table} (hs : Inv s) (ht : Truths s hid) {c : G.Call} {o : Call.Ans G c × Mid G}
    (ho : o ∈ (gen (midRules hid) c s).support) (hc : Clean o.2.tab) : Truths o.2 hid := by
  have := hs.shape ho
  generalize o.2 = s' at this hc
  cases this with
  | table T e => exact ht
  | fix k e =>
    have none : ∀ i ν h, s.hist i ν ≠ some h := fun i ν h hh => by have := (hs.entry _ _ _ hh).2.1; simp [e] at this
    refine ⟨fun _ _ _ hh => absurd hh (none _ _ _), fun pid b hb => ?_⟩
    obtain ⟨i, ν, o, k⟩ := (hs.shown pid).1 (by simp [show s.shown pid = some b from hb])
    obtain ⟨h, hh, -⟩ := hs.passed _ _ _ _ k
    exact absurd hh (none _ _ _)
  | draw i ν a b c => exact ht
  | stop T i ν e a => exact ht
  | send T i ν h o e a b =>
    refine ⟨fun i' ν' h' hh r le lt τ hd => ?_, ht.2⟩
    rcases a.drawn_after (hs.at e hc) b hh le hd with ⟨i₁, ν₁, h₁, k1, k2, k3, k4, k5⟩ | ⟨rfl, k1, k2, -, k3, -⟩
    · have := ht.1 _ _ _ k1 r k2 (k3 ▸ lt) τ k5
      rwa [k3, k4, show h₁.v.pid = h'.v.pid from (congrArg View.pid k4 :)] at this
    · rw [k1, k2, show h'.v.pid = h.v.pid from (congrArg View.pid k2 :)]
      exact (PMF.mem_support_pure_iff _ _).1 k3
  | pass i ν L j v y a b c =>
    refine ⟨ht.1, fun pid b hb => ?_⟩
    by_cases k : pid = v.pid
    · subst k
      simp only [Mid.pass, update_self, Option.some.injEq] at hb
      cases e : s.shown v.pid with
      | none => rw [e] at hb; exact hb.symm
      | some b' => rw [e] at hb; exact ht.2 _ _ (e.trans (congrArg some hb))
    · exact ht.2 _ _ (by simpa only [Mid.pass, update_of_ne k] using hb)
theorem Digits.step (hR : G.circ.Reads) {s : Mid G} {ω : Spare G} (hs : Inv s) (ht : Digits s ω) {c : G.Call}
    {o : Call.Ans G c × Mid G} (ho : o ∈ (gen (simRules ω) c s).support) (hc : Clean o.2.tab) : Digits o.2 ω := by
  have := hs.shape ho
  generalize o.2 = s' at this hc
  cases this with
  | table T e => exact ht
  | fix k e =>
    have none : ∀ i ν h, s.hist i ν ≠ some h := fun i ν h hh => by have := (hs.entry _ _ _ hh).2.1; simp [e] at this
    refine ⟨fun _ _ _ hh => absurd hh (none _ _ _), fun pid b hb => ?_⟩
    obtain ⟨i, ν, o, k⟩ := (hs.shown pid).1 (by simp [show s.shown pid = some b from hb])
    obtain ⟨h, hh, -⟩ := hs.passed _ _ _ _ k
    exact absurd hh (none _ _ _)
  | draw i ν a b c => exact ht
  | stop T i ν e a => exact ht
  | send T i ν h o e a b =>
    refine ⟨fun i' ν' h' hh r le lt τ hd ag l a' h1 h2 => ?_, ht.2⟩
    have hs' := hs.at e hc
    rcases a.drawn_after hs' b hh le hd with ⟨i₁, ν₁, h₁, k1, k2, k3, k4, k5⟩ | ⟨rfl, k1, k2, -, k3, -⟩
    · rw [← k4] at ag
      have ag' := (a.agrees_after hs' b ((hs'.entry _ _ _ k1).2.2.2.1.cut r) fun p => by
        rw [cut_len k2]
        exact (a.only hs' k1 p k2 (k3 ▸ lt) (by simp [show (s.at T).log.drawn _ _ = _ from k5])).1.le).1 ag
      have := ht.1 _ _ _ k1 r k2 (k3 ▸ lt) τ k5 ag' l a' h1 (k3 ▸ h2)
      rwa [k3, show h₁.v.pid = h'.v.pid from (congrArg View.pid k4 :)] at this
    · rw [k2] at ag
      have ag' := (a.agrees_after hs' b a.chain fun _ => le_rfl).1 ag
      rw [k1, show h'.v.pid = h.v.pid from (congrArg View.pid k2 :)]
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 k3
      have op : G.circ.Open (G.circ.out l) := ⟨l, rfl⟩
      simp only [Log.sum, if_pos ag', keep, fill, if_pos (And.intro h1 (k1 ▸ h2)), dif_pos op]
      rw [hR.2.2.1 op.choose_spec]
      rfl
  | pass i ν L j v y a b c =>
    refine ⟨ht.1, fun pid b hb => ?_⟩
    by_cases k : pid = v.pid
    · subst k
      simp only [Mid.pass, update_self, Option.some.injEq] at hb
      cases e : s.shown v.pid with
      | none => rw [e] at hb; exact hb.symm
      | some b' => rw [e] at hb; exact ht.2 _ _ (e.trans (congrArg some hb))
    · exact ht.2 _ _ (by simpa only [Mid.pass, update_of_ne k] using hb)
/-- Where all rounds of a view are complete, it agrees with the drawn sums exactly if it is true. -/
theorem Truths.agrees (hR : G.circ.Reads) {s : Mid G} {hid : G.Table} (ht : Truths s hid) {x : G.Name} {L : G.Lay} {v : G.View}
    (hs : Inv s) (c : Chain s.tab x L v) (hd : ∀ r < v.len, (s.log.drawn (r + 1) (v.digest r)).isSome) :
    s.log.Agrees v ↔ IsTrue L v.seen (values L (hid.mix s.table) v.pid) := by
  unfold Log.Agrees IsTrue
  rw [seen_length]
  refine forall₃_congr fun r h1 h2 => ?_
  obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨τ, e⟩ := Option.isSome_iff_exists.1 (hd r h2)
  obtain ⟨i, ν, h, a, b, -⟩ := (hs.sums _ _).1 (hd r h2)
  rw [← cut_now (show r ≤ v.len by omega)] at b
  obtain ⟨-, rfl, f⟩ := hs.same_label a (c.cut r) b.label.1 b.label.2
  have := ht.1 _ _ _ a r b.label.1 b.2.2.1 τ (by rwa [b.label.2, cut_now (by omega)])
  rw [f, show h.v.pid = v.pid from (congrArg View.pid f :), cut_seen] at this
  have k := term_append hR 1 h.L (r := r + 1) (v.seen.take r) (v.seen.drop r) (values h.L (hid.mix s.table) v.pid)
    (by rw [List.length_take, seen_length]; omega)
  rw [List.take_append_drop] at k
  simp only [Nat.add_sub_cancel, e, Option.some.injEq, this, truth, k, eq_comm]

end Pingo.Engine.Proof
