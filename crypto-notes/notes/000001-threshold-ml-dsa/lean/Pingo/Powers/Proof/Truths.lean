import Pingo.Powers.Proof.Struct
/-! The sums in the log stay true, the fixed points keep their rule, and a state stops being sound only at a send. -/
noncomputable section
namespace Pingo.Powers.Proof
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
    (r = h.v.len ∧ h'.L = h.L ∧ cut h'.v r = h.v ∧ h.v.len < 31 ∧ τ ∈ (ρ.sum s.table s.log h.L h.v).support ∧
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

theorem no_shown {s : Mid G} (hs : Inv s) (e : s.known = none) (pid z) : s.shown pid ≠ some z := fun hb => by
  obtain ⟨i, ν, o, k⟩ := (hs.shown pid).1 (by simp [hb])
  obtain ⟨h, hh, -⟩ := hs.passed _ _ _ _ k
  have := (hs.entry _ _ _ hh).2.1
  simp [e] at this

/-- The points that are fixed at a first pass follow the rule of the game. -/
theorem shows_step {s : Mid G} {ρ : Rules G} (hs : Inv s) (ht : Shows s (ρ.pts s.table)) {c : G.Call}
    {o : Call.Ans G c × Mid G} (ho : o ∈ (gen ρ c s).support) : Shows o.2 (ρ.pts o.2.table) := by
  have := hs.shape ho
  generalize o.2 = s' at this
  cases this with
  | fix k e => exact fun pid z hb => absurd hb (no_shown hs e pid z)
  | pass i ν L j v y a b c =>
    intro pid z hb
    by_cases k : pid = v.pid
    · subst k
      simp only [Mid.pass, update_self, Option.some.injEq] at hb
      cases e : s.shown v.pid with
      | none => rw [e] at hb; rw [← hb]; rfl
      | some b' => rw [e] at hb; exact ht _ _ (e.trans (congrArg some hb))
    · exact ht pid _ (by simpa only [Mid.pass, update_of_ne k] using hb)
  | _ => exact ht

theorem Shows.step {s : Mid G} {hid : G.Table} (hs : Inv s) (ht : Shows s fun L v => namedPts L v (mix hid s.table))
    {c : G.Call} {o : Call.Ans G c × Mid G} (ho : o ∈ (gen (simRules hid) c s).support) :
    Shows o.2 fun L v => namedPts L v (mix hid o.2.table) := shows_step (ρ := simRules hid) hs ht ho

theorem Truths.step {s : Mid G} {hid : G.Table} (hs : Inv s) (ht : Truths s hid) {c : G.Call} {o : Call.Ans G c × Mid G}
    (ho : o ∈ (gen (midRules hid) c s).support) (hc : Clean o.2.tab) : Truths o.2 hid := by
  refine ⟨?_, shows_step (ρ := midRules hid) hs ht.2 ho⟩
  have := hs.shape ho
  generalize o.2 = s' at this hc
  cases this with
  | fix k e => exact fun i ν h hh => by have := (hs.entry _ _ _ hh).2.1; simp [e] at this
  | send T i ν h o e a b =>
    intro i' ν' h' hh r le lt τ hd
    rcases a.drawn_after (hs.at e hc) b hh le hd with ⟨i₁, ν₁, h₁, k1, k2, k3, k4, k5⟩ | ⟨rfl, k1, k2, -, k3, -⟩
    · have := ht.1 _ _ _ k1 r k2 lt τ k5
      rwa [k3, k4, show h₁.v.pid = h'.v.pid from (congrArg View.pid k4 :)] at this
    · rw [k1, k2, show h'.v.pid = h.v.pid from (congrArg View.pid k2 :)]
      exact (PMF.mem_support_pure_iff _ _).1 k3
  | _ => exact ht.1

/-- The sum that the log holds for a round of a view is its true reply. -/
theorem Truths.drawn {s : Mid G} {hid : G.Table} (ht : Truths s hid) {x : G.Name} {L : G.Lay} {v : G.View}
    (hs : Inv s) (c : Chain s.tab x L v) {r : ℕ} (lt : r < v.len) {τ : G.Msg} (e : s.log.drawn (r + 1) (v.digest r) = some τ) :
    τ = truth L (r + 1) v.seen (values L (mix hid s.table) v.pid) := by
  obtain ⟨i, ν, h, a, b, -⟩ := (hs.sums (r + 1) (v.digest r)).1 (by simp [e])
  rw [← cut_now (show r ≤ v.len by omega)] at b
  obtain ⟨-, rfl, f⟩ := hs.same_label a (c.cut r) b.label.1 b.label.2
  have := ht.1 _ _ _ a r b.label.1 b.2.2.1 τ (by rwa [b.label.2, cut_now (by omega)])
  rw [f, show h.v.pid = v.pid from (congrArg View.pid f :), cut_seen] at this
  have k := term_append 1 h.L (r := r + 1) (v.seen.take r) (v.seen.drop r) (values h.L (mix hid s.table) v.pid)
    (by rw [List.length_take, seen_length]; omega)
  rw [List.take_append_drop] at k
  rw [this, truth, truth, k]

/-- Where all rounds of a view are complete, it agrees with the drawn sums exactly if it is true. -/
theorem Truths.agrees {s : Mid G} {hid : G.Table} (ht : Truths s hid) {x : G.Name} {L : G.Lay} {v : G.View}
    (hs : Inv s) (c : Chain s.tab x L v) (hd : ∀ r < v.len, (s.log.drawn (r + 1) (v.digest r)).isSome) :
    s.log.Agrees v ↔ IsTrue L v.seen (values L (mix hid s.table) v.pid) := by
  unfold Log.Agrees IsTrue
  rw [seen_length]
  refine forall₃_congr fun r h1 h2 => ?_
  obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨τ, e⟩ := Option.isSome_iff_exists.1 (hd r h2)
  simp only [Nat.add_sub_cancel, e, Option.some.injEq, ← ht.drawn hs c h2 e, eq_comm]

/-- A state stops being sound only at a send that finds a flawed position or completes Verdict at a root. -/
theorem Sound.step {P : G.Label → G.Group → Prop} {σ : G.Secrets} {s : Mid G} {ρ : Rules G} (hs : Inv s) (h0 : Sound P σ s)
    {c : G.Call} {o : Call.Ans G c × Mid G} (ho : o ∈ (gen ρ c s).support) (hc : Clean o.2.tab) (h1 : ¬ Sound P σ o.2) :
    ∃ T i ν h l, Ready (s.at T) i ν h ∧ o.2 = (s.at T).after i ν h l ∧ (∀ z a, s.tab z = some a → T z = some a) ∧
      (Flawed P h.L h.j h.v ∨ (h.v.len = 31 ∧ Root (mix σ s.table.secrets) l h.L h.v)) := by
  have := hs.shape ho
  generalize o.2 = s' at this hc h1
  cases this with
  | fix k e => exact absurd (fun i ν h hh => by have := (hs.entry _ _ _ hh).2.1; simp [e] at this) h1
  | send T i ν h o e a b =>
    refine ⟨T, i, ν, h, o.2, a, rfl, e, ?_⟩
    by_contra n
    obtain ⟨n1, n2⟩ := not_or.1 n
    have hs' := hs.at e hc
    refine h1 fun i' ν' h' hh => ?_
    by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      obtain rfl := Option.some.inj ((hist_self (s.at T) _).symm.trans hh)
      refine ⟨fun r le => ?_, fun e' _ rt => n2 ⟨e', rt⟩⟩
      rcases le.eq_or_lt with rfl | lt
      · rwa [cut_self]
      · rcases a.next with ⟨-, -, z⟩ | ⟨r0, z1, -, z⟩
        · omega
        · have := (h0 _ _ _ z).1 r (by simp only [cut_len (show r0 ≤ h.v.len by omega)]; omega)
          simpa only [cut_cut (show r ≤ r0 by omega)] using this
    · rw [hist_ne _ _ k] at hh
      refine ⟨(h0 _ _ _ hh).1, fun e' all rt => ?_⟩
      by_cases old : All h'.L (s.log.told h'.v.now)
      · have dr := (hs'.complete hh e' fun l hl _ => old l hl).2.2.1
        have same : drawnErrors o.2 h'.v = drawnErrors s.log h'.v := funext fun r => by
          unfold drawnErrors
          rcases send_log b with ⟨lt, -, m, τ, -, f⟩ | ⟨-, -, m, f⟩ | ⟨-, m, f⟩ <;> rw [f]
          · simp only [Log.fix, Log.note]
            rw [if_neg]
            rintro ⟨rfl, g⟩
            have := dr h.v.len (by omega)
            rw [show h'.v.digest h.v.len = h.v.now from g, (a.fresh hs').2.2] at this
            cases this
          · rfl
          · rfl
        refine (h0 _ _ _ hh).2 e' old ?_
        have : Root (mix σ s.table.secrets) o.2 h'.L h'.v := rt
        simpa only [Root, same] using this
      · have g : h'.v.now = h.v.now := by
          by_contra ne
          refine old fun l hl => ?_
          have := all l hl
          rcases send_log b with ⟨-, -, m, τ, -, f⟩ | ⟨-, -, m, f⟩ | ⟨-, m, f⟩
          · simpa only [Mid.after, f, Log.fix, Log.note] using this
          · simpa only [Mid.after, f, Log.note] using this
          · simpa only [Mid.after, f, Log.tell, ne, false_and, if_false] using this
        obtain ⟨-, eL, ev⟩ := (hs'.entry _ _ _ hh).2.2.2.1.unique hc a.chain g
        exact n2 ⟨ev ▸ e', eL ▸ ev ▸ rt⟩
  | _ => exact absurd h0 h1

end Pingo.Powers.Proof
