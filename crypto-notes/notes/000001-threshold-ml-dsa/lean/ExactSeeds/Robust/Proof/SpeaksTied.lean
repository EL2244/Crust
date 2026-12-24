import ExactSeeds.Robust.Proof.SpeaksMessage
/-! The values after the act of sending. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}

theorem act_label (o : Order p pend) (l : p.Leads u) (l' : p.Leads v) (e : X.label u = X.label v) : u = v :=
  Leads.unique o.tidy l l' (congrArg Prod.snd e)
/-- The log of words and the log of the simulator hold the same messages. -/
theorem Ready.sent_after (R : Ready μ p y L x W i n v) (h : TrueAt μ p x i v τ) (d : X.G.Packet) (l : p.Leads u)
    (k : (p.sent i n v).said u.g j) : ∃ w z, (wordsAfter L.1 (sendCall μ p.m p.st i v) (flat d)).sent (X.label u) j = some w ∧
      (x.forms X.A X.t p.m v i τ d).2.sent u.g j = some z ∧ w.1 = X.frame u ∧
      (w.2.1 = fun e : X.words.Pos => X.own μ p.m p.st u j e.1 e.2) ∧ ∀ c e, ¬ IsBare e → w.2.2 ⟨c, e⟩ = z c e := by
  rw [act_forms_sent]
  by_cases e : u = v ∧ j = i
  · obtain ⟨rfl, rfl⟩ := e
    refine ⟨(X.frame u, (sendCall μ p.m p.st j u).t, L.1.message (sendCall μ p.m p.st j u) (flat d)), (x.forms X.A X.t p.m u j τ d).1,
      ?_, ?_, rfl, rfl, fun c e b => ?_⟩
    · simp only [wordsAfter, sendCall, update_self]
    · simp only [update_self]
    · rw [← R.message h d]
      exact (if_neg b).symm
  · have old : p.said u.g j := k.resolve_right fun m => e ⟨Leads.unique R.order.tidy l R.order.leads m.1, m.2⟩
    obtain ⟨w, z, a, b, c⟩ := R.tied.sent u j l old
    refine ⟨w, z, Eq.trans ?_ a, Eq.trans ?_ b, c⟩
    · by_cases m : u = v
      · subst m
        simp only [wordsAfter, sendCall, update_self, update_of_ne fun m : j = i => e ⟨rfl, m⟩]
      · simp only [wordsAfter, sendCall, update_of_ne fun t => m (act_label R.order l R.order.leads t)]
    · by_cases m : u = v
      · subst m
        simp only [update_self, update_of_ne fun m : j = i => e ⟨rfl, m⟩]
      · simp only [update_of_ne fun t => m (Leads.unique R.order.tidy l R.order.leads t)]
theorem Ready.stray_after (R : Ready μ p y L x W i n v) (d : X.words.Msg) {b}
    (k : (wordsAfter L.1 (sendCall μ p.m p.st i v) d).sent b j ≠ none) : ∃ u, p.Leads u ∧ b = X.label u ∧ (p.sent i n v).said u.g j := by
  by_cases e : b = X.label v ∧ j = i
  · exact ⟨v, R.order.leads, e.1, .inr ⟨rfl, e.2⟩⟩
  · have old : L.1.sent b j ≠ none := by
      by_cases m : b = X.label v
      · subst m
        simpa only [wordsAfter, sendCall, update_self, update_of_ne fun m : j = i => e ⟨rfl, m⟩] using k
      · simpa only [wordsAfter, sendCall, update_of_ne m] using k
    obtain ⟨u, l, m, t⟩ := R.tied.stray b j old
    exact ⟨u, l, m, .inl t⟩
theorem Ready.after (R : Ready μ p y L x W i n v) (K : Looked μ p x i v st) (h : TrueAt μ p x i v τ) (d : X.G.Packet) {E : X.entering.Log}
    (S : Entries μ p E s) : Tied μ (p.after i n v tr st s) ((y.1.1, s), y.2) (wordsAfter L.1 (sendCall μ p.m p.st i v) (flat d), E)
      { (x.forms X.A X.t p.m v i τ d).2 with tally := s } (W.note (X.showing ⟨p.m, v, opens x v i⟩ st)) := by
  obtain ⟨er, sn, rfl⟩ : ∃ er sn, st = { p.st with errors := er, seen := sn } := ⟨_, _, K.same⟩
  have t := R.tied
  exact {
    same := t.same
    tally := rfl
    answers := t.answers
    filled := ⟨t.filled.parts, t.filled.hot⟩
    safe := t.safe
    fair := ⟨fun k => k.elim (fun k => k.elim (fun k => t.fair.1 (.inl k)) R.fair_words) S.fair, R.fair_vault _⟩
    sent := fun u j l k => R.sent_after h d l k
    stray := fun b j k => R.stray_after _ k
    made := S.made
    data := S.data
    closed := S.closed
    sound := S.sound
    record := fun u a z D => R.record_after (d := d) h D
    blank := fun name z k => R.blank_after (d := d) k
    vault := fun tag z k => k.elim (fun k => let ⟨u, a, D, e⟩ := t.vault tag z k; ⟨u, a, D.after, e⟩)
      fun ⟨a, e, E⟩ => ⟨v, a, R.done E.1, e⟩
    errors := fun name side k => (K.new name side k).elim
      (fun k => let ⟨u, a, w, z⟩ := t.errors name side k; ⟨u, a, w.after, z⟩)
      fun ⟨w, s, e, a, q, z⟩ => ⟨v, a, R.whole.1 w, s, e, q, z⟩
    shift := fun u r a side w ky b e q => by
      have w : (p.sent i n v).Whole u := w
      show er (u.seen a).name side = some ((x.forms X.A X.t p.m v i τ d).2.errors u (u.seen a) side) ∧ (r, u.view, a,
        .shifts (bySlot side fun f => (x.forms X.A X.t p.m v i τ d).2.record (u.seen a).name (.plain .short (.shift f)))) ∈ sn
      rw [R.errors_stay h w q b e]
      by_cases k : u = v
      · subst k
        rw [act_bySlot_congr (α := Fp) (side := side) fun f m => R.record_after (d := d) h (w.done (act_holds_shift (w := f) b e q m))]
        exact K.shift r a side (R.whole.2 w) ky b e q
      · have w' := R.order.whole_old w k
        have old := t.shift u r a side w' ky b e q
        rw [act_bySlot_congr (α := Fp) (side := side) fun f m => R.record_stays (d := d) h (w'.done (act_holds_shift (w := f) b e q m))]
        exact ⟨(K.old _ side (by simp [old.1])).trans old.1, K.seen _ old.2⟩
    mark := fun u r a side w ky b q => by
      have w : (p.sent i n v).Whole u := w
      show (r, u.view, a,
        .marks (bySlot side fun f => (x.forms X.A X.t p.m v i τ d).2.record (u.seen a).name (.plain .two (.mark f)))) ∈ sn
      by_cases k : u = v
      · subst k
        rw [act_bySlot_congr (α := ZMod 2) (side := side) fun f m => R.record_after (d := d) h (w.done (act_holds_mark (w := f) b q m))]
        exact K.mark r a side (R.whole.2 w) ky b q
      · have w' := R.order.whole_old w k
        rw [act_bySlot_congr (α := ZMod 2) (side := side) fun f m => R.record_stays (d := d) h (w'.done (act_holds_mark (w := f) b q m))]
        exact K.seen _ (t.mark u r a side w' ky b q)
    low := fun r w a g j b c e => K.seen _ (t.low r w a g j b c e)
    band := fun r w a g D j b c e => K.seen _ (t.band r w a g D j b c e) }
end ExactSeeds.Robust.Proof.Setup
