import ExactSeeds.SlotRuns.Proof.SpeaksMessage
import ExactSeeds.SlotRuns.Proof.SpeaksTiedCore
/-! The values after the act of sending. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}

theorem Ready.after (R : Ready μ p st₀ L x W i n v) (K : Looked μ p x i v st) {τ : X.G.Msg} (h : TrueAt μ p x i v τ) (d : X.G.Msg)
    (d' : X.G.H → X.G.Ver) (d'' : X.G.Packet) : Tied μ (p.after i n v st) st₀ (boxAfter μ p L i v (forms X.C X.A X.t p.m x v i τ d d' d'').1)
      (forms X.C X.A X.t p.m x v i τ d d' d'').2 (W.note (X.showing ⟨p.m, v, opens x v i⟩ st)) := by
  obtain ⟨er, sn, rfl⟩ : ∃ er sn, st = { p.st with errors := er, seen := sn } := ⟨_, _, K.same⟩
  have o := R.order.after'
  have t := R.tied
  exact {
    same := t.same
    filled := ⟨t.filled.parts, t.filled.hot⟩
    safe := t.safe
    fair := ⟨fun k => k.elim t.fair.1 R.fair_box, R.fair_vault _⟩
    sent := fun g j => by
      rw [forms_sent]
      by_cases e : g = v.g
      · subst e
        by_cases e : j = i
        · subst e; simp [boxAfter]
        · simp [boxAfter, e, t.sent]
      · simp [boxAfter, e, t.sent]
    data := fun u j y l s => by
      by_cases e : u.g = v.g
      · obtain rfl := Leads.unique R.order.tidy l R.order.leads e
        by_cases e : j = i
        · subst e
          simp only [boxAfter, update_self, Option.some.injEq] at s
          subst s
          exact ⟨rfl, rfl⟩
        · exact t.data u j y l (by simpa [boxAfter, e] using s)
      · exact t.data u j y l (by simpa [boxAfter, e] using s)
    macs := t.macs
    macsNone := t.macsNone
    record := fun u a y D => R.record_after o h D
    blank := fun name y k => by
      rw [forms_record, dif_neg fun ⟨a, e, E⟩ => k v a (R.done E) e]
      exact t.blank name y fun u a D => k u a D.after
    vault := fun tag y k => k.elim (fun k => let ⟨u, a, D, e⟩ := t.vault tag y k; ⟨u, a, D.after, e⟩)
      fun ⟨a, e, E⟩ => ⟨v, a, R.done E.1, e⟩
    errors := fun name side k => (K.new name side k).elim
      (fun k => let ⟨u, a, w, z⟩ := t.errors name side k; ⟨u, a, w.after, z⟩)
      fun ⟨w, s, e, a, q, z⟩ => ⟨v, a, R.whole.1 w, s, e, q, z⟩
    shift := fun u a side w s e q => by
      rw [R.errors_stay o h w q fun f => Leads.fetch w.1 s f e]
      by_cases k : u = v
      · subst k
        rw [bySlot_congr (α := Fp) (side := side) fun z m => R.record_after (d := d) (d' := d') (d'' := d'') (a := a)
          (y := .plain .short (.shift z)) o h (Pub.Whole.done (p := p.after i n u p.st) w o (holds_shift (z := z) s e q m))]
        exact K.shift a side (R.whole.2 w) s e q
      · have w' := R.order.whole_old w k
        have old := t.shift u a side w' s e q
        rw [bySlot_congr (α := Fp) (side := side) fun z m => R.record_stays (d := d) (d' := d') (d'' := d'') o h
          (w'.done R.order (holds_shift (z := z) s e q m))]
        exact ⟨(K.old _ side (by simp [old.1])).trans old.1, K.seen _ old.2⟩
    mark := fun u a side w s q => by
      by_cases k : u = v
      · subst k
        rw [bySlot_congr (α := ZMod 2) (side := side) fun z m => R.record_after (d := d) (d' := d') (d'' := d'') (a := a)
          (y := .plain .two (.mark z)) o h (Pub.Whole.done (p := p.after i n u p.st) w o (holds_mark (z := z) s q m))]
        exact K.mark a side (R.whole.2 w) s q
      · have w' := R.order.whole_old w k
        rw [bySlot_congr (α := ZMod 2) (side := side) fun z m => R.record_stays (d := d) (d' := d') (d'' := d'') o h
          (w'.done R.order (holds_mark (z := z) s q m))]
        exact K.seen _ (t.mark u a side w' s q)
    low := fun r w a g s c e => K.seen _ (t.low r w a g s c e)
    band := fun r w a g D j s c e => K.seen _ (t.band r w a g D j s c e) }
end ExactSeeds.SlotRuns.Proof.Setup
