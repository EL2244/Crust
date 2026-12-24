import MoulinHelped.Proof.KeyConsistency.AboveInvLast
import MoulinHelped.Proof.KeyConsistency.AboveKeepsEarly
import MoulinHelped.Proof.KeyConsistency.AboveRevealMove
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (g : Oracles)
namespace Key.KP

theorem firstTag_cons (s : State G) (t : Tag G) (I : SessionId G) :
    ({ s with tags := t :: s.tags } : State G).firstTag I =
      (s.firstTag I).or (if t.2.1.sid = some I then some t.2.1 else none) := by
  simp only [State.firstTag, List.reverse_cons, List.find?_append]
  cases h : s.tags.reverse.find? (·.2.1.sid = some I) with
  | some u => simp
  | none => by_cases e : t.2.1.sid = some I <;> simp [e, List.find?]

theorem reveals_of_tag (x : Move G) (z : Upst G) (no : ℕ) (I : SessionId G) (v : Party G → OutputShares)
    (hp : z.1.committed[no]? = some (I, v)) (hm : I.1 matches .keygen _) (hn : z.2.1.firstTag I = none)
    (y : x.Reply × Upst G) (hy : y ∈ (upStep0 g x z).support) (hw : y.2.1 = z.1) (ht : (y.2.2.1.firstTag I).isSome) :
    Reveals g x z := by
  refine ⟨z.keyNo no, ?_, y, hy, no, I, v, by rw [hw]; exact hp, by simp only [Upst.keyNo, hw], hm, ht⟩
  rintro ⟨no', I', v', h', hk, hm', hs'⟩
  have := keyNo_inj hp h' hm hm' hk.symm
  subst this
  rw [hp] at h'
  cases h'
  rw [hn] at hs'
  exact absurd hs' (by simp)
theorem firstTag_same {s s' : State G} (h : s'.tags = s.tags) (I : SessionId G) : s'.firstTag I = s.firstTag I := by
  simp [State.firstTag, h]
theorem firstTag_tags {s s' : State G} (t : Tag G) (h : s'.tags = t :: s.tags) (I : SessionId G) :
    s'.firstTag I = (s.firstTag I).or (if t.2.1.sid = some I then some t.2.1 else none) := by
  have e : s'.firstTag I = ({ s with tags := t :: s.tags } : State G).firstTag I := by simp [State.firstTag, h]
  rw [e, firstTag_cons]

theorem shift_after (x : OnlineMove G) (z : Upst G) (n : ℕ → Omega) (nr : ¬ Reveals g (.online x) z) :
    ∀ y ∈ (upStep0 g (.online x) z).support, Upst.shift y.2 n = Upst.shift z n := by
  intro y hy
  obtain ⟨w, s, b⟩ := z
  obtain ⟨hw, -, htags⟩ := after_step (g := g) World.ideal0 x w ((s, b) : State G × Bool) y hy
  have hP (no : ℕ) (I : SessionId G) (v : Party G → OutputShares) (hp : w.committed[no]? = some (I, v)) (hm : I.1 matches .keygen _) :
      y.2.Pending no ↔ Upst.Pending (w, s, b) no := by
    simp only [Upst.Pending, hw]
    refine forall_congr' fun I' => forall_congr' fun v' => imp_congr_right fun hp' => ?_
    rw [hp] at hp'
    cases hp'
    rcases htags with e | ⟨D, e, -, et⟩
    · rw [firstTag_same e]
    · rw [firstTag_tags _ et]
      cases hz : (s.firstTag I) with
      | some d => simp
      | none =>
        simp only [Option.none_or]
        split_ifs with hr
        · exfalso
          exact nr (reveals_of_tag g _ (w, s, b) no I v hp hm hz y hy hw (by rw [firstTag_tags _ et, hz]; simp [hr]))
        · simp
  funext no j
  have hK : y.2.keyNo no = Upst.keyNo (w, s, b) no := by simp only [Upst.keyNo, hw]
  simp only [Upst.shift, hw, hK]
  cases hp : w.committed[no]? with
  | none => rfl
  | some Iv =>
    obtain ⟨I, v⟩ := Iv
    simp only
    cases hI : I.1 with
    | keygen ρ =>
      simp only
      rw [propext (hP no I v hp (by rw [hI]))]
    | batch S key K => rfl
    | reshare S key ρ => rfl
theorem elim_inr {α β γ : Type} {o : Option α} {a : β ⊕ γ} {f : α → β ⊕ γ} {k : γ} (hf : ∀ x c, f x ≠ .inr c)
    (h : o.elim a f = .inr k) : a = .inr k := by
  cases o with
  | none => exact h
  | some x => exact absurd h (hf x k)
theorem take_inr {a : OnlineRun G} {tags : List (Tag G)} {apart : Party G → Prop} {r : Broadcast G} {p : Private G}
    {k : PostCommit G (Option ReadyBatch)} (h : a.take tags apart r p = some (.inr k)) : ∃ kw ∈ a.wait, ∃ l, k = kw r l := by
  unfold Run.take at h
  cases hw : a.wait with
  | none => simp [hw] at h
  | some kw =>
    cases hl : a.log.head? with
    | none => simp [hw, hl] at h
    | some y =>
      simp only [hw, hl, Option.bind_eq_bind, Option.bind, pure, Option.some.injEq] at h
      refine ⟨kw, rfl, ?_⟩
      generalize (if y.1.spread = true then p.received false else r.list) = l at h
      split_ifs at h with h1
      have e := elim_inr (fun x c => by simp) h
      cases e
      exact ⟨l, rfl⟩

theorem rid_cons (d : Transcript G) (r : Broadcast G) (I : SessionId G) (h : d.sid = some I) : (⟨d.task, r :: d.past⟩ : Transcript G).sid = some I := by
  unfold Transcript.sid at h ⊢
  cases e : d.past.getLast? with
  | none => rw [e] at h; simp at h
  | some u =>
    rw [e] at h
    simp only [List.getLast?_cons, e, Option.getD_some, Option.map_some]
    exact h
theorem next_tags (s : State G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : OnlineRun G) (ha : s.runs[c]? = some a)
    (f : Outgoing G OutputShares) (k' : Broadcast G → (Party G → MoulinMajority.Vals) → PostCommit G (Option ReadyBatch))
    (ht : a.take s.tags (fun _ => False) r p = some (.inr (.send f k'))) (he : a.party ∈ f.echo) :
    ∀ y ∈ (fixed g (State.answer realHooks (.next c r p) s)).support,
      ∃ e, y.2.tags = (a.party, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G), e) :: s.tags := by
  intro y hy
  have hc : c < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  unfold State.answer at hy
  simp only [ha, ht, Sum.elim_inr] at hy
  unfold State.settle at hy
  simp only [List.getElem?_set_self hc, Option.elim, realHooks] at hy
  simp [Run.send] at hy
  subst hy
  simp only [List.getElem?_set_self hc, Option.getD_some, he, ↓reduceIte]
  exact ⟨_, rfl⟩
theorem quiet_after (c : ℕ) (r : Broadcast G) (p : Private G) (z : Upst G) (n : ℕ → Omega) (lf : z.LateFacts)
    (nr : ¬ Reveals g (.online (.next c r p)) z) : ∀ a ∈ z.2.1.runs[c]?, Upst.shift z n a.own.1 a.party ≠ 0 →
      ∀ k, a.take z.2.1.tags (fun _ => False) r p ≠ some (.inr k) := by
  obtain ⟨w, s, b⟩ := z
  intro a ha hψ k ht
  have hx : ∃ I v ρ, w.committed[a.own.1]? = some (I, v) ∧ I.1 = .keygen ρ ∧ Upst.Pending (w, s, b) a.own.1 := by
    simp only [Upst.shift] at hψ
    revert hψ
    cases hp : w.committed[a.own.1]? with
    | none => simp
    | some Iv =>
      obtain ⟨I, v⟩ := Iv
      cases hI : I.1 with
      | keygen ρ =>
        intro hψ
        by_cases hpd : Upst.Pending (w, s, b) a.own.1
        · exact ⟨I, v, ρ, rfl, hI, hpd⟩
        · simp [hI, hpd] at hψ
      | batch _ _ _ => simp [hI]
      | reshare _ _ _ => simp [hI]
  obtain ⟨I, v, ρ, hp, hI, hpend⟩ := hx
  have hm : I.1 matches .keygen _ := by rw [hI]
  obtain ⟨hrid, -, hwait⟩ := lf.ready a.own.1 I v hp hm hpend a (List.mem_of_getElem? ha) rfl
  obtain ⟨kw, hkw, l, rfl⟩ := take_inr ht
  obtain ⟨f, k', hf, he⟩ := hwait kw hkw r l
  rw [hf] at ht
  have e0 := step_after_eq g World.ideal0 (.next c r p) w s b
  obtain ⟨u, hu⟩ := (fixed g (State.answer realHooks (.next c r p) s)).support_nonempty
  obtain ⟨e, he'⟩ := next_tags g s c r p a ha f k' ht he u hu
  apply nr
  refine reveals_of_tag g _ (w, s, b) a.own.1 I v hp hm (hpend I v hp) (u.1, w, u.2, b) ?_ rfl ?_
  · change _ ∈ (step Task.plan (modeAt g World.ideal0) (.online (.next c r p)) (w, s, b)).support
    rw [e0]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨u, hu, rfl⟩
  · rw [firstTag_tags _ he', hpend I v hp, rid_cons a.transcript r I hrid]
    simp
end Key.KP
end MoulinHelped
