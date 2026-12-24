import Channels.Proof.Secrecy
/-! Agreement: with the values of one pair drawn early, linked sessions derive one key. -/
noncomputable section
namespace Channels
open Common Consensus Classical
open scoped ENNReal

variable {G : Setting} {n m N d l : ℕ} {seed c : Bytes} {st : State}

/-- How the keys at d and l were formed. -/
structure Formed₂ (G : Setting) (d l : ℕ) (seed c : Bytes) (st : State) : Prop where
  dialer : ∀ s, st.sessions[d]? = some s → s.dialer = true → s.secret = seed ∧ s.ek = G.pub seed ∧
    ∀ ct, s.ct = some ct → s.keys = some (G.kdf (G.dec seed ct) (s.body ct ++ s.ns))
  listener : ∀ t, st.sessions[l]? = some t → t.dialer = false → t.ct = some (G.enc t.ek c).1 ∧
    t.keys = some (G.kdf (G.enc t.ek c).2 (t.body (G.enc t.ek c).1 ++ t.ns))

theorem Formed₂.put {a : ℕ} {s s' : Session} (h : Formed₂ G d l seed c st) (hs : st.sessions[a]? = some s)
    (lt : Later s s') (e1 : s'.secret = s.secret)
    (e2 : s'.ct = s.ct ∧ s'.keys = s.keys ∨ s.dialer = true ∧ ∀ ct, s'.ct = some ct →
      s'.keys = some (G.kdf (G.dec s.secret ct) (s.body ct ++ s.ns))) : Formed₂ G d l seed c (st.put a s') := by
  have eb : ∀ x, s'.body x = s.body x := fun x => by simp only [Session.body, lt.dialer, lt.me, lt.peer, lt.ek]
  refine ⟨fun x hx dx => ?_, fun x hx dx => ?_⟩
  · rcases of_put hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
    · obtain ⟨h1, h2, h3⟩ := h.dialer s hs (lt.dialer ▸ dx)
      refine ⟨e1 ▸ h1, lt.ek ▸ h2, ?_⟩
      simp only [eb, lt.ns]
      rcases e2 with ⟨e2, e3⟩ | ⟨-, e2⟩
      · rw [e2, e3]; exact h3
      · exact h1 ▸ e2
    · exact h.dialer x hx dx
  · rcases of_put hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
    · have ds : s.dialer = false := lt.dialer ▸ dx
      rcases e2 with ⟨e2, e3⟩ | ⟨e2, -⟩
      · simpa only [eb, lt.ns, lt.ek, e2, e3] using h.listener s hs ds
      · simp [ds] at e2
    · exact h.listener x hx dx
theorem Formed₂.spoil (h : Formed₂ G d l seed c st) (i : ℕ) (cor used) :
    Formed₂ G d l seed c { Channels.spoil G st i with corrupt := cor, used := used } := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    (have hx : (Channels.spoil G st i).sessions[_]? = some x := hx
     rw [spoil_get, Option.map_eq_some_iff] at hx
     obtain ⟨s, hs, rfl⟩ := hx)
  exacts [h.dialer s hs, h.listener s hs]

theorem formed_step (fake : Option Key) (x : Call) (st : State) (h : Formed₂ G d l seed c st) :
    Leaves (fun r => Formed₂ G d l seed c r.2) (answer G n m call (given G d l (some seed) (some c)) fake x st) := by
  have mark : ∀ {a : ℕ} {s}, st.sessions[a]? = some s → Formed₂ G d l seed c (st.put a { s with shown := True }) :=
    fun hs => h.put hs ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => ⟨h, rfl, .rfl, .rfl⟩, fun _ => trivial⟩ rfl
      (.inl ⟨rfl, rfl⟩)
  cases x with
  | draw => exact fun _ => ⟨h.1, h.2⟩
  | use i msg => simp only [answer]; split; exacts [fun _ => h.spoil _ _ _, h]
  | corrupt i => exact fun _ => h.spoil _ _ _
  | other i ns msg => simp only [answer]; split; exacts [h, fun _ => h]
  | revealKey a => simp only [answer]; split; split; exacts [mark ‹_›, h, h]
  | revealState a => simp only [answer]; split; exacts [mark ‹_›, h]
  | test a => simp only [answer]; split; split; exacts [⟨h.1, h.2⟩, h, h]
  | dial i ns peer =>
    simp only [answer]; split
    · split
      · refine leaves_bind (P := fun x => st.sessions.length = d → x = (seed, G.pub seed)) ?_ fun x hx =>
          ⟨fun s hs ds => ?_, fun s hs ds => ?_⟩
        · simp only [given]; split
          · exact fun _ => rfl
          · exact leaves_mono (leaves_true _) fun _ _ e => absurd e ‹_›
        · rcases of_add hs with ⟨e, rfl⟩ | hs
          · rw [hx e.symm]; exact ⟨rfl, rfl, by simp⟩
          · exact h.dialer s hs ds
        · rcases of_add hs with ⟨-, rfl⟩ | hs
          · cases ds
          · exact h.listener s hs ds
      · exact h
    · exact h
  | listen i ns peer ek =>
    simp only [answer]; split
    · rename_i pk _
      split
      · refine leaves_bind (P := fun x => st.sessions.length = l → x = (c, (G.enc ek c).1,
            G.kdf (G.enc ek c).2 (name G pk ++ peer ++ ek ++ (G.enc ek c).1 ++ ns))) ?_ fun x hx _ =>
          ⟨fun s hs ds => ?_, fun s hs ds => ?_⟩
        · simp only [given]; split
          · exact fun _ => rfl
          · exact leaves_mono (leaves_true _) fun _ _ e => absurd e ‹_›
        · rcases of_add hs with ⟨-, rfl⟩ | hs
          · cases ds
          · exact h.dialer s hs ds
        · rcases of_add hs with ⟨e, rfl⟩ | hs
          · rw [hx e.symm]; exact ⟨rfl, rfl⟩
          · exact h.listener s hs ds
      · exact h
    · exact h
  | synAck a ct sig confirm =>
    simp only [answer]; split
    · rename_i s hs
      split
      · rename_i ho
        have later : ∀ ct k e acc, Later s { s with ct := ct, keys := k, ended := e, accepted := acc } := fun _ _ _ _ =>
          ⟨rfl, rfl, rfl, rfl, rfl, fun h => by simp [ho.1] at h, fun _ h => by simp [ho.2] at h, id⟩
        intro _
        show Leaves _ (ite _ _ _)
        split
        · split
          · exact fun _ => h.put hs (later _ _ _ _) rfl (.inr ⟨ho.1, fun _ e => by cases e; rfl⟩)
          · exact h.put hs (later _ _ _ _) rfl (.inr ⟨ho.1, fun _ e => by cases e; rfl⟩)
        · exact h.put hs (later _ _ _ _) rfl (.inl ⟨rfl, rfl⟩)
      · exact h
    · exact h
  | ack a sig confirm =>
    simp only [answer]; split
    · rename_i s hs
      split
      · split
        · rename_i ho
          have later : ∀ e acc, Later s { s with ended := e, accepted := acc } := fun _ _ =>
            ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => by simp [ho.2] at h, id⟩
          intro _
          show Leaves _ (ite _ _ _)
          have put := fun acc => h.put hs (later (some st.sessions.length) acc) rfl (.inl ⟨rfl, rfl⟩)
          split
          exacts [⟨(put True).1, (put True).2⟩, put _]
        · exact h
      · exact h
    · exact h

/-- The sessions d and l are linked and hold different keys. -/
def Differ (d l : ℕ) (st : State) : Prop :=
  ∃ s t, Link st d l ∧ st.sessions[d]? = some s ∧ st.sessions[l]? = some t ∧ s.keys ≠ t.keys
theorem Formed₂.agree (h : Formed₂ G d l seed c st) (ok : G.dec seed (G.enc (G.pub seed) c).1 = (G.enc (G.pub seed) c).2) :
    ¬ Differ d l st := by
  rintro ⟨s', t', ⟨s, t, e, hs, ht, sd, ⟨p1, p2, p3, p4, p5, p6, -⟩, -⟩, hs', ht', ne⟩
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
  have td : t.dialer = false := by cases h : t.dialer <;> simp_all
  obtain ⟨-, h2, h3⟩ := h.dialer s hs sd
  obtain ⟨k1, k2⟩ := h.listener t ht td
  rw [← p5, h2] at k1 k2
  refine ne ?_
  rw [h3 _ (p6.trans k1), k2, ok]
  simp [Session.body, sd, td, p2, p3, p4, p5]

theorem formed_at {k : ℕ} (fake : Option Key) (x : Call) (st : State) (h : ∃ l, Fits d k st l ∧ Formed₂ G d l seed c st) :
    Leaves (fun r => ∃ l, Fits d k r.2 l ∧ Formed₂ G d l seed c r.2)
      (answer G n m call (given G d (target G d k x st) (some seed) (some c)) fake x st) := by
  obtain ⟨l, f, h⟩ := h
  have h' : Formed₂ G d (target G d k x st) seed c st := by
    rcases f.near (target_fits (G := G) x st) with e | ⟨-, y, -⟩
    · exact e ▸ h
    · exact ⟨h.1, fun t ht => absurd ht (none_of_le y t)⟩
  exact leaves_mono (leaves_and (target_stays _ _ _ x st) (formed_step fake x st h')) fun _ y => ⟨_, y.1.1, y.2⟩

theorem agreement : Agreement := fun G N n m J fake A => by
  let p := (run G n m fake A).serve (store G.toSuite N) ([], [])
  let bad (seed c : Bytes) : ℝ≥0∞ := Consensus.ind (G.dec seed (G.enc (G.pub seed) c).1 ≠ (G.enc (G.pub seed) c).2)
  have e2 : G.failure = (both G bad).toReal := by rw [Kem.failure, chance_eq]; rfl
  let E (d k : ℕ) (st : State) : Prop := ∃ l, rank st d l = k ∧ Differ d l st
  have one : ∀ d k, ex p (fun r => Consensus.ind (E d k r.1.2)) ≤ both G bad := fun d k => by
    simp only [p, run, seed_early (d := d), both]
    simp only [coins_early (k := k)]
    refine ENNReal.tsum_le_tsum fun seed => ?_
    gcongr with c
    refine (ex_le_of_leaves (leaves_serve_fst (leaves_serve (formed_at fake) A start
      ⟨_, target_fits (G := G) .draw start, by simp [start], by simp [start]⟩) _ _) fun r hr => ?_).trans (ex_const _ _).le
    refine Consensus.ind_mono fun ⟨l, q, y⟩ ok => ?_
    obtain ⟨l', f, hr⟩ := hr
    obtain ⟨_, _, z, -⟩ := id y
    have a : At d k r.1.2 l := ⟨z.answers, q⟩
    exact hr.agree ok (f.elim (fun x => a.unique x ▸ y) fun x => absurd ⟨_, a⟩ x.1)
  have all : ex p (fun r => Consensus.ind (∃ d l, rank r.1.2 d l < J ∧ Differ d l r.1.2)) ≤ n * J * both G bad := by
    calc _ ≤ ex p fun r => ∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, Consensus.ind (E d k r.1.2) := by
          refine ex_le_of_leaves (leaves_serve_fst (leaves_serve (answer_few G n m _ _ _) A start (Nat.zero_le _)) _ _)
            fun r hr => ?_
          by_cases e : ∃ d l, rank r.1.2 d l < J ∧ Differ d l r.1.2
          swap
          · exact (ind_false e).le.trans zero_le
          obtain ⟨d, l, near, h⟩ := e
          obtain ⟨s, t, -, hs, -⟩ := id h
          refine (Consensus.ind_le_one _).trans ((ind_true (⟨l, rfl, h⟩ : E d _ r.1.2)).ge.trans (le_trans (Finset.single_le_sum
            (f := fun k => Consensus.ind (E d k r.1.2)) (fun _ _ => zero_le) (Finset.mem_range.2 near)) ?_))
          exact Finset.single_le_sum (f := fun d => ∑ k ∈ Finset.range J, Consensus.ind (E d k r.1.2))
            (fun _ _ => zero_le) (Finset.mem_range.2 ((lt_of_get hs).trans_le hr))
      _ ≤ ∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, both G bad := by
          simp only [ex_sum]
          exact Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun l _ => one d l
      _ = _ := by simp [mul_assoc]
  have fin : both G bad ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (both_le G fun _ _ => Consensus.ind_le_one _)
  rw [chance_map, close, map_eq, ex_bind, e2]
  refine (ENNReal.toReal_mono (by finiteness) all).trans (le_of_eq ?_)
  simp

end Channels
