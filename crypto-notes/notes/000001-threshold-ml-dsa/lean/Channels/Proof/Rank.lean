import Channels.Proof.Twin
/-! The guess of the listener by its rank among the answers to one dial. -/
noncomputable section
namespace Channels
open Common Consensus Classical
open scoped ENNReal

variable {G : Setting} {n m d k l : ℕ} {st st' : State} {fake : Option Key} {seed c : Bytes}

theorem Answers.lt (h : Answers st d l) : l < st.sessions.length := by
  obtain ⟨-, _, _, -, ht, -⟩ := h; exact lt_of_get ht
theorem answers_iff (mv : Moves st st') (hl : l < st.sessions.length) : Answers st' d l ↔ Answers st d l := by
  refine and_congr_right fun lt => ?_
  obtain ⟨s', hs', ls⟩ := mv.sessions d _ (List.getElem?_eq_getElem (lt.trans hl))
  obtain ⟨t', ht', lt'⟩ := mv.sessions l _ (List.getElem?_eq_getElem hl)
  simp only [hs', ht', List.getElem?_eq_getElem (lt.trans hl), List.getElem?_eq_getElem hl, Option.some.injEq,
    exists_and_left, exists_eq_left', ls.ns, ls.me, ls.peer, ls.ek, lt'.dialer, lt'.ns, lt'.me, lt'.peer, lt'.ek]
theorem rank_eq (mv : Moves st st') (hl : l ≤ st.sessions.length) : rank st' d l = rank st d l :=
  congrArg Finset.card (Finset.filter_congr fun _ hb => answers_iff mv ((Finset.mem_range.1 hb).trans_le hl))
theorem rank_lt {l' : ℕ} (h : Answers st d l) (lt : l < l') : rank st d l < rank st d l' :=
  Finset.card_lt_card ⟨Finset.filter_subset_filter _ (Finset.range_mono lt.le), fun x => by
    simpa using x (Finset.mem_filter.2 ⟨Finset.mem_range.2 lt, h⟩)⟩
theorem At.unique {l' : ℕ} (h : At d k st l) (h' : At d k st l') : l = l' := by
  rcases lt_trichotomy l l' with x | x | x
  · exact absurd (h.2.trans h'.2.symm) (rank_lt h.1 x).ne
  · exact x
  · exact absurd (h'.2.trans h.2.symm) (rank_lt h'.1 x).ne
theorem at_iff (mv : Moves st st') (hl : l < st.sessions.length) : At d k st' l ↔ At d k st l :=
  and_congr (answers_iff mv hl) (by rw [rank_eq mv hl.le])
theorem At.moves (h : At d k st l) (mv : Moves st st') : At d k st' l := (at_iff mv h.1.lt).2 h
theorem At.target (h : At d k st l) (x : Call) : target G d k x st = l := by
  rw [Channels.target, dif_pos ⟨l, h⟩]; exact At.unique (Exists.choose_spec (p := At d k st) ⟨l, h⟩) h
/-- The place l is that of the answer with rank k, or that answer has not started and l lies ahead. -/
def Fits (d k : ℕ) (st : State) (l : ℕ) : Prop :=
  At d k st l ∨ (¬ ∃ l, At d k st l) ∧ st.sessions.length ≤ l ∧ d < l
theorem target_fits (x : Call) (st : State) : Fits d k st (target G d k x st) := by
  by_cases u : ∃ l, At d k st l
  · obtain ⟨l, h⟩ := u; rw [h.target]; exact .inl h
  · refine .inr ⟨u, ?_⟩
    rw [target, dif_neg u]
    split
    · rename_i h
      cases x <;> first | exact h.1.elim | skip
      obtain ⟨s, _, hs, -⟩ := h.1
      exact ⟨le_rfl, lt_of_get hs⟩
    · omega
theorem Fits.back (h : Fits d k st' l) (mv : Moves st st') : Fits d k st l := by
  rcases h with h | ⟨u, a, b⟩
  · by_cases lt : l < st.sessions.length
    · exact .inl ((at_iff mv lt).1 h)
    · exact .inr ⟨fun ⟨l', h'⟩ => lt (h.unique (h'.moves mv) ▸ h'.1.lt), by omega, h.1.1⟩
  · exact .inr ⟨fun ⟨l', h'⟩ => u ⟨l', h'.moves mv⟩, mv.length.trans a, b⟩

variable {Q : Type} {R : Q → Type}
/-- How the sessions grow in one step: not at all, or by a session that the call describes. -/
theorem answer_grows (ask : KeyCall → Prog Q R (Option Bytes)) (box : Box Q R) (f : Option Key) (x : Call) (st : State) :
    Leaves (fun r => r.2.sessions.length = st.sessions.length ∨ r.2.sessions.length = st.sessions.length + 1 ∧
      ∀ d, Answers r.2 d st.sessions.length ↔ x.Answers G st d) (answer G n m ask box f x st) := by
  cases x with
  | dial i ns peer =>
    simp only [answer]; split
    · split
      · refine leaves_bind (leaves_true _) fun _ _ => .inr ⟨add_length _, fun d => iff_of_false ?_ id⟩
        rintro ⟨-, s, t, -, ht, e, -⟩
        cases (add_new _).symm.trans ht; cases e
      · exact .inl rfl
    · exact .inl rfl
  | listen i ns peer ek =>
    simp only [answer]; split
    · rename_i pk hp
      split
      · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => .inr ⟨add_length _, fun d => ⟨?_, ?_⟩⟩
        · rintro ⟨lt, s, t, hs, ht, -, e⟩
          cases (add_new _).symm.trans ht
          exact ⟨s, pk, (of_add hs).resolve_left fun y => lt.ne y.1, hp, e⟩
        · rintro ⟨s, pk', hs, hp', e⟩
          cases hp.symm.trans hp'
          exact ⟨lt_of_get hs, s, _, add_old _ hs, add_new _, rfl, e⟩
      · exact .inl rfl
    · exact .inl rfl
  | _ =>
    simp only [answer]
    repeat' first
      | exact .inl rfl
      | split
      | refine leaves_bind (leaves_true _) fun _ _ => ?_
      | exact .inl (put_length _)
      | exact .inl (spoil_length _)
theorem leaves_and {α : Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
/-- The target of a call still fits after it. -/
theorem target_stays (ask : KeyCall → Prog Q R (Option Bytes)) (box : Box Q R) (f : Option Key) (x : Call) (st : State) :
    Leaves (fun r => Fits d k r.2 (target G d k x st) ∧
      (target G d k x st = st.sessions.length → r.2.sessions.length ≠ st.sessions.length → ∃ l, At d k r.2 l))
      (answer G n m ask box f x st) := by
  refine leaves_mono (leaves_and (answer_moves G n m ask box f x st) (answer_grows ask box f x st)) fun r ⟨mv, g⟩ => ?_
  by_cases u : ∃ l, At d k st l
  · obtain ⟨l, h⟩ := u
    exact ⟨h.target x ▸ .inl (h.moves mv), fun _ _ => ⟨l, h.moves mv⟩⟩
  have old : ∀ l < st.sessions.length, ¬ At d k r.2 l := fun l lt h => u ⟨l, (at_iff mv lt).1 h⟩
  have fit := target_fits (G := G) (d := d) (k := k) x st
  rw [target, dif_neg u] at fit ⊢
  rcases g with g | ⟨g, a⟩
  · exact ⟨.inr ⟨fun ⟨l, h⟩ => old l (g ▸ h.1.lt) h, g ▸ (fit.resolve_left fun h => u ⟨_, h⟩).2⟩, fun _ y => absurd g y⟩
  · have new : At d k r.2 st.sessions.length ↔ x.Answers G st d ∧ rank st d st.sessions.length = k :=
      and_congr (a d) (by rw [rank_eq mv le_rfl])
    split
    · exact ⟨.inl (new.2 ‹_›), fun _ _ => ⟨_, new.2 ‹_›⟩⟩
    · rename_i no
      refine ⟨.inr ⟨fun ⟨l, h⟩ => ?_, by omega, by omega⟩, fun y => by omega⟩
      have := h.1.lt
      by_cases lt : l < st.sessions.length
      · exact old l lt h
      · exact no (new.1 ((by omega : l = st.sessions.length) ▸ h))

/-- Ends and the test refer to sessions that have started. -/
def Short (st : State) : Prop := (∀ (a : ℕ) s e, st.sessions[a]? = some s → s.ended = some e → e ≤ st.sessions.length) ∧
  ∀ a, st.tested = some a → a < st.sessions.length
theorem Short.put {a : ℕ} {s : Session} (h : Short st) (hs : ∀ e, s.ended = some e → e ≤ st.sessions.length) :
    Short (st.put a s) :=
  ⟨fun b t e ht he => (put_length _).symm ▸ (of_put ht).elim (fun x => hs e (x.2 ▸ he)) fun x => h.1 b t e x.2 he,
    fun b hb => (put_length _).symm ▸ h.2 b hb⟩
theorem Short.add {s : Session} (h : Short st) (hs : s.ended = none) : Short (st.add s) :=
  ⟨fun b t e ht he => (add_length _).symm ▸ (of_add ht).elim (fun x => by simp [x.2, hs] at he)
      fun x => (h.1 b t e x he).trans (Nat.le_succ _), fun b hb => (add_length _).symm ▸ (h.2 b hb).trans (Nat.lt_succ_self _)⟩
theorem Short.spoil (h : Short st) (i : ℕ) : Short (spoil G st i) := by
  refine ⟨fun b t e ht he => ?_, fun b hb => (spoil_length i).symm ▸ h.2 b hb⟩
  rw [spoil_get, Option.map_eq_some_iff] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact (spoil_length i).symm ▸ h.1 b s e hs he
theorem answer_short (ask : KeyCall → Prog Q R (Option Bytes)) (box : Box Q R) (f : Option Key) (x : Call) (h : Short st) :
    Leaves (fun r => Short r.2) (answer G n m ask box f x st) := by
  have now : ∀ e, some st.sessions.length = some e → e ≤ st.sessions.length := fun e x => by cases x; exact le_rfl
  have mark : ∀ {a : ℕ} {s : Session}, st.sessions[a]? = some s → Short (st.put a { s with shown := True }) :=
    fun {a s} hs => h.put fun e he => h.1 a s e hs he
  cases x <;> simp only [answer] <;>
    repeat' first
      | exact h
      | split
      | refine leaves_bind (leaves_true _) fun _ _ => ?_
      | exact h.put now
      | exact mark ‹_›
      | exact h.add rfl
      | exact h.spoil _
      | exact ⟨h.1, fun a e => by cases e; exact lt_of_get ‹_›⟩

theorem Fits.near {l' : ℕ} (h : Fits d k st l) (h' : Fits d k st l') :
    l = l' ∨ st.sessions.length ≤ l ∧ st.sessions.length ≤ l' ∧ d < l' := by
  rcases h with h | h <;> rcases h' with h' | h'
  exacts [.inl (h.unique h'), absurd ⟨_, h⟩ h'.1, absurd ⟨_, h'⟩ h.1, .inr ⟨h.2.1, h'.2⟩]
theorem none_of_le (h : st.sessions.length ≤ l) (t : Session) : st.sessions[l]? ≠ some t := fun e => (lt_of_get e).not_ge h
theorem Rel.fits {l' : ℕ} (r : Rel G d l fake seed c st st') (h : Fits d k st l) (h' : Fits d k st l') :
    Rel G d l' fake seed c st st' := by
  rcases h.near h' with rfl | ⟨a, b, -⟩
  · exact r
  refine ⟨r.1.trans ?_, r.2.1, fun t ht => absurd ht (none_of_le b t)⟩
  simp only [mask, State.mk.injEq, true_and, and_true]
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_mapIdx]
  cases e : st.sessions[i]? with
  | none => rfl
  | some s =>
    have := lt_of_get e
    simp only [Option.map_some, blank, show (i = d ∨ i = l) ↔ (i = d ∨ i = l') by omega]
theorem Alive.fits {l' : ℕ} (a : Alive d l st) (s : Short st) (h : Fits d k st l) (h' : Fits d k st l') : Alive d l' st := by
  rcases h.near h' with rfl | ⟨x, y, z⟩
  · exact a
  refine ⟨z, fun u hu => ⟨(a.dialer u hu).1, (a.dialer u hu).2.1, fun e he => ?_⟩, fun t ht => absurd ht (none_of_le y t),
    fun b hb => (a.tested b hb).imp_right fun e => ?_⟩
  · exact absurd (((a.dialer u hu).2.2 e he).1.trans_le (s.1 _ _ _ hu he)) x.not_gt
  · exact absurd (e ▸ s.2 b hb) x.not_gt

theorem moves_mask : Moves st (mask d l fake st) :=
  ⟨fun _ _ h => ⟨_, to_mask h, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ e => ⟨e, rfl, .rfl, .rfl⟩, id⟩, fun _ h => h,
    fun _ h => h⟩
theorem at_mask {d' l' : ℕ} : At d' k (mask d l fake st) l' ↔ At d' k st l' :=
  ⟨fun h => (at_iff moves_mask (mask_length ▸ h.1.lt)).1 h, fun h => h.moves moves_mask⟩
theorem target_mask (x : Call) : target G d k x (mask d l fake st) = target G d k x st := by
  have : x.Answers G (mask d l fake st) d ↔ x.Answers G st d := by
    cases x <;> first | exact .rfl | skip
    exact ⟨fun ⟨_, pk, hs, r⟩ => (of_mask hs).elim fun s h => ⟨s, pk, h.1, by rw [h.2] at r; exact r⟩, fun ⟨_, pk, hs, r⟩ => ⟨_, pk, to_mask hs, r⟩⟩
  by_cases u : ∃ l, At d k st l
  · obtain ⟨l', h⟩ := u
    rw [h.target, (at_mask.2 h).target]
  · simp only [target, at_mask, dif_neg u, mask_length, this, rank_eq (moves_mask (d := d) (l := l) (fake := fake)) le_rfl]
theorem short_mask (h : Short st) : Short (mask d l fake st) :=
  ⟨fun a _ e hs he => (of_mask hs).elim fun s x => mask_length.symm ▸ h.1 a s e x.1 (by rw [x.2] at he; exact he),
    fun a ha => mask_length.symm ▸ h.2 a ha⟩

theorem Twin.map {α σ : Type} {Rel Rel' : σ → σ → Prop} {Dead Dead' A : σ → Prop} {p p' : Prog Q R (α × σ)}
    (h : Twin Rel Dead p p') (a : Leaves (fun r => A r.2) p) (a' : Leaves (fun r => A r.2) p')
    (h1 : ∀ s s', Rel s s' → A s → Rel' s s') (h2 : ∀ s, Dead s → A s → Dead' s) : Twin Rel' Dead' p p' := by
  induction h with
  | ret x h => exact .ret x (h1 _ _ h a)
  | dead h h' => exact .dead (leaves_mono (leaves_and h a) fun _ x => h2 _ x.1 x.2) (leaves_mono (leaves_and h' a') fun _ x => h2 _ x.1 x.2)
  | draw μ _ ih => exact .draw μ fun b => ih b (a b) (a' b)
  | ask x _ ih => exact .ask x fun b => ih b (a b) (a' b)

def RelAt (G : Setting) (d k : ℕ) (fake : Option Key) (seed c : Bytes) (st st' : State) : Prop :=
  Short st ∧ ∃ l, Fits d k st l ∧ Rel G d l fake seed c st st'
def DeadAt (d k : ℕ) (st : State) : Prop := ¬ ∃ l, Fits d k st l ∧ Alive d l st
theorem deadAt_stays (ask : KeyCall → Prog Q R (Option Bytes)) (box : Box Q R) (f : Option Key) (x : Call) (st : State)
    (h : DeadAt d k st) : Leaves (fun r => DeadAt d k r.2) (answer G n m ask box f x st) :=
  leaves_mono (answer_moves G n m ask box f x st) fun _ mv ⟨l, a, b⟩ => h ⟨l, a.back mv, b.back mv⟩
theorem twin_at (ok : G.dec seed (G.enc (G.pub seed) c).1 = (G.enc (G.pub seed) c).2) (x : Call) (st st' : State)
    (h : RelAt G d k fake seed c st st') :
    Twin (RelAt G d k fake seed c) (DeadAt d k)
      (answer G n m call (given G d (target G d k x st) (some seed) (some c)) fake x st)
      (answer G n m call (planted G d (target G d k x st') (G.pub seed) (G.enc (G.pub seed) c).1 fake
        fun x => pure (G.kdf (G.enc (G.pub seed) c).2 x)) none x st') := by
  obtain ⟨s, l, f, r⟩ := h
  have r := r.fits f (target_fits (G := G) x st)
  have e : target G d k x st' = target G d k x st := by rw [r.1, target_mask]
  rw [e]
  refine (twin_step ok x st st' r).map (A := fun u => Short u ∧ Fits d k u (target G d k x st))
    (leaves_and (answer_short _ _ _ _ s) (leaves_mono (target_stays _ _ _ x st) fun _ y => y.1))
    (leaves_and (answer_short _ _ _ _ (r.1 ▸ short_mask s)) (leaves_mono (target_stays _ _ _ x st') fun _ y => e ▸ y.1))
    (fun _ _ y z => ⟨z.1, _, z.2, y⟩) fun _ y z ⟨_, a, b⟩ => y (b.fits z.1 a z.2)

theorem Link.answers (h : Link st d l) : Answers st d l := by
  obtain ⟨s, t, _, hs, ht, sd, p, -, lt, -⟩ := h
  exact ⟨lt, s, t, hs, ht, by have := p.1; cases h : t.dialer <;> simp_all, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩
theorem PairAt.alive (h : PairAt d k st) : ¬ DeadAt d k st := fun x =>
  h.elim fun l y => x ⟨l, .inl ⟨y.1.2.1.answers, y.2⟩, y.1.alive⟩
theorem pairAt_mask (f : Fits d k st l) : PairAt d k (mask d l fake st) ↔ PairAt d k st := by
  have e : ∀ l', At d k st l' → l' = l := fun l' h => (f.elim h.unique fun x => absurd ⟨_, h⟩ x.1)
  constructor <;> rintro ⟨l', p, q⟩
  · have a := at_mask.1 ⟨p.2.1.answers, q⟩
    cases e _ a; exact ⟨_, pair_mask.1 p, a.2⟩
  · have a : At d k st l' := ⟨p.2.1.answers, q⟩
    cases e _ a; exact ⟨_, pair_mask.2 p, (at_mask.2 a).2⟩

end Channels
