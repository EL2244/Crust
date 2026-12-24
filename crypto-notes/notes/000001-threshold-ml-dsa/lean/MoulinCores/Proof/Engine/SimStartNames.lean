import MoulinCores.Proof.Engine.SimStartSound

/-! # A start keeps the names -/
noncomputable section
namespace MoulinCores.Run.Over.Start
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}
  {s₁ : Vec 5 ℤ} {f : (F.setting C C').Func} {T : Tab (ZV F C C')} {j : p.Party} {o : F.Order} {rid : F.Dg}
  {s : F.Home C C'} {fr : F.Front} {name name' : ℕ → Option F.Dg} {hid : F.Dg → F.Sources × F.Values}

/-- The tests of a join in the book. -/
def Joins (C : Finset p.Party) (B : Book p) (j : p.Party) (n : ℕ) (r : MoulinCores.Request p) : Prop :=
  j ∈ p.signers r.crew \ C ∧ B.status j n = .idle ∧ (∀ i i' y, r.Names n i y → r.Names n i' y → i = i') ∧ ∀ y, r.Carries y → B.Free j r.crew y
def joinBook (B : Book p) (j : p.Party) (n : ℕ) (r : MoulinCores.Request p) : Book p := (B.mark j r.Carries (.locked n)).setStatus j n .joined
theorem step_join {B : Book p} {n r k} (hk : B.key = some k) (hr : B.requests[n]? = some r) :
    Book.step C N (.act n (.join j)) B = pure (if Joins C B j n r then (some (), joinBook B j n r) else (none, B)) := by
  simp only [Book.step, hk, hr, Book.act]
  by_cases c : Joins C B j n r
  · rw [if_pos c]; exact if_pos c
  · rw [if_neg c]; exact if_neg c
theorem join_some {s : F.Front} (e : s.join N C j o = some fr) : ∃ k r, s.desk.book.key = some k ∧
    (s.list o).desk.book.requests[s.number o]? = some r ∧ Joins C (s.list o).desk.book j (s.number o) r ∧ (s.list o).desk.book.tries ≤ N.tries ∧
    fr = { (s.list o).book (joinBook (s.list o).desk.book j (s.number o) r) with
      runs := update s.runs j (update (s.runs j) (s.salts j) (some (s.number o))) } := by
  have kk : (s.list o).desk.book.key = s.desk.book.key := by unfold Front.list; split_ifs <;> rfl
  unfold Front.join at e
  dsimp only at e
  split_ifs at e with c
  rcases hk : (s.list o).desk.book.key with _ | k
  · simp [Front.local', Book.step, hk, Pure.pure] at c
  rcases hr : (s.list o).desk.book.requests[s.number o]? with _ | r
  · simp [Front.local', Book.step, hk, hr, Pure.pure] at c
  have l : (s.list o).local' N C (.act (s.number o) (.join j)) = if Joins C (s.list o).desk.book j (s.number o) r then
      (some (), joinBook (s.list o).desk.book j (s.number o) r) else (none, (s.list o).desk.book) := by
    unfold Front.local'; rw [step_join hk hr]; rfl
  rw [l] at c e
  have J : Joins C (s.list o).desk.book j (s.number o) r := by_contra fun n => by simp [if_neg n] at c
  rw [if_pos J] at e
  exact ⟨k, r, kk ▸ hk, rfl, J, c.2, (Option.some.inj e).symm⟩

/-- What a start changes in the public memory, for signers and for helpers. -/
structure Moved (s : F.Front) (fr : F.Front) (name name' : ℕ → Option F.Dg) (o : F.Order) (rid : F.Dg) : Prop where
  orders : fr.orders = s.orders ∨ o ∉ s.orders ∧ fr.orders = s.orders ++ [o]
  other : ∀ n, n ≠ s.number o → name' n = name n
  here : o ∈ fr.orders → name' (s.number o) = some rid
  requests : ∀ (n : ℕ) r, (s.desk.book.requests[n]? = some r → fr.desk.book.requests[n]? = some r) ∧
    (fr.desk.book.requests[n]? = some r → s.desk.book.requests[n]? = some r ∨ n = s.number o ∧ o ∉ s.orders)
  passed : ∀ l n, fr.desk.book.status l n = .passed ↔ s.desk.book.status l n = .passed
  same : fr.desk.marks = s.desk.marks ∧ fr.desk.tested = s.desk.tested ∧ fr.named = s.named ∧ fr.desk.book.rounded = s.desk.book.rounded ∧
    fr.batch = s.batch ∧ fr.salts = s.salts ∧ fr.desk.book.key = s.desk.book.key

theorem number_new {s : F.Front} (h : o ∉ s.orders) : s.number o = s.orders.length := List.idxOf_eq_length h
theorem number_at {s : F.Front} (h : o ∈ s.orders) : s.orders[s.number o]? = some o := by
  rw [Front.number, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h)]; exact congrArg some (List.getElem_idxOf _)
section At
variable (h : Taken X s₁ f T j o rid) (n₀ : Names N s f name) (m : Moved s.toFront fr name name' o rid)
include h n₀
/-- A listed request stands under the name of the start. -/
theorem listed_at (ho : o ∈ s.orders) : ∃ B, At s f name (s.number o) o rid B := by
  obtain ⟨rid', B, a⟩ := n₀.named _ o (number_at ho)
  obtain ⟨-, -, -, -, -, t, -⟩ := h.sound.request rid' B a.2.2.1
  obtain rfl : rid' = rid := Option.some.inj ((a.2.2.2 ▸ t).symm.trans h.name)
  exact ⟨B, a⟩
theorem at_here {n o' B} (a : At s f name n o' rid B) : n = s.number o ∧ o' = o ∧ found X f o rid = B := by
  obtain rfl : o' = o := Sum.inl.inj (a.2.2.2.symm.trans (h.old a.2.2.1).2.1)
  exact ⟨(n₀.number a.1).symm, rfl, (h.old a.2.2.1).1⟩
theorem at_ne {n o' rid' B} (a : At s f name n o' rid' B) (c : rid' ≠ rid) : n ≠ s.number o := by
  rintro rfl
  by_cases ho : o ∈ s.orders
  · obtain ⟨B', b⟩ := listed_at h n₀ ho
    exact c (a.unique b).2.1
  · have := a.1; rw [number_new ho] at this; simp at this
include m
theorem orders_old {n : ℕ} {o'} (e : s.orders[n]? = some o') : fr.orders[n]? = some o' := by
  rcases m.orders with a | ⟨-, a⟩ <;> rw [a]
  exacts [e, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]]
theorem orders_new {n : ℕ} {o'} (e : fr.orders[n]? = some o') : s.orders[n]? = some o' ∨ n = s.number o ∧ o' = o ∧ o ∉ s.orders := by
  rcases m.orders with a | ⟨b, a⟩ <;> rw [a] at e
  · exact .inl e
  · rw [number_new b]
    rcases lt_trichotomy n s.orders.length with c | rfl | c
    · exact .inl (by rwa [List.getElem?_append_left c] at e)
    · exact .inr ⟨rfl, by simpa using e.symm, b⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
theorem at_old {n o' rid' B} (a : At s f name n o' rid' B) (c : rid' ≠ rid) :
    At { s with toFront := fr } (after X f j o rid hid) name' n o' rid' B :=
  ⟨orders_old h n₀ m a.1, (m.other n (at_ne h n₀ a c)).trans a.2.1, after_old c a.2.2.1, a.2.2.2⟩
theorem at_new (ho : o ∈ fr.orders) :
    At { s with toFront := fr } (after X f j o rid hid) name' (s.number o) o rid (joinedRecord X f j o rid) := by
  refine ⟨?_, m.here ho, after_new, h.found_facts.1⟩
  rcases m.orders with a | ⟨b, a⟩
  · exact a ▸ number_at (a ▸ ho)
  · show fr.orders[_]? = _
    rw [a, number_new b]; simp
theorem at_cases {n o' rid' B} (a : At { s with toFront := fr } (after X f j o rid hid) name' n o' rid' B) :
    (rid' ≠ rid ∧ At s f name n o' rid' B) ∨ (rid' = rid ∧ n = s.number o ∧ o' = o ∧ B = joinedRecord X f j o rid ∧ o ∈ fr.orders) := by
  have mem : o' ∈ fr.orders := List.mem_of_getElem? a.1
  rcases after_cases a.2.2.1 with ⟨rfl, rfl⟩ | ⟨c, e⟩
  · obtain rfl : o' = o := Sum.inl.inj (a.2.2.2.symm.trans h.found_facts.1)
    refine .inr ⟨rfl, ?_, rfl, rfl, mem⟩
    rcases orders_new h n₀ m a.1 with b | b
    exacts [(n₀.number b).symm, b.1]
  · have ne : n ≠ s.number o := by
      rintro rfl
      rcases orders_new h n₀ m a.1 with b | ⟨-, rfl, -⟩
      · by_cases ho : o ∈ s.orders
        · obtain rfl : o' = o := Option.some.inj (b.symm.trans (number_at ho))
          exact c (Option.some.inj (a.2.1.symm.trans (m.here mem)))
        · rw [number_new ho] at b; simp at b
      · exact c (Option.some.inj (a.2.1.symm.trans (m.here mem)))
    rcases orders_new h n₀ m a.1 with b | b
    · exact .inl ⟨c, b, (m.other n ne).symm.trans a.2.1, e, a.2.2.2⟩
    · exact (ne b.1).elim
omit m in
/-- Nobody has passed the batch of the start. -/
theorem not_passed (l) : s.desk.book.status l (s.number o) ≠ .passed := fun z => by
  by_cases ho : o ∈ s.orders
  · obtain ⟨B, a⟩ := listed_at h n₀ ho
    obtain ⟨out, e⟩ := Option.isSome_iff_exists.1 ((n₀.results l _).1.2 z)
    obtain ⟨o', rid', B', y, b, d, -⟩ := n₀.batch _ _ ((n₀.results l _).2 out e).1
    obtain ⟨-, rfl, rfl⟩ := a.unique b
    exact h.not_first a.2.2.1 d
  · rw [n₀.status.2 l _ (number_new ho).ge] at z; cases z
omit m in
theorem no_slot : s.runs j (f.count j) = none := by
  rcases e : s.runs j (f.count j) with _ | n
  exacts [rfl, ((n₀.runs.1 j _ n e).2.1 h.idle).elim]

/-- The fields that both cases share. -/
theorem names_of (keyed : fr.desk.book.keyed = s.desk.book.keyed)
    (plain : fr.desk.book.spoiled = ∅ ∧ ∀ a, fr.desk.book.agreed a = none) (orders : fr.orders.Nodup ∧ fr.desk.book.requests.length = fr.orders.length)
    (request : ∀ r, o ∉ s.orders → o ∈ fr.orders → fr.desk.book.requests[s.number o]? = some r → r.program = o.program ∧ r.crew = o.crew ∧ r.size = o.size ∧
      ∀ a : F.Index, o.Has .attempts a → (∃ n', s.batch (o.nonce a).1 = some n' ∧ r.nonce a = (n', ((o.nonce a).2 : ℕ))) ∧
        ∀ b, (o.carried a b = none → r.carried a b = none) ∧
          ∀ y, o.carried a b = some y → ∃ n', s.batch y.1 = some n' ∧ r.carried a b = some (n', (y.2.2 : ℕ)))
    (unlisted : o ∉ fr.orders → j ∉ p.signers o.crew)
    (status : ∀ l n, fr.desk.book.status l n = if l = j ∧ n = s.number o ∧ j ∈ p.signers o.crew then .joined else s.desk.book.status l n)
    (listed' : j ∈ p.signers o.crew → o ∈ fr.orders)
    (runs : ∀ l k, fr.runs l k = if l = j ∧ k = f.count j ∧ j ∈ p.signers o.crew then some (s.number o) else s.runs l k)
    (held : ∀ l y, fr.desk.book.held l y ≠ none → s.desk.book.held l y ≠ none)
    (carried : j ∈ p.signers o.crew → ∀ r y, fr.desk.book.requests[s.number o]? = some r → r.Carries y →
      s.desk.book.held j y ≠ none ∧ ∀ r', s.desk.book.requests[y.batch]? = some r' → p.signers r'.crew = p.signers r.crew)
    (phase : fr.desk.book.phase = s.desk.book.phase) (tries : fr.desk.book.tries = (listed fr).ncard ∧ fr.desk.book.tries ≤ N.tries) :
    Names N { s with toFront := fr } (after X f j o rid hid) name' := by
  obtain ⟨-, -, -, sr, sb, ss, sk⟩ := m.same
  have hk : s.desk.book.key ≠ none := fun e => by have := ((n₀.key.1 e).2 j).2; have := h.salted; simp_all
  have priv (l) (c : l ≠ j) : o ∉ s.orders → l ∈ p.signers o.crew → (joinedRecord X f j o rid).priv l = none := fun ho hl => by
    rw [priv_ne c]
    rcases e : f.records rid with _ | B
    · simp [found, e]
    · rw [(h.old e).1]; exact n₀.unlisted rid B o e (h.old e).2.1 ho l hl
  have sub {o'} (e : o' ∈ s.orders) : o' ∈ fr.orders := by
    rcases m.orders with a | ⟨-, a⟩ <;> rw [a]
    exacts [e, List.mem_append_left _ e]
  refine ⟨⟨fun e => (hk (sk ▸ e)).elim, fun _ => ⟨keyed ▸ (n₀.key.2.1 hk).1, (n₀.key.2.1 hk).2⟩, fun e => (hk (sk ▸ e)).elim⟩, plain, orders,
    ss.trans n₀.salts, fun n o' e => ?_, fun n o' r e e' => ?_, fun rid' B o' e x u l hl => ?_, ⟨fun n o' rid' B a l => ?_, fun l n e => ?_⟩,
    ⟨fun l k n e => ?_, fun l k n o' rid' B a hl ru => ?_⟩, fun g n e => ?_, fun l n => ⟨?_, fun out e => ?_⟩, fun l y e => ?_,
    fun l n r y e st c => ?_, fun l a s' v e => ?_, fun a => ?_, tries⟩
  · rcases orders_new h n₀ m e with b | ⟨rfl, rfl, -⟩
    · obtain ⟨rid', B, a⟩ := n₀.named n o' b
      by_cases c : rid' = rid
      · subst c
        obtain ⟨rfl, rfl, -⟩ := at_here h n₀ a
        exact ⟨_, _, at_new h n₀ m (sub (List.mem_of_getElem? b))⟩
      · exact ⟨_, _, at_old h n₀ m a c⟩
    · exact ⟨_, _, at_new h n₀ m (List.mem_of_getElem? e)⟩
  · show _ ∧ _ ∧ _ ∧ ∀ a : F.Index, _ → (∃ n', fr.batch _ = _ ∧ _) ∧ ∀ b, _ ∧ ∀ y, _ → ∃ n', fr.batch _ = _ ∧ _
    rw [sb]
    rcases orders_new h n₀ m e with b | ⟨rfl, rfl, b⟩
    · obtain ⟨r', z⟩ := n₀.request_at b
      obtain rfl := Option.some.inj (((m.requests n r').1 z).symm.trans e')
      exact n₀.request n o' _ b z
    · exact request r b (List.mem_of_getElem? e) e'
  · rcases after_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · obtain rfl : o' = o := Sum.inl.inj (x.symm.trans h.found_facts.1)
      exact priv l (by rintro rfl; exact unlisted u hl) (fun z => u (sub z)) hl
    · exact n₀.unlisted rid' B o' e x (fun z => u (sub z)) l hl
  · show fr.desk.book.status l n ≠ _ ↔ _
    rw [status]
    rcases at_cases h n₀ m a with ⟨c, b⟩ | ⟨rfl, rfl, rfl, rfl, -⟩
    · rw [if_neg fun z => at_ne h n₀ b c z.2.1]; exact n₀.status.1 n o' rid' B b l
    · by_cases c : l = j
      · subst c
        by_cases d : l ∈ p.signers o'.crew
        · simp [d, priv_self]
        · rw [if_neg fun z => d z.2.2]
          refine iff_of_false (fun z => ?_) fun z => d z.1
          by_cases ho : o' ∈ s.orders
          · obtain ⟨B, b⟩ := listed_at h n₀ ho
            exact d ((n₀.status.1 _ _ _ _ b l).1 z).1
          · exact z (n₀.status.2 l _ (number_new ho).ge)
      · rw [if_neg fun z => c z.1]
        by_cases ho : o' ∈ s.orders
        · obtain ⟨B, b⟩ := listed_at h n₀ ho
          rw [priv_ne c, (at_here h n₀ b).2.2]; exact n₀.status.1 _ _ _ _ b l
        · exact iff_of_false (fun z => z (n₀.status.2 l _ (number_new ho).ge)) fun z => by simp [priv l c ho z.1] at z
  · show fr.desk.book.status l n = _
    have le : s.orders.length ≤ n := by
      refine le_trans ?_ e
      rcases m.orders with a | ⟨-, a⟩ <;> simp [show ({ s with toFront := fr } : F.Home C C').orders = fr.orders from rfl, a]
    rw [status, if_neg, n₀.status.2 l n le]
    rintro ⟨-, rfl, d⟩
    exact absurd (List.getElem?_eq_some_iff.1 (at_new (hid := hid) h n₀ m (listed' d)).1).1 (not_lt.2 e)
  · change fr.runs l k = some n at e
    rw [runs] at e
    split_ifs at e with c
    · obtain ⟨rfl, rfl, d⟩ := c
      obtain rfl := Option.some.inj e
      exact ⟨le_rfl, by rw [after_stand_self]; simp, _, _, _, at_new h n₀ m (listed' d), d, .inr (runs_self.2 rfl)⟩
    · obtain ⟨a, b, o', rid', B, d, hl, ru⟩ := n₀.runs.1 l k n e
      have c' : ¬ (l = j ∧ k = f.count j) := by rintro ⟨rfl, rfl⟩; exact b h.idle
      refine ⟨a, by rwa [after_stand c'], ?_⟩
      rw [after_stand c']
      by_cases z : rid' = rid
      · subst z
        obtain ⟨rfl, rfl, -⟩ := at_here h n₀ d
        exact ⟨_, _, _, at_new h n₀ m (sub (List.mem_of_getElem? d.1)), hl, ru.imp_right (h.runs_iff c').2⟩
      · exact ⟨_, _, _, at_old h n₀ m d z, hl, ru.imp_right (h.runs_iff c').2⟩
  · show fr.runs l k = some n
    rw [runs]
    by_cases c' : l = j ∧ k = f.count j
    · obtain ⟨rfl, rfl⟩ := c'
      obtain rfl := runs_self.1 ru
      rcases at_cases h n₀ m a with ⟨c, -⟩ | ⟨-, rfl, rfl, -⟩
      exacts [(c rfl).elim, if_pos ⟨rfl, rfl, hl⟩]
    · rw [if_neg fun z => c' ⟨z.1, z.2.1⟩]
      replace ru := (h.runs_iff c').1 ru
      rcases at_cases h n₀ m a with ⟨-, b⟩ | ⟨rfl, rfl, rfl, -⟩
      · exact n₀.runs.2 l k n o' rid' B b hl ru
      · by_cases ho : o' ∈ s.orders
        · obtain ⟨B, b⟩ := listed_at h n₀ ho
          exact n₀.runs.2 l k _ _ _ _ b hl ru
        · rcases ru with z | ⟨r, z⟩ | ⟨_, B, _, -, b, d⟩
          · obtain ⟨B, b, d, -⟩ := h.sound.joined l k _ z
            simp [n₀.unlisted _ B _ b (h.old b).2.1 ho l hl] at d
          · obtain ⟨-, B, b, d, -⟩ := h.sound.going l k _ r z
            simp [n₀.unlisted _ B _ b (h.old b).2.1 ho l hl] at d
          · exact (h.not_first b d).elim
  · obtain ⟨o', rid', B, y, a, b, l, d⟩ := n₀.batch g n (sb ▸ e)
    exact ⟨o', rid', B, y, at_old h n₀ m a fun z => h.not_first (z ▸ a.2.2.1) b, b, l, (m.passed l n).2 d⟩
  · exact (n₀.results l n).1.trans (m.passed l n).symm
  · obtain ⟨a, k, b, d⟩ := (n₀.results l n).2 out e
    have c' : ¬ (l = j ∧ k = f.count j) := by rintro ⟨rfl, rfl⟩; rw [h.idle] at d; cases d
    exact ⟨sb ▸ a, k, (runs l k).trans ((if_neg fun z => c' ⟨z.1, z.2.1⟩).trans b), (after_stand c').trans d⟩
  · obtain ⟨a, r, b, d⟩ := n₀.held l y (held l y e)
    exact ⟨(m.passed _ _).2 a, r, (m.requests _ r).1 b, d⟩
  · change fr.desk.book.status l n ≠ _ at st
    rw [status] at st
    split_ifs at st with z
    · obtain ⟨rfl, rfl, d⟩ := z
      obtain ⟨a, b⟩ := carried d r y e c
      obtain ⟨a, r', u, w⟩ := n₀.held l y a
      exact ⟨(m.passed _ _).2 a, r', (m.requests _ r').1 u, w, b r' u⟩
    · rcases (m.requests n r).2 e with e | ⟨rfl, ho⟩
      · obtain ⟨a, r', u, w⟩ := n₀.carried l n r y e st c
        exact ⟨(m.passed _ _).2 a, r', (m.requests _ r').1 u, w⟩
      · exact (st (n₀.status.2 l _ (number_new ho).ge)).elim
  · obtain ⟨a₁, a₂, a₃⟩ := n₀.phase l a s' v (phase ▸ e)
    exact ⟨(m.passed _ _).2 a₁, sr ▸ a₂, fun z => let ⟨b, r, u, d⟩ := a₃ z; ⟨(m.passed _ _).2 b, r, (m.requests _ r).1 u, d⟩⟩
  · show a ∈ fr.desk.book.rounded ↔ a ∈ listed fr ∧ ∃ l, fr.desk.book.status l a.1 = _
    simp only [sr, n₀.rounded, m.passed]
    refine and_congr_left fun ⟨l, z⟩ => ⟨fun ⟨o', u, d⟩ => ⟨o', orders_old h n₀ m u, d⟩, fun ⟨o', u, d⟩ => ?_⟩
    rcases orders_new h n₀ m u with u | ⟨u, -⟩
    exacts [⟨o', u, d⟩, (not_passed h n₀ l (u ▸ z)).elim]
end At

/-! ## Helpers -/
theorem moved_helper (h : Taken X s₁ f T j o rid) (n₀ : Names N s f name) : Moved s.toFront s.toFront name name o rid :=
  ⟨.inl rfl, fun _ _ => rfl, fun ho => let ⟨_, a⟩ := listed_at h n₀ ho; a.2.1, fun _ _ => ⟨id, .inl⟩, fun _ _ => .rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
theorem names_helper (h : Taken X s₁ f T j o rid) (n₀ : Names N s f name) (hj : j ∉ p.signers o.crew) :
    Names N { s with toFront := s.toFront } (after X f j o rid hid) name :=
  names_of h n₀ (moved_helper h n₀) rfl n₀.plain n₀.orders (fun _ a b => (a b).elim) (fun _ => hj)
    (fun _ _ => (if_neg fun z => hj z.2.2).symm) (fun z => (hj z).elim) (fun _ _ => (if_neg fun z => hj z.2.2).symm) (fun _ _ => id)
    (fun z => (hj z).elim) rfl n₀.tries

/-! ## Signers -/
theorem listed_finite (s : F.Front) : (listed s).Finite := by
  refine Set.Finite.subset (Finset.finite_toSet (range s.orders.length ×ˢ range ((s.orders.map (·.size)).sum))) ?_
  rintro a ⟨o, u, -, w⟩
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
  exact ⟨(List.getElem?_eq_some_iff.1 u).1, w.trans_le (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? u)))⟩
theorem listed_list {s : F.Front} (ho : o ∉ s.orders) :
    (listed (s.list o)).ncard = (listed s).ncard + if o.program = .attempts then o.size else 0 := by
  have e : (s.list o).orders = s.orders ++ [o] := by unfold Front.list; rw [if_neg ho]
  let A : Set Name := (fun i => (s.orders.length, i)) '' (range (if o.program = .attempts then o.size else 0) : Finset ℕ)
  have u : listed (s.list o) = listed s ∪ A := by
    ext ⟨n, i⟩
    simp only [listed, e, A, Set.mem_union, Set.mem_setOf_eq, Set.mem_image, mem_coe, mem_range, Prod.mk.injEq]
    rcases lt_trichotomy n s.orders.length with c | rfl | c
    · rw [List.getElem?_append_left c]; exact ⟨.inl, fun z => z.elim id fun ⟨_, _, z, _⟩ => by omega⟩
    · by_cases d : o.program = .attempts <;> simp [d]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]
      exact ⟨fun ⟨_, z, _⟩ => (by cases z), fun z => z.elim id fun ⟨_, _, z, _⟩ => by omega⟩
  rw [u, Set.ncard_union_eq _ (listed_finite s) ((Finset.finite_toSet _).image _),
    Set.ncard_image_of_injective _ (fun _ _ z => (Prod.mk.inj z).2), Set.ncard_coe_finset, card_range]
  rw [Set.disjoint_left]
  rintro _ ⟨_, z, -⟩ ⟨_, -, rfl⟩
  simp at z

section Signer
variable (h : Taken X s₁ f T j o rid) (n₀ : Names N s f name) (e : s.join N C j o = some fr)
include n₀
theorem list_facts : (s.list o).desk.book = { s.desk.book with requests := (s.list o).desk.book.requests, tries := (s.list o).desk.book.tries } ∧
    ((o ∈ s.orders ∧ s.list o = s.toFront) ∨ o ∉ s.orders ∧ (s.list o).orders = s.orders ++ [o] ∧
      (s.list o).desk.book.requests = s.desk.book.requests ++ [s.request o]) ∧ (s.list o).desk.book.tries = (listed (s.list o)).ncard := by
  by_cases ho : o ∈ s.orders
  · have : s.list o = s.toFront := if_pos ho
    rw [this]; exact ⟨rfl, .inl ⟨ho, rfl⟩, n₀.tries.1⟩
  · rw [listed_list ho, ← n₀.tries.1]
    unfold Front.list
    rw [if_neg ho]; exact ⟨rfl, .inr ⟨ho, rfl, rfl⟩, rfl⟩
include e in
theorem moved_signer : Moved s.toFront fr name (update name (s.number o) (some rid)) o rid := by
  obtain ⟨k, r, -, hr, J, -, rfl⟩ := join_some e
  obtain ⟨b, c, -⟩ := list_facts (o := o) n₀
  refine ⟨?_, fun n z => update_of_ne z .., fun _ => update_self .., fun n r' => ?_, fun l n => ?_, ?_⟩
  · rcases c with ⟨-, c⟩ | c
    exacts [.inl (show (s.list o).orders = _ from congrArg Front.orders c), .inr ⟨c.1, c.2.1⟩]
  · show ((_ → (s.list o).desk.book.requests[n]? = _) ∧ ((s.list o).desk.book.requests[n]? = _ → _))
    rcases c with ⟨-, c⟩ | ⟨ho, -, c⟩ <;> rw [c]
    · exact ⟨id, .inl⟩
    · refine ⟨fun z => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 z).1, z], fun z => ?_⟩
      rw [number_new ho, ← n₀.orders.2]
      rcases lt_trichotomy n s.desk.book.requests.length with d | rfl | d
      · exact .inl (by rwa [List.getElem?_append_left d] at z)
      · exact .inr ⟨rfl, ho⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at z; cases z
  · show update (s.list o).desk.book.status j (update ((s.list o).desk.book.status j) _ _) l n = _ ↔ _
    have i := J.2.1
    rw [b] at i ⊢
    by_cases z : l = j
    · subst z
      by_cases w : n = s.number o
      · subst w; simp [show s.desk.book.status l _ = _ from i]
      · simp [update_of_ne w]
    · simp [update_of_ne z]
  · unfold Front.list; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
include h e in
theorem names_signer (hj : j ∈ p.signers o.crew) :
    Names N { s with toFront := fr } (after X f j o rid hid) (update name (s.number o) (some rid)) := by
  have m := moved_signer (rid := rid) n₀ e
  obtain ⟨k, r, hk, hr, J, tr, rfl⟩ := join_some e
  obtain ⟨b, c, ct⟩ := list_facts (o := o) n₀
  have free (y) (z : r.Carries y) : s.desk.book.held j y = some .free := by have := (J.2.2.2 y z).1; rwa [b] at this
  have mem : o ∈ (s.list o).orders := by
    rcases c with ⟨ho, c⟩ | c
    exacts [by rw [c]; exact ho, by simp [c.2.1]]
  refine names_of h n₀ m (by show (s.list o).desk.book.keyed = _; rw [b]) ?_ ?_ (fun r' ho _ z => ?_)
    (fun z => (z mem).elim) (fun l n => ?_) (fun _ => mem) (fun l k => ?_) (fun l y z => ?_) (fun _ r' y z w => ?_)
    (by show (s.list o).desk.book.phase = _; rw [b]) ⟨ct, tr⟩
  · show (s.list o).desk.book.spoiled = ∅ ∧ ∀ a, (s.list o).desk.book.agreed a = none
    rw [b]; exact n₀.plain
  · show (s.list o).orders.Nodup ∧ (s.list o).desk.book.requests.length = (s.list o).orders.length
    rcases c with ⟨-, c⟩ | ⟨ho, c, d⟩
    · rw [c]; exact n₀.orders
    · rw [c, d]; exact ⟨List.Nodup.append n₀.orders.1 (List.nodup_singleton _) (by simpa using ho), by simp [n₀.orders.2]⟩
  · obtain rfl : r = r' := Option.some.inj (hr.symm.trans z)
    obtain ⟨-, -, d⟩ := c.resolve_left fun c => ho c.1
    obtain rfl : r = s.request o := by
      rw [d, number_new ho, ← n₀.orders.2] at hr; simpa using hr.symm
    have known (g : F.Dg) (y : Item p) (u : (s.request o).Carries y) (w : y.batch = (s.batch g).getD (s.number o)) : ∃ n', s.batch g = some n' := by
      rcases z : s.batch g with _ | n'
      · have := (n₀.held j y (by simp [free y u])).1
        rw [w, z] at this
        exact (not_passed h n₀ j this).elim
      · exact ⟨n', rfl⟩
    refine ⟨rfl, rfl, rfl, fun a ha => ⟨?_, fun b' => ⟨fun z => by simp [Front.request, z], fun y z => ?_⟩⟩⟩
    · have e₁ : (s.request o).nonce a = ((s.batch (o.nonce a).1).getD (s.number o), ((o.nonce a).2 : ℕ)) := by simp [Front.request]
      obtain ⟨n', z⟩ := known (o.nonce a).1 _ ⟨ha.1, a, ha.2, .inl rfl⟩ (by rw [e₁]; rfl)
      exact ⟨n', z, by rw [e₁, z]; rfl⟩
    · have e₁ : (s.request o).carried a b' = some ((s.batch y.1).getD (s.number o), (y.2.2 : ℕ)) := by simp [Front.request, z]
      obtain ⟨n', z⟩ := known y.1 _ ⟨ha.1, a, ha.2, .inr ⟨b', _, e₁, rfl⟩⟩ rfl
      exact ⟨n', z, by rw [e₁, z]; rfl⟩
  · show update (s.list o).desk.book.status j (update ((s.list o).desk.book.status j) _ _) l n = _
    rw [b]
    by_cases z : l = j
    · subst z
      by_cases w : n = s.number o
      · subst w; simp [hj]
      · simp [update_of_ne w, w]
    · simp [update_of_ne z, z]
  · show update s.runs j (update (s.runs j) (s.salts j) _) l k = _
    rw [n₀.salts]
    by_cases z : l = j
    · subst z
      by_cases w : k = f.count l
      · subst w; simp [hj]
      · simp [update_of_ne w, w]
    · simp [update_of_ne z, z]
  · change update (s.list o).desk.book.held j _ l y ≠ none at z
    rw [b] at z
    by_cases w : l = j
    · subst w
      by_cases u : r.Carries y
      · simp [free y u]
      · simpa [u] using z
    · rwa [update_of_ne w] at z
  · obtain rfl : r = r' := Option.some.inj (hr.symm.trans z)
    refine ⟨by simp [free y w], fun r'' u => ?_⟩
    obtain ⟨-, r₀, v, t, -⟩ := J.2.2.2 y w
    obtain rfl := Option.some.inj (((m.requests _ _).1 u).symm.trans v)
    exact t
end Signer

end MoulinCores.Run.Over.Start
