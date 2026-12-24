import MoulinTables.Proof.Two.Wire.Locks.Views

/-! # What the rules of the board keep: chains of views, one answer for an attempt, and the keys that are open -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

/-- All honest signers have sent on the view. -/
def Complete (B : Board R) (v : View p) (J : Job R) : Prop := B.jobs (.step v) = some J ∧ v.list.signers \ C ⊆ B.who (.step v)
/-- The position `i` of the view was answered. -/
def Answered (B : Board R) (v : View p) (J : Job R) (i : ℕ) : Prop := Complete C B v J ∧ Released v i ∧ J.Live v i
/-- The keys that a complete view shows. -/
def shown (J : Job R) (v : View p) : Set (Key p) :=
  {c | (∃ l ∈ v.list.signers, c = .gate v.list.coin l ∧ v.steps.length = 1 ∧ v.toss = J.coin) ∨
    ∃ i, Released v i ∧ J.Live v i ∧ c.Shown (R := R) (attemptAt v i) (residues (J.number v i)) (J.answer v i).isSome}
/-- What the rules ask of a view and its job. -/
structure Formed (v : View p) (J : Job R) : Prop where
  sub : v.list.signers ⊆ p.preparers
  card : #v.list.signers = p.T
  short : v.list.positions.length ≤ 16
  nodup : (v.list.positions.map (·.attempt)).Nodup
  toss : J.values.toss v.list.coin = R.enc J.coin
  steps : v.steps ≠ []
  fits : v.steps.sum ≤ v.list.positions.length
  grows : sent v < v.steps.sum
  chals : J.setting.chals.length = v.steps.sum
  bits : J.Bits
/-- The invariant of a board and a side. It reads neither the log, nor the sums, terms, points and values that were set. -/
structure Inv (B : Board R) (S : Side R) : Prop where
  opened : ∀ c, c ∈ S.opened ↔ ∃ v J, Complete C B v J ∧ c ∈ shown J v
  named : ∀ a, S.named a = (B.fixed a).map (·.1)
  job : ∀ l J, B.jobs l = some J → (∃ j, j ∈ B.who l) ∧ J.Bits ∧ ∀ a, l.Reads a → B.fixed a = some (J.fixes a)
  had : ∀ j l, j ∈ B.who l → j ∉ C ∧ ∃ J, B.jobs l = some J
  listed : ∀ j l, j ∈ B.who (.list l) → j ∈ l.signers ∧ l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ l.positions.length ≤ 16 ∧
    (l.positions.map (·.attempt)).Nodup ∧ (∃ J, B.jobs (.list l) = some J ∧ B.bases l = some J ∧ J.setting.chals = [] ∧
      J.values.toss l.coin = R.enc J.coin ∧ B.coins l.coin = some (J.setting.named (.coin l.coin), J.coin)) ∧
    ∃ w, B.last j l.coin = some w ∧ w.list = l
  stepped : ∀ j v, j ∈ B.who (.step v) → j ∈ v.list.signers \ C ∧ j ∈ B.who (labelOf (before v)) ∧ j ∈ B.who (.list v.list) ∧
    (∃ J, B.jobs (.step v) = some J ∧ Formed v J ∧ B.bases v.list = some J.base ∧
      ∀ J' ∈ B.jobs (labelOf (before v)), J'.setting.chals = J.setting.chals.take (sent v)) ∧
    ∃ w, B.last j v.list.coin = some w ∧ w.list = v.list ∧ w.toss = v.toss ∧ v.steps <+: w.steps
  lasts : ∀ j n w, B.last j n = some w → w.list.coin = n ∧ j ∈ B.who (labelOf w) ∧ (w.steps = [] → w = { list := w.list })
  gates : ∀ l, l ∈ B.opened ↔ ∃ v J, Complete C B v J ∧ v.list = l ∧ v.toss = J.coin
  claims : ∀ v J i, B.jobs (.step v) = some J → v.list ∈ B.opened → i < v.steps.sum → J.Live v i → B.claimed (attemptAt v i) = some v.list
  answers : ∀ v (i : Fin 16) y, B.answers v i = some y ↔ ∃ J, Answered C B v J i ∧ y = (J.number v i, J.answer v i)
  passed : ∀ a, a ∈ B.passed ↔ ∃ v J i, Answered C B v J i ∧ J.Passes v i ∧ attemptAt v i = a
/-- The message of `j` is the last honest one under its label. -/
def Last (B : Board R) (j : p.Party) (v : View p) : Prop := (v.list.signers \ C).erase j ⊆ B.who (.step v)
/-- What a message leaves in the notes. -/
structure Leaving (B : Board R) (j : p.Party) (l : Label p) (J : Job R) (M : Notes R) : Prop where
  who : M.who = update B.who l (insert j (B.who l))
  answers : M.answers = (opening C J B.toNotes j l).answers
  passed : ∀ a, a ∈ M.passed ↔ a ∈ B.passed ∨ ∃ v i, l = .step v ∧ J.Opens C B.toNotes j v i ∧ J.Passes v i ∧ attemptAt v i = a
/-- The sender has sent on the view, or may send on it now. -/
def At (B : Board R) (j : p.Party) (v : View p) (J : Job R) : Prop :=
  (j ∈ B.who (.step v) ∧ B.jobs (.step v) = some J) ∨ B.Allows C (.send j (.step v) J)
/-- The jobs of two views agree on what the earlier one reads. -/
def Along (w : View p) (J' J : Job R) : Prop := J'.base = J.base ∧ J'.setting.chals = J.setting.chals.take w.steps.sum
variable (R) in
/-- The keys in the chain of `g` at position `i`. -/
def chainKeys (v : View p) (i : ℕ) (g : p.Party) : Set (Key p) :=
  {c | c = .gate v.list.coin g ∨ ∃ n < i, c = tieKey R C' (attemptAt v n) g false}
variable {C C'} {B : Board R} {S : Side R} {v v' : View p} {J J' : Job R} {j g : p.Party} {i i' : ℕ} {ε : ℝ} {a : Name}

theorem Inv.start : Inv C ({} : Board R) {} := by
  refine ⟨fun _ => ⟨nofun, fun ⟨_, _, c, _⟩ => nomatch c.1⟩, fun _ => rfl, nofun, nofun, nofun, nofun, nofun,
    fun _ => ⟨nofun, fun ⟨_, _, c, _⟩ => nomatch c.1⟩, nofun, fun _ _ _ => ⟨nofun, fun ⟨_, c, _⟩ => nomatch c.1.1⟩,
    fun _ => ⟨nofun, fun ⟨_, _, _, c, _⟩ => nomatch c.1.1⟩⟩
/-- The invariant does not read the log. -/
theorem Inv.side (h : Inv C B S) {S' : Side R} (n : S'.named = S.named) (o : S'.opened = S.opened) : Inv C B S' :=
  { h with opened := o ▸ h.opened, named := n ▸ h.named }
/-- It reads these parts of the board alone. -/
theorem Inv.congr (h : Inv C B S) {B' : Board R} (w : B'.who = B.who) (e : B'.jobs = B.jobs) (b : B'.bases = B.bases) (l : B'.last = B.last)
    (f : B'.fixed = B.fixed) (c : B'.coins = B.coins) (o : B'.opened = B.opened) (m : B'.claimed = B.claimed) (r : B'.answers = B.answers)
    (s : B'.passed = B.passed) : Inv C B' S := by
  exact ⟨by simpa only [Complete, w, e] using h.opened, by simpa only [f] using h.named, by simpa only [w, e, f] using h.job,
    by simpa only [w, e] using h.had, by simpa only [w, e, b, l, c] using h.listed, by simpa only [w, e, b, l] using h.stepped,
    by simpa only [w, l] using h.lasts, by simpa only [Complete, w, e, o] using h.gates, by simpa only [e, o, m] using h.claims,
    by simpa only [Answered, Complete, w, e, r] using h.answers, by simpa only [Answered, Complete, w, e, s] using h.passed⟩
theorem Inv.breaks (h : Inv C B S) : Inv C { B with broken := True } S := h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem Formed.lt (f : Formed v J) (r : Released v i) : i < v.list.positions.length ∧ i < 16 :=
  ⟨r.2.trans_le f.fits, (r.2.trans_le f.fits).trans_le f.short⟩
theorem Inv.formed (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) : Formed v J ∧ j ∈ v.list.signers \ C ∧
    j ∈ B.who (labelOf (before v)) ∧ j ∈ B.who (.list v.list) := by
  obtain ⟨hj, -, -, bits, -, ne, la, -, ba, fits, gr, ch, -⟩ := a
  have w := (h.lasts _ _ _ la).2.1
  have l : j ∈ B.who (.list v.list) := by
    by_cases z : (before v).steps = []
    · rwa [labelOf, if_pos z, before_list] at w
    · rw [labelOf_step z] at w; simpa using (h.stepped _ _ w).2.2.1
  obtain ⟨a, s, b, c, d, ⟨J', -, e, -, f, -⟩, -⟩ := h.listed _ _ l
  obtain rfl : J' = J.base := Option.some.inj (e.symm.trans ba)
  exact ⟨⟨s, b, c, d, f, ne, fits, gr, ch, bits⟩, mem_sdiff.2 ⟨a, hj⟩, w, l⟩
theorem foldl_name (m : Name → Named R) (L : List Position) (S : Side R) (h : ∀ x ∈ L, S.named x.attempt = none ∨ S.named x.attempt = some (m x.attempt)) :
    let S' := L.foldl (fun S x => S.name x.attempt (m x.attempt)) S
    S'.opened = S.opened ∧ S'.log = S.log ∧ ∀ a, S'.named a = if ∃ x ∈ L, x.attempt = a then some (m a) else S.named a := by
  induction L generalizing S with
  | nil => simp
  | cons x L ih =>
    have e (a) : (S.name x.attempt (m x.attempt)).named a = if x.attempt = a then some (m a) else S.named a := by
      by_cases z : x.attempt = a
      · subst z; rcases h x List.mem_cons_self with y | y <;> simp [Side.name, y]
      · simp [Side.name, z, update_of_ne (Ne.symm z)]
    obtain ⟨a, b, c⟩ := ih (S.name x.attempt (m x.attempt)) fun y hy => by
      rw [e]; split_ifs; exacts [.inr rfl, h y (List.mem_cons_of_mem _ hy)]
    refine ⟨a, b, fun n => (c n).trans ?_⟩
    rw [e]; by_cases z : x.attempt = n <;> simp [z]
theorem naming_facts (h : Inv C B S) {l : Label p} (a : B.Allows C (.send j l J)) : (S.naming J l).opened = S.opened ∧ (S.naming J l).log = S.log ∧
    ∀ n, (S.naming J l).named n = if l.Reads n then some (J.setting.named (.attempt n)) else S.named n := by
  have k (n) (r : l.Reads n) : S.named n = none ∨ S.named n = some (J.setting.named (.attempt n)) := by
    rw [h.named]; exact (a.2.2.2.2.1 n r).imp (fun z => by rw [z]; rfl) fun z => by rw [z]; rfl
  cases l with
  | commit n =>
    obtain ⟨x, y, z⟩ := foldl_name (fun a => J.setting.named (.attempt a)) [⟨n, 0, 0⟩] S fun x hx => by
      obtain rfl := List.mem_singleton.1 hx; exact k n rfl
    exact ⟨x, y, fun m => (z m).trans (by simp [Label.Reads, eq_comm])⟩
  | list l =>
    obtain ⟨x, y, z⟩ := foldl_name (fun a => J.setting.named (.attempt a)) l.positions S fun x hx => k _ ⟨x, hx, rfl⟩
    exact ⟨x, y, fun m => (z m).trans (if_congr Iff.rfl rfl rfl)⟩
  | step v =>
    obtain ⟨x, y, z⟩ := foldl_name (fun a => J.setting.named (.attempt a)) v.list.positions S fun x hx => k _ ⟨x, hx, rfl⟩
    exact ⟨x, y, fun m => (z m).trans (if_congr Iff.rfl rfl rfl)⟩
theorem naming_named (h : Inv C B S) {l : Label p} (a : B.Allows C (.send j l J)) (n : Name) :
    (S.naming J l).named n = if l.Reads n then some (J.setting.named (.attempt n)) else S.named n := (naming_facts h a).2.2 n
theorem last_iff : v.list.signers \ C ⊆ insert j (B.who (.step v)) ↔ Last C B j v := subset_insert_iff
theorem opening_answers (M : Notes R) (l : Label p) (w : View p) (k : Fin 16) : (opening C J M j l).answers w k =
    if l = .step w then (if J.Opens C M j w k then some (J.number w k, J.answer w k) else none) else M.answers w k := by
  cases l with
  | step v =>
    by_cases e : v = w
    · subst e; rw [if_pos rfl]; exact congrFun (update_self v _ M.answers) k
    · rw [if_neg fun z => e (Label.step.inj z)]; exact congrFun (update_of_ne (Ne.symm e) _ M.answers) k
  | _ => rw [if_neg nofun]; rfl
/-- The open keys after a message. -/
theorem Inv.closing (h : Inv C B S) {l : Label p} (a : B.Allows C (.send j l J)) {M : Notes R} (hM : Leaving C B j l J M) :
    ((S.naming J l).closing C J M l).opened = S.opened ∪ {c | ∃ v, l = .step v ∧ Last C B j v ∧ c ∈ shown J v} ∧
    ((S.naming J l).closing C J M l).named = (S.naming J l).named ∧ ((S.naming J l).closing C J M l).log = S.log ∧
    (S.naming J l).opened = S.opened ∧ (S.naming J l).log = S.log ∧
    ∀ a, (S.naming J l).named a = if l.Reads a then some (J.setting.named (.attempt a)) else S.named a := by
  obtain ⟨n₁, n₂, n₃⟩ := naming_facts h a
  suffices ((S.naming J l).closing C J M l).opened = S.opened ∪ {c | ∃ v, l = .step v ∧ Last C B j v ∧ c ∈ shown J v} ∧
      ((S.naming J l).closing C J M l).named = (S.naming J l).named ∧ ((S.naming J l).closing C J M l).log = S.log from
    ⟨this.1, this.2.1, this.2.2, n₁, n₂, n₃⟩
  cases l with
  | commit m | list m => exact ⟨n₁.trans (by simp), rfl, n₂⟩
  | step v =>
    have f := (h.formed a).1
    simp only [Side.closing, hM.who, update_self, last_iff]
    split_ifs with z
    swap
    · refine ⟨n₁.trans (Set.union_eq_self_of_subset_right ?_).symm, rfl, n₂⟩
      rintro c ⟨_, e, y, -⟩; cases e; exact absurd y z
    refine ⟨?_, rfl, n₂⟩
    simp only [Side.open, n₁]
    refine congrArg _ (Set.ext fun c => ⟨fun ⟨s, _⟩ => ⟨v, rfl, z, s.imp_right fun ⟨i, y, e, s⟩ => ?_⟩, fun ⟨_, e, _, s⟩ => ?_⟩)
    · rw [Option.mem_def, hM.answers, opening_answers, if_pos rfl] at e
      split_ifs at e with o; cases e; exact ⟨i, o.1, o.2.2, s⟩
    · cases e
      rcases s with ⟨l, x, rfl, y⟩ | ⟨i, r, lv, s⟩
      · exact ⟨.inl ⟨l, x, rfl, y⟩, trivial⟩
      · refine ⟨.inr ⟨⟨i, (f.lt r).2⟩, _, by rw [Option.mem_def, hM.answers, opening_answers, if_pos rfl, if_pos ⟨r, z, lv⟩], s⟩, ?_⟩
        have : (S.naming J (.step v)).named (attemptAt v i) ≠ none := by
          rw [n₃, if_pos (show (Label.step v).Reads _ from attempt_mem (f.lt r).1)]; nofun
        cases c <;> first | trivial | exact (s.1 ▸ this :)
/-- A view on which an honest signer may still send is not complete. -/
theorem not_complete (a : B.Allows C (.send j (.step v) J)) (hj : j ∈ v.list.signers \ C) : ¬ Complete C B v J' := fun c => a.2.1 (c.2 hj)
/-- A message keeps the invariant. -/
theorem Inv.send (h : Inv C B S) {l : Label p} (a : B.Allows C (.send j l J)) {M : Notes R} (hM : Leaving C B j l J M) :
    Inv C (B.note C M j l J) ((S.naming J l).closing C J M l) := by
  obtain ⟨cl₁, cl₂, -, -, -, cl₃⟩ := h.closing a hM
  set B' := B.note C M j l J with hB
  have who (k l') : k ∈ B'.who l' ↔ k ∈ B.who l' ∨ (l' = l ∧ k = j) := by
    have : B'.who = M.who := by cases l <;> rfl
    rw [this, hM.who]; by_cases e : l' = l
    · subst e; simp [or_comm]
    · simp [e]
  have jobs : B'.jobs = update B.jobs l (some J) := by cases l <;> rfl
  have fx (n) : B'.fixed n = if l.Reads n then some (J.fixes n) else B.fixed n := by cases l <;> rfl
  have up {l' J'} (e : B.jobs l' = some J') : B'.jobs l' = some J' := by
    rw [jobs]; by_cases z : l' = l
    · subst z; rcases a.2.2.1 with y | y <;> simp_all
    · rwa [update_of_ne z]
  have dn {l' J' k} (w : k ∈ B.who l') (e : B'.jobs l' = some J') : B.jobs l' = some J' := by
    obtain ⟨J'', t⟩ := (h.had _ _ w).2; rw [up t] at e; exact e ▸ t
  have cases {l' J'} (e : B'.jobs l' = some J') : B.jobs l' = some J' ∨ l' = l ∧ J' = J := by
    by_cases z : l' = l
    · subst z; exact .inr ⟨rfl, by simpa [jobs] using e.symm⟩
    · exact .inl (by simpa [jobs, z] using e)
  have comp (v J') : Complete C B' v J' ↔ Complete C B v J' ∨ l = .step v ∧ J' = J ∧ Last C B j v := by
    refine ⟨fun c => ?_, fun x => x.elim (fun c => ⟨up c.1, fun k hk => (who _ _).2 (.inl (c.2 hk))⟩) fun ⟨e, e', c⟩ =>
      ⟨by rw [jobs, e, e', update_self], fun k hk => (who _ _).2 (by simpa [e, or_comm] using last_iff.2 c hk)⟩⟩
    by_cases e : Label.step v = l
    · subst e
      exact .inr ⟨rfl, by simpa [jobs] using c.1.symm, last_iff.1 fun k hk => by simpa [or_comm] using (who _ _).1 (c.2 hk)⟩
    · exact .inl ⟨by simpa [jobs, e] using c.1, fun k hk => by simpa [e] using (who _ _).1 (c.2 hk)⟩
  have nc {v J'} (e : l = .step v) : ¬ Complete C B v J' := by subst e; exact not_complete a (h.formed a).2.1
  have opened (c) : c ∈ ((S.naming J l).closing C J M l).opened ↔ ∃ v J', Complete C B' v J' ∧ c ∈ shown J' v := by
    simp only [cl₁, Set.mem_union, h.opened, comp, Set.mem_setOf_eq]
    exact ⟨fun x => x.elim (fun ⟨v, I, c, s⟩ => ⟨v, I, .inl c, s⟩) fun ⟨v, e, c, s⟩ => ⟨v, J, .inr ⟨e, rfl, c⟩, s⟩,
      fun ⟨v, I, c, s⟩ => c.elim (fun c => .inl ⟨v, I, c, s⟩) fun ⟨e, e', c⟩ => .inr ⟨v, e, c, e' ▸ s⟩⟩
  have named (n) : ((S.naming J l).closing C J M l).named n = (B'.fixed n).map (·.1) := by
    rw [cl₂, cl₃, fx]; split_ifs; exacts [rfl, h.named n]
  have job (l' J') (e : B'.jobs l' = some J') : (∃ k, k ∈ B'.who l') ∧ J'.Bits ∧ ∀ n, l'.Reads n → B'.fixed n = some (J'.fixes n) := by
    rcases cases e with e | ⟨rfl, rfl⟩
    · obtain ⟨⟨k, hk⟩, b, x⟩ := h.job l' J' e
      refine ⟨⟨k, (who _ _).2 (.inl hk)⟩, b, fun n r => ?_⟩
      rw [fx]; split_ifs with y
      · exact (a.2.2.2.2.1 n y).elim (fun z => by rw [x n r] at z; cases z) fun z => z.symm.trans (x n r)
      · exact x n r
    · exact ⟨⟨j, (who _ _).2 (.inr ⟨rfl, rfl⟩)⟩, a.2.2.2.1, fun n r => by rw [fx, if_pos r]⟩
  have had (k l') (w : k ∈ B'.who l') : k ∉ C ∧ ∃ I, B'.jobs l' = some I := ((who _ _).1 w).elim
    (fun w => let ⟨x, I, y⟩ := h.had _ _ w; ⟨x, I, up y⟩) fun ⟨e, e'⟩ => ⟨e' ▸ a.1, J, by rw [jobs, e, update_self]⟩
  have answers (v) (i : Fin 16) (y) : B'.answers v i = some y ↔ ∃ I, Answered C B' v I i ∧ y = (I.number v i, I.answer v i) := by
    have : B'.answers = M.answers := by cases l <;> rfl
    simp only [this, hM.answers, opening_answers, Answered, comp]
    by_cases e : l = .step v
    · simp only [e, true_and, nc e, false_or, if_true]
      split_ifs with o
      · exact ⟨fun z => ⟨J, ⟨⟨rfl, o.2.1⟩, o.1, o.2.2⟩, (Option.some.inj z).symm⟩, fun ⟨I, ⟨⟨z, _⟩, _⟩, x⟩ => by rw [x, z]⟩
      · exact ⟨nofun, fun ⟨I, ⟨⟨z, c⟩, r, x⟩, _⟩ => absurd ⟨r, c, z ▸ x⟩ o⟩
    · simp only [e, false_and, or_false, if_false]; exact h.answers v i y
  have passed (n) : n ∈ B'.passed ↔ ∃ v I i, Answered C B' v I i ∧ I.Passes v i ∧ attemptAt v i = n := by
    have : B'.passed = M.passed := by cases l <;> rfl
    simp only [this, hM.passed, h.passed, Answered, comp]
    exact ⟨fun x => x.elim (fun ⟨v, I, i, ⟨c, r⟩, s⟩ => ⟨v, I, i, ⟨.inl c, r⟩, s⟩) fun ⟨v, i, e, o, s⟩ => ⟨v, J, i, ⟨.inr ⟨e, rfl, o.2.1⟩, o.1, o.2.2⟩, s⟩,
      fun ⟨v, I, i, ⟨c, r⟩, s⟩ => c.elim (fun c => .inl ⟨v, I, i, ⟨c, r⟩, s⟩) fun ⟨e, e', c⟩ => .inr ⟨v, i, e, ⟨r.1, c, e' ▸ r.2⟩, e' ▸ s⟩⟩
  cases l with
  | commit n =>
    have w₁ (k l') : k ∈ B'.who (.list l') ↔ k ∈ B.who (.list l') := by simp [who]
    have w₂ (k v) : k ∈ B'.who (.step v) ↔ k ∈ B.who (.step v) := by simp [who]
    refine ⟨opened, named, job, had, fun k l' x => ?_, fun k v x => ?_, fun k n w e => ?_, fun l => (h.gates l).trans (by simp [comp]),
      fun v I i e => h.claims v I i ((cases e).resolve_right nofun), answers, passed⟩
    · obtain ⟨x₁, x₀, x₂, x₃, x₄, ⟨J', y, z⟩, x₅⟩ := h.listed k l' ((w₁ ..).1 x); exact ⟨x₁, x₀, x₂, x₃, x₄, ⟨J', up y, z⟩, x₅⟩
    · obtain ⟨x₁, x₂, x₃, ⟨J', y, z₁, z₂, z₃⟩, x₅⟩ := h.stepped k v ((w₂ ..).1 x)
      exact ⟨x₁, (who ..).2 (.inl x₂), (who ..).2 (.inl x₃), ⟨J', up y, z₁, z₂, fun J'' e => z₃ J'' (dn x₂ e)⟩, x₅⟩
    · obtain ⟨x₁, x₂, x₃⟩ := h.lasts k n w e; exact ⟨x₁, (who ..).2 (.inl x₂), x₃⟩
  | list l =>
    obtain ⟨hj, -, -, -, -, a₁, a₀, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := a
    have w₂ (k v) : k ∈ B'.who (.step v) ↔ k ∈ B.who (.step v) := by simp [who]
    have ba {l' J'} (e : B.bases l' = some J') : B'.bases l' = some J' := by
      show update B.bases l (some J) l' = _
      by_cases z : l' = l
      · subst z; rcases a₈ with y | y <;> simp_all
      · rwa [update_of_ne z]
    have co {n x} (e : B.coins n = some x) : B'.coins n = some x := by
      show update B.coins l.coin _ n = _
      by_cases z : n = l.coin
      · subst z; rw [update_self]; exact a₉.elim (fun y => by rw [e] at y; cases y) fun y => y.symm.trans e
      · rwa [update_of_ne z]
    have la (k n) : B'.last k n = if k = j ∧ n = l.coin then some { list := l } else B.last k n := by
      show update B.last j (update (B.last j) l.coin (some { list := l })) k n = _
      by_cases z : k = j <;> simp [z, update_apply]
    have lu {k n w} (e : B.last k n = some w) : B'.last k n = some w := by
      rw [la, if_neg]; exact e; rintro ⟨rfl, rfl⟩; rw [a₅] at e; cases e
    refine ⟨opened, named, job, had, fun k l' x => ?_, fun k v x => ?_, fun k n w e => ?_, fun l => (h.gates l).trans (by simp [comp]),
      fun v I i e => h.claims v I i ((cases e).resolve_right nofun), answers, passed⟩
    · rcases (who ..).1 x with x | ⟨e, rfl⟩
      · obtain ⟨x₁, x₀, x₂, x₃, x₄, ⟨J', y, z, z₁, z₂, z₃⟩, w, x₅, x₆⟩ := h.listed k l' x
        exact ⟨x₁, x₀, x₂, x₃, x₄, ⟨J', up y, ba z, z₁, z₂, co z₃⟩, w, lu x₅, x₆⟩
      · cases e
        exact ⟨a₁, a₀, a₂, a₃, a₄, ⟨J, by simp [jobs], update_self l _ B.bases, a₆, a₇, update_self l.coin _ B.coins⟩, _, by rw [la, if_pos ⟨rfl, rfl⟩], rfl⟩
    · obtain ⟨x₁, x₂, x₃, ⟨J', y, z₁, z₂, z₃⟩, w, x₅, x₆⟩ := h.stepped k v ((w₂ ..).1 x)
      exact ⟨x₁, (who ..).2 (.inl x₂), (who ..).2 (.inl x₃), ⟨J', up y, z₁, ba z₂, fun J'' e => z₃ J'' (dn x₂ e)⟩, w, lu x₅, x₆⟩
    · rw [la] at e; split_ifs at e with z
      · obtain ⟨rfl, rfl⟩ := z; cases e; exact ⟨rfl, (who ..).2 (.inr ⟨by simp [labelOf], rfl⟩), fun _ => rfl⟩
      · obtain ⟨x₁, x₂, x₃⟩ := h.lasts k n w e; exact ⟨x₁, (who ..).2 (.inl x₂), x₃⟩
  | step v =>
    obtain ⟨f, hj, wb, wl⟩ := h.formed a
    obtain ⟨-, fresh, same, -, -, ne, a₁, -, a₂, -, -, -, a₃, a₄⟩ := a
    have w₁ (k l') : k ∈ B'.who (.list l') ↔ k ∈ B.who (.list l') := by simp [who]
    have la (k n) : B'.last k n = if k = j ∧ n = v.list.coin then some v else B.last k n := by
      show update B.last j (update (B.last j) v.list.coin (some v)) k n = _
      by_cases z : k = j <;> simp [z, update_apply]
    have op (l) : l ∈ B'.opened ↔ l ∈ B.opened ∨ l = v.list ∧ v.toss = J.coin ∧ Last C B j v := by
      show l ∈ ite _ _ _ ↔ _
      split_ifs with z
      · exact ⟨fun x => x.symm.imp_right fun x => ⟨x, z⟩, fun x => (x.imp_right And.left).symm⟩
      · exact ⟨.inl, fun x => x.elim id fun x => absurd x.2 z⟩
    refine ⟨opened, named, job, had, fun k l' x => ?_, fun k u x => ?_, fun k n w e => ?_, fun l => ?_, fun w I i e o r lv => ?_, answers, passed⟩
    · obtain ⟨x₁, x₀, x₂, x₃, x₄, ⟨J', y, z⟩, w, x₅, x₆⟩ := h.listed k l' ((w₁ ..).1 x)
      refine ⟨x₁, x₀, x₂, x₃, x₄, ⟨J', up y, z⟩, ?_⟩
      rw [la]; split_ifs with c
      · obtain ⟨rfl, c⟩ := c; rw [c, a₁] at x₅; cases x₅; exact ⟨v, rfl, by simpa using x₆⟩
      · exact ⟨w, x₅, x₆⟩
    · rcases (who ..).1 x with x | ⟨e, rfl⟩
      · obtain ⟨x₁, x₂, x₃, ⟨J', y, z₁, z₂, z₃⟩, w, x₅, x₆, x₇, x₈⟩ := h.stepped k u x
        refine ⟨x₁, (who ..).2 (.inl x₂), (who ..).2 (.inl x₃), ⟨J', up y, z₁, z₂, fun J'' e => z₃ J'' (dn x₂ e)⟩, ?_⟩
        rw [la]; split_ifs with c
        · obtain ⟨rfl, c⟩ := c; rw [c, a₁] at x₅; cases x₅
          have z : (before v).steps ≠ [] := fun z => z₁.steps (List.prefix_nil.1 (z ▸ x₈))
          exact ⟨v, rfl, by simpa using x₆, (before_toss z).symm.trans x₇, x₈.trans (Ext.before z).steps⟩
        · exact ⟨w, x₅, x₆, x₇, x₈⟩
      · cases e
        exact ⟨hj, (who ..).2 (.inl wb), (who ..).2 (.inl wl), ⟨J, by simp [jobs], f, a₂, fun J'' e => a₃ J'' (dn wb e)⟩,
          v, by rw [la, if_pos ⟨rfl, rfl⟩], rfl, rfl, List.prefix_rfl⟩
    · rw [la] at e; split_ifs at e with z
      · obtain ⟨rfl, rfl⟩ := z; cases e; exact ⟨rfl, (who ..).2 (.inr ⟨labelOf_step ne, rfl⟩), fun z => absurd z ne⟩
      · obtain ⟨x₁, x₂, x₃⟩ := h.lasts k n w e; exact ⟨x₁, (who ..).2 (.inl x₂), x₃⟩
    · simp only [op, h.gates, comp]
      exact ⟨fun x => x.elim (fun ⟨w, I, c, s⟩ => ⟨w, I, .inl c, s⟩) fun ⟨e, t, c⟩ => ⟨v, J, .inr ⟨rfl, rfl, c⟩, e.symm, t⟩,
        fun ⟨w, I, c, s⟩ => c.elim (fun c => .inl ⟨w, I, c, s⟩) fun ⟨e, e', c⟩ => by cases e; exact .inr ⟨s.1.symm, e' ▸ s.2, c⟩⟩
    · show (if B.Claims C J j v (attemptAt w i) then some v.list else B.claimed (attemptAt w i)) = some w.list
      by_cases s : w.list = v.list
      · rw [if_pos, s]
        refine ⟨((op _).1 o).imp (s ▸ ·) (·.2.2), w, I, ?_, i, r, lv, rfl⟩
        exact (cases e).elim (fun e => .inr ⟨e, s⟩) fun ⟨e, e'⟩ => .inl ⟨Label.step.inj e, e'⟩
      · have old := h.claims w I i ((cases e).resolve_right fun z => s (by cases z.1; rfl)) (((op _).1 o).resolve_right fun z => s z.1) r lv
        rw [if_neg, old]
        exact fun c => (a₄ _ c).elim (fun z => by rw [old] at z; cases z) fun z => s (Option.some.inj (old.symm.trans z))
theorem answer_isSome : (J.answer v i).isSome = true ↔ J.Passes v i := by unfold Job.answer; split_ifs with e <;> simp [e]
theorem leaves_bind {Q α β : Type} {A : Q → Type} {P : α → Prop} {P' : β → Prop} {x : Prog Q A α} {f : α → Prog Q A β} (h : Leaves P x)
    (h' : ∀ a, P a → Leaves P' (f a)) : Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_any {Q α : Type} {A : Q → Type} (x : Prog Q A α) : Leaves (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l k ih | ask z k ih => exact ih
theorem leaves_seq {Q α β : Type} {A : Q → Type} {P' : β → Prop} (x : Prog Q A α) {f : α → Prog Q A β} (h' : ∀ a, Leaves P' (f a)) :
    Leaves P' (x >>= f) := leaves_bind (leaves_any x) fun a _ => h' a
theorem leaves_mono {Q α : Type} {A : Q → Type} {P P' : α → Prop} {x : Prog Q A α} (h : Leaves P x) (m : ∀ a, P a → P' a) : Leaves P' x := by
  rw [← bind_pure x]; exact leaves_bind h m
theorem leaves_via {Q Q' α : Type} {A : Q → Type} {A' : Q' → Type} {P : α → Prop} {x : Prog Q A α} (h : Leaves P x)
    (g : (z : Q) → Prog Q' A' (A z)) : Leaves P (x.via g) := by
  induction x with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_seq (g z) fun r => ih r (h r)
theorem foldl_keeps {α β : Type} {P : α → Prop} {f : α → β → α} {l : List β} (h : ∀ a, ∀ b ∈ l, P a → P (f a b)) {a : α} (s : P a) : P (l.foldl f a) := by
  induction l generalizing a with
  | nil => exact s
  | cons b l ih => exact ih (fun a b hb => h a b (List.mem_cons_of_mem _ hb)) (h a b List.mem_cons_self s)
theorem leaves_map {Q α β : Type} {A : Q → Type} {P' : β → Prop} (x : Prog Q A α) {f : α → β} (h' : ∀ a, P' (f a)) : Leaves P' (f <$> x) :=
  leaves_seq x (f := fun a => pure (f a)) h'
theorem leaves_pure {Q α : Type} {A : Q → Type} {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q A α) := h
/-- The notes differ at most in the values that were set and in the attempts that passed, which are `P`. -/
structure Like (M : Notes R) (P : Set Name) (N : Notes R) : Prop where
  (who : N.who = M.who) (sent : N.sent = M.sent) (points : N.points = M.points) (sums : N.sums = M.sums) (toss : N.toss = M.toss)
  (answers : N.answers = M.answers) (passed : N.passed = P)
theorem Like.refl (M : Notes R) : Like M M.passed M := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Like.put {M N : Notes R} {P} (h : Like M P N) (z y) : Like M P (N.put z y) := { h with }
theorem Like.path {M N : Notes R} {P} (h : Like M P N) (m s a x b g y) : Like M P (N.path C C' m s a x b g y) :=
  (Like.put (foldl_keeps (P := Like M P) (fun _ _ _ e => e.put ..) h) ..).put ..
attribute [local irreducible] every lift Finset.toList List.finRange in
theorem unlock_leaves (g : Stage) (σ : Setting R) (v : View p) (i : Fin 16) (x z) {M N : Notes R} {P} (h : Like M P N) :
    Leaves (Like M (if z.isSome then insert (attemptAt v i) P else P)) (unlockO C C' g σ v i x z N) := by
  simp only [unlockO]
  refine leaves_seq _ fun s => leaves_bind (P := Like M P) ?_ fun N e => leaves_pure ?_
  · split_ifs
    · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_pure ?_
      exact foldl_keeps (P := Like M P) (fun _ _ _ e => e.put ..) (foldl_keeps (P := Like M P) (fun _ _ _ e => e.path ..) h)
    · exact h
  · have e' : Like M (insert (attemptAt v i) P) { N with passed := insert (attemptAt v i) N.passed } := { e with passed := by rw [← e.passed] }
    cases z with
    | none => exact e
    | some z =>
      simp only [Option.elim_some, Option.isSome_some, if_true]
      split_ifs
      exacts [foldl_keeps (P := Like _ _) (fun _ _ _ e => e.put ..) e', e']
attribute [local irreducible] unlockO in
theorem unlocks_like (g : Stage) (σ : Setting R) (v : View p) (N : Notes R) (L : List (Fin 16)) {M : Notes R} {P} (e : Like N P M) :
    Leaves (fun M' => Like N M'.passed M' ∧ ∀ n, n ∈ M'.passed ↔ n ∈ P ∨ ∃ i ∈ L, (∃ y ∈ N.answers v i, y.2.isSome) ∧ attemptAt v i = n)
      (L.foldlM (fun M i => (M.answers v i).elim (pure M) fun z => unlockO C C' g σ v i z.1 z.2 M) M) := by
  induction L generalizing M P with
  | nil => exact ⟨e.passed ▸ e, by simp [e.passed]⟩
  | cons i L ih =>
    rw [List.foldlM_cons, e.answers]
    rcases c : N.answers v i with _ | y
    · exact leaves_mono (ih e) fun M' x => ⟨x.1, fun n => (x.2 n).trans (by simp [c])⟩
    · refine leaves_bind (unlock_leaves g σ v i y.1 y.2 e) fun M₁ e₁ => leaves_mono (ih e₁) fun M' x => ⟨x.1, fun n => (x.2 n).trans ?_⟩
      simp only [List.mem_cons, exists_eq_or_imp, c, Option.mem_def, Option.some.injEq, exists_eq_left']
      by_cases b : y.2.isSome
      · rw [if_pos b, Set.mem_insert_iff, or_assoc, or_left_comm]; exact or_congr_right (or_congr_left ⟨fun e => ⟨b, e.symm⟩, fun e => e.2.symm⟩)
      · rw [if_neg b]; exact or_congr_right ⟨.inr, fun e => e.resolve_left fun e => b e.1⟩
/-- What the streams that are set late leave in the notes. -/
theorem unlocks_leave (g : Stage) (h : Inv C B S) {l : Label p} (a : B.Allows C (.send j l J)) (m z) :
    Leaves (fun M => Leaving C B j l J M ∧ let N := noted (opening C J B.toNotes j l) j l m z
      M.sent = N.sent ∧ M.points = N.points ∧ M.sums = N.sums ∧ M.toss = N.toss)
      (unlocks C C' g J.setting (noted (opening C J B.toNotes j l) j l m z) l) := by
  set N := noted (opening C J B.toNotes j l) j l m z with hN
  have w : N.who = update B.who l (insert j (B.who l)) := by cases l <;> rfl
  have ps : N.passed = B.passed := by cases l <;> rfl
  cases l with
  | commit n | list n => exact ⟨⟨w, rfl, fun n => by simp [ps]⟩, rfl, rfl, rfl, rfl⟩
  | step v =>
    have f := (h.formed a).1
    refine leaves_mono (unlocks_like g J.setting v N (List.finRange 16) (.refl N)) fun M x =>
      ⟨⟨x.1.who.trans w, x.1.answers, fun n => (x.2 n).trans (or_congr (by rw [ps]) ?_)⟩, x.1.sent, x.1.points, x.1.sums, x.1.toss⟩
    have an (i : Fin 16) : N.answers v i = if J.Opens C B.toNotes j v i then some (J.number v i, J.answer v i) else none :=
      (opening_answers B.toNotes (.step v) v i).trans (if_pos rfl)
    refine ⟨fun ⟨i, _, ⟨y, e, b⟩, s⟩ => ?_, fun ⟨_, i, e, o, b, s⟩ => ?_⟩
    · rw [Option.mem_def, an] at e; split_ifs at e with o; cases e
      exact ⟨v, i, rfl, o, answer_isSome.1 b, s⟩
    · cases e
      exact ⟨⟨i, (f.lt o.1).2⟩, List.mem_finRange _, ⟨_, by rw [Option.mem_def, an, if_pos o], answer_isSome.2 b⟩, s⟩
/-- Each call keeps the invariant, and open keys stay open. -/
theorem Inv.full (ω : Kept R) (g : Stage) (h : Inv C B S) (x : Post R) :
    Leaves (fun r => Inv C r.2.1 r.2.2 ∧ S.opened ⊆ r.2.2.opened) (full C C' ω g x (B, S)) := by
  by_cases c : B.Allows C x ∧ ¬ B.broken
  swap
  · rw [full_refuse c]; exact ⟨h.breaks, le_rfl⟩
  cases x with
  | hash z =>
    rw [full_hash c.2]
    cases B.set z
    · refine leaves_bind (P := fun r => r.2.named = S.named ∧ r.2.opened = S.opened) ?_ fun r e => ⟨h.side e.1 e.2, e.2.ge⟩
      unfold hashC
      by_cases m : (spotOf z).Mine R C' ∧ Shaped z
      · rw [if_pos m]; split <;> exact leaves_map _ fun _ => ⟨rfl, rfl⟩
      · rw [if_neg m]; exact leaves_map _ fun _ => ⟨rfl, rfl⟩
    · exact ⟨h, le_rfl⟩
  | «show» j a k =>
    rw [full_show c]
    refine leaves_pure ?_
    unfold testC; split_ifs
    exacts [⟨h, le_rfl⟩, ⟨h, le_rfl⟩, ⟨h.side rfl rfl, le_rfl⟩]
  | send j l J =>
    rw [full_send c, sendC]
    refine leaves_seq _ fun u => leaves_seq _ fun w => leaves_seq _ fun r => leaves_bind (leaves_via (unlocks_leave g h c.1 _ _) _) fun M e => ?_
    exact ⟨h.send c.1 e.1, (h.closing c.1 e.1).1 ▸ Set.subset_union_left⟩

theorem At.facts (h : Inv C B S) (a : At C B j v J) : Formed v J ∧ j ∈ v.list.signers \ C ∧ j ∈ B.who (labelOf (before v)) ∧
    B.bases v.list = some J.base ∧ ∀ J' ∈ B.jobs (labelOf (before v)), J'.setting.chals = J.setting.chals.take (sent v) := by
  rcases a with ⟨w, e⟩ | a
  · obtain ⟨x₁, x₂, -, ⟨J', y, z⟩, -⟩ := h.stepped j v w
    obtain rfl : J' = J := Option.some.inj (y.symm.trans e)
    exact ⟨z.1, x₁, x₂, z.2⟩
  · obtain ⟨f, x₁, x₂, -⟩ := h.formed a
    exact ⟨f, x₁, x₂, a.2.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
theorem Inv.at (h : Inv C B S) (w : j ∈ B.who (.step v)) : ∃ J, At C B j v J ∧ B.jobs (.step v) = some J :=
  let ⟨J, e, _⟩ := (h.stepped j v w).2.2.2.1; ⟨J, .inl ⟨w, e⟩, e⟩
/-- All who have sent on a view did so on the job of the next message. -/
theorem Inv.same_job (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) (w : g ∈ B.who (.step v)) : At C B g v J := by
  obtain ⟨J', -, y⟩ := h.at w
  rcases a.2.2.1 with z | z
  · rw [y] at z; cases z
  · exact .inl ⟨w, z⟩
/-- The party has sent on each earlier view, on a job that agrees. -/
theorem At.down (h : Inv C B S) (a : At C B j v J) {w : View p} (e : Ext w (before v)) :
    j ∈ B.who (.step w) ∧ ∃ J', B.jobs (.step w) = some J' ∧ Along w J' J := by
  induction v using views_ind generalizing J with
  | h v ih =>
    obtain ⟨f, -, x, ba, ch⟩ := a.facts h
    rw [labelOf_step e.ne'] at x ch
    obtain ⟨J₁, a₁, e₁⟩ := h.at x
    have b₁ : J₁.base = J.base := Option.some.inj (((a₁.facts h).2.2.2.1.symm.trans (by rw [before_list])).trans ba)
    rcases e.cases with rfl | e'
    · exact ⟨x, J₁, e₁, b₁, by rw [sum_before]; exact ch _ e₁⟩
    · obtain ⟨y, J', y₁, y₂, y₃⟩ := ih f.steps a₁ e'
      refine ⟨y, J', y₁, y₂.trans b₁, ?_⟩
      rw [y₃, ch _ e₁, List.take_take, min_eq_left (by simpa only [sum_before] using e.sum_le)]
theorem At.up (h : Inv C B S) (w : j ∈ B.who (.step v)) (e : B.jobs (.step v) = some J) {u : View p} (x : Ext u v) :
    j ∈ B.who (.step u) ∧ ∃ J', B.jobs (.step u) = some J' ∧ Along u J' J := x.cases.elim (fun z => by
  subst z; exact ⟨w, J, e, rfl, (List.take_of_length_le (At.facts h (.inl ⟨w, e⟩)).1.chals.le).symm⟩) (At.down h (.inl ⟨w, e⟩))
/-- Two views of a party on one coin lie on one chain. -/
theorem Inv.linear (h : Inv C B S) (a : At C B j v J) (a' : j ∈ B.who (.step v')) (e : v.list.coin = v'.list.coin) : Ext v v' ∨ Ext v' v := by
  obtain ⟨-, -, -, ⟨_, -, f', -⟩, w', l', x'⟩ := h.stepped j v' a'
  rcases a with ⟨a, -⟩ | a
  · obtain ⟨-, -, -, ⟨_, -, f, -⟩, w, l, x⟩ := h.stepped j v a
    obtain rfl : w = w' := Option.some.inj (l.symm.trans (e ▸ l'))
    exact (List.prefix_or_prefix_of_prefix x.2.2 x'.2.2).imp (fun z => ⟨x.1.symm.trans x'.1, x.2.1.symm.trans x'.2.1, z, f.steps⟩)
      fun z => ⟨x'.1.symm.trans x.1, x'.2.1.symm.trans x.2.1, z, f'.steps⟩
  · obtain rfl : before v = w' := Option.some.inj (a.2.2.2.2.2.2.1.symm.trans (e ▸ l'))
    exact .inr (Ext.trans ⟨x'.1.symm, x'.2.1.symm, x'.2.2, f'.steps⟩ (.before fun z => f'.steps (List.prefix_nil.1 (z ▸ x'.2.2))))
/-- Their jobs agree at the positions of both. -/
theorem Inv.agree (h : Inv C B S) (a : At C B j v J) (a' : j ∈ B.who (.step v')) (e' : B.jobs (.step v') = some J') (e : v.list.coin = v'.list.coin) :
    v'.list = v.list ∧ v'.toss = v.toss ∧ J'.base = J.base ∧ ∀ k < min v.steps.sum v'.steps.sum,
      J'.number v' k = J.number v k ∧ J'.answer v' k = J.answer v k ∧ (J'.Passes v' k ↔ J.Passes v k) ∧ (J'.Live v' k ↔ J.Live v k) := by
  have key {w u : View p} {I I' : Job R} (x : Ext w u) (y : Along w I' I) : ∀ k < w.steps.sum,
      I'.number w k = I.number u k ∧ I'.answer w k = I.answer u k ∧ (I'.Passes w k ↔ I.Passes u k) ∧ (I'.Live w k ↔ I.Live u k) := by
    have va : I'.values = I.values := congrArg (·.values) y.1
    have ch (k) (hk : k < w.steps.sum) : I'.setting.chals.getD k 0 = I.setting.chals.getD k 0 := by
      simp only [y.2, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
    have n (k) (hk : k < w.steps.sum) : I'.number w k = I.number u k := by simp only [Job.number, va, x.attemptAt, ch k hk]
    have ps (k) (hk : k < w.steps.sum) : I'.Passes w k ↔ I.Passes u k := by simp only [Job.Passes, va, x.attemptAt, n k hk]
    refine fun k hk => ⟨n k hk, by simp only [Job.answer, ps k hk, va, x.attemptAt, ch k hk], ps k hk, and_congr ?_ ?_⟩
    · rw [x.toss, show I'.coin = I.coin from congrArg (·.coin) y.1]
    · exact forall₂_congr fun m hm => (ps m (hm.trans hk)).not
  rcases h.linear a a' e with x | x
  · rcases a with a | a
    · obtain ⟨-, I, y, z⟩ := At.up h a' e' x
      obtain rfl : I = J := Option.some.inj (y.symm.trans a.2)
      exact ⟨x.list.symm, x.toss.symm, z.1.symm, fun k hk => let ⟨a, b, c, d⟩ := key x z k (lt_min_iff.1 hk).1; ⟨a.symm, b.symm, c.symm, d.symm⟩⟩
    · exact absurd (At.up h a' e' x).1 a.2.1
  · have : Along v' J' J := by
      rcases x.cases with rfl | x'
      · rcases a with a | a
        · obtain rfl : J' = J := Option.some.inj (e'.symm.trans a.2)
          exact ⟨rfl, (List.take_of_length_le (At.facts h (.inl ⟨a', e'⟩)).1.chals.le).symm⟩
        · exact absurd a' a.2.1
      · obtain ⟨-, I, y, z⟩ := At.down h a x'
        obtain rfl : I = J' := Option.some.inj (y.symm.trans e'); exact z
    exact ⟨x.list, x.toss, this.1, fun k hk => key x this k (lt_min_iff.1 hk).2⟩
/-- An answer to the attempt at a live position of an open list came in this list and at this position. -/
theorem Inv.mine (h : Inv C B S) (a : At C B j v J) (o : v.list ∈ B.opened ∨ B.Allows C (.send j (.step v) J) ∧ Last C B j v) (r : i < v.steps.sum)
    (l : J.Live v i) (y : Answered C B v' J' i') (e : attemptAt v' i' = attemptAt v i) : j ∈ B.who (.step v') ∧ v.list.coin = v'.list.coin ∧ i = i' := by
  have c := h.claims v' J' i' y.1.1 ((h.gates _).2 ⟨v', J', y.1, rfl, y.2.2.1⟩) y.2.1.2 y.2.2
  have al (a : B.Allows C (.send j (.step v) J)) (o : v.list ∈ B.opened ∨ Last C B j v) : v.list = v'.list :=
    (a.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ⟨o, v, J, .inl ⟨rfl, rfl⟩, i, r, l, rfl⟩).elim (fun z => by rw [← e, c] at z; cases z)
      fun z => Option.some.inj (z.symm.trans (e ▸ c))
  have s : v.list = v'.list := o.elim (fun o => a.elim (fun a => Option.some.inj ((h.claims v J i a.2 o r l).symm.trans (e ▸ c))) (al · (.inl o)))
    fun o => al o.1 (.inr o.2)
  have w := y.1.2 (s ▸ (a.facts h).2.1)
  have f := (a.facts h).1
  exact ⟨w, by rw [s], attempt_inj f.nodup (r.trans_le f.fits) (s ▸ ((At.facts h (.inl ⟨w, y.1.1⟩)).1.lt y.2.1).1)
    (by simpa only [attemptAt, s] using e.symm)⟩
/-- An attempt is answered once. -/
theorem Inv.once (h : Inv C B S) (x : Answered C B v J i) (y : Answered C B v' J' i') (e : attemptAt v i = attemptAt v' i') :
    v = v' ∧ J = J' ∧ i = i' := by
  obtain ⟨j, hj⟩ := (h.job _ _ x.1.1).1
  have o {v J i} (x : Answered C B v J i) : B.claimed (attemptAt v i) = some v.list :=
    h.claims v J i x.1.1 ((h.gates _).2 ⟨v, J, x.1, rfl, x.2.2.1⟩) x.2.1.2 x.2.2
  have l : v.list = v'.list := Option.some.inj ((o x).symm.trans (e ▸ o y))
  have a : At C B j v J := .inl ⟨hj, x.1.1⟩
  have w := y.1.2 (l ▸ (a.facts h).2.1)
  have f := (a.facts h).1
  obtain rfl : i = i' := attempt_inj f.nodup (f.lt x.2.1).1 (l ▸ ((At.facts h (.inl ⟨w, y.1.1⟩)).1.lt y.2.1).1) (by simpa only [attemptAt, l] using e)
  obtain rfl := ext_same (h.linear a w (by rw [l])) x.2.1 y.2.1
  exact ⟨rfl, Option.some.inj (x.1.1.symm.trans y.1.1), rfl⟩
/-- The attempt at a position that the last message opens was not answered before. -/
theorem Inv.fresh (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) (o : J.Opens C B.toNotes j v i) (y : Answered C B v' J' i') :
    attemptAt v' i' ≠ attemptAt v i := by
  intro e
  obtain ⟨w, c, rfl⟩ := h.mine (.inr a) (.inr ⟨a, o.2.1⟩) o.1.2 o.2.2 y e
  exact not_complete a (h.formed a).2.1 ((ext_same (h.linear (.inr a) w c) o.1 y.2.1) ▸ y.1)
/-- A key of an attempt is open only after an answer that shows it. -/
theorem Inv.of_key (h : Inv C B S) {c : Key p} (o : c ∈ S.opened) (n : ∀ m l, c ≠ .gate m l) :
    ∃ v J i, Answered C B v J i ∧ c.Shown (R := R) (attemptAt v i) (residues (J.number v i)) (J.answer v i).isSome := by
  obtain ⟨v, J, c₁, ⟨l, -, e, -⟩ | ⟨i, r, l, s⟩⟩ := (h.opened c).1 o
  exacts [absurd e (n _ _), ⟨v, J, i, ⟨c₁, r, l⟩, s⟩]
theorem tie_shown {x : Residues p} {b b' : Bool} {a' : Name} : (tieKey R C' a j b).Shown (R := R) a' x b' ↔ a = a' ∧ b = b' := by
  unfold tieKey; split_ifs <;> rfl
theorem Inv.tie_iff (h : Inv C B S) {b : Bool} :
    tieKey R C' a j b ∈ S.opened ↔ ∃ v J i, Answered C B v J i ∧ attemptAt v i = a ∧ (J.Passes v i ↔ b = true) := by
  constructor
  · intro o
    obtain ⟨v, J, i, x, s⟩ := h.of_key o (by unfold tieKey; split_ifs <;> simp)
    obtain ⟨rfl, rfl⟩ := tie_shown.1 s
    exact ⟨v, J, i, x, rfl, answer_isSome.symm⟩
  · rintro ⟨v, J, i, x, rfl, e⟩
    exact (h.opened _).2 ⟨v, J, x.1, .inr ⟨i, x.2.1, x.2.2, tie_shown.2 ⟨rfl, Bool.eq_iff_iff.2 (e.symm.trans answer_isSome.symm)⟩⟩⟩
theorem Inv.accept_iff (h : Inv C B S) : tieKey R C' a j true ∈ S.opened ↔ a ∈ B.passed := by
  rw [h.tie_iff, h.passed]
  exact ⟨fun ⟨v, J, i, x, e, y⟩ => ⟨v, J, i, x, y.2 rfl, e⟩, fun ⟨v, J, i, x, y, e⟩ => ⟨v, J, i, x, e, iff_of_true y rfl⟩⟩
/-- No key of the attempt at a position that the last message opens is open before it. -/
theorem Inv.shut_before (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) (o : J.Opens C B.toNotes j v i) {c : Key p} {x b}
    (s : c.Shown (R := R) (attemptAt v i) x b) : c ∉ S.opened := by
  intro z
  obtain ⟨v', J', i', y, s'⟩ := h.of_key z fun m l e => by subst e; exact s
  refine h.fresh a o y ?_
  cases c <;> first | exact s.elim | exact s'.1.symm.trans s.1
/-- The key `ξ` of an honest signer is open only for its one list on the coin, at the true coin. -/
theorem Inv.of_gate (h : Inv C B S) (a : At C B j v J) (o : .gate v.list.coin j ∈ S.opened) :
    v.list ∈ B.opened ∧ v.toss = J.coin ∧ ∃ w I, Complete C B w I ∧ Ext w v ∧ w.steps.length = 1 := by
  obtain ⟨w, I, c, ⟨l, hl, e, one, t⟩ | ⟨i, -, -, s⟩⟩ := (h.opened _).1 o
  · obtain ⟨e₁, rfl⟩ := Key.gate.inj e
    have x := c.2 (mem_sdiff.2 ⟨hl, (mem_sdiff.1 (a.facts h).2.1).2⟩)
    obtain ⟨y₁, y₂, y₃, -⟩ := h.agree a x c.1 e₁
    refine ⟨(h.gates _).2 ⟨w, I, c, y₁, t⟩, by rw [← y₂, t]; exact congrArg (·.coin) y₃, w, I, c, (h.linear a x e₁).elim (fun z => ?_) id, one⟩
    have := z.steps.length_le; have := List.length_pos_iff.2 z.ne
    exact view_ext z.list z.toss (z.steps.eq_of_length (by omega)) ▸ .refl z.ne
  · exact s.elim
/-- The chain of an honest signer is open at live positions alone. -/
theorem Inv.of_chain (h : Inv C B S) (a : At C B j v J) (r : i ≤ v.steps.sum) (o : chainKeys R C' v i j ⊆ S.opened) : v.list ∈ B.opened ∧ J.Live v i := by
  obtain ⟨g₁, g₂, -⟩ := h.of_gate a (o (.inl rfl))
  refine ⟨g₁, ?_⟩
  induction i with
  | zero => exact ⟨g₂, nofun⟩
  | succ n ih =>
    have l := ih (by omega) fun c hc => o (hc.imp_right fun ⟨m, hm, e⟩ => ⟨m, by omega, e⟩)
    obtain ⟨v', J', i', y, e, b⟩ := h.tie_iff.1 (o (.inr ⟨n, Nat.lt_succ_self n, rfl⟩))
    obtain ⟨w, c, rfl⟩ := h.mine a (.inl g₁) (by omega) l y e
    have := ((h.agree a w y.1.1 c).2.2.2 n (lt_min (by omega) y.2.1.2)).2.2.1
    exact ⟨g₂, fun k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (l.2 k) fun z => z ▸ fun ps => nomatch b.1 (this.2 ps)⟩
/-- Chain and lock are both open only after a pass at this position. -/
theorem Inv.both_open (h : Inv C B S) (a : At C B j v J) (r : Released v i) (o : chainKeys R C' v i j ⊆ S.opened)
    (o' : tieKey R C' (attemptAt v i) j true ∈ S.opened) : Answered C B v J i ∧ J.Passes v i := by
  obtain ⟨g₁, l⟩ := h.of_chain a r.2.le o
  obtain ⟨v', J', i', y, e, b⟩ := h.tie_iff.1 o'
  obtain ⟨w, c, rfl⟩ := h.mine a (.inl g₁) r.2 l y e
  obtain rfl := ext_same (h.linear a w c) r y.2.1
  obtain rfl : J' = J := a.elim (fun a => Option.some.inj (y.1.1.symm.trans a.2)) fun a => absurd w a.2.1
  exact ⟨y, b.2 rfl⟩
/-- At an answered position the chain of each signer is open. -/
theorem Inv.chain_open (h : Inv C B S) (x : Answered C B v J i) (hg : g ∈ v.list.signers) : chainKeys R C' v i g ⊆ S.opened := by
  obtain ⟨j, hj⟩ := (h.job _ _ x.1.1).1
  have a : At C B j v J := .inl ⟨hj, x.1.1⟩
  have up {w} (e : Ext w v) : ∃ I, Complete C B w I ∧ j ∈ B.who (.step w) := by
    obtain ⟨y, I, z, -⟩ := At.up h hj x.1.1 e
    exact ⟨I, ⟨z, fun k hk => (At.up h (x.1.2 (e.list ▸ hk)) x.1.1 e).1⟩, y⟩
  rintro _ (rfl | ⟨n, hn, rfl⟩)
  · obtain ⟨w, e, one⟩ := exists_first (a.facts h).1.steps
    obtain ⟨I, c, y⟩ := up e
    have : I.coin = J.coin := congrArg (·.coin) (h.agree a y c.1 (by rw [e.list])).2.2.1
    exact (h.opened _).2 ⟨w, I, c, .inl ⟨g, e.list ▸ hg, by rw [e.list], one, by rw [e.toss, this]; exact x.2.2.1⟩⟩
  · obtain ⟨w, e, r⟩ := exists_released (hn.trans x.2.1.2)
    obtain ⟨I, c, y⟩ := up e
    obtain ⟨-, -, z₁, z₂⟩ := (h.agree a y c.1 (by rw [e.list])).2.2.2 n (lt_min (hn.trans x.2.1.2) r.2)
    exact h.tie_iff.2 ⟨w, I, n, ⟨c, r, z₂.2 ⟨x.2.2.1, fun k hk => x.2.2.2 k (hk.trans hn)⟩⟩, e.attemptAt n,
      iff_of_false (z₁.not.2 (x.2.2.2 n hn)) nofun⟩
theorem tieGuess_key (b : Bool) (k : Bunch R) : (tieGuess C' a j b k).1 = tieKey R C' a j b := by unfold tieGuess tieKey; split_ifs <;> rfl
/-- The guesses of a call of the right shape are at the keys of the chain. -/
theorem guesses_keys {i : Fin 16} {k : Chain R} (s : Shaped (.body v i g k)) (c : Key p) :
    (∃ x ∈ guesses C' (.body v i g k), x.1 = c) ↔ c ∈ chainKeys R C' v i g := by
  simp only [guesses, List.mem_cons, List.mem_map, chainKeys, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, rfl | ⟨x, hx, rfl⟩, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨x.1, List.mem_range.1 (List.of_mem_zip hx).1, tieGuess_key ..⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨_, .inl rfl, rfl⟩
    · have : n ∈ ((List.range i).zip k.2).map Prod.fst := by
        rw [List.map_fst_zip (by rw [show k.2.length = i from s, List.length_range])]; exact List.mem_range.2 hn
      obtain ⟨⟨_, y⟩, hy, rfl⟩ := List.mem_map.1 this
      exact ⟨_, .inr ⟨_, hy, rfl⟩, tieGuess_key ..⟩
/-- A list has a signer outside `C⁺`, and an attempt has a garbler apart. -/
theorem Fine.signer (F : Fine (R := R) C C' ε) (f : Formed v J) : ∃ g, Apart C' v.list.signers g :=
  exists_apart F.card (by have := F.rings.majority; rw [f.card]; omega)
theorem Fine.garbler (F : Fine (R := R) C C' ε) (a : Name) : ∃ g, Apart C' (R.garblers a) g := exists_apart F.card (F.rings.roles a).1
/-- The spots of a view are ready once its attempts are named. -/
theorem Inv.ready (h : Inv C B S) (a : B.Allows C (.send j (.step v) J)) {i : Fin 16} (r : Released v i) (g : p.Party) :
    (S.naming J (.step v)).Ready (.body v i g) ∧ (S.naming J (.step v)).Ready (.lock v i g) := by
  have f := (h.formed a).1
  have n (k) (hk : k < v.list.positions.length) : (S.naming J (.step v)).named (attemptAt v k) ≠ none := by
    rw [naming_named h a, if_pos (show (Label.step v).Reads _ from attempt_mem hk)]; nofun
  exact ⟨fun k hk => n k (hk.trans (f.lt r).1), n _ (f.lt r).1⟩

end MoulinTables.Two.Wire.Locks
