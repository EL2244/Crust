import Reshare.Statement.KeyFiles
import Mathlib.Order.Basic

/-! The invariant of the rule on key files, and how it passes to changed states. -/

namespace Reshare.KeyFiles

variable {K P N X : Type} [LinearOrder K] [DecidableEq P] [DecidableEq N] [DecidableEq X]

/-- The committee that generated the key has its file. -/
def Root (s : Setup K P N X) (st : State K P N X) (x : X) : Prop :=
  ∃ r, st.file r = true ∧ s.key r = x ∧ s.purpose (s.home r) = none

/-- What holds of one place. -/
structure Loc (s : Setup K P N X) (st : State K P N X) (k : K) (p : P) (c : Place N X) : Prop where
  blank : c.word = .unborn → c.name = none ∧ c.material = false ∧ c.listed = false
  opn : c.word = .open → c.name = none ∧ c.key = s.purpose k ∧ c.secrets = true ∧ p ∈ s.member k ∧
    ∀ x, s.purpose k = some x → Root s st x
  sto : c.word = .stored →
    ∃ r, c.name = some r ∧ c.key = some (s.key r) ∧ c.share = true ∧ c.secrets = true
  nam : ∀ r, c.name = some r → s.home r = k ∧ Fits s r ∧
    (c.word = .stored ∨ c.faulty = true ∨ Passed s st r p) ∧
    (s.purpose k ≠ none → Root s st (s.key r))
  gone : c.word = .gone → c.material = false
  brk : c.word = .broken → c.exposed = true
  mrk : c.mark = true → ∃ r, c.name = some r ∧ ∀ q ∈ s.member k, q ≠ p → st.sent r q = true
  see : c.exposed = true → c.faulty = true ∨ st.filed k = true
  gar : c.garbled = true → c.faulty = true

/-- The list of step 6 holds the records that are due. -/
structure Lst (s : Setup K P N X) (held : X → Option K) (k : K) (c : Place N X) : Prop where
  sound : c.listed = true → c.serves = true → due held k c = true
  full : Fresh s → due held k c = true → c.listed = true ∨ c.exposed = true

structure Inv (s : Setup K P N X) (st : State K P N X) : Prop where
  apart : Apart s ∧ Numbered s
  loc : ∀ k, s.outside k = false → ∀ p, Loc s st k p (st.place k p)
  lst : ∀ k, s.outside k = false → ∀ p, Lst s (st.held p) k (st.place k p)
  sent : ∀ r, s.outside (s.home r) = false → ∀ q, st.sent r q = true →
    (st.place (s.home r) q).exposed = true ∨ (st.place (s.home r) q).name = some r
  whole : ∀ r, s.outside (s.home r) = false → st.file r = true → ∀ q ∈ s.member (s.home r),
    (st.place (s.home r) q).name = some r ∨
    ((st.place (s.home r) q).exposed = true ∧ (st.place (s.home r) q).faulty = true)
  root : ∀ r, s.outside (s.home r) = false → st.file r = true → Fits s r ∧ Root s st (s.key r)
  one : ∀ r r', s.outside (s.home r) = false → st.file r = true → st.file r' = true →
    s.home r = s.home r' → r = r'
  filed : ∀ k, st.filed k = true → ∃ r, st.file r = true ∧ s.home r = k
  held : ∀ p x h, st.held p x = some h → ∃ r, st.took p r = true ∧ s.home r = h ∧ s.key r = x
  took : ∀ p r, st.took p r = true → st.file r = true
  seen : ∀ p r, st.seen p r = true → ∃ h, st.held p (s.key r) = some h ∧ s.home r ≤ h
  top : ∀ r, st.file r = true → ∃ t, s.key t = s.key r ∧ Newest s st t

/-- Some committee has passed its bound. -/
def Over (s : Setup K P N X) (st : State K P N X) : Prop :=
  ∃ r, s.outside (s.home r) = false ∧ Sent s st r ∧
    s.f (s.home r) < (exposed s st (s.home r)).card

/-- Names stay, and exposure and faults only grow. -/
def Mono (c c' : Place N X) : Prop :=
  (∀ r, c.name = some r → c'.name = some r) ∧ (c.exposed = true → c'.exposed = true) ∧
    (c.faulty = true → c'.faulty = true)

omit [DecidableEq N] [DecidableEq X] in
theorem Mono.refl (c : Place N X) : Mono c c := ⟨fun _ h => h, id, id⟩

omit [DecidableEq P] [DecidableEq N] [DecidableEq X] in
theorem Loc.mono {s : Setup K P N X} {st st' : State K P N X} {k : K} {p : P} {c : Place N X}
    (h : Loc s st k p c) (hf : ∀ r, st.file r = true → st'.file r = true)
    (hd : ∀ k, st.filed k = true → st'.filed k = true)
    (ht : ∀ r, st.took p r = true → st'.took p r = true)
    (hs : ∀ r q, st.sent r q = true → st'.sent r q = true) : Loc s st' k p c := by
  have hr : ∀ x, Root s st x → Root s st' x := fun x ⟨r, a, b⟩ => ⟨r, hf r a, b⟩
  refine ⟨h.blank, fun w => ?_, h.sto, fun r e => ?_, h.gone, h.brk, fun m => ?_, fun e => ?_,
    h.gar⟩
  · obtain ⟨a, b, c, d, e⟩ := h.opn w
    exact ⟨a, b, c, d, fun x hx => hr x (e x hx)⟩
  · obtain ⟨a, b, c, d⟩ := h.nam r e
    refine ⟨a, b, ?_, fun n => hr _ (d n)⟩
    rcases c with c | c | ⟨r', c1, c2⟩
    · exact Or.inl c
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr ⟨r', ht r' c1, c2⟩)
  · obtain ⟨r, a, b⟩ := h.mrk m
    exact ⟨r, a, fun q hq ne => hs r q (b q hq ne)⟩
  · exact (h.see e).imp id (hd k)

omit [DecidableEq P] [DecidableEq N] [DecidableEq X] in
/-- A change of places and of what hosts hold, with files and echoes as before. -/
theorem Inv.change {s : Setup K P N X} {st : State K P N X} (h : Inv s st)
    (pl : K → P → Place N X) (de : N → Bool) (he : P → X → Option K) (se tk : P → N → Bool)
    (hl : ∀ k, s.outside k = false → ∀ p, Loc s st k p (pl k p))
    (hm : ∀ k, s.outside k = false → ∀ p, Mono (st.place k p) (pl k p))
    (hs : ∀ k, s.outside k = false → ∀ p, Lst s (he p) k (pl k p)) (h0 : ∀ p r, st.took p r = true → tk p r = true)
    (h1 : ∀ p x k, he p x = some k → ∃ r, tk p r = true ∧ s.home r = k ∧ s.key r = x)
    (h2 : ∀ p r, tk p r = true → st.file r = true)
    (h3 : ∀ p r, se p r = true → ∃ k, he p (s.key r) = some k ∧ s.home r ≤ k) :
    Inv s { st with place := pl, dealt := de, held := he, seen := se, took := tk } := by
  refine ⟨h.apart, fun k o p => (hl k o p).mono (fun _ => id) (fun _ => id) (h0 p) (fun _ _ => id),
    hs, fun r o q e => ?_, fun r o e q hq => ?_, h.root, h.one, h.filed, h1, h2, h3, h.top⟩
  · exact (h.sent r o q e).imp (hm _ o q).2.1 ((hm _ o q).1 r)
  · exact (h.whole r o e q hq).imp ((hm _ o q).1 r)
      fun a => ⟨(hm _ o q).2.1 a.1, (hm _ o q).2.2 a.2⟩

omit [DecidableEq N] [DecidableEq X] in
theorem Inv.put {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (k : K) (p : P)
    (c : Place N X) (hc : s.outside k = false →
      Loc s st k p c ∧ Mono (st.place k p) c ∧ Lst s (st.held p) k c) : Inv s (st.put k p c) := by
  refine h.change (set st.place k p c) st.dealt st.held st.seen st.took ?_ ?_ ?_ (fun _ _ => id)
    h.held h.took h.seen <;> intro k' o p' <;> unfold set <;> split
  · next e => obtain ⟨rfl, rfl⟩ := e; exact (hc o).1
  · exact h.loc k' o p'
  · next e => obtain ⟨rfl, rfl⟩ := e; exact (hc o).2.1
  · exact Mono.refl _
  · next e => obtain ⟨rfl, rfl⟩ := e; exact (hc o).2.2
  · exact h.lst k' o p'

theorem set_true {A B : Type} [DecidableEq A] [DecidableEq B] {t : A → B → Bool} {a a' : A}
    {b b' : B} (h : t a' b' = true) : set t a b true a' b' = true := by
  unfold set; split <;> simp [h]

omit [DecidableEq X] in
theorem Inv.send {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (r : N) (p : P)
    (hp : (st.place (s.home r) p).exposed = true ∨ (st.place (s.home r) p).name = some r) :
    Inv s { st with sent := set st.sent r p true } := by
  refine ⟨h.apart, fun k o q => (h.loc k o q).mono (fun _ => id) (fun _ => id) (fun _ => id)
    (fun _ _ => set_true), h.lst, fun r' o q e => ?_, h.whole, h.root, h.one, h.filed, h.held, h.took,
    h.seen, h.top⟩
  by_cases c : r' = r ∧ q = p
  · obtain ⟨rfl, rfl⟩ := c; exact hp
  · exact h.sent r' o q (by simpa [set, c] using e)

omit [DecidableEq P] [DecidableEq X] in
/-- A file that, inside the claims, an unexposed place with the mark has approved. -/
theorem Inv.fire {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (r : N)
    (hw : s.outside (s.home r) = false → ∃ m ∈ s.member (s.home r),
      (st.place (s.home r) m).exposed = false ∧ (st.place (s.home r) m).name = some r ∧
      (st.place (s.home r) m).mark = true) : Inv s (st.fire s r) := by
  have up : ∀ r', st.file r' = true → (st.fire s r).file r' = true := by
    intro r' e; simp [State.fire, e]
  have new : (st.fire s r).file r = true := by simp [State.fire]
  have back : ∀ r', (st.fire s r).file r' = true → r' = r ∨ st.file r' = true := by
    intro r' e; simpa [State.fire] using e
  have same : ∀ r', s.outside (s.home r) = false → st.file r' = true → s.home r' = s.home r →
      r' = r := by
    intro r' o e q
    obtain ⟨m, hm, hx, hn, _⟩ := hw o
    rcases h.whole r' (q ▸ o) e m (q ▸ hm) with a | a
    · rw [q, hn] at a; exact (Option.some.inj a).symm
    · rw [q, hx] at a; cases a.1
  have hr : ∀ x, Root s st x → Root s (st.fire s r) x := fun x ⟨r, a, b⟩ => ⟨r, up r a, b⟩
  refine ⟨h.apart, fun k o q => (h.loc k o q).mono up (fun k e => by simp [State.fire, e])
    (fun _ => id) (fun _ _ => id), h.lst, h.sent, fun r' o e q hq => ?_, fun r' o e => ?_,
    fun a b o ea eb q => ?_,
    fun k e => ?_, h.held, fun p r' e => up _ (h.took p r' e), h.seen, fun r' e => ?_⟩
  · rcases back r' e with rfl | e
    · obtain ⟨m, hm, hx, hn, hk⟩ := hw o
      by_cases c : q = m
      · subst c; exact Or.inl hn
      · obtain ⟨r2, a, b⟩ := (h.loc _ o m).mrk hk
        rw [hn] at a; cases a
        rcases h.sent _ o q (b q hq c) with x | x
        · rcases (h.loc _ o q).see x with y | y
          · exact Or.inr ⟨x, y⟩
          · obtain ⟨r3, y1, y2⟩ := h.filed _ y
            exact h.whole _ o (same r3 o y1 y2 ▸ y1) q hq
        · exact Or.inl x
    · exact h.whole r' o e q hq
  · rcases back r' e with rfl | e
    · obtain ⟨m, _, _, hn, _⟩ := hw o
      obtain ⟨_, b, _, d⟩ := (h.loc _ o m).nam _ hn
      refine ⟨b, ?_⟩
      by_cases c : s.purpose (s.home r') = none
      · exact ⟨r', new, rfl, c⟩
      · exact hr _ (d c)
    · exact ⟨(h.root r' o e).1, hr _ (h.root r' o e).2⟩
  · rcases back a ea with ha | ha <;> rcases back b eb with hb | hb
    · exact ha.trans hb.symm
    · exact ha.trans (same b (ha ▸ o) hb (ha ▸ q.symm)).symm
    · exact (same a (hb ▸ q ▸ o) ha (hb ▸ q)).trans hb.symm
    · exact h.one a b o ha hb q
  · by_cases c : k = s.home r
    · exact ⟨r, new, c.symm⟩
    · obtain ⟨r', a, b⟩ := h.filed k (by simpa [State.fire, c] using e)
      exact ⟨r', up _ a, b⟩
  · have step : ∀ t, Newest s st t → ∃ t', s.key t' = s.key t ∧ Newest s (st.fire s r) t' := by
      intro t ⟨t1, t2⟩
      by_cases c : s.key r = s.key t ∧ s.home t < s.home r
      · refine ⟨r, c.1, new, fun r2 e2 k2 => ?_⟩
        rcases back r2 e2 with rfl | e2
        · exact le_refl _
        · exact (t2 r2 e2 (k2.trans c.1)).trans c.2.le
      · refine ⟨t, rfl, up _ t1, fun r2 e2 k2 => ?_⟩
        rcases back r2 e2 with rfl | e2
        · exact not_lt.mp fun lt => c ⟨k2, lt⟩
        · exact t2 r2 e2 k2
    by_cases old : ∃ r2, st.file r2 = true ∧ s.key r2 = s.key r'
    · obtain ⟨r2, a, b⟩ := old
      obtain ⟨t, c, d⟩ := h.top r2 a
      obtain ⟨t', c', d'⟩ := step t d
      exact ⟨t', c'.trans (c.trans b), d'⟩
    · rcases back r' e with rfl | e
      · refine ⟨r', rfl, new, fun r2 e2 k2 => ?_⟩
        rcases back r2 e2 with rfl | e2
        · exact le_refl _
        · exact absurd ⟨r2, e2, k2⟩ old
      · exact absurd ⟨r', e, rfl⟩ old

omit [DecidableEq N] [DecidableEq X] in
theorem due_iff {held : X → Option K} {k : K} {c : Place N X} :
    due held k c = true ↔ c.serves = true ∧ ∃ x h, c.key = some x ∧ held x = some h ∧ k < h := by
  unfold due
  cases hk : c.key with
  | none => simp
  | some x => cases hh : held x <;> simp [hh]

omit [DecidableEq N] [DecidableEq X] in
theorem serves_iff {c : Place N X} :
    c.serves = true ↔ (c.word = .open ∨ c.word = .stored) ∧ c.garbled = false := by
  simp [Place.serves]

omit [DecidableEq P] [DecidableEq N] [DecidableEq X] in
/-- The invariant does not read these notes. -/
theorem Inv.notes {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (a : N → Bool)
    (b : P → Bool) : Inv s { st with published := a, retired := b } :=
  ⟨h.apart, fun k o p => (h.loc k o p).mono (fun _ => id) (fun _ => id) (fun _ => id) (fun _ _ => id),
    h.lst, h.sent, h.whole, h.root, h.one, h.filed, h.held, h.took, h.seen, h.top⟩

theorem raise_spec (o : Option K) (k : K) :
    ∃ h, raise o k = some h ∧ k ≤ h ∧ (h = k ∨ o = some h) ∧ ∀ g, o = some g → g ≤ h := by
  cases o with
  | none => exact ⟨k, rfl, le_refl _, Or.inl rfl, by simp⟩
  | some g =>
    by_cases c : g < k
    · exact ⟨k, by simp [raise, c], le_refl _, Or.inl rfl, by simpa using c.le⟩
    · exact ⟨g, by simp [raise, c], not_lt.mp c, Or.inr rfl, by simp⟩

omit [DecidableEq P] [DecidableEq N] [DecidableEq X] in
theorem inv_start {s : Setup K P N X} (h : Apart s ∧ Numbered s) : Inv s (start : State K P N X) := by
  refine ⟨h, fun k _ p => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun k _ p => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;> simp [start, Place.material, due, Place.serves]

end Reshare.KeyFiles
