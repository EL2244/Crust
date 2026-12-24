import MoulinCores.Proof.Hash.Runs
import MoulinCores.Proof.Reader.Invariant

/-! # The challenge in the view of a verdict is the challenge of the settled attempt -/
noncomputable section
namespace MoulinCores.Hash
open Common Common.KeyOnly Function Classical
variable {p : Profile} {N : Counts} (g : Bytes → Out) (k : Public)

/-- A signer that was told `w₁` holds the challenge of its message and this value. -/
def Views (B : Book p) : Prop :=
  ∀ j a ph v, B.phase j a = some (ph, v) → ph ≠ .ready → ph ≠ .topped → v.chal = chalOf g k.pk v.msg v.top
structure Tied (B : Book p) (s : Logged p) : Prop where
  key : B.key = none ∨ B.key = some k ∧ s.1.valid
  views : Views g k B
  settled : ∀ a ∈ s.1.seen.settled, s.1.seen.turn a ≠ none ∧
    ∀ j m, B.tops a j = some m → s.1.chal a = some (chalOf g k.pk m (s.1.arc a))
  agreed : ∀ a v, B.agreed a = some v → a ∈ s.1.seen.settled ∧ s.1.chal a = some v.chal
  log : ∀ m ∈ s.2, m ∈ B.signed

variable {g k} {B B' : Book p} {s s' : Logged p}
theorem Views.set (h : Views g k B) (j : p.Party) (a : Name) {o : Option (Phase × View)}
    (ho : ∀ ph v, o = some (ph, v) → ph ≠ .ready → ph ≠ .topped → v.chal = chalOf g k.pk v.msg v.top) : Views g k (B.setPhase j a o) := by
  intro j' a' ph v e
  simp only [Book.setPhase] at e
  by_cases b : j' = j
  · subst b
    by_cases c : a' = a
    · subst c; exact ho ph v (by simpa using e)
    · exact h j' a' ph v (by simpa [c] using e)
  · exact h j' a' ph v (by simpa [b] using e)
theorem Views.close (h : Views g k B) (j : p.Party) (a : Name) : Views g k (B.close j a) :=
  Views.set (B := B.mark j _ _) h j a fun _ _ e => nomatch e
theorem Views.pass (h : Views g k B) (n : ℕ) (r : Request p) (j : p.Party) : Views g k (B.pass n r j) := by
  intro j' a' ph v e
  simp only [Book.pass] at e
  by_cases b : j' = j
  · subst b
    rw [update_self] at e
    split_ifs at e
    · intro c; exact (c (Prod.mk.inj (Option.some.inj e)).1.symm).elim
    · exact h j' a' ph v e
  · exact h j' a' ph v (by simpa [b] using e)
theorem Tied.move (t : Tied g k B s) (q : Quiet s s') (v : Views g k B') (e1 : B'.key = B.key := by rfl) (e2 : B'.tops = B.tops := by rfl)
    (e3 : B'.agreed = B.agreed := by rfl) (e4 : ∀ m ∈ B.signed, m ∈ B'.signed := by exact fun _ => id) : Tied g k B' s' :=
  ⟨by rw [e1, q.valid]; exact t.key, v, by rw [e2, q.settled, q.turn, q.chal, q.arc]; exact t.settled,
    by rw [e3, q.settled, q.chal]; exact t.agreed, by rw [q.log]; exact fun m h => e4 m (t.log m h)⟩

variable {C : Finset p.Party}
theorem honest_of_top (i : Inv C B s.1.seen) {a : Name} {r : Request p} (hr : B.At a.1 r) {l : p.Party}
    (h : B.status l a.1 = .passed) : l ∈ r.honest C := by
  obtain ⟨r', e, hl, -⟩ := i.sound.joined l a.1 (by rw [h]; nofun)
  rwa [Option.some.inj (e.symm.trans hr)] at hl

theorem tied_top (i : Inv C B s.1.seen) (t : Tied g k B s) {n : ℕ} {r : Request p} (hr : B.At n r) (x j msg) :
    Runs N g k (fun o s => Tied g k o.2 s) (B.act C N k.pk n r (.top x j msg)) s := by
  simp only [Book.act, Runs.ite_iff, Runs.map_iff, Runs.pure_iff]
  refine ⟨fun ready => ?_, fun _ => t⟩
  obtain ⟨⟨ph, v⟩, e, rfl⟩ := Option.map_eq_some_iff.1 ready
  obtain ⟨passed, -, -, stands⟩ := i.sound.phase j (n, x) _ v e
  have open' : (n, x) ∉ s.1.seen.settled := fun h => by
    obtain ⟨r', m, hr', all⟩ := (i.linked.settled _).1 h
    have := all j (honest_of_top i hr' passed)
    rw [stands.1] at this; exact nomatch this
  have views : Views g k (B.setPhase j (n, x) (some (.topped, { msg }))) :=
    t.views.set j _ fun _ _ e _ c => (c (Prod.mk.inj (Option.some.inj e)).1.symm).elim
  have still {s' : Logged p} (q : Quiet s s') (l : List Bytes) (hl : ∀ m ∈ B.signed, m ∈ l) : Tied g k { B.setPhase j (n, x) (some (.topped, { msg })) with
      tops := update B.tops (n, x) (update (B.tops (n, x)) j (some msg)), signed := l } s' := by
    refine Tied.move (B := { B with tops := update B.tops (n, x) (update (B.tops (n, x)) j (some msg)) })
      ⟨t.key, t.views, fun a ha => ⟨(t.settled a ha).1, ?_⟩, t.agreed, t.log⟩ q views rfl rfl rfl hl
    have : a ≠ (n, x) := fun e => open' (e ▸ ha)
    simpa only [update_of_ne this] using (t.settled a ha).2
  refine ⟨fun all => ⟨id, fun y hy => ?_⟩, fun _ => Runs.quiet id id fun _ _ q => still q _ fun _ => id⟩
  rcases mid_settle N g k _ msg s y hy with e | ⟨h, w, e⟩ <;> rw [e]
  · exact still (.refl s) _ fun _ => List.mem_cons_of_mem _
  refine ⟨t.key, views, fun a ha => ?_, fun a v ha => ?_, fun m hm => ?_⟩
  · by_cases b : a = (n, x)
    · subst b
      refine ⟨h.1.1, fun l m hm => ?_⟩
      simp only [update_self] at hm
      have : l ∈ r.honest C := by
        by_cases c : l = j
        · exact c ▸ honest_of_top i hr passed
        · exact honest_of_top i hr (i.sound.tops _ l (by rw [update_of_ne c] at hm; rw [hm]; nofun))
      rw [all l this] at hm
      simp only [settledAt, update_self, Option.some.inj hm]
    · simpa only [settledAt, Seen.note, update_of_ne b] using t.settled a (ha.resolve_left b)
  · have := t.agreed a v ha
    have b : a ≠ (n, x) := fun e => open' (e ▸ this.1)
    exact ⟨.inr this.1, by simpa only [settledAt, update_of_ne b] using this.2⟩
  · exact (List.mem_cons.1 hm).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (t.log m h)

theorem tied_release (i : Inv C B s.1.seen) (t : Tied g k B s) {n : ℕ} {r : Request p} (x j) :
    Runs N g k (fun o s => Tied g k o.2 s) (B.act C N k.pk n r (.release x j)) s := by
  simp only [Book.act]
  split
  swap
  · exact t
  rename_i v e
  simp only [Runs.ite_iff, Runs.map_iff, Runs.pure_iff, Runs.seq_iff]
  have views := Views.close (B := B.mark j (· = .nonce (r.nonce x)) .spent) t.views j (n, x)
  refine ⟨fun _ => ⟨fun _ => ⟨id, fun y hy => ?_⟩, fun _ => t.move (.refl s) views⟩, fun _ => t⟩
  have q := mid_quiet N g k (x := .truth (n, x) v) id s y hy
  show Tied g k (if y.1 then _ else _) y.2
  split_ifs with b
  · obtain ⟨b1, b2⟩ := mid_truth N g k _ v s y hy b
    refine Tied.move (B := { B with agreed := update B.agreed (n, x) (some v) }) ⟨t.key, t.views, t.settled, fun a v' ha => ?_, t.log⟩ q views
    by_cases c : a = (n, x)
    · subst c
      simp only [update_self] at ha
      rw [← Option.some.inj ha, (t.settled _ b1).2 j _ (i.sound.phase j _ _ v e).2.2.2.1, t.views j _ _ v e nofun nofun, b2]
      exact ⟨b1, rfl⟩
    · exact t.agreed a v' (by simpa only [update_of_ne c] using ha)
  · exact t.move q views

theorem tied_act (i : Inv C B s.1.seen) (t : Tied g k B s) {n : ℕ} {r : Request p} (hr : B.At n r) (x : Act p) :
    Runs N g k (fun o s => Tied g k o.2 s) (B.act C N k.pk n r x) s := by
  cases x with
  | top x j msg => exact tied_top i t hr x j msg
  | release x j => exact tied_release i t x j
  | join j | fail j | spoil =>
    simp only [Book.act, Runs.ite_iff, Runs.map_iff, Runs.pure_iff]
    exact ⟨fun _ => t.move (.refl s) t.views, fun _ => t⟩
  | pass j points =>
    simp only [Book.act, Runs.ite_iff, Runs.map_iff, Runs.pure_iff]
    exact ⟨fun _ => t.move (.refl s) (t.views.pass n r j), fun _ => t⟩
  | nonce | kit | block | start | enter | showBlock | showDither =>
    simp only [Book.act, Runs.ite_iff, Runs.map_iff, Runs.pure_iff]
    exact ⟨fun _ => Runs.quiet id id fun _ _ q => t.move q t.views, fun _ => t⟩
  | round x J υ v =>
    simp only [Book.act, Runs.ite_iff, Runs.map_iff, Runs.pure_iff]
    refine ⟨fun _ => ⟨id, fun y hy => ?_⟩, fun _ => t⟩
    rcases mid_round N g k _ J υ v s y hy with e | ⟨e', -, w, e⟩ <;> rw [e]
    · exact t.move (.refl s) t.views
    · refine ⟨t.key, t.views, fun a ha => ?_, t.agreed, t.log⟩
      have b : a ≠ (n, x) := fun c => (t.settled a ha).1 (c ▸ e')
      simpa only [Seen.note, update_of_ne b] using t.settled a ha
  | hear x j w =>
    simp only [Book.act]
    split
    · simp only [digest, challengeOf, Runs.seq_iff, Runs.pure_iff, Runs.hash_iff]
      split_ifs
      · refine t.move (.refl s) (t.views.set j _ fun _ _ e _ _ => ?_)
        rw [← (Prod.mk.inj (Option.some.inj e)).2]; simp only [chalOf, muOf]
      · exact t.move (.refl s) (t.views.close j _)
    · exact t
  | «open» x j kit =>
    simp only [Book.act]
    split
    swap
    · exact t
    rename_i st v e
    simp only [Runs.ite_iff, Runs.map_iff, Runs.pure_iff, Runs.seq_iff]
    refine ⟨fun _ => Runs.quiet id id fun _ _ q => ?_, fun _ => t⟩
    have views (P : Item p → Prop) : Views g k ((B.mark j P .spent).setPhase j (n, x) (some (.after st, if st = p.last then { v with kit } else v))) :=
      Views.set (B := B.mark j P .spent) t.views j _ fun _ _ e' _ _ => by
        rw [← (Prod.mk.inj (Option.some.inj e')).2]
        have := t.views j _ _ v e nofun nofun
        split_ifs <;> exact this
    exact ⟨fun _ => Runs.quiet id id fun _ _ q' => Runs.quiet id id fun _ _ q'' => t.move ((q.trans q').trans q'') (views _),
      fun _ => t.move q (views _)⟩
  | tell x j ψ D =>
    simp only [Book.act]
    split
    swap
    · exact t
    rename_i st v e
    rw [Runs.pure_iff]
    have := t.views j _ _ v e nofun nofun
    split_ifs
    · exact t.move (.refl s) (t.views.set j _ fun _ _ e' _ _ => by rw [← (Prod.mk.inj (Option.some.inj e')).2]; exact this)
    · exact t.move (.refl s) (t.views.set j _ fun _ _ e' _ _ => by rw [← (Prod.mk.inj (Option.some.inj e')).2]; exact this)
    · exact t.move (.refl s) (t.views.close j _)
  | ask x =>
    simp only [Book.act]
    split
    swap
    · exact t
    rename_i v e
    simp only [Runs.ite_iff, Runs.map_iff, Runs.pure_iff]
    exact ⟨fun _ => Runs.quiet id (not_not.2 (t.agreed _ v e).2) fun _ _ q => t.move q t.views, fun _ => t⟩
  | close x j => exact t.move (.refl s) (t.views.close j _)

theorem tied_step (i : Inv C B s.1.seen) (t : Tied g k B s) (x : Call p) :
    Runs N g k (fun o s => Tied g k o.2 s) (Book.step C N x B) s := by
  cases x with
  | key =>
    simp only [Book.step, Runs.ite_iff, Runs.map_iff, Runs.pure_iff]
    refine ⟨fun _ => t, fun _ => ⟨id, fun y hy => ?_⟩⟩
    rw [(PMF.mem_support_pure_iff ..).1 hy]
    exact ⟨.inr ⟨rfl, trivial⟩, t.views, t.settled, t.agreed, t.log⟩
  | propose r => exact t.move (.refl s) t.views
  | act n x =>
    simp only [Book.step]
    split
    · rename_i k' r e e'
      obtain rfl : k = k' := Option.some.inj ((t.key.resolve_left (by rw [e]; nofun)).1.symm.trans e)
      exact tied_act i t e' x
    · exact t
  | drop j y =>
    simp only [Book.step, Runs.pure_iff]
    split
    · exact t.move (.refl s) (t.views.close j _)
    · exact t.move (.refl s) t.views
    · exact t
  | restart j =>
    refine t.move (.refl s) fun j' a ph v e => ?_
    by_cases b : j' = j
    · subst b; simp at e
    · exact t.views j' a ph v (by simpa [b] using e)

end MoulinCores.Hash
