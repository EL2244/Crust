import Refine.Frazil.Proof.Party.Base
import Refine.Frazil.Proof.Party.Start
import Refine.Frazil.Proof.Party.Final
/-! # Lists that wait -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil.Proof.Lists
variable {p : Profile} {m : Memory}

/-! ## Entries close lists and open none -/
theorem close_sub (i k) : (m.close p i k).lists ⊆ m.lists := by
  unfold Memory.close
  cases m.lists[i]?
  exacts [fun _ h => h, (List.eraseIdx_sublist ..).subset]
theorem entry_sub (b) : (m.entry p b).2.lists ⊆ m.lists := by
  unfold Memory.entry
  dsimp only
  generalize (if byteAt b 0 = 2 then 12 + keyBytes p else if byteAt b 0 = 4 then 12 else 11) = len
  generalize (if byteAt b 0 = 2 then (.error .Test : Except Abort ℕ) else .ok len) = bad
  split
  · exact fun _ h => h
  split
  · exact fun _ h => List.mem_of_mem_filter h
  cases m.find _
  · exact fun _ h => h
  · simp only [Option.elim]; split <;> exact close_sub _ _
theorem settle_sub : ∀ (n) (m : Memory) (b), (m.settle p n b).2.lists ⊆ m.lists
  | 0, _, _ => fun _ h => h
  | n + 1, m, b => by
    have := entry_sub (p := p) (m := m) b
    unfold Memory.settle
    split
    · exact fun _ h => h
    split <;> rename_i e <;> rw [e] at this
    exacts [fun _ h => this (settle_sub n _ _ h), this]
theorem closeNamed_sub (b) : (m.closeNamed p b).lists ⊆ m.lists := by
  unfold Memory.closeNamed
  dsimp only
  split
  · cases m.find _
    exacts [fun _ h => h, close_sub _ _]
  · exact fun _ h => h

/-! ## A step after its tests -/
/-- The terms for the keys of the coin, if they leave now, and the list after the Picks of a step. -/
def withKeys (s : list.Signer) (o : Opened) (c : ℕ) (reply : Bytes) (a : Opened × Bytes) : Bytes × Opened :=
  let o' := { a.1 with d := stepDigest o.d c a.2 reply, steps := o.steps + 1 }
  if o.accept = [] ∧ 0 < o.due s.share.group.profile c then (o'.coinKeys s, o'.tagged s) else ([], o')
def past (aes : Cipher) (s : list.Signer) (m : Store) (o : Opened) (c : ℕ) (reply : Bytes) (told : List ℕ) : Try (Bytes × Opened × Store) := do
  let a ← Opened.inTurn { o with shown := if o.steps = 0 then reply else o.shown } (Opened.pickAt s m) (List.range' o.picks.length c)
  let z := withKeys s o c reply a
  if Three s.share.group.profile then
    let b ← z.2.release aes s m told
    let x ← drawn (z.2.masks s o.picks.length c)
    pure (z.1 ++ b.2 ++ x, b.1, o.marked m o.picks.length c)
  else
    let b ← z.2.inTurn (fun o _ => o.bodyTwo s m) (List.range c)
    pure (z.1 ++ b.2, b.1, m)
theorem step_past (aes s st) (o : Opened) (c reply) : o.step aes s st c reply = toldOf o c reply >>= past aes s st o c reply := by
  unfold Opened.step toldOf past withKeys Opened.due
  simp only [apply_ite Prod.fst, apply_ite Prod.snd]
  split
  · rfl
  · by_cases h : o.steps = 0
    · simp only [if_pos h]
    · simp only [if_neg h]

/-! ## A step never says Order -/
def Plain {α : Type} (x : Try α) : Prop := x ≠ some (.error .Order)
theorem Plain.bind {α β : Type} {x : Try α} {f : α → Try β} (a : Plain x) (b : ∀ y, Plain (f y)) : Plain (x >>= f) := fun e => by
  obtain ⟨_, e1, e2⟩ | ⟨y, -, e⟩ := bind_some.1 e
  · cases e2; exact a e1
  · exact b y e
theorem Plain.pure {α : Type} (a : α) : Plain (pure a : Try α) := fun e => by cases pure_some.1 e
theorem Plain.must {α : Type} (k : Abort) (x : Option α) (h : k ≠ .Order := by nofun) : Plain (must k x) := fun e => by
  cases x <;> cases e; exact h rfl
theorem Plain.drawn {α : Type} (x : Option α) : Plain (drawn x) := fun e => by cases x <;> cases e
theorem Plain.inTurn {α : Type} {f : Opened → α → Try (Opened × Bytes)} (h : ∀ o x, Plain (f o x)) (o : Opened) (l : List α) : Plain (o.inTurn f l) := by
  suffices ∀ (a : Opened × Bytes), Plain (l.foldlM (init := a) fun a x => do let b ← f a.1 x; Pure.pure (b.1, a.2 ++ b.2)) from this _
  induction l with
  | nil => exact fun a => .pure a
  | cons x l ih => exact fun a => by rw [List.foldlM_cons]; exact .bind (.bind (h _ _) fun _ => .pure _) ih
theorem step_plain (aes s st) (o : Opened) (c r) : Plain (o.step aes s st c r) := by
  rw [step_past]
  refine .bind ?_ fun t => .bind (.inTurn (fun _ _ => .bind (.must .Used _) fun _ => .bind (.drawn _) fun _ => .bind (.must .Test _) fun _ =>
    .bind (.must .Used _) fun _ => .pure _) _ _) fun a => ?_
  · obtain ⟨-, t, e⟩ | ⟨-, e⟩ := toldOf_tested (o := o) (c := c) (reply := r) <;> rw [e] <;> exact nofun
  dsimp only
  split
  · refine .bind (.bind (.must .Used _) fun l => ?_) fun _ => .bind (.drawn _) fun _ => .pure _
    cases l
    · exact .pure _
    · exact .bind (.bind (.drawn _) fun _ => .pure _) fun _ => .bind (.inTurn (fun _ _ => .bind (.must .Used _) fun _ => .pure _) _ _) fun _ => .pure _
  · exact .bind (.inTurn (fun _ _ => .bind (.must .Used _) fun _ => .bind (.drawn _) fun _ => .pure _) _ _) fun _ => .pure _

/-! ## The ends of a Step and of a List -/
theorem advance_cases {aes s b} : ∀ x ∈ m.advance aes s b,
    ((b.length < 10 ∨ ∀ i ∈ m.find (shortName b), m.lists[i]? = none) ∧ ∃ e, x = (.error e, m)) ∨ ∃ i ∈ m.find (shortName b), ∃ o ∈ m.lists[i]?,
    (o.HoldsBack s.share.group.profile (byteAt b 10) ∧ o.Tested (byteAt b 10) (b.drop 11) ∧ x = (.error .Order, m)) ∨
    (¬ (o.HoldsBack s.share.group.profile (byteAt b 10) ∧ o.Tested (byteAt b 10) (b.drop 11)) ∧
      ∃ e ≠ Abort.Order, x = (.error e, m.close s.share.group.profile i 16)) ∨ ∃ y, o.step aes s m.store (byteAt b 10) (b.drop 11) = some (.ok y) ∧
      ¬ o.HoldsBack s.share.group.profile (byteAt b 10) ∧ o.Tested (byteAt b 10) (b.drop 11) ∧ x = (.ok y.1, ⟨y.2.2, m.lists.set i y.2.1⟩) := by
  intro x e
  unfold Memory.advance at e
  dsimp only at e
  split at e
  · cases e; exact .inl ⟨.inl ‹_›, _, rfl⟩
  split at e
  · rename_i ho
    cases e
    exact .inl ⟨.inr fun i hi => by simpa [show m.find _ = some i from hi] using ho, _, rfl⟩
  rename_i i o ho
  obtain ⟨k, hk, ho⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨o', ho, ⟨⟩⟩ := Option.map_eq_some_iff.1 ho
  split at e
  · rename_i ten
    cases e
    refine .inr ⟨i, hk, o, ho, .inr (.inl ⟨fun ⟨_, _, pos, t⟩ => ?_, .Malformed, nofun, rfl⟩)⟩
    rw [byteAt_out ten.le, Nat.zero_add] at pos
    rw [List.drop_of_length_le (by omega)] at t
    split at t
    · cases t
    · rw [Large.unpackP, unpack, if_neg (by simp; omega)] at t; cases t
  split at e
  · rename_i c; cases e; exact .inr ⟨i, hk, o, ho, .inl ⟨c.1, c.2, rfl⟩⟩
  rename_i c
  obtain ⟨y | y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  · exact .inr ⟨i, hk, o, ho, .inr (.inl ⟨c, y, fun z => step_plain _ _ _ _ _ _ (z ▸ ey), rfl⟩)⟩
  · have t : o.Tested (byteAt b 10) (b.drop 11) := by
      by_contra n
      exact nomatch (untested (aes := aes) (s := s) (m := m.store) n).symm.trans ey
    exact .inr ⟨i, hk, o, ho, .inr (.inr ⟨y, ey, fun z => c ⟨z, t⟩, t, rfl⟩)⟩
theorem start_new {aes s A b w i x} (e : m.start aes s A b w i = .ok x) : A.key = (s.share.group.kid, s.share.group.tr) ∧
    ∃ o, x.2.lists = m.lists ++ [o] ∧ o.waits = w ∧ o.accept = [] ∧ o.mu = bytes A.mu.val ∧ o.signers = A.signers.val ∧ m.store.FreeCoin o.coin := by
  unfold Memory.start at e
  obtain ⟨_, -, e⟩ := then_ok.1 e
  obtain ⟨_, e1, e⟩ := then_ok.1 e
  obtain ⟨l, -, e⟩ := then_ok.1 e
  obtain ⟨_, -, e⟩ := then_ok.1 e
  obtain ⟨h, -, e⟩ := then_ok.1 e
  obtain ⟨_, e3, e⟩ := then_ok.1 e
  cases e
  exact ⟨(need_ok.1 e1).2.1, _, rfl, rfl, rfl, rfl, (need_ok.1 e1).2.2.1.symm, (need_ok.1 e3).1⟩
/-- A Step that passes on a list that waits sends no body. -/
theorem pass_waiting {aes s st c r y} {o : Opened} (f : FitList s.share.group.profile s.share.me.val o) (e : o.step aes s st c r = some (.ok y))
    (n : ¬ o.HoldsBack s.share.group.profile c) (t : o.Tested c r) (w : o.waits) :
    o.due s.share.group.profile c = 0 ∧ Three s.share.group.profile ∧ o.picks.length - o.accept.length = 0 ∧ y.2.1.accept = o.accept := by
  have z : o.due s.share.group.profile c = 0 := by by_contra z; exact n ⟨w, Nat.pos_of_ne_zero z⟩
  obtain ⟨-, -, -, -, -, k6, k7, -⟩ := keeps_holds aes s st o c r y f e
  have a := f.accept
  by_cases h3 : Three s.share.group.profile <;> simp only [Opened.due, h3, if_true, if_false] at z a k7
  · exact ⟨by simp [Opened.due, h3, z], h3, z, (k6.eq_of_length (by omega)).symm⟩
  · have := t.2.1; omega
/-- Each list after a message is an earlier one, an earlier one after a step, or new. -/
theorem sign_lists {aes s A b w} (f : FitMemory s.share.group.profile s.share.me.val m) : ∀ x ∈ m.sign aes s A b w, ∀ o' ∈ x.2.lists,
    (∃ o ∈ m.lists, o'.waits = o.waits ∧ listNames o = listNames o' ∧ (o.waits → o'.accept = o.accept)) ∨
    o'.waits = w ∧ o'.accept = [] ∧ ∃ a ∈ A, a.key = (s.share.group.kid, s.share.group.tr) ∧ o'.mu = bytes a.mu.val ∧ o'.signers = a.signers.val ∧
      (m.settle s.share.group.profile 1024 b).2.store.FreeCoin o'.coin := by
  intro x e o' ho'
  have a := settle_sub (p := s.share.group.profile) 1024 m b
  have g := (settle_fit f 1024 b).1
  obtain e | ⟨c, e⟩ | ⟨c, rfl⟩ | ⟨A, hA, c, i, y, ey, e⟩ | ⟨c, e⟩ := sign_cases x e
  · exact .inl ⟨o', a (e ▸ ho'), rfl, rfl, fun _ => rfl⟩
  · obtain ⟨-, _, rfl⟩ | ⟨i, -, o, ho, ⟨-, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨y, ey, n, t, rfl⟩⟩ := advance_cases x e
    · exact .inl ⟨o', a ho', rfl, rfl, fun _ => rfl⟩
    · exact .inl ⟨o', a ho', rfl, rfl, fun _ => rfl⟩
    · exact .inl ⟨o', a (close_sub _ _ ho'), rfl, rfl, fun _ => rfl⟩
    · rcases List.mem_or_eq_of_mem_set ho' with c | rfl
      · exact .inl ⟨o', a c, rfl, rfl, fun _ => rfl⟩
      · have hm := List.mem_of_getElem? ho
        obtain ⟨k1, -, k3, -, -, -, -, -, -, k10, k11, -, -, -, -, k16, -⟩ := keeps_holds aes s _ o _ _ y (g.lists.2 o hm) ey
        exact .inl ⟨o, a hm, k16, by rw [listNames, listNames, k1, k3, k10, k11], fun c => (pass_waiting (g.lists.2 o hm) ey n t c).2.2.2⟩
  · refine .inl ⟨o', a ?_, rfl, rfl, fun _ => rfl⟩
    obtain ⟨-, _, e⟩ | ⟨i, -, o, -, ⟨_, e⟩ | ⟨-, -, -, e⟩⟩ := rest_cases (m := (m.settle s.share.group.profile 1024 b).2) s c <;> rw [e] at ho'
    exacts [ho', close_sub _ _ ho', close_sub _ _ ho']
  · obtain ⟨k, o, e', r⟩ := start_new ey
    rcases List.mem_append.1 (e' ▸ e ▸ ho') with c | c
    · exact .inl ⟨o', a c, rfl, rfl, fun _ => rfl⟩
    · obtain rfl := List.mem_singleton.1 c
      exact .inr ⟨r.1, r.2.1, A, hA, k, r.2.2⟩
  · exact .inl ⟨o', a (closeNamed_sub _ (e ▸ ho')), rfl, rfl, fun _ => rfl⟩

theorem pass_masks {aes s st c r y} {o : Opened} (f : FitList s.share.group.profile s.share.me.val o) (e : o.step aes s st c r = some (.ok y))
    (h3 : Three s.share.group.profile) (z : o.picks.length - o.accept.length = 0) : y.2.1.masks s o.picks.length c = some y.1 := by
  rw [step_past, Proof.Lists.bind_ok] at e
  obtain ⟨t, e0, e⟩ := e
  obtain ⟨-, -, -, ht, -⟩ := toldOf_ok f e0
  obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨a, -, e⟩ := Proof.Lists.bind_ok.1 e
  simp only [withKeys, Opened.due, if_pos h3, z, lt_irrefl, and_false, if_false, Proof.Lists.bind_ok, pure_ok] at e
  obtain ⟨b, e2, x, ex, rfl⟩ := e
  obtain rfl := pure_ok.1 e2
  simpa using drawn_ok.1 ex
/-- What one call leaves of the lists. -/
theorem call_lists {aes s g m'} (f : FitMemory s.share.group.profile s.share.me.val m) (c : Call aes s m g m') : ∀ o' ∈ m'.lists,
    (∃ o ∈ m.lists, o'.waits = o.waits ∧ listNames o = listNames o' ∧ (o.waits → o'.accept = o.accept)) ∨
    (o'.waits = true ∧ o'.accept = [] ∧ s.share.group.profile.late) ∨ o'.waits = false ∧
    ∃ A : party.Approval, A.key = (s.share.group.kid, s.share.group.tr) ∧ o'.mu = bytes A.mu.val ∧ o'.signers = A.signers.val ∧
      (m' = (m.approve s A o'.first).2 ∨ ∃ b, ∃ x ∈ m.sign aes s (some A) b, m' = x.2 ∧ (m.settle s.share.group.profile 1024 b).2.store.FreeCoin o'.coin) := by
  intro o' ho'
  have old (h : o' ∈ m.lists) : ∃ o ∈ m.lists, o'.waits = o.waits ∧ listNames o = listNames o' ∧
      (o.waits → o'.accept = o.accept) := ⟨o', h, rfl, rfl, fun _ => rfl⟩
  cases c with
  | salt b => exact .inl (old (settle_sub _ _ _ ho'))
  | sign A b x e =>
    obtain r | ⟨a, -, A, rfl, r⟩ := sign_lists f x e o' ho'
    exacts [.inl r, .inr (.inr ⟨a, A, r.1, r.2.1, r.2.2.1, .inr ⟨b, x, e, rfl, r.2.2.2⟩⟩)]
  | announce A b x e =>
    obtain r | ⟨a, n, _, h, -⟩ := sign_lists f x e o' ho'
    · exact .inl r
    · exact .inr (.inl ⟨a, n, by by_contra c; rw [if_neg c] at h; cases h⟩)
  | approve A d =>
    obtain e | ⟨k, i, o, -, l, e⟩ := approve_eq (m := m) s A d
    · exact .inl (old (by rwa [e] at ho'))
    · rw [e] at ho'
      rcases List.mem_or_eq_of_mem_set ho' with h | rfl
      · exact .inl (old h)
      · exact .inr (.inr ⟨rfl, A, k, l.2.2.2, l.2.2.1, .inl (by rw [show _ = d from l.2.1])⟩)
  | decline d =>
    obtain e | ⟨i, e⟩ := decline_eq (p := s.share.group.profile) (m := m) d <;> rw [e] at ho'
    exacts [.inl (old ho'), .inl (old (close_sub _ _ ho'))]
  | withdraw => exact .inl (old (List.mem_of_mem_filter ho'))
  | discard => cases ho'
  | take => exact .inl (old ho')
  | verdict => exact .inl (old ho')

abbrev sw (w : Bool) (o : Opened) : Opened := { o with waits := w }
abbrev up (w : Bool) (y : Opened × Bytes) : Opened × Bytes := (sw w y.1, y.2)
theorem inTurn_w {α : Type} {w} {f : Opened → α → Try (Opened × Bytes)} (h : ∀ o x, f (sw w o) x = up w <$> f o x) (o : Opened) (l : List α) :
    (sw w o).inTurn f l = up w <$> o.inTurn f l := by
  suffices ∀ a : Opened × Bytes, (l.foldlM (m := Try) (init := up w a) fun a x => do let b ← f a.1 x; pure (b.1, a.2 ++ b.2)) =
      up w <$> (l.foldlM (m := Try) (init := a) fun a x => do let b ← f a.1 x; pure (b.1, a.2 ++ b.2)) from this (o, [])
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    simp only [List.foldlM_cons, h, map_bind, bind_assoc, bind_map_left, pure_bind]
    congr 1; funext b; exact ih (b.1, a.2 ++ b.2)
section
variable {w : Bool} {aes : Cipher} {s : list.Signer} {m : Store}
theorem pick_w (o : Opened) (i) : (sw w o).pickAt s m i = up w <$> o.pickAt s m i := by
  simp only [Opened.pickAt, map_bind, map_pure]; rfl
theorem two_w (o : Opened) : (sw w o).bodyTwo s m = up w <$> o.bodyTwo s m := by
  simp only [Opened.bodyTwo, map_bind, map_pure]; rfl
theorem three_w (o : Opened) (x) : (sw w o).bodyThree s m x = up w <$> o.bodyThree s m x := by
  simp only [Opened.bodyThree, map_bind, map_pure]; rfl
theorem keepers_w (o : Opened) (x l) : (sw w o).keepers s x l = up w <$> o.keepers s x l := by
  simp only [Opened.keepers, map_bind, map_pure]
  congr 1; funext pad
  split <;> rfl
theorem release_w (o : Opened) (t) : (sw w o).release aes s m t = up w <$> o.release aes s m t := by
  simp only [Opened.release, map_bind]
  congr 1; funext l
  cases l with
  | nil => rfl
  | cons x l =>
    dsimp only
    rw [keepers_w, map_bind, bind_map_left]
    congr 1; funext a
    dsimp only
    rw [inTurn_w three_w, map_bind, bind_map_left]
    rfl
theorem step_w (o : Opened) (c r) : (sw w o).step aes s m c r = (fun y => (y.1, sw w y.2.1, y.2.2)) <$> o.step aes s m c r := by
  rw [step_past, step_past, map_bind]
  congr 1; funext t
  unfold past
  have := inTurn_w (w := w) (pick_w (s := s) (m := m)) { o with shown := if o.steps = 0 then r else o.shown } (List.range' o.picks.length c)
  dsimp only at this ⊢
  rw [this, map_bind, bind_map_left]
  congr 1; funext a
  have z : withKeys s (sw w o) c r (up w a) = ((withKeys s o c r a).1, sw w (withKeys s o c r a).2) := by
    by_cases k : o.accept = [] ∧ 0 < o.due s.share.group.profile c
    · rw [withKeys, withKeys, if_pos k, if_pos (by exact k)]; rfl
    · rw [withKeys, withKeys, if_neg k, if_neg (by exact k)]
  rw [z]
  dsimp only
  split
  · rw [release_w]; simp only [map_bind, bind_map_left, map_pure]; rfl
  · rw [inTurn_w (f := fun o (_ : ℕ) => o.bodyTwo s m) fun o _ => two_w o]; simp only [map_bind, bind_map_left, map_pure]
theorem held_after {o : Opened} {c r y} (f : FitList s.share.group.profile s.share.me.val o) (e : o.step aes s m c r = some (.ok y))
    (n : ¬ o.HoldsBack s.share.group.profile c) (t : o.Tested c r) (hw : o.waits) : ∀ c', y.2.1.HoldsBack s.share.group.profile c' := by
  obtain ⟨-, h3, z, acc⟩ := pass_waiting f e n t hw
  obtain ⟨-, -, -, k4, -, -, -, -, -, -, -, -, -, -, -, k16, -⟩ := keeps_holds aes s m o c r y f e
  have := t.2.1
  have a := f.accept
  rw [if_pos h3] at a
  exact fun c' => ⟨k16 ▸ hw, by rw [Opened.due, if_pos h3, k4, acc]; omega⟩
end
theorem unmoved_holds : Unmoved := fun _ _ _ => ⟨fun _ _ _ _ _ _ _ => rfl, fun _ o c r => step_w o c r⟩

theorem withheld_holds : Withheld := by
  intro aes s m p key f
  refine ⟨fun g m' c => ⟨fun u o' ho' w => ?_, fun late n o' ho' => ?_⟩, fun b ten i hi o ho w x e => ?_,
    fun b => ⟨fun A x e o' ho n => ?_, fun x e o' ho n => ?_, fun o' ho n => ?_, fun o' ho n => ⟨o', settle_sub _ _ _ ho, n, rfl⟩,
      fun o' ho n => ⟨o', List.mem_of_mem_filter ho, n, rfl⟩, fun A x e o' ho n => ?_⟩, fun A d => ?_⟩
  · obtain ⟨o, h, a, -, r⟩ | ⟨-, r, -⟩ | ⟨a, -⟩ := call_lists f c o' ho'
    exacts [(r (a ▸ w)).trans (u o h (a ▸ w)), r, absurd (a.symm.trans w) nofun]
  · obtain ⟨o, h, a, -⟩ | ⟨-, -, l⟩ | ⟨a, -⟩ := call_lists f c o' ho'
    exacts [a ▸ n o h, absurd l late, by simp [a]]
  · obtain ⟨n, -⟩ | ⟨i', hi', o', ho', r⟩ := advance_cases x e
    · exact absurd (n.resolve_left (by omega) i hi) (by rw [show m.lists[i]? = some o from ho]; nofun)
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    obtain rfl : o = o' := Option.some.inj (ho.symm.trans ho')
    obtain ⟨a, t, rfl⟩ | ⟨n, _, k, rfl⟩ | ⟨y, ey, n, t, rfl⟩ := r
    · exact (if_pos ⟨a.2, t⟩).mpr ⟨rfl, rfl⟩
    · exact (if_neg fun c => n ⟨⟨w, c.1⟩, c.2⟩).mpr ⟨k, rfl⟩
    · have fo := f.lists.2 o (List.mem_of_getElem? ho)
      obtain ⟨z, h3, z', r⟩ := pass_waiting fo ey n t w
      exact ⟨z, h3, y.2.1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ho).1, r, pass_masks fo ey h3 z', held_after fo ey n t w⟩
  · obtain ⟨o, h, a, r, -⟩ | ⟨a, -⟩ := sign_lists f x e o' ho
    exacts [⟨o, h, a ▸ n, r⟩, absurd a n]
  · obtain ⟨o, h, a, r, -⟩ | ⟨-, -, _, h, -⟩ := sign_lists f x e o' ho
    exacts [⟨o, h, a ▸ n, r⟩, nomatch h]
  · obtain e | ⟨i, e⟩ := decline_eq (p := p) (m := m) b <;> rw [e] at ho
    exacts [⟨o', ho, n, rfl⟩, ⟨o', close_sub _ _ ho, n, rfl⟩]
  · obtain ⟨o, h, a, r, -⟩ | ⟨-, z, _, ⟨⟩, r⟩ := sign_lists f x e o' ho
    exacts [.inl ⟨o, h, a ▸ n, r⟩, .inr ⟨r.1, r.2.1, r.2.2.1, z, r.2.2.2⟩]
  · obtain e | ⟨k, i, o, ho, l, e⟩ := approve_eq (m := m) s A d <;> simp only [e]
    · rw [if_neg nofun]; trivial
    · rw [if_pos trivial]; exact ⟨k, i, o, ho, l, rfl⟩

theorem declines_holds : Declines := by
  intro s m d p j x f
  refine ⟨?_, ?_, fun A => (approve_fit f s A d).symm, fun c => ?_, fun i hi o ho => ?_⟩
  · obtain e | ⟨i, e⟩ := decline_eq (p := p) (m := m) d <;> rw [e]
    exacts [Fol.follows (.refl _), Fol.follows (close_never f i)]
  · obtain e | ⟨i, e⟩ := decline_eq (p := p) (m := m) d <;> rw [e]
    exacts [f, (close_fit f i 16).1]
  · have : m.lists.findIdx? (·.first = d) = none := by simpa [List.findIdx?_eq_none_iff] using c
    simp [x, Memory.decline, this]
  · have e : x = (decide (o.accept = []), m.close p i 16) := by
      simp only [x, Memory.decline, show m.lists.findIdx? (·.first = d) = some i from hi, Option.bind_some, show m.lists[i]? = some o from ho, Option.map_some]
    rw [e]
    refine ⟨by simp, fun n y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    have l := (f.lists.2 o (List.mem_of_getElem? ho)).picks.2.1
    have h := (spends_holds (fun _ _ => default) s m f n).1 i 16 o ho (o.positions[k], k) (List.mem_zipIdx_iff_getElem?.2 (by simp))
    exact ⟨h.1.trans (if_pos (by omega)), fun t => (h.2 t).trans (if_pos (by omega))⟩

end Refine.Frazil.Holder
