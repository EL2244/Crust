import HelpersCores.Proof.Extra
/-! # The acts that stay, and the steps of a batch -/
noncomputable section
namespace HelpersCores
open Classical Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Block Name Hold View Request)
open NunatakCores.Plain (Widths Ask Seen Safe Inv truly chalOf Act Runs vault)
variable {p : Profile} {Γ : Parties} {L : Locks} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p Γ} {c : Cells Γ L} {s : Seen p} {V : Vault p}

theorem Extra.decay (e : Extra ω g key B s) {st k ph} (hs : ∀ l n, st l n = B.status l n ∨ B.status l n = .joined ∧ st l n = .failed)
    (hk : ∀ l y, B.kept l y = none ∨ B.kept l y = some .spent ∨ B.kept l y = some .dropped → k l y = none ∨ k l y = some .spent ∨ k l y = some .dropped)
    (hp : ∀ l a x, ph l a = some x → B.phase l a = some x) : Keeps B s { B.toBook with status := st, kept := k, phase := ph } s where
  idle l n h := by show st l n ≠ _; rcases hs l n with z | ⟨-, z⟩ <;> simp [z, h]
  taken l n h := by
    replace h : st l n = _ := h
    rcases hs l n with z | ⟨-, z⟩
    exacts [.inl (z ▸ h), by simp [z] at h]
  phase j a x v h := .inl (hp j a _ h)
  dead a j y _ h := ⟨by show st j _ = _; rcases hs j y.batch with z | ⟨z, -⟩; exacts [z.trans h.1, by simp [h.1] at z], hk j y h.2⟩
  shut l n r y a h w := e.shut l n r y a h (by
    replace w : st l n = _ ∨ st l n = _ := w
    rcases hs l n with z | ⟨z, -⟩
    exacts [by rwa [z] at w, .inl z])
theorem mark_dead (B : NunatakCores.Plain.Book p Γ) (j P k) (h : ∀ y, P y → k = .dropped ∨ k = .spent ∨ B.kept j y = some .free ∨ ∃ a, B.kept j y = some (.bound a)) (l y)
    (d : B.kept l y = none ∨ B.kept l y = some .spent ∨ B.kept l y = some .dropped) :
    (B.mark j P k).kept l y = none ∨ (B.mark j P k).kept l y = some .spent ∨ (B.mark j P k).kept l y = some .dropped := by
  rw [NunatakCores.Plain.Book.mark_kept]; split_ifs with e
  · obtain ⟨rfl, e⟩ := e
    rcases h y e with rfl | rfl | u | ⟨_, u⟩ <;> simp_all
  · exact d
theorem Extra.close (e : Extra ω g key B s) (j a) : Keeps B s (B.toBook.close j a) s :=
  e.decay (st := B.status) (k := (B.toBook.close j a).kept) (ph := (B.toBook.close j a).phase) (fun _ _ => .inl rfl)
    (mark_dead _ j _ _ fun _ u => .inr (.inr (.inr ⟨a, u⟩))) fun l a' x h => by
      rw [NunatakCores.Plain.Book.close, NunatakCores.Plain.Book.setPhase_phase] at h
      split_ifs at h; exact h
theorem Whole.close (i : Whole ω Q g key B c s V) (j a) : Whole ω Q g key (B.base (·.close j a)) c s V := i.keeps (i.base.close j a) (i.extra.close j a)
theorem Extra.drop (e : Extra ω g key B s) (j P) : Keeps B s (B.toBook.mark j P .dropped) s :=
  e.decay (st := B.status) (k := (B.toBook.mark j P .dropped).kept) (ph := B.phase) (fun _ _ => .inl rfl) (mark_dead _ j _ _ fun _ _ => .inl rfl)
    fun _ _ _ => id

/-- What an act of `NunatakCores/Plain` keeps. -/
def Kept' (ω : Widths) (Q : ℕ) (key : Key) (B : Book p Γ) (s : Seen p) (V : Vault p) {β : Type} (o : β × NunatakCores.Plain.Book p Γ) (s' : Seen p) (V' : Vault p) : Prop :=
  Keeps B s o.2 s' ∧ ∀ a, Safe ω Q key (.release a) s V → Safe ω Q key (.release a) s' V'
theorem Whole.still (i : Whole ω Q g key B c s V) {β : Type} (b : β) : Kept' ω Q key B s V (b, B.toBook) s V := ⟨{ shut := i.extra.shut }, fun _ => id⟩
theorem held_mark {P : Item p → Prop} {k y a} (h : s.hold y = .held a) (n : ¬ P y) : (s.mark P k).hold y = .held a := (if_neg n).trans h

theorem Whole.stays (ok : Γ.Ok) (i : Whole ω Q g key B c s V) {n r} (hr : B.At n r) (x : Act p Γ) (hx : Stays x) :
    After ω Q g key (Kept' ω Q key B s V) (B.toBook.act ω g Q key.pub n r x) s V := by
  have shut := i.extra.shut
  have spoilt {y} (h1 : n ∈ B.spoiled) (h2 : r.Has n y) (a j) : y ∉ B.spentFor a j := by
    obtain ⟨r', u, v, w⟩ := i.base.sound.spoiled n h1
    cases hr.unique u; exact i.unspent ok hr v w h2 a j
  cases x with
  | join | pass | spoil | hear | openBlock | tell | openNonce | finish => exact hx.elim
  | fail j =>
    simp only [NunatakCores.Plain.Book.act, After.ite_iff]
    refine ⟨fun h => ⟨i.extra.decay (st := ((B.toBook.mark j (B.kept j · = some (.locked n)) .dropped).setStatus j n .failed).status)
      (k := (B.toBook.mark j (B.kept j · = some (.locked n)) .dropped).kept) (ph := B.phase) (fun l m => ?_)
      (mark_dead _ j _ _ fun _ _ => .inl rfl) fun _ _ _ => id, fun _ => id⟩, fun _ => i.still _⟩
    rw [NunatakCores.Plain.Book.setStatus_status]; split_ifs with e
    exacts [.inr ⟨e.1 ▸ e.2 ▸ h, rfl⟩, .inl rfl]
  | close k j => exact ⟨i.extra.close j _, fun _ => id⟩
  | nonce k v v' U =>
    simp only [NunatakCores.Plain.Book.act, After.ite_iff]
    exact ⟨fun _ h o ho => ⟨{
      made := fun _ => Or.inr, shut, read := fun _ _ _ => s.read_stays h.1 o.1
      held := fun _ _ _ _ e => held_mark (P := (· = .nonce (n, k))) e (by rintro rfl; simp [h.1.1] at e) }, fun _ u => safe_note i.base u h.1 ho⟩, fun _ => i.still _⟩
  | early k v =>
    simp only [NunatakCores.Plain.Book.act, After.ite_iff]
    exact ⟨fun _ h o ho => ⟨{
      made := fun _ => Or.inr, shut, read := fun _ _ _ => s.read_stays h.1 o.1
      held := fun _ _ _ _ e => held_mark (P := (· = .nonce (n, k))) e (by rintro rfl; simp [show s.hold _ = _ from h.1] at e) }, fun _ u => safe_note i.base u h.1 ho⟩, fun _ => i.still _⟩
  | arc k v U =>
    simp only [NunatakCores.Plain.Book.act, After.ite_iff]
    exact ⟨fun _ h o ho => ⟨{ shut }, fun _ u => safe_note i.base u h.1 ho⟩, fun _ => i.still _⟩
  | block k b v =>
    simp only [NunatakCores.Plain.Book.act, After.ite_iff]
    exact ⟨fun _ h o ho => ⟨{
      made := fun _ => Or.inr, shut, read := fun _ _ _ => s.read_stays h.1 o.1
      held := fun _ _ _ _ e => held_mark (P := (· = .block ((n, k), b))) e (by rintro rfl; simp [show s.hold _ = _ from h.1] at e) }, fun _ u => safe_note i.base u h.1 ho⟩, fun _ => i.still _⟩
  | enter k =>
    simp only [NunatakCores.Plain.Book.act, After.ite_iff]
    exact ⟨fun u h o ho => ⟨{
      shut, read := fun _ _ _ => s.read_stays h.1 o.1
      held := fun a j y hy e => held_mark e fun z => i.unspent ok hr u.1 (fun l z => i.base.sound.entered_of_passed hr z u.2.2.1 u.2.2.2.1)
        (Request.Names.has ⟨u.2.2.1, z⟩) a j hy }, fun _ u => safe_note i.base u h.1 ho⟩, fun _ => i.still _⟩
  | round k ν =>
    simp only [NunatakCores.Plain.Book.act]
    split
    next own arc h1 h2 =>
      simp only [After.ite_iff]
      refine ⟨fun u => ⟨{ shut, rounds := fun a κ e => ?_ }, fun _ => id⟩, fun _ => i.still _⟩
      exact (update_of_ne (by rintro rfl; simp [u.1] at e) ..).trans e
    next => exact i.still _
  | showNonce m =>
    simp only [NunatakCores.Plain.Book.act, After.ite_iff]
    exact ⟨fun u h o ho => ⟨{
      shut, read := fun _ _ _ => s.read_stays h.1 o.1
      held := fun a j y hy e => held_mark e (by rintro rfl; exact spoilt u.1 u.2.1 a j hy) }, fun _ u => safe_note i.base u h.1 ho⟩, fun _ => i.still _⟩
  | showBlock m =>
    simp only [NunatakCores.Plain.Book.act, After.ite_iff]
    exact ⟨fun u h o ho => ⟨{
      shut, read := fun _ _ _ => s.read_stays h.1 o.1
      held := fun a j y hy e => held_mark e (by rintro rfl; exact spoilt u.1 u.2.1 a j hy) }, fun _ u => safe_note i.base u h.1 ho⟩, fun _ => i.still _⟩
  | showAttempt k =>
    simp only [NunatakCores.Plain.Book.act, After.ite_iff]
    refine ⟨fun u h o ho => ⟨{
      shut, read := fun _ _ _ => s.read_stays h.1 o.1
      held := fun a j y hy e => held_mark e fun z => spoilt u.1 (Request.Names.has (i := k) ?_) a j hy }, fun _ u => safe_note i.base u h.1 ho⟩, fun _ => i.still _⟩
    obtain ⟨r', x, d, -⟩ := i.base.sound.entered _ u.2.1
    cases hr.unique x
    exact ⟨d, i.base.linked.plan _ r u.2.1 hr ▸ z⟩
  | top k j msg =>
    simp only [NunatakCores.Plain.Book.act]
    split
    next v κ h1 h2 =>
      have fresh := (i.base.sound.ready (a := (n, k)) h1 hr).2.2.1
      have keeps (T S) {s' : Seen p} (e : s'.hold = s.hold) : Keeps B s { B.toBook.topped j (n, k) msg with truth := T, signed := S } s' := {
        shut, held := fun _ _ _ _ u => by rwa [e], read := fun _ _ _ u => by rwa [e]
        tops := fun a l m u => ((B.toBook.topped_tops ..).trans (if_neg (by rintro ⟨rfl, rfl⟩; simp [fresh] at u))).trans u
        phase := fun l a x w u => by
          replace u : (B.toBook.setPhase j (n, k) (some (.topped, { msg }))).phase l a = _ := u
          rw [NunatakCores.Plain.Book.setPhase_phase] at u
          split_ifs at u with z
          · obtain ⟨rfl, rfl⟩ := z; cases u
            refine .inr ⟨by_contra fun z => ?_, nofun⟩
            obtain ⟨w, z⟩ := Option.ne_none_iff_exists'.1 z
            cases (i.extra.replies _ _ w z).2.2 _ _ h1
          · exact .inl u }
      simp only [After.ite_iff]
      exact ⟨fun _ safe o ho => ⟨keeps _ _ rfl, fun _ u => safe_note i.base u safe.1 ho⟩, fun _ => ⟨keeps _ _ rfl, fun _ => id⟩⟩
    next => exact i.still _
theorem Whole.lifted (i : Whole ω Q g key B c s V) {β : Type} {x : NunatakCores.Plain.Asker p (β × NunatakCores.Plain.Book p Γ)}
    (h : Runs ω Q g key (fun o s V => Inv ω Q g key o.2 s V) x s V) (h' : After ω Q g key (Kept' ω Q key B s V) x s V) :
    Goes ω Q g key (fun o c s V => Whole ω Q g key o.2 c s V) (B.lift x) c s V :=
  (Goes.map_iff ..).2 (Goes.of_runs ((After.and h h').mono fun _ _ _ u => i.keeps u.1 u.2.1 u.2.2))

theorem Whole.propose (i : Whole ω Q g key B c s V) (r₀ : Request p Γ) : Keeps B s { B.toBook with requests := B.requests ++ [r₀] } s where
  «at» n r e := (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
  shut l n r y a h w := by
    obtain ⟨r', e, -⟩ := i.base.sound.joined l n w.ne_idle
    cases h.unique ((List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e)
    exact i.extra.shut l n r y a e w

theorem Whole.vouch (i : Whole ω Q g key B c s V) {n r j} (hr : B.At n r) (h1 : j ∈ Γ.honest r.crew) (h2 : B.status j n = .idle)
    (h3 : ∀ i i' y, r.Names n i y → r.Names n i' y → i = i') (h4 : ∀ y, r.Carries y → B.Holds j r.crew y) : Whole ω Q g key (B.vouch n r j) c s V := by
  let Ends (a : Name) := ∃ y, r.Carries y ∧ B.kept j y = some (.bound a)
  let k := (B.toBook.mark j (fun y => ∃ a, Ends a ∧ B.kept j y = some (.bound a)) .free).kept
  let ph := update B.phase j fun a => if Ends a then none else B.phase j a
  have kept (l y) : k l y = if l = j ∧ ∃ a, Ends a ∧ B.kept j y = some (.bound a) then some .free else B.kept l y := B.toBook.mark_kept ..
  have phase {l a x} (e : ph l a = some x) : B.phase l a = some x ∧ (l = j → ¬ Ends a) := by
    by_cases z : l = j
    · subst z; simp only [ph, update_self] at e; split_ifs at e with u; exact ⟨e, fun _ => u⟩
    · exact ⟨by simpa only [ph, update_of_ne z] using e, fun u => absurd u z⟩
  have base := i.base.decay (st := B.status) (k := k) (ph := ph) (fun _ _ => .inl rfl) (fun l y => by
      rw [kept]; split_ifs with e
      exacts [by obtain ⟨rfl, a, -, e⟩ := e; exact .inr (.inr (.inr ⟨a, e, rfl⟩)), .inl rfl])
    (fun l y m => by rw [kept]; split_ifs; exacts [nofun, i.base.sound.locked l y m]) fun l a x e => ⟨(phase e).1, fun y hy => by
      rw [kept, if_neg, hy]
      rintro ⟨rfl, a', u, w⟩
      cases hy.symm.trans w; exact (phase e).2 rfl u⟩
  have joined := base.join hr h1 h2 h3 fun y hy => ⟨by
      show k j y = _
      rw [kept]; split_ifs with e
      · rfl
      · exact (h4 y hy).1.resolve_right fun ⟨a, u⟩ => e ⟨rfl, a, ⟨y, hy, u⟩, u⟩, (h4 y hy).2⟩
  let B₁ : NunatakCores.Plain.Book p Γ := { B.toBook with status := B.status, kept := k, phase := ph }
  have st (l m) : ((B₁.mark j r.Carries (.locked n)).setStatus j n .joined).status l m = if l = j ∧ m = n then .joined else B.status l m :=
    NunatakCores.Plain.Book.setStatus_status ..
  have alive {y} (hy : r.Carries y) (d : B.Dead j y) : False := by rcases (h4 y hy).1 with u | ⟨_, u⟩ <;> simpa [u] using d.2
  refine i.keeps (B' := (B₁.mark j r.Carries (.locked n)).setStatus j n .joined) joined {
    idle := fun l m e => by rw [st]; split_ifs <;> simp [e]
    taken := fun l m e => by rw [st] at e; split_ifs at e; exact .inl e
    phase := fun l a x v e => .inl (phase e).1
    dead := fun a l y _ d => ⟨by rw [st, if_neg (by rintro ⟨rfl, e⟩; simp [← e, d.1] at h2)]; exact d.1, ?_⟩
    shut := fun l m r' y a u w z => ?_ }
  · have : ((B₁.mark j r.Carries (.locked n)).setStatus j n .joined).kept l y = k l y :=
      (B₁.mark_kept ..).trans (if_neg (by rintro ⟨rfl, e⟩; exact alive e d))
    rw [this]
    exact mark_dead B.toBook j (fun y => ∃ a, Ends a ∧ B.kept j y = some (.bound a)) .free (fun _ ⟨a, _, u⟩ => .inr (.inr (.inr ⟨a, u⟩))) l y d.2
  · simp only [NunatakCores.Plain.Book.Pending, st] at w
    split_ifs at w with e
    · obtain ⟨rfl, rfl⟩ := e
      cases hr.unique u
      intro hy
      have d := (i.extra.spent a l y hy).2.1
      rcases z with z | z
      · have := d.1; rw [z.batch, h2] at this; cases this
      · exact alive z d
    · exact i.extra.shut l m r' y a u w z

theorem Whole.take (ok : Γ.Ok) (i : Whole ω Q g key B c s V) {n r j} (hr : B.At n r) (h0 : n ∈ B.passed) (h1 : B.status j n = .joined) :
    Whole ω Q g key (B.base (·.pass n r j)) c s V := by
  obtain ⟨r', x, -, a1, a2, a3⟩ := i.extra.passed n h0
  cases hr.unique x
  have st (l m) : (B.toBook.pass n r j).status l m = if l = j ∧ m = n then .passed else B.status l m := NunatakCores.Plain.Book.setStatus_status ..
  refine i.keeps (B' := B.toBook.pass n r j) (i.base.pass ok hr h1 a1 a2 a3) {
    idle := fun l m e => by rw [st]; split_ifs <;> simp [e]
    taken := fun l m e => by rw [st] at e; split_ifs at e with u; exacts [.inr (u.2 ▸ h0), .inl e]
    phase := fun l a x v e => ?_
    dead := fun a l y hy d => ⟨by rw [st]; split_ifs; exacts [rfl, d.1], ?_⟩
    shut := fun l m r' y a u w => i.extra.shut l m r' y a u (by
      simp only [NunatakCores.Plain.Book.Pending, st] at w; split_ifs at w; exacts [by simp at w, w]) }
  · by_cases z : l = j
    · subst z
      simp only [NunatakCores.Plain.Book.pass, update_self] at e
      split_ifs at e with u
      · cases e
        exact .inr ⟨by_contra fun z => by simpa [u.1, h1] using i.replied z, nofun⟩
      · exact .inl e
    · exact .inl ((congrFun (update_of_ne z ..) a).symm.trans e)
  · have : (B.toBook.pass n r j).kept l y = B.kept l y := by
      by_cases z : l = j
      · subst z
        have no (u : r.Has n y) : False := i.extra.shut l n r y a hr (.inl h1) u hy
        simp only [NunatakCores.Plain.Book.pass, update_self]
        rw [dif_neg fun ⟨_, _, u⟩ => no u.has, if_neg fun u => no (u.elim .inl fun u => i.base.sound.locks l y n r u hr)]
      · exact congrFun (update_of_ne z ..) y
    rw [this]; exact d.2

theorem Whole.pass (i : Whole ω Q g key B c s V) {n r} (hr : B.At n r) (h1 : B.On n r) (h2 : n ∉ B.spoiled) (h3 : ∀ y, r.New n y → y ∈ B.made)
    (h4 : ∀ i < r.size, B.rounds (n, i) ≠ none) : Whole ω Q g key { B with passed := insert n B.passed } c s V :=
  ⟨i.base, { i.extra with
    taken := fun l m e => .inr (i.extra.taken l m e)
    passed := by rintro m (rfl | e); exacts [⟨r, hr, h1, h2, h3, h4⟩, i.extra.passed m e] }, i.ripe.later fun _ => id⟩
theorem Whole.spoil (i : Whole ω Q g key B c s V) {n r} (hr : B.At n r) (h1 : B.On n r) (h2 : n ∉ B.passed) :
    Whole ω Q g key { B with spoiled := insert n B.spoiled } c s V :=
  i.keeps (i.base.spoil hr h1 fun j e => h2 (i.extra.taken j n e))
    { shut := i.extra.shut, spoiled := by rintro m (rfl | e); exacts [.inr h2, .inl e] }
end HelpersCores
