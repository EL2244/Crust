import Nunatak.Engine.Keygen.Proof.Bind.Step
/-! # What holds of all runs of the game, and the binding on all draws -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
variable {G : FieldQ} {κ : Kem} {Yb Y α : Type} {L : ℕ}
variable (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ)

/-- What a delivery's step gives. -/
def Gives (st : PState G κ) (cs : Party → κ.Coins) (i : Party) (ok : Prop)
    (y : Option (Sent G κ) × Option (Outbox G κ × PState G κ)) : Prop :=
  Acts c st i y ∧ (st.stage = 0 → y = (some (plain c i (zeroth st cs).1), some (zeroth st cs))) ∧
    (st.stage = 2 → ¬ ok → y = (none, none))
variable [Fintype Yb] [Nonempty Yb] in
theorem moves_spec (s : Runs G κ Yb L) (r i bad peer d src xs) :
    Leaves (Gives c (r.run.party i) (r.run.coins i) i (Checks c s r i d src))
      (moves c C nm Mac F expandA s r i bad peer d src xs) := by
  refine leaves_and (leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => act_spec ..)
    (leaves_and ?_ ?_)
  · by_cases h : (r.run.party i).stage = 0
    · rw [moves, if_neg (by omega), if_pos (by omega), pure_bind, act_zero c C nm Mac F expandA _ h]
      exact fun _ => rfl
    · exact leaves_all (fun _ e => absurd e h) _
  · by_cases h : (r.run.party i).stage = 2 ∧ ¬ Checks c s r i d src
    · rw [moves, if_pos (.inr h.1), given, if_neg (by omega), if_neg h.2]
      exact fun _ _ => rfl
    · exact leaves_all (fun _ e e' => absurd ⟨e, e'⟩ h) _
/-- The run with party `i` marked as opened. -/
def openAt (r : Run G κ Y) (i : Party) : Run G κ Y := { r with note := { r.note with opened := update r.note.opened i true } }
/-- The run after a delivery. -/
def nextRun (s : List (Run G κ Y)) (r : Run G κ Y) (i : Party) (bad : Option (Msg G κ)) (peer : Option (Hello κ)) (d : Str64)
    (src : Option ℕ) (o : Option (Sent G κ)) (u : Keygen.Run G κ Y) (g : Option Str64) : Run G κ Y :=
  ⟨u, noteAfter c i bad peer src o (r.run.party i).stage (Checks c s r i d src) r.note g⟩
/-- One answer of the honest parties, whose new runs have draws in `W`. -/
inductive Next (W : Draws κ → Prop) (s : List (Run G κ Y)) : List (Run G κ Y) → Prop
  | still : Next W s s
  | start (ρ w) : W w → Next W s (s ++ [⟨started ρ w, blank ρ⟩])
  | deliver {k r i} (bad peer d src y g) : s[k]? = some r → i ≠ c → ¬ (r.run.party i).done →
      Gives c (r.run.party i) (r.run.coins i) i (Checks c s r i d src) y →
      Next W s (s.set k (nextRun c s r i bad peer d src y.1 (r.run.after i (r.run.party i).stage y.2) g))
  | opens {k r} (i) : s[k]? = some r → Next W s (s.set k (openAt r i))
variable [Fintype Yb] [Nonempty Yb] in
theorem host_next {new : Runs G κ Yb L → OProg G κ (Draws κ)} {W : Draws κ → Prop} {s : Runs G κ Yb L} (h : Leaves W (new s)) (x) :
    Leaves (fun y => Next c W s y.2) (hostOn c C nm Mac F expandA dg new x s) := by
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact fun _ => .still
  · exact leaves_map _ (leaves_mono h fun w hw => .start ρ w hw)
  · simp only [hostOn]
    rcases e : s[k]? with _ | r
    · exact .still
    dsimp only
    split
    · exact .still
    next n =>
    refine leaves_bind (moves_spec c C nm Mac F expandA s r i bad peer d src xs) fun y hy => ?_
    rw [mark_eq, Functor.map_map]
    exact leaves_map _ (leaves_all (fun g => .deliver bad peer d src y g e (fun a => n (.inl a)) (fun a => n (.inr a)) hy) _)
  iterate 3 exact .still
  simp only [hostOn]
  rcases e : s[k]? with _ | r
  · exact .still
  dsimp only
  split
  · exact .still
  · exact .opens i e
variable {c}
theorem Acts.moved {r : Keygen.Run G κ Y} {i : Party} {y} (h : Acts c (r.party i) i y) (m : ℕ) : Moved r (r.after i m y.2) i :=
  moved_after r i m fun x hx => by
    rcases h with rfl | ⟨z, out, st', rfl, f, -⟩ <;> cases hx
    exact f.2.1
theorem openAt_grows (r : Run G κ Y) (i : Party) : Grows r.note (openAt r i).note := by
  refine { Grows.refl r.note with opened := fun j h => ?_ }
  show update r.note.opened i true j = true
  by_cases e : j = i
  · rw [e, update_self]
  · rwa [update_of_ne e]
theorem tidy_start (ρ : Roles) (w : Draws κ) : Tidy (⟨started ρ w, blank ρ⟩ : Run G κ Y) :=
  fun _ _ => ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
/-- Each run of `s` is in `s'` at its place, with a note that has grown. -/
def More (s s' : List (Run G κ Y)) : Prop := ∀ (m : ℕ) r, s[m]? = some r → ∃ r', s'[m]? = some r' ∧ Grows r.note r'.note
theorem More.refl (s : List (Run G κ Y)) : More s s := fun _ r h => ⟨r, h, .refl _⟩
theorem more_append (s l : List (Run G κ Y)) : More s (s ++ l) := fun _ r h =>
  ⟨r, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h], .refl _⟩
theorem more_set {s : List (Run G κ Y)} {k : ℕ} {r r' : Run G κ Y} (e : s[k]? = some r) (g : Grows r.note r'.note) :
    More s (s.set k r') := fun m u h => by
  by_cases a : k = m
  · subst a
    obtain rfl : r = u := Option.some.inj (e.symm.trans h)
    exact ⟨r', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, g⟩
  · exact ⟨u, (List.getElem?_set_ne a).trans h, .refl _⟩
theorem Next.tidy {W} {s s' : List (Run G κ Y)} (h : Next c W s s') (t : ∀ r ∈ s, Tidy r) : (∀ r ∈ s', Tidy r) ∧ More s s' := by
  cases h with
  | still => exact ⟨t, .refl s⟩
  | start ρ w _ => exact ⟨fun r hr => (List.mem_append.1 hr).elim (t r) fun a => List.mem_singleton.1 a ▸ tidy_start ρ w,
      more_append _ _⟩
  | deliver bad peer d src y g e hi live hy =>
    have tr := t _ (List.mem_of_getElem? e)
    exact ⟨fun u hu => (List.mem_or_eq_of_mem_set hu).elim (t u) fun a => a ▸ tr.next c bad peer src y.1 live (hy.1.moved _) _ g,
      more_set e (noteAfter_grows c bad peer src y.1 (tr _ fun x => live (.inl x)) _ g)⟩
  | @opens k r i e =>
    have tr : Tidy (openAt r i) := t r (List.mem_of_getElem? e)
    exact ⟨fun u hu => (List.mem_or_eq_of_mem_set hu).elim (t u) fun a => a ▸ tr, more_set e (openAt_grows ..)⟩

variable (c) in
/-- What holds of party `j` of a run. -/
structure Good (r : Run G κ Y) (j : Party) : Prop where
  me : (r.run.party j).me = j
  gate : (r.note.passed j).isSome ∨ (r.run.party j).stage ≤ 2 ∧ (r.run.party j).kept = none
  fresh : ∀ h, r.note.own j = some h → h.1 = (r.run.party j).fresh
  sent : 1 ≤ (r.run.party j).stage → (r.note.own j).isSome
  mine : (r.note.digest j).isSome → r.note.own j = some (r.note.heard j j)
  peer : ∀ h, r.note.peer j = some h → r.note.heard j (third j c) = h
variable (c) in
/-- A check that passed met two equal digests. -/
def Met (s : List (Run G κ Y)) (r : Run G κ Y) (j : Party) : Prop := ∀ a, r.note.passed j = some a →
  j ≠ c ∧ ∃ r' g, s[a]? = some r' ∧ r.note.digest j = some g ∧ r'.note.digest (third j c) = some g
variable (c) in
/-- What holds of all runs. -/
def Inv (s : List (Run G κ Y)) : Prop := ∀ r ∈ s, Tidy r ∧ ∀ j, Good c r j ∧ Met c s r j
theorem Met.more {s s' : List (Run G κ Y)} {r : Run G κ Y} {j : Party} (h : Met c s r j) (m : More s s') : Met c s' r j :=
  fun a ha => let ⟨n, u, g, e, x, y⟩ := h a ha; let ⟨u', e', gr⟩ := m a u e; ⟨n, u', g, e', x, (gr.digest _ g y).1⟩
theorem own_zero {i : Party} (hi : i ≠ c) {st : PState G κ} (me : st.me = i) (cs : Party → κ.Coins) :
    helloOf (((some (plain c i (zeroth st cs).1)).bind (· c)).bind Sum.getLeft?) = some (hello i st.fresh cs) := by
  rw [Option.bind_some, plain_left c hi hi.symm]
  simp only [zeroth, me, if_neg hi.symm, helloOf]
theorem Good.next {s : List (Run G κ Y)} {r : Run G κ Y} {i : Party} (hi : i ≠ c) {bad peer d src y g}
    (bl : Blank (r.run.party i).stage r.note i) (hy : Gives c (r.run.party i) (r.run.coins i) i (Checks c s r i d src) y) (j : Party) (h : Good c r j) :
    Good c (nextRun c s r i bad peer d src y.1 (r.run.after i (r.run.party i).stage y.2) g) j := by
  by_cases e : j = i
  swap
  · obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := noteAfter_ne c bad peer src y.1 e (r.run.party i).stage (Checks c s r i d src) r.note g
    have p := (hy.1.moved (r.run.party i).stage).2 j e
    constructor <;> simp only [nextRun, a₁, a₂, a₃, a₄, a₅, p]
    exacts [h.me, h.gate, h.fresh, h.sent, h.mine, h.peer]
  subst e
  obtain ⟨n₁, n₂, -⟩ := third_facts j c hi
  have base : let st := (r.run.after j (r.run.party j).stage y.2).party j
      st.me = j ∧ st.fresh = (r.run.party j).fresh ∧ (y = (none, none) ∧ st.stage = (r.run.party j).stage ∧
        st.kept = (r.run.party j).kept ∨ y ≠ (none, none) ∧ st.stage = (r.run.party j).stage + 1 ∧
          ((r.run.party j).stage ≤ 1 → st.kept = (r.run.party j).kept)) := by
    rcases hy.1 with rfl | ⟨z, out, st', rfl, f, k⟩ <;> simp only [Run.after, update_self]
    · exact ⟨h.me, rfl, .inl ⟨trivial, rfl, rfl⟩⟩
    · exact ⟨f.1.1.trans h.me, f.1.2.2.1, .inr ⟨by simp, f.2.1, fun l => (k l).1⟩⟩
  obtain ⟨me, fr, st⟩ := base
  have gate := h.gate
  unfold nextRun noteAfter
  split_ifs with a b e
  · have ow := h.sent a.ge
    refine ⟨me, gate.imp_right fun x => ?_, fun z hz => (h.fresh z hz).trans fr.symm, fun _ => ow, fun _ => ?_, fun z hz => ?_⟩
    · rcases st with st | st
      exacts [⟨st.2.1.le.trans x.1, st.2.2.trans x.2⟩, ⟨by dsimp only; omega, (st.2.2 a.le).trans x.2⟩]
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ow
      simp [hears, hz]
    · simp only [update_self] at hz
      simp [hears, hz, n₁, n₂]
  · have y0 := hy.2.1 b
    have ow : update r.note.own j (helloOf ((y.1.bind (· c)).bind Sum.getLeft?)) j =
        some (hello j (r.run.party j).fresh (r.run.coins j)) := by rw [update_self, y0]; exact own_zero hi h.me _
    refine ⟨me, gate.imp_right fun x => ?_, fun z hz => ?_, fun _ => by dsimp only; rw [ow]; rfl, fun x => ?_, h.peer⟩
    · rcases st with st | st
      exacts [⟨st.2.1.le.trans x.1, st.2.2.trans x.2⟩, ⟨by dsimp only; omega, (st.2.2 (by omega)).trans x.2⟩]
    · obtain rfl := Option.some.inj (ow.symm.trans hz)
      exact fr.symm
    · simp [(bl.2.1 (by omega)).2] at x
  · refine ⟨me, .inl ?_, fun z hz => (h.fresh z hz).trans fr.symm, fun _ => h.sent (by omega), h.mine, h.peer⟩
    have := e.2.2
    rcases src with _ | a
    · cases this
    · simp
  · refine ⟨me, gate.imp_right fun x => ?_, fun z hz => (h.fresh z hz).trans fr.symm, fun _ => h.sent (by omega), h.mine, h.peer⟩
    rcases st with st | st
    · exact ⟨st.2.1.le.trans x.1, st.2.2.trans x.2⟩
    · exact absurd (hy.2.2 (by omega) fun k => e ⟨by omega, k⟩) st.1
theorem Met.next {s : List (Run G κ Y)} {r : Run G κ Y} {i : Party} (hi : i ≠ c) (bl : Blank (r.run.party i).stage r.note i)
    (bad peer d src o u g) (j : Party) (h : Met c s r j) : Met c s (nextRun c s r i bad peer d src o u g) j := by
  have gr := noteAfter_grows c bad peer src o bl (Checks c s r i d src) g
  intro a ha
  by_cases old : r.note.passed j = some a
  · obtain ⟨n, u', x, e, y, z⟩ := h a old
    exact ⟨n, u', x, e, (gr.digest j x y).1, z⟩
  by_cases e : j = i
  swap
  · exact absurd ((noteAfter_ne c bad peer src o e _ _ _ g).2.2.2.2.symm.trans ha) old
  subst e
  unfold nextRun noteAfter at ha ⊢
  split_ifs at ha ⊢ with x y z
  iterate 2 exact absurd ha old
  swap; exact absurd ha old
  obtain rfl : src = some a := (update_self j src r.note.passed).symm.trans ha
  obtain ⟨u', e, e'⟩ := Option.bind_eq_some_iff.1 z.2.2
  exact ⟨hi, u', d, e, z.2.1, e'⟩
theorem Next.inv {W} {s s' : List (Run G κ Y)} (h : Next c W s s') (t : Inv c s) : Inv c s' := by
  obtain ⟨ti, m⟩ := h.tidy fun r hr => (t r hr).1
  have old : ∀ r ∈ s, ∀ j, Good c r j ∧ Met c s' r j := fun r hr j => ⟨((t r hr).2 j).1, ((t r hr).2 j).2.more m⟩
  refine fun u hu => ⟨ti u hu, ?_⟩
  cases h with
  | still => exact old u hu
  | start ρ w _ =>
    refine (List.mem_append.1 hu).elim (old u) fun a j => ?_
    rw [List.mem_singleton.1 a]
    exact ⟨⟨rfl, .inr ⟨Nat.zero_le _, rfl⟩, nofun, nofun, nofun, nofun⟩, nofun⟩
  | @deliver k r i bad peer d src y g e hi live hy =>
    refine (List.mem_or_eq_of_mem_set hu).elim (old u) fun a j => ?_
    have tr := t r (List.mem_of_getElem? e)
    have bl := tr.1 i fun x => live (.inl x)
    rw [a]
    exact ⟨(tr.2 j).1.next hi bl hy j, ((tr.2 j).2.next hi bl bad peer d src _ _ g j).more m⟩
  | @opens k r i e =>
    refine (List.mem_or_eq_of_mem_set hu).elim (old u) fun a j => ?_
    obtain ⟨x, y⟩ := old r (List.mem_of_getElem? e) j
    rw [a]
    exact ⟨⟨x.me, x.gate, x.fresh, x.sent, x.mine, x.peer⟩, y⟩
variable (c) [Fintype Yb] [Nonempty Yb] in
theorem play_inv (new : Runs G κ Yb L → OProg G κ (Draws κ)) (B : Adversary G κ Yb α) :
    Leaves (fun y => Inv c y.2) (B.serve (hostOn c C nm Mac F expandA dg new) []) :=
  leaves_serve (fun x s hs => leaves_mono (host_next c C nm Mac F expandA dg (W := fun _ => True)
    (leaves_all (fun _ => trivial) _) x) fun _ h => h.inv hs) B nofun
theorem gated : Gated := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg α B
  have e : play (X := Empty) (RX := fun e => e.elim) c C nm Mac F expandA dg B =
      (B.serve (hostOn c C nm Mac F expandA dg fun _ => draws) []).via oracle := by
    rw [play, via_serve]
    exact congrArg (B.serve · []) (funext₂ fun x s => host_eq c C nm Mac F expandA dg x s)
  rw [e]
  refine leaves_via (leaves_mono (play_inv c C nm Mac F expandA dg _ B) fun y h r hr i x => ?_) _
  refine ((h r hr).2 i).1.gate.resolve_right fun a => x.elim (by omega) fun b => ?_
  simp [a.2] at b

/-! ## The binding -/

variable (c) in
/-- Two instances of one honest party drew one fresh string. -/
def Clash (s : List (Run G κ Y)) : Prop := ∃ (a a' : ℕ) (r r' : Run G κ Y) (j : Party), a ≠ a' ∧ j ≠ c ∧ s[a]? = some r ∧
  s[a']? = some r' ∧ (r.run.party j).fresh = (r'.run.party j).fresh
theorem note_at {s : List (Run G κ Y)} {k : ℕ} {n : Note κ} (h : (s.map Run.note)[k]? = some n) : ∃ r, s[k]? = some r ∧ r.note = n := by
  rw [List.getElem?_map] at h
  exact Option.map_eq_some_iff.1 h
theorem at_note {s : List (Run G κ Y)} {k : ℕ} {r : Run G κ Y} (h : s[k]? = some r) : (s.map Run.note)[k]? = some r.note := by
  rw [List.getElem?_map, h]; rfl
theorem unbound_cases {s : List (Run G κ Y)} (t : Inv c s) (h : Unbound c (s.map Run.note)) :
    Collides (s.map Run.note) ∨ Clash c s := by
  obtain ⟨k, i, n, a, e, pa, h⟩ := h
  obtain ⟨r, er, rfl⟩ := note_at e
  obtain ⟨hi, u, g, eu, x, y⟩ := ((t r (List.mem_of_getElem? er)).2 i).2 a pa
  by_contra no
  obtain ⟨nc, nl⟩ := not_or.1 no
  have same : (u.note.roles, u.note.heard (third i c)) = (r.note.roles, r.note.heard i) := by_contra fun ne =>
    nc ⟨_, List.mem_map_of_mem (List.mem_of_getElem? eu), _, List.mem_map_of_mem (List.mem_of_getElem? er), _, _, g, y, x, ne⟩
  refine h fun a' => ⟨fun ⟨n₁, n₂, e₁, e₂, _, d₂, _, h₂⟩ => by_contra fun ne => ?_, fun e' => e' ▸
    ⟨_, _, e, at_note eu, by simp [x], by simp [y], (Prod.mk.inj same).1, (Prod.mk.inj same).2⟩⟩
  obtain rfl := Option.some.inj (e.symm.trans e₁)
  obtain ⟨u', eu', rfl⟩ := note_at e₂
  have a₁ := ((t u (List.mem_of_getElem? eu)).2 (third i c)).1
  have a₂ := ((t u' (List.mem_of_getElem? eu')).2 (third i c)).1
  refine nl ⟨a', a, u', u, _, ne, (third_facts i c hi).1, eu', eu, ?_⟩
  rw [← a₁.fresh _ (a₁.mine (by simp [y])), ← a₂.fresh _ (a₂.mine d₂), h₂, (Prod.mk.inj same).2]
/-- A win on an instance, with no instance unbound, is a win on a clean pair. -/
theorem wins_clean {s : List (Run G κ Y)} (t : Inv c s) {y : (ℕ × Party) × Prop} (h : Wins c y (s.map Run.note))
    (nu : ¬ Unbound c (s.map Run.note)) : ∃ k₁ < s.length, ∃ k₂ < s.length,
      (y.2 ∧ y.1.1 = pair c k₁ k₂ y.1.2) ∧ Clean c (s.map Run.note) (pair c k₁ k₂) := by
  obtain ⟨⟨k, i⟩, P⟩ := y
  obtain ⟨hP, n, e, pa, no, op⟩ := h
  dsimp only at *
  obtain ⟨b, pa⟩ := Option.isSome_iff_exists.1 pa
  have only : ∀ {k i n a}, (s.map Run.note)[k]? = some n → n.passed i = some a → ∀ a', Paired c (s.map Run.note) k i a' ↔ a' = a :=
    fun e p => by_contra fun x => nu ⟨_, _, _, _, e, p, x⟩
  have pd := (only e pa b).2 rfl
  obtain ⟨n₁, n', e₁, e', d₁, d₂, ro, he⟩ := id pd
  obtain rfl := Option.some.inj (e.symm.trans e₁)
  obtain ⟨r, er, rfl⟩ := note_at e
  obtain ⟨u, eu, rfl⟩ := note_at e'
  have hi := (((t r (List.mem_of_getElem? er)).2 i).2 b pa).1
  obtain ⟨m₁, m₂, m₃⟩ := third_facts i c hi
  have a₁ := ((t r (List.mem_of_getElem? er)).2 i).1
  have a₂ := ((t u (List.mem_of_getElem? eu)).2 (third i c)).1
  suffices key : ∀ K : Party → ℕ, K i = k → K (third i c) = b → Clean c (s.map Run.note) K by
    have l₁ := (List.getElem?_eq_some_iff.1 er).1
    have l₂ := (List.getElem?_eq_some_iff.1 eu).1
    by_cases x : i = c + 1
    · have : third i c ≠ c + 1 := x ▸ m₂
      exact ⟨k, l₁, b, l₂, ⟨hP, (if_pos x).symm⟩, key _ (if_pos x) (if_neg this)⟩
    · have : third i c = c + 1 := (by decide : ∀ i c : Party, i ≠ c → i ≠ c + 1 → third i c = c + 1) i c hi x
      exact ⟨b, l₂, k, l₁, ⟨hP, (if_neg x).symm⟩, key _ (if_neg x) (if_pos this)⟩
  intro K k₁ k₂ j hj n hn
  by_cases x : j = i
  · subst x
    rw [k₁] at hn
    obtain rfl := Option.some.inj (e.symm.trans hn)
    rw [k₂]
    refine ⟨no, fun h hh => ⟨_, e', ?_⟩, fun a ha => Option.some.inj (ha.symm.trans pa), fun n' hn' => ?_⟩
    · rw [a₂.mine d₂, he, a₁.peer h hh]
    · exact Option.some.inj (e'.symm.trans hn') ▸ ro
  · obtain rfl := peer_of i j c hi hj x
    rw [k₂] at hn
    obtain rfl := Option.some.inj (e'.symm.trans hn)
    rw [m₃, k₁]
    refine ⟨op b _ pd e', fun h hh => ⟨_, e, ?_⟩, fun a ha => ?_, fun n' hn' => ?_⟩
    · have := a₂.peer h hh
      rw [m₃] at this
      rw [a₁.mine d₁, ← he, this]
    · exact ((only e' ha k).1 ⟨_, _, e', e, d₂, m₃.symm ▸ d₁, ro.symm, m₃.symm ▸ he.symm⟩).symm
    · exact Option.some.inj (e.symm.trans hn') ▸ ro.symm
end Nunatak.Engine.Keygen.Bind
