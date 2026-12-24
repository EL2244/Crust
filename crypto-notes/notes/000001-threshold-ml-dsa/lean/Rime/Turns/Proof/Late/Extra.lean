import Rime.Proof.Sessions.BoxLast
import Rime.Turns.Proof.Late.Left
/-! # Rime in turns: what the layer late keeps beside the links -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
open Rime.Share (peek muIn)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} (t : Lo ρ W) (ts : Si ρ W T)
abbrev Pts (ρ : Row) (W : World ρ.n) (T : ℕ) := List (Both ρ W T)
def tab : (z : Both ρ W T) → z.Ans | .inl z => t z | .inr z => ts z
def Clear (pts : Pts ρ W T) : Prop := ∀ a ∈ pts, ∀ b ∈ pts, watch a → watch b → mark a (tab t ts a) = mark b (tab t ts b) → a = b
def SentAll (σ : Gates.Sent ρ) (x : Gate ρ W T) : Prop := ∀ p ∈ x.needs, (σ (p, x.i, ts (.ap x.gid x.mu))).isSome
def Seen (g : Group (setting ρ W)) (pts : Pts ρ W T) (msg : Bytes) : Prop :=
  .inl (.f (muIn t.f g.pk msg)) ∈ pts ∧ .inr (.ap g.gid (muAt t g msg)) ∈ pts
def Noted (g : Group (setting ρ W)) (pts : Pts ρ W T) (b : Held ρ W T) : Prop :=
  Seen t g pts (format b.ctx b.M) ∧ .inl (.s (.session g.gid b.x.mu b.x.Wk (b.cms ·) b.sum)) ∈ pts
def Bnd (g : Group (setting ρ W)) (pts : Pts ρ W T) (log : Log ρ W) (j : Fin ρ.n) (b : Held ρ W T) : Prop :=
  ∃ k salt, Good t ts g j k b salt ∧ (j, b.note) ∈ log ∧ Noted t g pts b ∧ j ∉ W.C
def Waits (pts : Pts ρ W T) (S : Sh ρ W T) (d : DS ρ W) (S' : Sh ρ W T) (w : Place ρ × Held ρ W T × Seed) : Prop :=
  S' w.2.1.x = some w.2.2 ∧ ∃ g k salt, Seat d g w.1.1 k ∧ (d.links w.1).other = some ((w.2.1.u, salt), none) ∧
    S w.2.1.x = some (xor w.2.2 (vals t g w.1.1 k w.2.1.u salt).sd) ∧
    .inl (.s (.commit g.gid w.1.1 (vals t g w.1.1 k w.2.1.u salt).sd)) ∈ pts ∧ Noted t g pts w.2.1
/-- All of Extra but that no waiting state has all its keys. -/
structure Loose (form : Form) (pts : Pts ρ W T) (S : Sh ρ W T) (a : Above ρ W T) (d : DS ρ W) (S' : Sh ρ W T) : Prop where
  early : a.early = none
  sent : ∀ z, (a.sent z).isSome → ∃ g msg, d.group = some g ∧ (z.1, approved msg) ∈ a.log ∧ z.2.2 = apAt t ts g msg ∧ Seen t g pts msg
  held : ∀ x b, (a.slots x).held = some b → ∀ g ∈ d.group, Noted t g pts b
  wait : ∀ w ∈ a.waiting, form = .gates ∧ Waits t pts S d S' w
  shade : ∀ x, (∃ w ∈ a.waiting, w.2.1.x = x) ∨ (∃ v, a.gates x = some v ∧ S x = some v ∧ SentAll ts a.sent x) ∨
    (a.gates x = none ∧ S x = S' x ∧ ((S x).isSome → SentAll ts a.sent x))
  binds : ∀ j Wk ct msg, (j, .bind Wk ct msg) ∈ d.log → ∃ g b, d.group = some g ∧ Bnd t ts g pts a.log j b ∧
    b.note = .bind Wk ct msg ∧ (form = .gates → SentAll ts a.sent b.x)
  answers : form = .tags → ∀ j ct p, (j, .answer ct p) ∈ d.log → ∃ g b, d.group = some g ∧ Bnd t ts g pts a.log j b ∧
    b.x.ssid = ct ∧ SentAll ts a.sent b.x
def Extra (form : Form) (pts : Pts ρ W T) (S : Sh ρ W T) (a : Above ρ W T) (d : DS ρ W) (S' : Sh ρ W T) : Prop :=
  Loose t ts form pts S a d S' ∧ ∀ w ∈ a.waiting, ¬ SentAll ts a.sent w.2.1.x
variable {t ts} {form : Form} {pts pts' : Pts ρ W T} {S S' : Sh ρ W T} {a a' : Above ρ W T} {d d' : DS ρ W} {g : Group (setting ρ W)}
theorem Seen.mono {msg} (h : Seen t g pts msg) (m : pts ⊆ pts') : Seen t g pts' msg := ⟨m h.1, m h.2⟩
theorem Noted.mono {b} (h : Noted t g pts b) (m : pts ⊆ pts') : Noted t g pts' b := ⟨h.1.mono m, m h.2⟩
theorem Bnd.mono {log log' j b} (h : Bnd t ts g pts log j b) (m : pts ⊆ pts') (m' : log ⊆ log') : Bnd t ts g pts' log' j b :=
  let ⟨k, salt, x, y, z, v⟩ := h; ⟨k, salt, x, m' y, z.mono m, v⟩
theorem SentAll.mono {σ σ' x} (h : SentAll ts σ x) (m : ∀ z, (σ z).isSome → (σ' z).isSome) : SentAll ts σ' x := fun p hp => m _ (h p hp)
theorem Waits.mono {w} (h : Waits t pts S d S' w) (m : pts ⊆ pts') (st : ∀ g i k, Seat d g i k → Seat d' g i k)
    (kp : (d'.links w.1).other = (d.links w.1).other) : Waits t pts' S d' S' w :=
  let ⟨x, g, k, salt, s, o, y, z, v⟩ := h; ⟨x, g, k, salt, st _ _ _ s, kp.trans o, y, m z, v.mono m⟩
/-- A step that keeps the waiting states, the gates and both tables. -/
theorem Loose.step (h : Loose t ts form pts S a d S') (m : pts ⊆ pts') (log : a.log ⊆ a'.log) (early : a'.early = none)
    (more : ∀ z, (a.sent z).isSome → (a'.sent z).isSome) (sent : ∀ z, (a'.sent z).isSome → (a.sent z).isSome ∨
      ∃ g msg, d'.group = some g ∧ (z.1, approved msg) ∈ a'.log ∧ z.2.2 = apAt t ts g msg ∧ Seen t g pts' msg)
    (w : a'.waiting = a.waiting) (gates : a'.gates = a.gates) (gr : ∀ g, d.group = some g → d'.group = some g)
    (st : ∀ g i k, Seat d g i k → Seat d' g i k) (kp : ∀ x ∈ a.waiting.map (·.1), (d'.links x).other = (d.links x).other)
    (held : ∀ x b, (a'.slots x).held = some b → ∀ g ∈ d'.group, Noted t g pts' b)
    (binds : ∀ j Wk ct msg, (j, .bind Wk ct msg) ∈ d'.log → (j, .bind Wk ct msg) ∈ d.log ∨ ∃ g b, d'.group = some g ∧
      Bnd t ts g pts' a'.log j b ∧ b.note = .bind Wk ct msg ∧ (form = .gates → SentAll ts a'.sent b.x))
    (answers : form = .tags → ∀ j ct p, (j, .answer ct p) ∈ d'.log → (j, .answer ct p) ∈ d.log ∨ ∃ g b, d'.group = some g ∧
      Bnd t ts g pts' a'.log j b ∧ b.x.ssid = ct ∧ SentAll ts a'.sent b.x) : Loose t ts form pts' S a' d' S' where
  early := early
  sent z hz := (sent z hz).elim (fun o => let ⟨g, msg, x, y, e, v⟩ := h.sent z o; ⟨g, msg, gr g x, log y, e, v.mono m⟩) id
  held := held
  wait y hy := let ⟨f, v⟩ := h.wait y (w ▸ hy); ⟨f, v.mono m st (kp _ (List.mem_map_of_mem (w ▸ hy)))⟩
  shade x := by
    rw [w, gates]
    exact (h.shade x).imp_right fun o => o.imp (fun ⟨v, a, b, c⟩ => ⟨v, a, b, c.mono more⟩) fun ⟨a, b, c⟩ => ⟨a, b, fun e => (c e).mono more⟩
  binds j Wk ct msg e := (binds j Wk ct msg e).elim (fun o => let ⟨g, b, x, y, z, v⟩ := h.binds j Wk ct msg o
    ⟨g, b, gr g x, y.mono m log, z, fun f => (v f).mono more⟩) id
  answers f j ct p e := (answers f j ct p e).elim (fun o => let ⟨g, b, x, y, z, v⟩ := h.answers f j ct p o
    ⟨g, b, gr g x, y.mono m log, z, v.mono more⟩) id
/-- Both tables get one value at an input whose keys were all sent. -/
theorem Extra.fill (h : Extra t ts form pts S a d S') {x} (s : SentAll ts a.sent x) (n : a.gates x = none) (v : Seed) :
    Extra t ts form pts (update S x (some v)) a d (update S' x (some v)) := by
  refine ⟨{ h.1 with wait := fun w hw => ?_, shade := fun y => ?_ }, h.2⟩
  · have ne : w.2.1.x ≠ x := fun e => h.2 w hw (e ▸ s)
    obtain ⟨f, p, g, k, salt, q₁, q₂, q₃, q₄⟩ := h.1.wait w hw
    exact ⟨f, by rwa [update_of_ne ne], g, k, salt, q₁, q₂, by rwa [update_of_ne ne], q₄⟩
  · by_cases e : y = x
    · subst e; exact .inr (.inr ⟨n, by simp, fun _ => s⟩)
    · simp only [update_of_ne e]; exact h.1.shade y
theorem cpl_shaded {C' : PieceSet (setting ρ W)} (h : Extra t ts form pts S a d S') {x} (s : SentAll ts a.sent x) :
    Cpl (shadeAt x (a.sent, S)) (lawWith (semR C' t ts) (shaded a x) (d, S')) fun r y =>
      y.1 = r.1 ∧ r.2.1 = a.sent ∧ y.2.1 = d ∧ Extra t ts form pts r.2.2 a d y.2.2 := by
  rw [shaded, shadeAt]
  rcases h.1.shade x with ⟨w, hw, rfl⟩ | ⟨v, e, e', -⟩ | ⟨e, e', -⟩
  · exact (h.2 w hw s).elim
  · rw [e, show (a.sent, S).2 x = some v from e']; exact Cpl.pure ⟨rfl, rfl, rfl, h⟩
  · rw [e, Option.elim, run_shade, show (a.sent, S).2 x = (d, S').2 x from e']
    cases (d, S').2 x with
    | some v => exact Cpl.pure ⟨rfl, rfl, rfl, h⟩
    | none => exact Cpl.maps _ fun v _ => ⟨rfl, rfl, rfl, h.fill s e v⟩
theorem needs_fill (x : Gate ρ W T) (k) : (x.fill k).needs = x.needs := rfl
theorem mem_needs {x : Gate ρ W T} {p} (h : p ∈ x.needs) : p ∈ x.S.1 \ x.Wk.1 := by
  unfold Gate.needs at h
  split_ifs at h
  · cases h
  · exact mem_of_mem_erase (mem_sdiff.1 h).1
theorem SentAll.of_right {σ} {x : Gate ρ W T} (h : Gates.Right σ x (ts (.ap x.gid x.mu))) : SentAll ts σ x :=
  fun p hp => by rw [h ⟨p, mem_needs hp⟩ hp]; rfl
theorem Good.blank {i k b salt} (q : Good t ts g i k b salt) : b.x.fill 0 = b.x := by
  have e := q.note.2.2.2.2.2
  obtain ⟨u, cms, sum, ctx, M, ap', gid, mu, ssid, j, Q, Wk, keys⟩ := b
  simp only [Gate.fill, Gate.mk.injEq, heq_eq_eq, true_and]
  funext p
  split_ifs with c
  · refine Eq.symm ((e p).trans (if_neg ?_))
    unfold Gate.needs at c
    split_ifs at c
    · cases c
    · exact (mem_sdiff.1 c).2
  · rfl
theorem Good.sent {i k b salt} (q : Good t ts g i k b salt) : a.Sent b.x b.ap ↔ SentAll ts a.sent b.x := by
  obtain ⟨-, e, -, -, e', -⟩ := q.note
  rw [SentAll, e, ← e']; rfl

/-! ## Points with distinct marks -/
theorem Clear.mono (h : Clear t ts pts') (m : pts ⊆ pts') : Clear t ts pts := fun a ha b hb => h a (m ha) b (m hb)
theorem Clear.msg (h : Clear t ts pts) {m m'} (s : Seen t g pts m) (s' : Seen t g pts m') (e : muAt t g m = muAt t g m') : m = m' := by
  rw [muAt, muAt, Share.Box.take_head, Share.Box.take_head] at e
  have := h _ s.1 _ s'.1 rfl rfl (List.ofFn_injective e)
  exact List.append_cancel_left (Dealt.Ora.f.inj (Sum.inl.inj this))
theorem Clear.ap (h : Clear t ts pts) {m m'} (s : Seen t g pts m) (s' : Seen t g pts m') (e : apAt t ts g m = apAt t ts g m') : m = m' :=
  h.msg s s' (Side.ap.inj (Sum.inr.inj (h _ s.2 _ s'.2 rfl rfl e))).2
theorem Clear.session (h : Clear t ts pts) {i i' k k' b b' salt salt'} (q : Good t ts g i k b salt) (q' : Good t ts g i' k' b' salt')
    (n : Noted t g pts b) (n' : Noted t g pts b') (e : b.x.ssid = b'.x.ssid) :
    b.x.Wk = b'.x.Wk ∧ format b.ctx b.M = format b'.ctx b'.M ∧ ∀ j ∈ b.x.Wk.1, b.cms j = b'.cms j := by
  have := h _ n.2 _ n'.2 rfl rfl (q.note.2.2.2.1.symm.trans (e.trans q'.note.2.2.2.1))
  have mu := q.note.2.2.1; have mu' := q'.note.2.2.1
  generalize b.x.Wk = X at *; generalize b'.x.Wk = X' at *
  simp only [Sum.inl.injEq, Dealt.Ora.s.injEq, Masked.Point.session.injEq, true_and] at this
  obtain ⟨x, rfl, y, -⟩ := this
  exact ⟨rfl, h.msg n.1 n'.1 (mu.symm.trans (x.trans mu')), fun j hj => congrFun (eq_of_heq y) ⟨j, hj⟩⟩
theorem Clear.seed (h : Clear t ts pts) {i sd sd'} (m : .inl (.s (.commit g.gid i sd)) ∈ pts) (m' : .inl (.s (.commit g.gid i sd')) ∈ pts)
    (e : (t (.s (.commit g.gid i sd))).1 = (t (.s (.commit g.gid i sd'))).1) : sd = sd' :=
  (Masked.Point.commit.inj (Dealt.Ora.s.inj (Sum.inl.inj (h _ m _ m' rfl rfl e)))).2.2
end Rime.Turns
