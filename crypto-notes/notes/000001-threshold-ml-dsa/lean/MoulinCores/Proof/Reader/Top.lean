import MoulinCores.Proof.Reader.Decay
import Common.Tools.Challenge

/-! # Top, and the replies that a signer is told -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical Reader
variable {p : Profile} {C : Finset p.Party} {B : Book p} {s : Seen p} {N : Counts}

theorem Book.Stands.congr {B' : Book p} {j a v ph} (h : B.Stands j a v ph) (ht : B'.tops a j = B.tops a j)
    (ho : ∀ t, B'.opens a t j = B.opens a t j) : B'.Stands j a v ph := by
  cases ph <;> simpa only [Book.Stands, Book.Told, ht, ho] using h

/-- An attempt that a signer holds open is rounded, and no spoil has shown its dither. -/
theorem Reader.ready_of_passed (hs : B.Sound C) (hl : Linked C B s) {j a r} (hp : B.status j a.1 = .passed) (ha : B.Tries a r) :
    s.Ready a ∧ a ∈ B.started := by
  have := (hs.passed j a.1 hp).2 a.2 r ha
  refine ⟨⟨(hl.turn a).2 this, fun e => ?_⟩, hl.rounded this⟩
  obtain ⟨-, -, -, -, d⟩ := hs.spoiled _ (hs.bared a (hl.bared ▸ e))
  exact d j hp

theorem Inv.topped (h : Inv C B s) {j a r msg} (hr : B.At a.1 r) (hp : (B.phase j a).map (·.1) = some .ready)
    (G : List Bytes) (T : Name → Finset p.Slot) (S : Set Name) (hG : ∀ m ∈ B.signed, m ∈ G)
    (hG' : (∀ l ∈ r.honest C, update (B.tops a) j (some msg) l = some msg) → msg ∈ G)
    (hS : ∀ a', a' ∈ S ↔ a' ∈ s.settled ∨ a' = a ∧ ∀ l ∈ r.honest C, update (B.tops a) j (some msg) l = some msg)
    (hT : ∀ a', ∀ b ∈ T a', b ∈ s.tops a' ∨ a' = a ∧ ∀ l ∈ p.openers r.crew b \ C, update (B.tops a) j (some msg) l = some msg) :
    Inv C { B.setPhase j a (some (.topped, { msg })) with tops := update B.tops a (update (B.tops a) j (some msg)), signed := G }
      { s with begun := insert a s.begun, tops := T, settled := S } := by
  set B' : Book p := { B.setPhase j a (some (.topped, { msg })) with tops := update B.tops a (update (B.tops a) j (some msg)), signed := G }
  obtain ⟨hs, hl, hm⟩ := h
  obtain ⟨⟨_, v₀⟩, e₀, rfl : _ = Phase.ready⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨pa, tr, re, nt, no⟩ := hs.phase j a _ _ e₀
  have hj := hs.honest hr (l := j) (by simp [pa])
  have own (l) : B'.tops a l = update (B.tops a) j (some msg) l := by simp [B']
  have tp (a' l) : B'.tops a' l = if a' = a ∧ l = j then some msg else B.tops a' l := by
    by_cases x : a' = a <;> simp [B', x, update_apply]
  have mono {a' l m} (e : B.tops a' l = some m) : B'.tops a' l = some m := by rw [tp]; grind
  have mono' {a' l} (e : B.tops a' l ≠ none) : B'.tops a' l ≠ none := by rw [tp]; grind
  have old {a' r' m} (x : B.At a'.1 r') (y : ∀ l ∈ r'.honest C, B'.tops a' l = some m) :
      (a' = a ∧ m = msg ∧ ∀ l ∈ r.honest C, update (B.tops a) j (some msg) l = some msg) ∨ ∀ l ∈ r'.honest C, B.tops a' l = some m := by
    by_cases e : a' = a
    · subst e
      obtain rfl := hr.unique x
      obtain rfl : m = msg := by have := y j hj; rw [tp] at this; grind
      exact .inl ⟨rfl, rfl, fun l e => own l ▸ y l e⟩
    · exact .inr fun l x => by have := y l x; rw [tp] at this; grind
  refine ⟨{ hs with
    phase := fun l a' ph v e => ?_, tops := fun a' l e => ?_, opens := fun a' t l v e => ?_, releases := fun a' l v e => ?_
    signed := fun a' r' m x y => ?_ }, { hl with begun := fun a' e => ?_, settled := fun a' => ?_, tops := fun a' b e => ?_ }, { hm with }⟩
  · replace e : (B.setPhase j a (some (.topped, { msg }))).phase l a' = some (ph, v) := e
    rw [Book.setPhase_phase] at e
    split_ifs at e with x
    · obtain ⟨rfl, rfl⟩ := x
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨pa, tr, re, by rw [tp]; simp, rfl, rfl, rfl, no⟩
    · obtain ⟨b, c, d, f⟩ := hs.phase l a' ph v e
      exact ⟨b, c, d, f.congr (by rw [tp]; grind) fun _ => rfl⟩
  · by_cases x : a' = a ∧ l = j
    · obtain ⟨rfl, rfl⟩ := x; exact pa
    · exact hs.tops a' l (by rwa [tp, if_neg x] at e)
  · obtain ⟨b, c, d⟩ := hs.opens a' t l v e; exact ⟨b, mono c, d⟩
  · obtain ⟨⟨b, c⟩, d⟩ := hs.releases a' l v e; exact ⟨⟨mono b, c⟩, d⟩
  · rcases old x y with ⟨-, rfl, z⟩ | z
    · exact hG' z
    · exact hG m (hs.signed a' r' m x z)
  · rcases e with rfl | e
    · exact ⟨j, pa⟩
    · exact hl.begun a' e
  · refine (hS a').trans ⟨?_, fun ⟨r', m, x, y⟩ => ?_⟩
    · rintro (e | ⟨rfl, e⟩)
      · obtain ⟨r', m, x, y⟩ := (hl.settled a').1 e; exact ⟨r', m, x, fun l e => mono (y l e)⟩
      · exact ⟨r, msg, hr, fun l x => own l ▸ e l x⟩
    · rcases old x y with ⟨z, -, w⟩ | z
      · exact .inr ⟨z, w⟩
      · exact .inl ((hl.settled a').2 ⟨r', m, x, z⟩)
  · rcases hT a' b e with e | ⟨rfl, e⟩
    · obtain ⟨r', x, y⟩ := hl.tops a' b e; exact ⟨r', x, fun l e => mono' (y l e)⟩
    · exact ⟨r, hr, fun l x => by rw [own, e l x]; simp⟩

theorem Inv.top_allowed (ok : p.Ok) (h : Inv C B s) {j a r} (hr : B.At a.1 r) (hp : (B.phase j a).map (·.1) = some .ready) :
    s.Ready a ∧ a ∉ s.settled ∧ 768 ≤ #{i | p.slot i ∉ s.tops a} := by
  obtain ⟨hs, hl, hm⟩ := h
  obtain ⟨⟨_, v₀⟩, e₀, rfl : _ = Phase.ready⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨pa, ⟨r', tr⟩, re, nt, no⟩ := hs.phase j a _ _ e₀
  have hj := hs.honest hr (l := j) (by simp [pa])
  refine ⟨(ready_of_passed hs hl pa tr).1, fun e => ?_, (ok.places r.crew j (mem_sdiff.1 hj).1).trans (card_le_card fun i e => ?_)⟩
  · obtain ⟨r', m, x, y⟩ := (hl.settled a).1 e
    obtain rfl := hr.unique x
    rw [y j hj] at nt; cases nt
  · refine mem_filter.2 ⟨mem_univ _, fun x => ?_⟩
    obtain ⟨r', x, y⟩ := hl.tops a _ x
    obtain rfl := hr.unique x
    exact y j (mem_sdiff.2 ⟨(mem_filter.1 e).2, (mem_sdiff.1 hj).2⟩) nt

theorem Reader.fit_ball (o : Out) (ha : Admitted (sampleInBall o)) : Fit (sampleInBall o) :=
  And.intro ha (And.intro (sampleInBall_abs o) (sampleInBall_sum o))
theorem Inv.hear (h : Inv C B s) {j a v w c} (hp : B.phase j a = some (.topped, v)) (hc : Fit c) :
    Inv C (B.setPhase j a (some (.before 0, { v with top := w, chal := c }))) s := by
  refine h.setPhase fun ph v' e => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨pa, tr, re, t, lo, ki, ma, no⟩ := h.sound.phase j a _ _ hp
  exact ⟨pa, tr, re, Nat.zero_le _, ⟨t, hc, fun _ e => (Nat.not_lt_zero _ e).elim,
    fun _ e => (Nat.not_lt_zero _ e).elim⟩, ki, ma,
    fun i _ => by show v.low i = 0; rw [lo]; rfl, fun t _ => no t⟩

theorem Inv.tell (h : Inv C B s) {j a t v} {ψ : Vec 6 Fq} {D} (hp : B.phase j a = some (.after t, v))
    (hin : ∀ l, p.stage (p.slot l) = t → p.Inside l (ψ l)) :
    let v' : View := { v with low := fun l => if p.stage (p.slot l) = t then ψ l else v.low l }
    Inv C (B.setPhase j a (some (if t = p.last then (.releasing, { v' with mask := D }) else (.before (t + 1), v')))) s := by
  intro v'
  obtain ⟨pa, tr, re, op, ins, no⟩ := h.sound.phase j a _ _ hp
  obtain ⟨le, tp, fit, pre, -⟩ := h.sound.opens a t j v op
  have self : v = v.cut p t := Option.some.inj (op.symm.trans (pre t le_rfl))
  have told (D') : B.Told j a (t + 1) { v' with mask := D' } := by
    refine ⟨tp, fit, fun t' e => (pre t' (by omega)).trans ?_, fun i e => ?_⟩
    · simp only [View.cut, v', Option.some.injEq, View.mk.injEq, true_and, and_true]
      funext i; split_ifs with x y
      · omega
      · rfl
      · rfl
    · show p.Inside i (if _ then _ else _)
      split_ifs with x
      · exact hin i x
      · exact ins i (by omega)
  refine h.setPhase fun ph w e => ⟨pa, tr, re, ?_⟩
  split_ifs at e with x <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  · have := told D; rwa [x] at this
  · refine ⟨by omega, told v.mask, ?_, ?_, fun i e => ?_, fun t' e => no t' e⟩
    · show v.kit = 0; rw [self]; exact if_neg x
    · show v.mask = 0; rw [self]; rfl
    · show (if _ then _ else v.low i) = 0
      rw [if_neg (by omega), self]; exact if_neg (by omega)

end MoulinCores
