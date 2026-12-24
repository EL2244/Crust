import MoulinCores.Proof.Reader.Top
import MoulinCores.Proof.Reader.Batch

/-! # The opening of a stage, Mask and Check -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical Reader
variable {p : Profile} {C : Finset p.Party} {B : Book p} {s : Seen p} {N : Counts}

/-- The birth of a block in the plan of an attempt. -/
theorem Linked.born (hl : Linked C B s) {a r} (hr : B.At a.1 r) (ha : a ∈ B.started) (b) :
    ((s.plan a).born b, b) = r.blockAt a.1 a.2 b := by
  obtain ⟨r', x, -, -, y⟩ := hl.plan a ha
  obtain rfl := hr.unique x.1
  exact y b

/-- A block that a signer holds as bound or spent lies in no spoiled batch. -/
theorem Reader.not_shown (ok : p.Ok) (hC : #C ≤ p.f) (hs : B.Sound C) {j a r b} (ha : B.Tries a r) (hp : B.status j a.1 = .passed)
    (hb : B.held j (.block (r.blockAt a.1 a.2 b)) = some (.bound a)) : r.blockAt a.1 a.2 b ∉ B.shown := by
  intro e
  obtain ⟨a', r', x, y, z⟩ := hs.shown _ e
  obtain ⟨l, hl⟩ := exists_honest ok hC r'
  have cr : r'.crew = r.crew := hs.block_crew (l := j) (l' := l) ha (by simp [hp]) y
    (by rcases hs.stuck x y.1 hl with e | e <;> simp [e]) z
  have hj : j ∈ r'.honest C := by unfold Request.honest; rw [cr]; exact hs.honest ha.1 (by simp [hp])
  have := (hs.pending j a' r' b y (hs.stuck x y.1 hj)).1
  rw [show r'.blockAt a'.1 a'.2 b = _ from z, hb] at this
  simp at this

/-- A block that one of its honest openers holds as bound is unread. -/
theorem Inv.unread (ok : p.Ok) (hC : #C ≤ p.f) (h : Inv C B s) {j a r b} (ha : B.Tries a r) (hp : B.status j a.1 = .passed)
    (ho : j ∈ p.openers r.crew b) (hb : B.held j (.block (r.blockAt a.1 a.2 b)) = some (.bound a)) :
    s.reader (r.blockAt a.1 a.2 b) = none := by
  obtain ⟨hs, hl, -⟩ := h
  match e : s.reader (r.blockAt a.1 a.2 b) with
  | none => rfl
  | some none => exact (not_shown ok hC hs ha hp hb (hl.bySpoil _ e)).elim
  | some (some (a', c)) =>
    exfalso
    obtain ⟨r', x, y, z⟩ := hl.byAttempt _ a' c e
    obtain ⟨l, o⟩ := exists_honest_opener ok hC r'.crew b
    obtain ⟨v, o'⟩ := Option.ne_none_iff_exists'.1 (z l o)
    obtain ⟨-, -, -, -, r'', f, -⟩ := hs.opens a' _ l v o'
    obtain rfl := x.unique f.1
    have cr : r'.crew = r.crew := hs.block_crew (l := j) (l' := l) ha (by simp [hp]) f (by simp [hs.opens_passed (z l o)]) y
    obtain ⟨v, o'⟩ := Option.ne_none_iff_exists'.1
      (z j (mem_sdiff.2 ⟨cr ▸ ho, (mem_sdiff.1 (hs.honest ha.1 (l := j) (by simp [hp]))).2⟩))
    obtain ⟨-, -, -, -, r'', f, g, -⟩ := hs.opens a' _ j v o'
    obtain rfl := x.unique f.1
    have := (g b rfl).2
    rw [show r'.blockAt a'.1 a'.2 b = _ from y, hb] at this
    simp at this

/-- If all honest signers have opened all stages on the prefixes of one view, the attempt has read all its blocks. -/
theorem Reader.readAll (ok : p.Ok) (hC : #C ≤ p.f) (hs : B.Sound C) (hl : Linked C B s) {a r} {v : View} (ha : B.Tries a r) (hf : Fit v.chal)
    (hv : ∀ l ∈ r.honest C, B.tops a l = some v.msg ∧ ∀ t ≤ p.last, B.opens a t l = some (v.cut p t)) : s.ReadAll a v.chal := by
  obtain ⟨l, o⟩ := exists_honest ok hC r
  have st := (ready_of_passed hs hl (hs.tops a l (by simp [(hv l o).1])) ha).2
  refine ⟨(hl.settled a).2 ⟨r, v.msg, ha.1, fun l e => (hv l e).1⟩, hf, fun b => ?_⟩
  rw [hl.born ha.1 st]
  exact hl.complete a r b (v.cut p (p.stage b)) ha.1 fun l e => (hv l (opener_honest ok e)).2 _ (ok.stages b)

/-- The book after the record of an opening. -/
def Book.opened (B : Book p) (j : p.Party) (a : Name) (t : ℕ) (v : View) : Book p :=
  { B.setPhase j a (some (.after t, v)) with opens := update B.opens a (update (B.opens a) t (update (B.opens a t) j (some v))) }
theorem Book.opened_opens (B : Book p) (j a t v a' t' l) :
    (B.opened j a t v).opens a' t' l = if a' = a ∧ t' = t ∧ l = j then some v else B.opens a' t' l := by
  by_cases x : a' = a
  · by_cases y : t' = t <;> simp [Book.opened, x, y, update_apply]
  · simp [Book.opened, x]

section
variable {j : p.Party} {a : Name} {r : Request p} {t : ℕ} {v : View} {κ : Name}

theorem Book.Sound.opened (hs : B.Sound C) (hr : B.At a.1 r) (hp : B.phase j a = some (.before t, v))
    (hb : ∀ b, p.stage b = t → B.held j (.block (r.blockAt a.1 a.2 b)) = some .spent)
    (hk : t = p.last → B.held j (.kit κ) = some .spent ∧ B.Stays (.kit κ) r.crew) :
    (B.opened j a t (if t = p.last then { v with kit := κ } else v)).Sound C := by
  set v' : View := if t = p.last then { v with kit := κ } else v with hv
  set B' := B.opened j a t v'
  obtain ⟨pa, ⟨r', tr⟩, re, le, ⟨tp, fit, pre, ins⟩, ki, ma, lo, no⟩ := hs.phase j a _ _ hp
  obtain rfl := hr.unique tr.1
  have op (a' t' l) : B'.opens a' t' l = if a' = a ∧ t' = t ∧ l = j then some v' else B.opens a' t' l := B.opened_opens ..
  have mono {a' t' l w} (e : B.opens a' t' l = some w) : B'.opens a' t' l = some w := by
    have := no t le_rfl; rw [op]; grind
  have m : v'.msg = v.msg ∧ v'.chal = v.chal ∧ v'.low = v.low := by rw [hv]; split_ifs <;> simp
  have self : v'.cut p t = v' := by
    have : (fun i => if p.stage (p.slot i) < t then v.low i else 0) = v.low := funext fun i => by
      split_ifs with x
      · rfl
      · exact (lo i (by omega)).symm
    rw [hv]; split_ifs with x
    · simp only [View.cut, this, if_pos x, ma]
    · cases v; simp only [View.cut, if_neg x] at *; simp only [this, ki, ma]
  have cut (t') (e : t' < t) : v'.cut p t' = v.cut p t' := by
    have : t' ≠ p.last := by omega
    rw [hv]; split_ifs <;> simp only [View.cut, if_neg this]
  refine { hs with pending := fun l a' r' b x y => ?_, phase := fun l a' ph w e => ?_, opens := fun a' t' l w e => ?_, releases := fun a' l w e => ?_ }
  · obtain ⟨z, w⟩ := hs.pending l a' r' b x y
    refine ⟨z, fun a'' r'' u e => ?_⟩
    rw [op]; split_ifs with c
    · obtain ⟨rfl, c, rfl⟩ := c
      obtain rfl := hr.unique u
      rw [← e, hb b c] at z; simp at z
    · exact w a'' r'' u e
  · replace e : (B.setPhase j a (some (.after t, v'))).phase l a' = some (ph, w) := e
    rw [Book.setPhase_phase] at e
    split_ifs at e with x
    · obtain ⟨rfl, rfl⟩ := x
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨pa, ⟨r, tr⟩, re, by rw [op]; simp, m.2.2 ▸ ins, fun t' e => by rw [op, if_neg (by omega)]; exact no t' e.le⟩
    · obtain ⟨b, c, d, f⟩ := hs.phase l a' ph w e
      exact ⟨b, c, d, f.congr rfl fun _ => by rw [op]; grind⟩
  · rw [op] at e
    split_ifs at e with x
    · obtain ⟨rfl, rfl, rfl⟩ := x
      obtain rfl := Option.some.inj e
      refine ⟨le, m.1 ▸ tp, m.2.1 ▸ fit, fun t'' e => ?_, r, tr, fun b e => ?_, fun e => ?_⟩
      · rcases e.eq_or_lt with rfl | e
        · rw [op, self]; simp
        · exact cut t'' e ▸ mono (pre t'' e)
      · exact ⟨(hs.held l _ (by simp [hb b e])).1, .inr (.inl (hb b e))⟩
      · have : v'.kit = κ := by rw [hv, if_pos e]
        rw [this]
        exact ⟨⟨(hs.held l _ (by simp [(hk e).1])).1, .inr (.inl (hk e).1)⟩, (hk e).2⟩
    · obtain ⟨b, c, d, f, g⟩ := hs.opens a' t' l w e
      exact ⟨b, c, d, fun t'' e => mono (f t'' e), g⟩
  · obtain ⟨⟨b, c, d, f⟩, g⟩ := hs.releases a' l w e
    exact ⟨⟨b, c, fun t'' e => mono (d t'' e), f⟩, g⟩

theorem Linked.opened (hs : B.Sound C) (hl : Linked C B s) (hr : B.At a.1 r) (hp : B.phase j a = some (.before t, v)) (v' : View)
    (un : ∀ b, p.stage b = t → j ∈ p.openers r.crew b → s.reader (r.blockAt a.1 a.2 b) = none) (slots : Finset p.Slot)
    (hslots : ∀ b, b ∈ slots ↔ p.stage b = t ∧ j ∈ p.openers r.crew b ∧
      ∀ l ∈ p.openers r.crew b \ C, update (B.opens a t) j (some v') l = some v') (ψ) :
    Linked C (B.opened j a t v') (s.note (.low a slots v'.chal) ψ) := by
  set B' := B.opened j a t v'
  obtain ⟨pa, ⟨r', tr⟩, -, -, -, -, -, -, no⟩ := hs.phase j a _ _ hp
  obtain rfl := hr.unique tr.1
  have hj := hs.honest hr (l := j) (by simp [pa])
  have st := (ready_of_passed hs hl pa tr).2
  have op (a' t' l) : B'.opens a' t' l = if a' = a ∧ t' = t ∧ l = j then some v' else B.opens a' t' l := B.opened_opens ..
  have own (l) : B'.opens a t l = update (B.opens a t) j (some v') l := by simp [B', Book.opened]
  have rd (β) : (s.note (.low a slots v'.chal) ψ).reader β =
      if β.2 ∈ slots ∧ β = r.blockAt a.1 a.2 β.2 then some (some (a, v'.chal)) else s.reader β := by
    have : β.1 = (s.plan a).born β.2 ↔ β = r.blockAt a.1 a.2 β.2 := by rw [← hl.born hr st]; exact ⟨fun e => Prod.ext e rfl, congrArg Prod.fst⟩
    simp only [Seen.note, this]
  refine { hl with begun := fun a' e => ?_, bySpoil := fun β e => ?_, byAttempt := fun β a' c e => ?_, complete := fun a' r' b w x y => ?_ }
  · rcases e with rfl | e
    · exact ⟨j, pa⟩
    · exact hl.begun a' e
  · rw [rd] at e; split_ifs at e
    · cases e
    · exact hl.bySpoil β e
  · rw [rd] at e; split_ifs at e with x
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj e))
      obtain ⟨y, -, z⟩ := (hslots _).1 x.1
      exact ⟨r, hr, x.2.symm, fun l e => by rw [y, own, z l e]; simp⟩
    · obtain ⟨r', y, z, w⟩ := hl.byAttempt β a' c e
      exact ⟨r', y, z, fun l e => by have := w l e; rw [op]; grind⟩
  · rw [rd]; split_ifs with c
    · obtain ⟨u, u', -⟩ := (hslots _).1 c.1
      by_cases e : a' = a
      · subst e
        obtain rfl := hr.unique x
        have := y j (mem_sdiff.2 ⟨u', (mem_sdiff.1 hj).2⟩)
        rw [op, if_pos ⟨rfl, u, rfl⟩] at this
        rw [Option.some.inj this]
      · have := hl.complete a' r' b w x fun l z => by have := y l z; rwa [op, if_neg (fun z => e z.1)] at this
        rw [c.2, un _ u u'] at this; cases this
    · refine hl.complete a' r' b w x fun l z => ?_
      have := y l z
      rw [op] at this; split_ifs at this with e
      · obtain ⟨rfl, e, rfl⟩ := e
        obtain rfl := hr.unique x
        obtain rfl := Option.some.inj this
        exact (c ⟨(hslots b).2 ⟨e, (mem_sdiff.1 z).1, fun l z => by rw [← own, ← e]; exact y l z⟩, rfl⟩).elim
      · exact this

theorem Masked.opened (hs : B.Sound C) (hm : Masked C B s) (hr : B.At a.1 r) (hp : B.phase j a = some (.before t, v)) (v' : View)
    (hn : ¬ (t = p.last ∧ ∀ l ∈ r.honest C, update (B.opens a t) j (some v') l = some v')) (slots c ψ) :
    Masked C (B.opened j a t v') (s.note (.low a slots c) ψ) := by
  set B' := B.opened j a t v'
  have op (a' t' l) : B'.opens a' t' l = if a' = a ∧ t' = t ∧ l = j then some v' else B.opens a' t' l := B.opened_opens ..
  have own (l) : B'.opens a t l = update (B.opens a t) j (some v') l := by simp [B', Book.opened]
  refine { hm with masks := fun a' e => ?_, complete := fun a' r' w x y => ?_ }
  · obtain ⟨r', x, y⟩ := hm.masks a' e
    exact ⟨r', x, fun l e => by have := y l e; rw [op]; grind⟩
  · refine hm.complete a' r' w x fun l z => ?_
    have := y l z
    rw [op] at this; split_ifs at this with e
    · obtain ⟨rfl, e, rfl⟩ := e
      obtain rfl := hr.unique x
      obtain rfl := Option.some.inj this
      exact (hn ⟨e.symm, fun l z => by rw [← own, ← e]; exact y l z⟩).elim
    · exact this

theorem Masked.masked (hs : B.Sound C) (hm : Masked C B s) (hr : B.At a.1 r) (hp : B.phase j a = some (.before p.last, v)) (v' : View)
    (hs' : (B.opened j a p.last v').Sound C) (hn : ∀ l ∈ r.honest C, update (B.opens a p.last) j (some v') l = some v') (slots c ψ D) :
    Masked C (B.opened j a p.last v') ((s.note (.low a slots c) ψ).note (.mask a v') D) := by
  set B' := B.opened j a p.last v'
  have hj := hs.honest hr (l := j) (by simp [(hs.phase j a _ _ hp).1])
  have op (a' t' l) : B'.opens a' t' l = if a' = a ∧ t' = p.last ∧ l = j then some v' else B.opens a' t' l := B.opened_opens ..
  have own (l) : B'.opens a p.last l = update (B.opens a p.last) j (some v') l := by simp [B', Book.opened]
  refine ⟨fun a' e => ?_, fun a' r' w x y => ?_, fun κ e => ?_⟩
  · by_cases z : a' = a
    · subst z; exact ⟨r, hr, fun l e => by rw [own, hn l e]; simp⟩
    · obtain ⟨r', x, y⟩ := hm.masks a' (by simpa [Seen.note, z] using e)
      exact ⟨r', x, fun l e => by have := y l e; rw [op]; grind⟩
  · by_cases z : a' = a
    · subst z
      obtain rfl := hr.unique x
      have := y j hj
      rw [op, if_pos ⟨rfl, rfl, rfl⟩] at this
      obtain rfl := Option.some.inj this
      exact ⟨D, by simp [Seen.note]⟩
    · simpa [Seen.note, z] using hm.complete a' r' w x fun l e => by have := y l e; rwa [op, if_neg (fun e => z e.1)] at this
  · rcases e with rfl | e
    · obtain ⟨-, -, -, -, r', x, -, y⟩ := hs'.opens a _ j v' (by rw [own, hn j hj])
      obtain rfl := hr.unique x.1
      obtain ⟨r₀, y₀, y₁, -⟩ := (y rfl).2
      refine ⟨r₀.crew, y₀.under, fun l e => ?_⟩
      obtain ⟨-, -, -, -, _, -, -, z⟩ := hs'.opens a _ l v' (by rw [own, hn l (by rwa [y₁] at e)])
      exact (z rfl).1
    · exact hm.spent κ e

theorem Linked.masked (hl : Linked C B s) (hp : B.status j a.1 = .passed) (D) : Linked C B (s.note (.mask a v) D) :=
  { hl with begun := fun a' e => e.elim (fun e => e ▸ ⟨j, hp⟩) (hl.begun a') }

/-- Before the last opening, the kit and the attempt have no mask. -/
theorem Inv.unmasked (h : Inv C B s) (hr : B.At a.1 r) (hp : B.phase j a = some (.before p.last, v)) (hk : B.Free j r.crew (.kit κ)) :
    s.pools κ ≠ none ∧ κ ∉ s.spentKits ∧ s.masks a = none := by
  obtain ⟨hs, hl, hm⟩ := h
  obtain ⟨pa, -, -, -, -, -, -, -, no⟩ := hs.phase j a _ _ hp
  have hj := hs.honest hr (l := j) (by simp [pa])
  refine ⟨(hl.pools κ).2 (hs.held j _ (by simp [hk.1])).2, fun e => ?_, by_contra fun e => ?_⟩
  · obtain ⟨c, x, y⟩ := hm.spent κ e
    obtain ⟨r₀, k₀, k₁, -⟩ := hk.2
    obtain rfl : c = r₀.crew := x.unique (Book.At.under k₀)
    have := (y j (by rw [k₁]; exact hj)).2
    simp [hk.1] at this
  · obtain ⟨r', x, y⟩ := hm.masks a e
    obtain rfl := hr.unique x
    exact y j hj (no _ le_rfl)
end

end MoulinCores
