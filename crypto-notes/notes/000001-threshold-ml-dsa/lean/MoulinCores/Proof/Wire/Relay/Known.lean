import MoulinCores.Proof.Wire.Relay.Late

/-! # What the translator has learned from the ideal steps -/
noncomputable section
namespace MoulinCores.Wire.Relay
open Common Common.KeyOnly Finset Function Classical Outer Reader
variable {p : Profile} (C : Finset p.Party) (key : Key)

/-- The values that have shown are the true ones. -/
structure Known (B : Book p) (V : Vault p) (arc : Name → High) (low : Name → Vec 6 Fq) (mask : Name → Fp) : Prop where
  part : ∀ a i, arc a i = 0 ∨ (a ∈ B.rounded ∧ arc a i = (V.tries a).arc i)
  settled : ∀ a r m, B.At a.1 r → All C B (p.signers r.crew) (.top a m) → arc a = (V.tries a).arc
  read : ∀ a r i w, B.At a.1 r → All C B (p.openers r.crew (p.slot i)) (.stage a (p.stage (p.slot i)) w) → low a i = V.low key a w.chal i
  unread : ∀ a i, low a i = 0 ∨ ∃ r w, B.At a.1 r ∧ All C B (p.openers r.crew (p.slot i)) (.stage a (p.stage (p.slot i)) w)
  masked : ∀ a r w, B.At a.1 r → All C B (p.signers r.crew) (.stage a p.last w) → mask a = V.masked key a w
/-- What a step keeps. -/
structure Frame (B : Book p) (V : Vault p) (B' : Book p) (V' : Vault p) (sends : Option (p.Party × Label)) : Prop where
  requests : ∀ n r, B.At n r → B'.At n r
  rounded : B.rounded ⊆ B'.rounded
  sent : ∀ j l, Sent B' j l ↔ Sent B j l ∨ sends = some (j, l)
  tries : ∀ a ∈ B.rounded, V'.tries a = V.tries a
  sender : ∀ j l, Sent B j l → l.attempt ∈ B.rounded ∧ ∃ r, B.At l.attempt.1 r
  masked : ∀ a j w, Sent B j (.stage a p.last w) → V'.masked key a w = V.masked key a w

variable {C key} {B B' : Book p} {V V' : Vault p} {sends : Option (p.Party × Label)} {arc : Name → High} {low : Name → Vec 6 Fq}
  {mask : Name → Fp}
theorem Known.first (ok : p.Ok) (hC : #C ≤ p.f) : Known C key ({} : Book p) {} 0 0 0 :=
  ⟨fun _ _ => .inl rfl, fun _ _ _ h => by simp [Book.At] at h, fun _ _ _ _ h => by simp [Book.At] at h, fun _ _ => .inl rfl,
    fun _ _ _ h => by simp [Book.At] at h⟩
theorem Frame.all (f : Frame key B V B' V' sends) {O l} (h : All C B O l) : All C B' O l := fun i hi => (f.sent i l).2 (.inl (h i hi))
theorem Frame.back (f : Frame key B V B' V' sends) {O l r} (hO : ∃ i, i ∈ O \ C) (hne : ∀ i ∈ O \ C, sends ≠ some (i, l))
    (hr : B'.At l.attempt.1 r) (h : All C B' O l) : B.At l.attempt.1 r ∧ All C B O l ∧ l.attempt ∈ B.rounded := by
  have all : All C B O l := fun i hi => ((f.sent i l).1 (h i hi)).resolve_right (hne i hi)
  obtain ⟨i, hi⟩ := hO
  obtain ⟨x, r', y⟩ := f.sender i l (all i hi)
  exact ⟨hr.unique (f.requests _ _ y) ▸ y, all, x⟩
theorem low_congr {a : Name} (h : V'.tries a = V.tries a) (c : Chal) : V'.low key a c = V.low key a c := by simp only [Vault.low, h]

variable (ok : p.Ok) (hC : #C ≤ p.f) (k : Known C key B V arc low mask)
include ok hC k
theorem Known.old_settled (f : Frame key B V B' V' sends) {a r m} (hne : ∀ i, sends ≠ some (i, .top a m)) (hr : B'.At a.1 r)
    (h : All C B' (p.signers r.crew) (.top a m)) : arc a = (V'.tries a).arc := by
  obtain ⟨x, y, z⟩ := f.back (l := .top a m) (exists_honest ok hC r) (fun i _ => hne i) hr h
  rw [k.settled a r m x y, f.tries a z]
theorem Known.old_read (f : Frame key B V B' V' sends) {a r i w}
    (hne : ∀ j ∈ p.openers r.crew (p.slot i) \ C, sends ≠ some (j, .stage a (p.stage (p.slot i)) w)) (hr : B'.At a.1 r)
    (h : All C B' (p.openers r.crew (p.slot i)) (.stage a (p.stage (p.slot i)) w)) : low a i = V'.low key a w.chal i := by
  obtain ⟨x, y, z⟩ := f.back (l := .stage a _ w) (exists_honest_opener ok hC _ _) hne hr h
  rw [k.read a r i w x y, low_congr (f.tries a z)]
theorem Known.old_masked (f : Frame key B V B' V' sends) {a r w} (hne : ∀ i, sends ≠ some (i, .stage a p.last w)) (hr : B'.At a.1 r)
    (h : All C B' (p.signers r.crew) (.stage a p.last w)) : mask a = V'.masked key a w := by
  obtain ⟨x, y, -⟩ := f.back (l := .stage a _ w) (exists_honest ok hC r) (fun i _ => hne i) hr h
  obtain ⟨i, hi⟩ := exists_honest ok hC r
  rw [k.masked a r w x y, f.masked a i w (y i hi)]
omit ok hC in
theorem Known.old_part (f : Frame key B V B' V' sends) (a i) : arc a i = 0 ∨ (a ∈ B'.rounded ∧ arc a i = (V'.tries a).arc i) :=
  (k.part a i).imp id fun h => ⟨f.rounded h.1, by rw [h.2, f.tries a h.1]⟩
omit ok hC in
theorem Known.old_unread (f : Frame key B V B' V' sends) (a i) : low a i = 0 ∨
    ∃ r w, B'.At a.1 r ∧ All C B' (p.openers r.crew (p.slot i)) (.stage a (p.stage (p.slot i)) w) :=
  (k.unread a i).imp id fun ⟨r, w, x, y⟩ => ⟨r, w, f.requests _ _ x, f.all y⟩

/-- A step that opens nothing. -/
theorem Known.quiet (f : Frame key B V B' V' sends) (ht : ∀ j a m, sends ≠ some (j, .top a m)) (hs : ∀ j a s v, sends ≠ some (j, .stage a s v)) :
    Known C key B' V' arc low mask :=
  ⟨k.old_part f, fun _ _ _ => k.old_settled ok hC f fun _ => ht _ _ _, fun _ _ _ _ => k.old_read ok hC f fun _ _ => hs _ _ _ _, k.old_unread f,
    fun _ _ _ => k.old_masked ok hC f fun _ => hs _ _ _ _⟩

/-- A call of Top. -/
theorem Known.top {j a m q} {w : High} (f : Frame key B V B' V (some (j, .top a m))) (hq : B'.At a.1 q) (ro : a ∈ B'.rounded)
    (h₁ : ∀ i, w i = 0 ∨ w i = (V.tries a).arc i) (h₂ : All C B' (p.signers q.crew) (.top a m) → w = (V.tries a).arc) :
    Known C key B' V (update arc a fun i => if w i = 0 then arc a i else w i) low mask := by
  refine ⟨fun a' i => ?_, fun a' r m' hr h => ?_, fun _ _ _ _ => k.old_read ok hC f fun _ _ => nofun, k.old_unread f,
    fun _ _ _ => k.old_masked ok hC f fun _ => nofun⟩
  · by_cases e : a' = a
    · subst e; rw [update_self]
      split_ifs with z
      · exact k.old_part f a' i
      · exact .inr ⟨ro, (h₁ i).resolve_left z⟩
    · rw [update_of_ne e]; exact k.old_part f a' i
  · by_cases e : a' = a
    · subst e; rw [update_self]; funext i
      split_ifs with z
      · by_cases e' : m' = m
        · subst e'
          obtain rfl := hr.unique hq
          rcases k.part a' i with x | x
          · rw [x, ← h₂ h, z]
          · exact x.2
        · exact congrFun (k.old_settled ok hC f (fun _ x => e' (by cases x; rfl)) hr h) i
      · exact (h₁ i).resolve_left z
    · rw [update_of_ne e]; exact k.old_settled ok hC f (fun _ x => e (by cases x; rfl)) hr h

/-- The opening of a stage. -/
theorem Known.stage {j a s v q} (f : Frame key B V B' V (some (j, .stage a s v))) (hq : B'.At a.1 q) (hj : j ∉ C)
    (once : ¬ Sent B j (.stage a s v)) :
    Known C key B' V arc (update low a (low a + fun i => if p.stage (p.slot i) = s ∧ j ∈ p.openers q.crew (p.slot i) ∧
        All C B' (p.openers q.crew (p.slot i)) (.stage a s v) then V.low key a v.chal i else 0))
      (update mask a (if s = p.last ∧ All C B' (p.signers q.crew) (.stage a s v) then V.masked key a v else mask a)) := by
  have now : Sent B' j (.stage a s v) := (f.sent ..).2 (.inr rfl)
  have one {l w} (x : Sent B' l (.stage a s w)) (y : Sent B' l (.stage a s v)) : w = v := Option.some.inj (x.symm.trans y)
  refine ⟨k.old_part f, fun _ _ _ => k.old_settled ok hC f fun _ => nofun, fun a' r i w hr h => ?_, fun a' i => ?_, fun a' r w hr h => ?_⟩
  · by_cases e : a' = a
    · subst e
      obtain rfl := hr.unique hq
      rw [update_self, Pi.add_apply]
      split_ifs with z
      · obtain ⟨rfl, x, y⟩ := z
        have hx := mem_sdiff.2 ⟨x, hj⟩
        obtain rfl := one (h j hx) now
        rcases k.unread a' i with u | ⟨r', w', u, u'⟩
        · rw [u, zero_add]
        · obtain rfl := hr.unique (f.requests _ _ u)
          obtain rfl := one (f.all u' j hx) now
          exact (once (u' j hx)).elim
      · rw [add_zero]
        refine k.old_read ok hC f (fun l hl x => z ?_) hr h
        cases x
        exact ⟨rfl, (mem_sdiff.1 hl).1, h⟩
    · rw [update_of_ne e]; exact k.old_read ok hC f (fun _ _ x => e (by cases x; rfl)) hr h
  · by_cases e : a' = a
    · subst e
      rw [update_self, Pi.add_apply]
      split_ifs with z
      · exact .inr ⟨q, v, hq, z.1 ▸ z.2.2⟩
      · rw [add_zero]; exact k.old_unread f a' i
    · rw [update_of_ne e]; exact k.old_unread f a' i
  · by_cases e : a' = a
    · subst e
      obtain rfl := hr.unique hq
      rw [update_self]
      split_ifs with z
      · obtain ⟨rfl, y⟩ := z
        obtain ⟨l, hl⟩ := exists_honest ok hC r
        rw [one (h l hl) (y l hl)]
      · refine k.old_masked ok hC f (fun l x => z ?_) hr h
        cases x
        exact ⟨rfl, h⟩
    · rw [update_of_ne e]; exact k.old_masked ok hC f (fun _ x => e (by cases x; rfl)) hr h

/-- When all honest signers have called Release on one view, all values have shown. -/
theorem Known.released (hs : B.Sound C) {a r v} (hr : B.At a.1 r) (h : All C B (p.signers r.crew) (.release a v)) :
    arc a = (V.tries a).arc ∧ low a = V.low key a v.chal ∧ mask a = V.masked key a v := by
  have told (l) (hl : l ∈ p.signers r.crew \ C) := (hs.releases a l v (h l hl)).1
  refine ⟨k.settled a r v.msg hr fun l hl => (told l hl).1, funext fun i => k.read a r i (v.cut p _) hr fun l hl =>
    (told l (opener_honest ok hl)).2.2.1 _ (Nat.lt_succ_of_le (ok.stages _)), ?_⟩
  rw [k.masked a r (v.cut p p.last) hr fun l hl => (told l hl).2.2.1 _ (Nat.lt_succ_self _)]
  simp only [Vault.masked, View.cut_kit, View.cut_chal]

end MoulinCores.Wire.Relay
