import MoulinTables.Proof.Wire.Locks.Moves.State

/-! # The end of a message on a view -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {B B' : Board R} {K K' K₂ K₂' : Cells R}
  {I I₂ : View p → Option (Inner R)} {S : Side R} {v : View p} {s : Secrets R} {j : p.Party} {J : Job R}

/-- The terms of the corrupt signers. -/
def theirs (C C' : Finset p.Party) (J : Job R) (s : Secrets R) (v : View p) : Terms R :=
  ∑ i ∈ v.list.signers ∩ C, term C' J.setting {} 0 s i (.step v) v.list.signers
theorem body_sub (x y : Terms R) (i k) : bodyOf (x - y) i k = bodyOf x i k - bodyOf y i k := rfl
theorem body_add (x y : Terms R) (i k) : bodyOf (x + y) i k = bodyOf x i k + bodyOf y i k := rfl
theorem body_total (i : Fin 16) (k) : bodyOf (J.total C C' s (.step v)) i k =
    if (J.answer v i).isSome then (J.setting.kit v i).accept C' (s.2 i) k else ((J.setting.kit v i).seeds C' (s.2 i) k).1 := by
  by_cases c : J.Passes v i <;> simp [bodyOf, Job.total, Job.answer, c]
theorem accept_own {n : Named R} {t : KitKeys R} (h : j ∉ C') : n.accept C' t j = (t j).1.1 + (t j).1.2 := by
  simp only [Named.accept, Named.seeds, if_neg h]

theorem Tied.close (F : Fine (R := R) C C' ε) (h : Tied C C' B B' S.opened K K' I) (a : B.Allows C (.send j (.step v) J)) {m m' : Terms R}
    {z : Fin 16 → Vec 5 Fq} (hs : Has K₂ v s) (pl : ∀ c, c.Plain → K₂ c = K₂' c) (g : Widens K K₂) (g' : Widens K' K₂')
    (off : ∀ y, (∀ i, y ≠ .body v i j ∧ y ≠ .lock v i j) → K₂ (.spot y) = K (.spot y) ∧ K₂' (.spot y) = K' (.spot y))
    (sb : ∀ i : Fin 16, ¬ (Apart C' v.list.signers j ∧ Released v i) → K₂ (.spot (.body v i j)) = K₂' (.spot (.body v i j)))
    (sl : ∀ i : Fin 16, ¬ (j ∉ C' ∧ Released v i) → K₂ (.spot (.lock v i j)) = K₂' (.spot (.lock v i j)))
    (hm : ¬ Apart C' v.list.signers j → m' = m) (hc : ∃ x, m' = (m.1, m.2.1, m.2.2.1, x))
    (hl : j ∉ C' → ∀ i : Fin 16, Released v i → K₂ (.spot (.lock v i j)) = some (z i - J.setting.response C' v J.values i j))
    (hb : Apart C' v.list.signers j → ∀ i : Fin 16, Released v i → ∃ b b', K₂ (.spot (.body v i j)) = some b ∧ K₂' (.spot (.body v i j)) = some b' ∧
      b'.2 = b.2 ∧ ∀ k, b.1 k = if k ∈ v.list.signers then bodyOf m' i k - bodyOf m i k else b'.1 k)
    (hI : ∀ v', v' ≠ v → I₂ v' = I v')
    (hI' : ¬ v.list.signers \ C ⊆ insert j (B.who (.step v)) → ∀ g, Apart C' v.list.signers g → (g ∉ insert j (B.who (.step v)) → I₂ v = none) ∧
      (g ∈ insert j (B.who (.step v)) → ∃ ι, I₂ v = some ι ∧
        ∀ (i : Fin 16) k, Released v i → k ∈ v.list.signers → bodyOf (update (B.sent (.step v)) j m g) i k = ι i k))
    (sum : v.list.signers \ C ⊆ insert j (B.who (.step v)) → ∀ (i : Fin 16) k, Released v i → k ∈ v.list.signers →
      bodyOf (J.total C C' s (.step v) - theirs C C' J s v - ∑ l ∈ v.list.signers \ C, update (B.sent (.step v)) j m l) i k = 0) :
    ∃ N, lawWith (host C') (closing C C' J (noted (J.notes C B'.toNotes (.step v)) j (.step v) m' z) (.step v)) (S, K₂') =
        .pure (N, { S with opened := after C B S.opened j J (.step v) }, K₂') ∧
      Tied C C' (B.note (padNotes B.toNotes j (.step v) m) j (.step v) J) (B'.note N j (.step v) J) (after C B S.opened j J (.step v)) K₂ K₂' I₂ := by
  have W : (noted (J.notes C B'.toNotes (.step v)) j (.step v) m' z).who (.step v) = insert j (B.who (.step v)) := by
    simp only [noted, who_notes, update_self, h.who]
  have fin {N : Notes R} (x : Extends (Good C' (after C B S.opened j J (.step v)) K₂) (noted (J.notes C B'.toNotes (.step v)) j (.step v) m' z) N)
      (d : v.list.signers \ C ⊆ insert j (B.who (.step v)) → ∀ i : Fin 16, Released v i → J.Live v i → ∃ s, Has K₂ v s ∧
        (∀ g, Apart C' v.list.signers g → N.set ((Spot.body v i g).point s) ≠ none) ∧
        (J.Passes v i → (v.list, i.val) ∈ N.passed ∧ ∀ j ∈ v.list.signers \ C', N.set ((Spot.lock v i j).point s) ≠ none)) :=
    h.next (l := .step v) (m := m) (I₂ := I₂) a x pl g g' (fun y => by
      by_cases c : ∀ i, y ≠ .body v i j ∧ y ≠ .lock v i j
      · exact .inl (off y c)
      · push Not at c
        obtain ⟨i, c⟩ := c
        by_cases e : y = .body v i j
        · exact .inr ⟨v, i, rfl, .inl ⟨e, e ▸ sb i⟩⟩
        · exact .inr ⟨v, i, rfl, .inr ⟨c e, c e ▸ sl i⟩⟩) (fun n => hm (n v rfl)) (fun v' n => hI v' fun e => n (e ▸ rfl)) fun v' e => by
      cases e
      refine ⟨hc, hl, hb, fun g ap => ?_, d⟩
      by_cases c : v.list.signers \ C ⊆ insert j (B.who (.step v))
      · exact ⟨fun n => absurd (c (Apart.honest F ap).1) n, fun _ n => absurd c n⟩
      · exact ⟨(hI' c g ap).1, fun w _ => (hI' c g ap).2 w⟩
  by_cases full : v.list.signers \ C ⊆ insert j (B.who (.step v))
  swap
  · refine ⟨_, (closing_open (W ▸ full) _).trans ?_, fin (.refl ..) fun c => absurd c full⟩
    simp only [after, if_neg full]
  obtain ⟨fm, hj⟩ := h.inv.formed a
  obtain ⟨o, e⟩ := exists_apart F.card (S := v.list.signers) (by have := F.rings.majority; have := fm.card; omega)
  have ap : Apart C' v.list.signers o := (mem_filter.1 (e ▸ mem_singleton_self o : o ∈ {g ∈ v.list.signers | Apart C' v.list.signers g})).2
  obtain ⟨oh, oc⟩ := Apart.honest F ap
  have inv := h.inv.send a (M := padNotes B.toNotes j (.step v) m) rfl
  have cp : Complete C (B.note (padNotes B.toNotes j (.step v) m) j (.step v) J) v J :=
    ⟨by rw [note_jobs, update_self], by rw [note_who]; simpa only [padNotes, update_self] using full⟩
  have bd (i : Fin 16) : ∃ b b', Released v i → K₂ (.spot (.body v i o)) = some b ∧ K₂' (.spot (.body v i o)) = some b' ∧ b'.2 = b.2 ∧ ∀ k,
      b.1 k = if k ∈ v.list.signers then bodyOf (update (B'.sent (.step v)) j m' o) i k - bodyOf (update (B.sent (.step v)) j m o) i k else b'.1 k := by
    by_cases r : Released v i
    swap; · exact ⟨0, 0, fun c => absurd c r⟩
    by_cases c : o = j
    · subst c; simp only [update_self]
      obtain ⟨b, b', x⟩ := hb ap i r; exact ⟨b, b', fun _ => x⟩
    · simp only [update_of_ne c]
      obtain ⟨b, b', x, y, w⟩ := h.bodies v i o ⟨ap, (mem_insert.1 (full oh)).resolve_left c, r⟩
      exact ⟨b, b', fun _ => ⟨g _ _ x, g' _ _ y, w⟩⟩
  choose b b' bd using bd
  obtain ⟨N, law, x, st⟩ := closing_pure (G := Good C' (after C B S.opened j J (.step v)) K₂) (S := S) (J := J)
    (M := noted (J.notes C B'.toNotes (.step v)) j (.step v) m' z) (hs.mono fun c hc _ e => pl c hc ▸ e) e (W ▸ full) (fun i r => (bd i r).2.1)
    (fun i r lv => by
      obtain ⟨t₁, t₂, -⟩ := point_true (y := .body v i o) hs
      rw [chain_own oc]
      refine ⟨oc, t₁, fun x hx => inv.chain_open cp r lv (mem_sdiff.1 oh).1 ((guesses_keys t₁ _).1 ⟨x, hx, rfl⟩), t₂, b i, (bd i r).1,
        Prod.ext (funext fun k => ((bd i r).2.2.2 k).trans ?_) (bd i r).2.2.1.symm⟩
      simp only [streamSet, noted, notes_sent, update_self]
      by_cases hk : k ∈ v.list.signers
      swap; · rw [if_neg hk, if_neg hk]
      rw [if_pos hk, if_pos hk]
      have s₁ := sum full i k r hk
      have s₂ : ∑ l ∈ (v.list.signers \ C).erase o, update (B'.sent (.step v)) j m' l =
          ∑ l ∈ (v.list.signers \ C).erase o, update (B.sent (.step v)) j m l := sum_congr rfl fun l hl => by
        have n : ¬ Apart C' v.list.signers l := fun c => (mem_erase.1 hl).1 (Apart.unique c ap)
        by_cases c : l = j
        · subst c; rw [update_self, update_self, hm n]
        · rw [update_of_ne c, update_of_ne c]; exact h.sent _ l fun _ e => by cases e; exact n
      rw [← add_sum_erase _ _ oh, body_sub, body_sub, body_add, body_total] at s₁
      rw [s₂, body_add]
      unfold theirs at s₁
      exact congrArg _ (by linear_combination -s₁))
    fun i r lv ps k hk => by
      obtain ⟨k₁, k₂⟩ := mem_sdiff.1 hk
      obtain ⟨t₁, t₂, -⟩ := point_true (y := .lock v i k) hs
      rw [response_shift, accept_own k₂]
      refine ⟨k₂, t₁, fun x hx => ?_, t₂, _, ?_, rfl⟩
      · obtain rfl := List.mem_singleton.1 hx
        exact (inv.opened _).2 ⟨v, J, cp, k₁, i, r, rfl, lv, ps⟩
      · simp only [noted, update_self, (notes_rest (C := C) J B'.toNotes _).1]
        by_cases c : k = j
        · subst c; rw [update_self]; exact hl k₂ i r
        · have w := (mem_insert.1 (full (mem_sdiff.2 ⟨k₁, fun n => k₂ (F.sub n)⟩))).resolve_left c
          obtain ⟨J₀, -, y⟩ := h.inv.at w
          rw [update_of_ne c]
          exact g _ _ (h.locks v i k J ⟨k₂, w, r⟩ (a.2.2.1.resolve_left fun n => nomatch y.symm.trans n))
  refine ⟨N, law.trans (by simp only [after, if_pos full]), fin x fun _ i r lv => ⟨s, hs, fun o' ap' => ?_, fun ps => ⟨((st i r lv).2 ps).1, fun k hk => ?_⟩⟩⟩
  · obtain rfl := Apart.unique ap ap'
    have := (st i r lv).1
    rwa [chain_own oc] at this
  · have := ((st i r lv).2 ps).2 k hk
    rwa [accept_own (mem_sdiff.1 hk).2] at this

end MoulinTables.Wire.Locks
