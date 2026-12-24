import MoulinCores.Proof.Wire.FirstBoard.Tags.Late

/-! # Tags: the kept entries in cells, and the relation between the first two forms -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Tagged
open Common Common.KeyOnly SeedEngine MoulinCores.Wire.Guess Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}

/-! ## Sums of entries -/
section Rest
variable {M M' : Notes R} {J : Job R} {a : Name} {s : ℕ} {v : View}
theorem Near.fst (h : Near M M') (i) : (M.sent (.stage a s v) i).1 = (M'.sent (.stage a s v) i).1 := congrArg (·.1) (h.sent (.stage a s v) i)
theorem Near.snd (h : Near M M') (i) : (M.sent (.stage a s v) i).2.1 = (M'.sent (.stage a s v) i).2.1 :=
  congrArg (·.2.1) (h.sent (.stage a s v) i)
theorem Near.tag (h : Near M M') {i k} (ne : k ≠ i) : (M.sent (.stage a s v) i).2.2 k = (M'.sent (.stage a s v) i).2.2 k := by
  simpa only [Label.shown, update_of_ne ne] using congrArg (·.2.2 k) (h.sent (.stage a s v) i)
theorem Near.rest₁ (h : Near M M') (O X) : (rest panel C C' M J (.stage a s v) O X).1 = (rest panel C C' M' J (.stage a s v) O X).1 := by
  simp only [rest, Prod.fst_add, Prod.fst_sum, h.fst]
theorem Near.rest₂ (h : Near M M') (O X) : (rest panel C C' M J (.stage a s v) O X).2.1 = (rest panel C C' M' J (.stage a s v) O X).2.1 := by
  simp only [rest, Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, h.snd]
theorem rest_tag (O X k) : (rest panel C C' M J (.stage a s v) O X).2.2 k =
    (known panel C C' J.crew J.named (.stage a s v) O).2.2 k + ∑ i ∈ (O \ C) \ X, (M.sent (.stage a s v) i).2.2 k := by
  simp only [rest, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
theorem Near.rest₃ (h : Near M M') {O X k} (hk : k ∉ (O \ C) \ X) :
    (rest panel C C' M J (.stage a s v) O X).2.2 k = (rest panel C C' M' J (.stage a s v) O X).2.2 k := by
  rw [rest_tag, rest_tag, sum_congr rfl fun i hi => h.tag (by rintro rfl; exact hk hi)]
theorem rest_insert {O X i} (hi : i ∈ (O \ C) \ X) (k) : (rest panel C C' M J (.stage a s v) O X).2.2 k =
    (rest panel C C' M J (.stage a s v) O (insert i X)).2.2 k + (M.sent (.stage a s v) i).2.2 k := by
  rw [rest_tag, rest_tag, add_assoc, sdiff_insert, sum_erase_add _ _ hi]
theorem rest_noted {O j} (y : (Label.stage (R := R) a s v).Msg) (k) :
    (rest panel C C' (noted M j _ y) J (.stage a s v) O {j}).2.2 k = (rest panel C C' M J (.stage a s v) O {j}).2.2 k := by
  rw [rest_tag, rest_tag]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  simp only [noted, update_self]
  rw [update_of_ne (by simpa using (mem_sdiff.1 hi).2)]
/-- Messages that differ in the sender's own entry alone. -/
theorem built_near (h : Near M M') {j} {u u' : (Label.stage (R := R) a s v).Msg} {t t'} (h₁ : u.1 = u'.1) (h₂ : u.2.1 = u'.2.1)
    (h₃ : ∀ i, i ≠ j → u.2.2 i = u'.2.2 i) (h₄ : ∀ i ∈ crowd C J, i ≠ j → t i = t' i) :
    (Label.stage a s v).shown j (built panel C C' M j a s v J u t) = (Label.stage a s v).shown j (built panel C C' M' j a s v J u' t') := by
  simp only [built, Label.gather, Label.shown, h.who]
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun i => ?_))
  · dsimp only; split_ifs <;> simp only [h₁, h.rest₁]
  · dsimp only; split_ifs <;> simp only [h₂, h.rest₂]
  · by_cases e : i = j
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]
      split_ifs with b c
      · dsimp only; split_ifs with d f
        · rw [h.rest₃ fun m => (mem_sdiff.1 (mem_sdiff.1 m).1).2 f]
        · exact h₄ i (mem_sdiff.2 ⟨d, f⟩) e
        · rfl
      · dsimp only; split_ifs
        exacts [h₃ i e, rfl]
      · rfl
theorem built_tag {j} (u : (Label.stage (R := R) a p.last v).Msg) (t) {i} (hi : i ∈ crowd C J) :
    (built panel C C' M j a p.last v J u t).2.2 i = if Done C M J j (.stage a p.last v) then t i else u.2.2 i := by
  simp only [built, Label.gather, if_true, if_pos (mem_sdiff.1 hi).1]
  by_cases d : Done C M J j (.stage a p.last v)
  · rw [if_pos d, if_pos (show (p.signers J.crew \ C).erase j ⊆ _ from d)]; exact if_neg (mem_sdiff.1 hi).2
  · rw [if_neg d, if_neg (show ¬ (p.signers J.crew \ C).erase j ⊆ _ from d)]
end Rest

variable (panel C C') in
/-- The first form beside the second, whose cells hold the kept entries of labels that are not complete. -/
structure Tied (u : Board R × Tab (V R)) (B' : Board R) (T' : Tab (V R)) : Prop where
  record : u.1.1 = B'.1
  near : Near u.1.2.1 B'.2.1
  sound : Sound C u.1.1 u.1.2.1.who
  tab : ∀ z, NoOwn z → u.2 z = T' z
  fresh : ∀ a v j, T' (ownAt a v j) ≠ none → j ∈ u.1.2.1.who (.stage a p.last v)
  held : ∀ a v j, ¬ Full C u.1.1 u.1.2.1.who a v → j ∈ u.1.2.1.who (.stage a p.last v) →
    T' (ownAt a v j) = some ((u.1.2.1.sent (.stage a p.last v) j).2.2 j)
  kept : ∀ a j v, u.1.1.last a j = some v → u.1.2.2 a j = (u.1.2.1.sent (.stage a p.last v) j).2.2 j
  full : ∀ a v J, u.1.1.jobs (.stage a p.last v) = some J → crowd C J ⊆ u.1.2.1.who (.stage a p.last v) → ∃ K, u.2 keysAt = some K ∧
    ∀ i ∈ crowd C J, (rest panel C C' u.1.2.1 J (.stage a p.last v) (p.signers J.crew) ∅).2.2 i = trueTag J v.chal (tagKey C' J.named.tagKey K i)
/-- A step that leaves the last stages as they are. -/
theorem Tied.quiet {B B' B₁ B₁' : Board R} {T T' U U' : Tab (V R)} (h : Tied panel C C' (B, T) B' T') (k : After NoOwn T T' U U')
    (record : B₁.1 = B₁'.1) (near : Near B₁.2.1 B₁'.2.1) (sound : Sound C B₁.1 B₁.2.1.who)
    (jobs : ∀ a v, B₁.1.jobs (.stage a p.last v) = B.1.jobs (.stage a p.last v))
    (who : ∀ a v, B₁.2.1.who (.stage a p.last v) = B.2.1.who (.stage a p.last v))
    (sent : ∀ a v, B₁.2.1.sent (.stage a p.last v) = B.2.1.sent (.stage a p.last v)) (last : B₁.1.last = B.1.last)
    (kept : ∀ a j, B.1.last a j ≠ none → B₁.2.2 a j = B.2.2 a j) : Tied panel C C' (B₁, U) B₁' U' := by
  refine ⟨record, near, sound, k.same, fun a v j e => ?_, fun a v j f m => ?_, fun a j v e => ?_, fun a v J e s => ?_⟩ <;> dsimp only at *
  · rw [who]; exact h.fresh a v j (k.right _ (not_noOwn a v j) ▸ e)
  · rw [k.right _ (not_noOwn a v j), sent]
    exact h.held a v j (by simpa only [Full, jobs, who] using f) (who a v ▸ m)
  · rw [last] at e
    rw [kept a j (by rw [e]; exact nofun), sent]; exact h.kept a j v e
  · rw [jobs] at e; rw [who] at s
    obtain ⟨K, a₁, a₂⟩ := h.full a v J e s
    exact ⟨K, k.grow _ _ a₁, by simpa only [rest, sent] using a₂⟩
theorem After.refl {T T' : Tab (V R)} (h : ∀ z, NoOwn z → T z = T' z) : After NoOwn T T' T T' := ⟨h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => e⟩
/-- A message of a last stage. -/
theorem Tied.last {B B' : Board R} {T T' U U' : Tab (V R)} (h : Tied panel C C' (B, T) B' T') {j a v J}
    (ok : B.1.Allows panel C B.2.1.who (.send j (.stage a p.last v) J)) {y y' : (Label.stage (R := R) a p.last v).Msg}
    (e : (Label.stage a p.last v).shown j y = (Label.stage a p.last v).shown j y') (tab : ∀ z, NoOwn z → U z = U' z)
    (grow : ∀ K, T keysAt = some K → U keysAt = some K) (off : ∀ a' v' i, ownAt (R := R) a' v' i ≠ ownAt a v j → U' (ownAt a' v' i) = T' (ownAt a' v' i))
    (held : ¬ Done C B.2.1 J j (.stage a p.last v) → U' (ownAt a v j) = some (y.2.2 j))
    (full : Done C B.2.1 J j (.stage a p.last v) → ∃ K, U keysAt = some K ∧ ∀ i ∈ crowd C J,
      (rest panel C C' B.2.1 J (.stage a p.last v) (p.signers J.crew) {j}).2.2 i + y.2.2 i = trueTag J v.chal (tagKey C' J.named.tagKey K i)) (r r') :
    Tied panel C C' ((B.1.note (.send j (.stage a p.last v) J) r, noted B.2.1 j _ y, keep B.2.2 j (.stage a p.last v) y), U)
      (B'.1.note (.send j (.stage a p.last v) J) r', noted B'.2.1 j _ y', keep B'.2.2 j (.stage a p.last v) y') U' := by
  have lab {a' v'} (n : ¬ (a' = a ∧ v' = v)) : Label.stage (R := R) a' p.last v' ≠ .stage a p.last v := fun e => n (by cases e; exact ⟨rfl, rfl⟩)
  refine ⟨h.record ▸ rfl, h.near.noted j _ e, h.sound.note ok r, tab, fun a' v' i o => ?_, fun a' v' i f m => ?_, fun a' i v' o => ?_,
    fun a' v' J' o s => ?_⟩ <;> dsimp only at *
  · by_cases b : ownAt (R := R) a' v' i = ownAt a v j
    · cases b; simp [noted]
    · have := h.fresh a' v' i (off _ _ _ b ▸ o)
      by_cases n : a' = a ∧ v' = v
      · obtain ⟨rfl, rfl⟩ := n; simp only [noted, update_self]; exact mem_insert_of_mem this
      · simpa only [noted, update_of_ne (lab n)] using this
  · by_cases n : a' = a ∧ v' = v
    · obtain ⟨rfl, rfl⟩ := n
      simp only [noted, update_self] at m f ⊢
      by_cases b : i = j
      · subst b
        rw [update_self]
        exact held fun d => f ⟨J, by rw [note_jobs, update_self], by rw [update_self]; exact subset_insert_iff.2 d⟩
      · rw [update_of_ne b, off _ _ _ (ownAt_ne b)]
        refine h.held a' v' i (fun g => f ?_) ((mem_insert.1 m).resolve_left b)
        exact g.note ok r
    · simp only [noted, update_of_ne (lab n)] at m ⊢
      rw [off _ _ _ fun e => n (by cases e; exact ⟨rfl, rfl⟩)]
      refine h.held a' v' i (fun g => f ?_) m
      exact g.note ok r
  · rw [note_last] at o
    simp only [if_true] at o
    by_cases b : a' = a ∧ i = j
    · obtain ⟨rfl, rfl⟩ := b
      rw [update_self, update_self] at o
      cases o
      simp only [keep, noted, update_self]
    · have o' : B.1.last a' i = some v' := by
        by_cases c : a' = a
        · subst c; rwa [update_self, update_of_ne fun e => b ⟨rfl, e⟩] at o
        · rwa [update_of_ne c] at o
      have k₁ : keep B.2.2 j (.stage a p.last v) y a' i = B.2.2 a' i := by
        by_cases c : a' = a
        · subst c; simp only [keep, update_self]; rw [update_of_ne fun e => b ⟨rfl, e⟩]
        · simp only [keep, update_of_ne c]
      rw [k₁, h.kept a' i v' o']
      by_cases n : a' = a ∧ v' = v
      · obtain ⟨rfl, rfl⟩ := n; simp only [noted, update_self]; rw [update_of_ne fun e => b ⟨rfl, e⟩]
      · simp only [noted, update_of_ne (lab n)]
  · rw [note_jobs] at o
    by_cases n : a' = a ∧ v' = v
    · obtain ⟨rfl, rfl⟩ := n
      rw [update_self] at o
      cases o
      simp only [noted, update_self] at s
      obtain ⟨K, a₁, a₂⟩ := full (subset_insert_iff.1 s)
      refine ⟨K, a₁, fun i hi => ?_⟩
      rw [rest_insert (i := j) (by simpa [crowd] using ok.1), insert_empty, rest_noted, ← a₂ i hi]
      simp only [noted, update_self]
    · rw [update_of_ne (lab n)] at o
      simp only [noted, update_of_ne (lab n)] at s
      obtain ⟨K, a₁, a₂⟩ := h.full a' v' J' o s
      exact ⟨K, grow K a₁, by simpa only [rest, noted, update_of_ne (lab n)] using a₂⟩

end MoulinCores.Wire.First.Mid.Tagged
