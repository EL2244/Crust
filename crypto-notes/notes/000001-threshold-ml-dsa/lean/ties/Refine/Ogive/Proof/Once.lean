import Refine.Ogive.Proof.Once.Lists
/-! # Single use in the life of a keeper -/
noncomputable section
namespace Refine.Ogive.Single
open Classical Common
variable [Shake] {K : Keeper} (φ : Fns)

theorem goes (h : Base K) (m : Move) (hm : ∀ a, m = .keep a → a.link = none) : Goes K (K.move φ m) (K.drawn m) (K.spent φ m) := by
  cases m with
  | keep a => exact keep_goes h a (hm a rfl)
  | forget id => exact forget_goes h id
  | close id => exact less_goes h (.refl _) (.refl _) List.eraseP_sublist
  | dropBlocks => exact less_goes h (List.nil_sublist _) (.refl _) (.refl _)
  | commit b => exact (commit_goes φ h b).1
  | «open» b => exact open_goes φ h b
  | take b => exact take_goes φ h b
  | list b did gid i S ctx msg => exact list_goes φ h b did gid i S ctx msg
  | help b => exact help_goes φ h b
  | decline b => exact decline_goes h b
  | score b => exact (score_goes φ h b).1
  | release b => exact (release_goes φ h b).1
  | reclaim b => exact reclaim_goes h b
  | flags b => exact flags_goes φ h b
  | call b => exact (call_goes φ h b).1
theorem drawn_new (h : Base K) (m : Move) : (K.drawn m).Nodup ∧ ∀ x ∈ K.drawn m, ¬ Old (·.next) K x ∧ Old (·.next) (K.move φ m) x := by
  cases m with
  | commit b =>
    refine ⟨?_, (commit_goes φ h b).2⟩
    simp only [Keeper.drawn]
    split
    · exact List.nodup_range.map fun i j k => by simpa using k
    · simp
  | _ => simp [Keeper.drawn]
theorem kits_new (h : Base K) (m : Move) :
    (K.kitsTaken φ m).Nodup ∧ ∀ x ∈ K.kitsTaken φ m, ¬ Old (·.counter) K x ∧ Old (·.counter) (K.move φ m) x := by
  cases m with
  | score b => exact (score_goes φ h b).2
  | _ => simp [Keeper.kitsTaken]
theorem called_spent (h : Base K) (m : Move) : (K.called φ m).Nodup ∧ K.called φ m ⊆ K.spent φ m := by
  refine ⟨by unfold Keeper.called; cases K.calls φ m <;> simp, ?_⟩
  cases m with
  | release b => exact (release_goes φ h b).2
  | call b => exact (call_goes φ h b).2
  | _ => simp [Keeper.called, Keeper.calls]
theorem one_kind (m : Move) : K.drawn m = [] ∨ K.spent φ m = [] := by
  cases m with
  | commit b => exact .inr rfl
  | _ => exact .inl rfl

/-- What a history leaves: D was drawn, C called, U taken of kits and S spent. -/
structure Past (K : Keeper) (D C U S : List (Bytes × ℕ)) : Prop where
  base : Base K
  drawn : D.Nodup ∧ ∀ x ∈ D, Old (·.next) K x
  called : C.Nodup ∧ C ⊆ S
  kits : U.Nodup ∧ ∀ x ∈ U, Old (·.counter) K x
  live : ∀ x, K.live.count x ≤ 1 ∧ (0 < K.live.count x → Old (·.next) K x)
  spent : ∀ x ∈ S, K.live.count x = 0 ∧ Old (·.next) K x
theorem Past.step {D C U S} (p : Past K D C U S) (m : Move) (hm : ∀ a, m = .keep a → a.link = none) :
    Past (K.move φ m) (D ++ K.drawn m) (C ++ K.called φ m) (U ++ K.kitsTaken φ m) (S ++ K.spent φ m) := by
  have g := goes φ p.base m hm
  obtain ⟨d1, d2⟩ := drawn_new φ p.base m
  obtain ⟨k1, k2⟩ := kits_new φ p.base m
  obtain ⟨c1, c2⟩ := called_spent φ p.base m
  have fresh (x) (o : Old (·.next) K x) : (K.drawn m).count x = 0 := List.count_eq_zero.2 fun k => (d2 x k).1 o
  have was (x) (k : x ∈ K.spent φ m) : 0 < K.live.count x ∧ (K.move φ m).live.count x = 0 := by
    have a := g.live x
    have b := List.count_pos_iff.2 k
    have c := (p.live x).1
    rcases one_kind φ (K := K) m with e | e
    · rw [e, List.count_nil] at a; omega
    · rw [e] at k; simp at k
  refine ⟨g.base, ⟨List.nodup_append.2 ⟨p.drawn.1, d1, fun x a y b e => (d2 y b).1 (e ▸ p.drawn.2 x a)⟩, fun x k => ?_⟩,
    ⟨List.nodup_append.2 ⟨p.called.1, c1, fun x a y b e => ?_⟩, fun x k => ?_⟩,
    ⟨List.nodup_append.2 ⟨p.kits.1, k1, fun x a y b e => (k2 y b).1 (e ▸ p.kits.2 x a)⟩, fun x k => ?_⟩, fun x => ?_, fun x k => ?_⟩
  · exact (List.mem_append.1 k).elim (fun k => g.next x (p.drawn.2 x k)) fun k => (d2 x k).2
  · have := (p.spent x (p.called.2 a)).1
    have := (was y (c2 b)).1
    subst e; omega
  · exact List.mem_append.2 ((List.mem_append.1 k).imp (p.called.2 ·) (c2 ·))
  · exact (List.mem_append.1 k).elim (fun k => g.counter x (p.kits.2 x k)) fun k => (k2 x k).2
  · have a := g.live x
    have b := List.nodup_iff_count_le_one.1 d1 x
    have c := p.live x
    by_cases z : 0 < K.live.count x
    · have := fresh x (c.2 z)
      exact ⟨by omega, fun _ => g.next x (c.2 z)⟩
    · exact ⟨by omega, fun k => (d2 x (List.count_pos_iff.1 (by omega))).2⟩
  · rcases List.mem_append.1 k with k | k
    · have a := g.live x
      have := p.spent x k
      have := fresh x this.2
      exact ⟨by omega, g.next x (p.spent x k).2⟩
    · exact ⟨(was x k).2, g.next x ((p.live x).2 (was x k).1)⟩
theorem Past.along {D C U S} (p : Past K D C U S) (ms : List Move) (hm : ∀ a, .keep a ∈ ms → a.link = none) :
    Past (ms.foldl (Keeper.move φ) K) (D ++ Keeper.along φ Keeper.drawn K ms) (C ++ Keeper.along φ (Keeper.called φ) K ms)
      (U ++ Keeper.along φ (Keeper.kitsTaken φ) K ms) (S ++ Keeper.along φ (Keeper.spent φ) K ms) := by
  induction ms generalizing K D C U S with
  | nil => simpa [Keeper.along] using p
  | cons m ms ih =>
    simpa only [Keeper.along, List.foldl_cons, List.append_assoc] using
      ih (p.step φ m fun a e => hm a (by simp [e])) fun a k => hm a (by simp [k])
theorem unless_free {α : Type} (s : Step (Keeper × α)) (hs : ∀ y, s = .ok y → y.1.free ⊆ K.free) : (K.unlessRefused s).1.free ⊆ K.free := by
  cases s with
  | ok y => exact hs y rfl
  | error w => exact fun _ k => k
theorem listed_free {x : Asked} {y} (e : K.listed φ x = .ok y) : y.1.free ⊆ K.free := by
  simp only [Keeper.listed, bind_ok, need_ok, pure_ok] at e
  obtain ⟨n, -, -, -, -, -, got, -, -, -, rfl⟩ := e
  exact (lessNamed_sub _ _ _).subset
theorem live_sub (h : Base K) (m : Move) : (K.move φ m).live ⊆ K.live ++ K.drawn m := by
  by_cases k : ∃ a, m = .keep a
  · obtain ⟨a, rfl⟩ := k
    simp only [Keeper.move, Keeper.keep]
    split <;> exact List.subset_append_left _ _
  · intro x m'
    have := (goes φ h m fun a e => absurd ⟨a, e⟩ k).live x
    have := List.count_pos_iff.2 m'
    exact List.count_pos_iff.1 (by rw [List.count_append]; omega)
theorem once : Once := fun φ s ms hm => by
  have start : Past (.new s) [] [] [] [] := ⟨⟨by simp [Keeper.new], by simp [Keeper.new], by simp [Keeper.new], by simp [Keeper.new]⟩,
    by simp, by simp, by simp, by simp [Keeper.new, Keeper.live], by simp⟩
  have p := start.along φ ms hm
  simp only [List.nil_append] at p
  exact ⟨p.drawn.1, p.called.1, p.kits.1, List.nodup_iff_count_le_one.2 fun x => (p.live x).1,
    fun x a b => absurd (List.count_pos_iff.2 a) (by rw [(p.spent x b).1]; simp), live_sub φ p.base⟩
end Refine.Ogive.Single
