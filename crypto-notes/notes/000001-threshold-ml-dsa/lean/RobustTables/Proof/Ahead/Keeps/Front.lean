import RobustTables.Proof.Ahead.Keeps.Step

/-! # What the record of batches keeps -/
noncomputable section
namespace RobustTables.Ahead.Keeps
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {F F' : X.Front} {W W' : X.Held} {G G' : X.Grove} {V V' : Vault p} {x : X.Move} {ε : ℝ}

theorem move_stage (F : X.Front) (j b s l n) : (F.move j b s).stage l n = if l = j ∧ n = b then s else F.stage l n := by
  by_cases e : l = j <;> simp [Front.move, e, update_apply]
/-- An attempt of a batch for which a party has a leaf. -/
theorem mem_leaves (ok : X.Ok ε) {b j a} : a ∈ X.leaves b j ↔ X.batch (.attempt a) = b ∧ j ∈ members a := by
  rw [← (ok.items b).2, leaves, List.mem_filter, attempts, List.mem_filterMap, decide_eq_true_eq]
  refine and_congr_left' ⟨fun ⟨y, m, e⟩ => ?_, fun m => ⟨_, m, rfl⟩⟩
  cases y <;> cases e
  exact m
theorem foldl_off {A B D : Type} {_ : DecidableEq A} (k : D → A) (f : D → B) (l : List D) (g : A → B) {a : A} (h : ∀ r ∈ l, k r ≠ a) :
    l.foldl (fun g r => update g (k r) (f r)) g a = g a := by
  induction l generalizing g with
  | nil => rfl
  | cons r l ih => rw [List.foldl_cons, ih _ fun s m => h s (List.mem_cons_of_mem _ m), update_of_ne (h r List.mem_cons_self).symm]

variable (C) in
/-- The part of `Grows` on the record of batches. -/
structure Later (x : X.Move) (F F' : X.Front) : Prop where
  names : ∀ y m, F.names y = some m → F'.names y = some m
  points : ∀ a, F.names (some (.attempt a)) ≠ none → F'.points a = F.points a
  chosen : ∀ b K, F.chosen b = some K → F'.chosen b = some K
  fresh : ∀ j b, F'.stage j b = .fresh → F.stage j b = .fresh
  busy : ∀ j b, Busy (F'.stage j b) → Busy (F.stage j b) ∨ x = .lock j b ∧ F.MayLock C j b
  live : F.live ⊆ F'.live
  spoiled : F.spoiled ⊆ F'.spoiled
theorem Later.same (a : F'.names = F.names) (b : F'.points = F.points) (c : F'.chosen = F.chosen) (d : F'.stage = F.stage) (e : F'.live = F.live)
    (f : F'.spoiled = F.spoiled) : Later C x F F' :=
  ⟨fun _ _ u => a ▸ u, fun _ _ => b ▸ rfl, fun _ _ u => c ▸ u, fun _ _ u => d ▸ u, fun _ _ u => .inl (d ▸ u), e.ge, f.ge⟩
theorem Later.outside (h : Later C x F F') {a} (o : Outside F a) : Outside F' a := o.imp fun K u => ⟨h.chosen _ K u.1, u.2⟩
theorem base_same (h : Base C F W) (a : F'.names = F.names) (c : F'.chosen = F.chosen) (d : F'.stage = F.stage) (e : F'.live = F.live)
    (f : F'.spoiled = F.spoiled) : Base C F' W :=
  ⟨by rw [a, d]; exact h.locked, by rw [a]; exact h.made, by rw [d, e]; exact h.live, by rw [e, f]; exact h.apart, by rw [c, d]; exact h.chosen,
    by unfold Outside; rw [c]; exact h.committed⟩
theorem base_desk (h : Base C F W) (a : W.desk.book.made ⊆ W'.desk.book.made) (b : ∀ y ∈ W'.desk.committed, y ∈ W.desk.committed ∨ Outside F y.2) :
    Base C F W' := ⟨h.locked, fun y e => a (h.made y e), h.live, h.apart, h.chosen, fun y e => (b y e).elim (h.committed y) id⟩
/-- One stage moves. -/
theorem staged (h : Base C F W) {j b s} (a : F'.names = F.names) (b' : F'.points = F.points) (d : F'.stage = (F.move j b s).stage)
    (c : ∀ n K, F.chosen n = some K → F'.chosen n = some K) (e : F.live ⊆ F'.live) (f : F'.spoiled = F.spoiled) (g : ∀ n ∈ F.spoiled, n ∉ F'.live)
    (s₁ : s ≠ .fresh) (s₂ : Busy s → Busy (F.stage j b) ∨ x = .lock j b ∧ F.MayLock C j b) (s₃ : s = .ready ∨ s = .passed → b ∈ F'.live)
    (s₄ : s = .passed → F'.chosen b ≠ none) : Base C F' W ∧ Later C x F F' := by
  have l : Later C x F F' := by
    refine ⟨fun _ _ u => a ▸ u, fun _ _ => b' ▸ rfl, c, fun l n u => ?_, fun l n u => ?_, e, f.ge⟩ <;> rw [d, move_stage] at u <;> split_ifs at u with w
    exacts [(s₁ u).elim, u, w.1 ▸ w.2 ▸ s₂ u, .inl u]
  refine ⟨⟨fun i n u => ?_, a ▸ h.made, fun i n u => ?_, f ▸ g, fun i n u => ?_, fun y u => l.outside (h.committed y u)⟩, l⟩
  · rw [a]; exact (l.busy i n u).elim (h.locked i n) fun w => ⟨w.2.1, w.2.2.2⟩
  · rw [d, move_stage] at u; split_ifs at u with w
    exacts [w.2 ▸ s₃ u, e (h.live i n u)]
  · rw [d, move_stage] at u; split_ifs at u with w
    · exact w.2 ▸ s₄ u
    · obtain ⟨K, w⟩ := Option.ne_none_iff_exists'.1 (h.chosen i n u)
      rw [c n K w]; nofun
theorem noted (h : Base C F W) {made} (m : made ⊆ W.desk.book.made) (x : X.Move) :
    (Base C (F.note made x) W ∧ Later C x F (F.note made x)) ∧ (F.note made x).formed = F.formed := by
  have same : (Base C F W ∧ Later C x F F) ∧ F.formed = F.formed := ⟨⟨h, .same rfl rfl rfl rfl rfl rfl⟩, rfl⟩
  cases x with
  | name y n k =>
    simp only [Front.note]; split_ifs with e
    swap
    · exact same
    have old {z} (u : F.names z ≠ none) : update F.names y (some n) z = F.names z := update_of_ne (by rintro rfl; exact u e.1) ..
    refine ⟨⟨⟨fun j b u => ?_, fun z u => ?_, h.live, h.apart, h.chosen, h.committed⟩, fun z k u => (old (by simp [u])).trans u,
      fun a u => if_neg (by rintro rfl; exact u e.1), fun _ _ u => u, fun _ _ u => u, fun _ _ u => .inl u, subset_rfl, subset_rfl⟩, rfl⟩
    · obtain ⟨a, b, c⟩ := h.locked j b u
      exact ⟨a, (old b).trans_ne b, fun z w => (old (c z w)).trans_ne (c z w)⟩
    · by_cases w : some z = y
      · exact m (e.2 z w.symm)
      · exact h.made z fun c => u ((update_of_ne w ..).trans c)
  | spoil b =>
    simp only [Front.note]; split_ifs with e
    · exact same
    · exact ⟨⟨⟨h.locked, h.made, h.live, fun n u => u.elim (fun w => w ▸ e) (h.apart n), h.chosen, h.committed⟩,
        fun _ _ u => u, fun _ _ => rfl, fun _ _ u => u, fun _ _ u => u, fun _ _ u => .inl u, subset_rfl, Set.subset_insert ..⟩, rfl⟩
  | ready j b =>
    simp only [Front.note]; split_ifs with e
    swap
    · exact same
    exact ⟨staged h rfl rfl rfl (fun _ _ u => u) (Set.subset_insert ..) rfl (fun n u w => w.elim (fun c => e.2 (c ▸ u)) (h.apart n u)) nofun
      (fun _ => .inl (.inl e.1)) (fun _ => .inl rfl) nofun, rfl⟩
  | pass j b K =>
    simp only [Front.note]; split_ifs with e
    swap
    · exact same
    refine ⟨staged h rfl rfl rfl (fun n L u => ?_) subset_rfl rfl h.apart nofun (fun _ => .inl (.inr (.inl e.1))) (fun _ => h.live j b (.inl e.1))
      (fun _ => by simp), rfl⟩
    by_cases w : n = b
    · subst w; simp [e.2.2 L u]
    · exact (update_of_ne w ..).trans u
  | dismiss j b =>
    exact ⟨staged h rfl rfl rfl (fun _ _ u => u) subset_rfl rfl h.apart nofun (fun u => by simp [Busy] at u) nofun nofun, rfl⟩
  | late x =>
    cases x with
    | call x named =>
      cases x with
      | restart j =>
        have st (l n) : (F.note made (.late (.call (.restart j) named))).stage l n = F.stage l n ∨
            (F.note made (.late (.call (.restart j) named))).stage l n = .gone := by
          by_cases e : l = j
          · subst e; simp only [Front.note, update_self]; split_ifs with u
            exacts [.inl u.symm, .inr rfl]
          · exact .inl (congrFun (update_of_ne e ..) n)
        have back {l n} {P : Firm.Stage → Prop} (g : ¬ P .gone) (u : P ((F.note made (.late (.call (.restart j) named))).stage l n)) : P (F.stage l n) := by
          rcases st l n with e | e <;> rw [e] at u
          exacts [u, (g u).elim]
        exact ⟨⟨⟨fun l n u => h.locked l n (back (by simp [Busy]) u), h.made, fun l n u => h.live l n (back (P := fun s => s = .ready ∨ s = .passed) (by simp) u),
          h.apart, fun l n u => h.chosen l n (back (P := (· = .passed)) nofun u), h.committed⟩, fun _ _ u => u, fun _ _ => rfl, fun _ _ u => u,
          fun l n u => back (P := (· = .fresh)) nofun u, fun l n u => .inl (back (by simp [Busy]) u), subset_rfl, subset_rfl⟩, rfl⟩
      | _ => exact same
    | _ => exact same
  | _ => exact same
/-- A party that may take an attempt has passed a run whose set does not hold it. -/
theorem outside_of_hold (h : Base C F W) {j a} (e : F.MayHold j (.attempt a)) : Outside F a := by
  obtain ⟨K, u⟩ := Option.ne_none_iff_exists'.1 (h.chosen j _ e.1)
  exact ⟨K, u, fun m => e.2 ⟨e.1, K, u, m⟩⟩
/-- The parts together. -/
theorem grows (l : Later C x G.front G'.front) (f : G'.front.formed = G.front.formed) (f' : G'.leaf = G.leaf)
    (s : (∀ j a, x ≠ .commit j a ∧ x ≠ .audit j a) → G'.set = G.set) {key take} (w : Went key take W.desk V W'.desk V') : Grows C x G W V G' W' V' :=
  ⟨l.names, l.points, l.chosen, l.fresh, l.busy, l.live, l.spoiled, fun _ _ _ => by rw [f, f']; exact ⟨rfl, rfl⟩, s, w.made, w.stay.1, w.committed.ge,
    fun _ => w.committed⟩

end RobustTables.Ahead.Keeps
