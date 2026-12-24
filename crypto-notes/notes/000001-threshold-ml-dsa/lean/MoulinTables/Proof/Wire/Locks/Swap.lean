import MoulinTables.Proof.Wire.Locks.SwapRel

/-! # The two hosts agree until a guess is true -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores.Wire.Locks (lazy_pure)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C' : Finset p.Party} {T : Tbl R} {S : Side R} {K : Cells R} {z : Hash R}

theorem Rel.coins (h : Rel C' T S K) (y) : Coins (update T (.hash z) y) K := fun n => by
  rw [show update T (.hash z) y (.coinKeys n) = T (.coinKeys n) from update_of_ne (by simp) _ T]; exact h.coin n
theorem Rel.kits (h : Rel C' T S K) (y) : Kits (update T (.hash z) y) K := fun n => by
  rw [show update T (.hash z) y (.kitKeys n) = T (.kitKeys n) from update_of_ne (by simp) _ T]; exact h.kit n
theorem hash_ne {z' : Hash R} (e : z' ≠ z) (y) : update T (.hash z) y (.hash z') = T (.hash z') := update_of_ne (fun c => e (by cases c; rfl)) _ T
/-- A read at a true point is a read of its spot. -/
theorem read_spot (h : Rel C' T S K) (r : Real C' K z) (e : S.T z = none) :
    Both (fun a b => a.1 = uncast z b.1 ∧ Rel C' a.2 S b.2) (ro Table.law (.hash z) T) (ro (Cell.law R) (.spot (spotOf z)) K) := by
  have t := h.hash z
  rw [if_pos ⟨r, e⟩] at t
  rcases d : K (.spot (spotOf z)) with _ | y
  · rw [d] at t
    have law : Table.law (.hash z) = (Cell.law R (.spot (spotOf z))).map (uncast z) := by cases z <;> exact (PMF.map_id _).symm
    rw [ro_none _ t, ro_none _ d, law, PMF.map_comp]
    refine Both.maps _ fun y => ⟨rfl, ?_⟩
    suffices ∀ K' : Cells R, K' (.spot (spotOf z)) = some y → (∀ c, c ≠ .spot (spotOf z) → K' c = K c) →
        Rel C' (update T (.hash z) (some (uncast z y))) S K' from this _ (update_self (Cell.spot (spotOf z)) (some y) K) fun c e => update_of_ne e _ K
    intro K' here off
    have key (c : Key p) : K' (.key c) = K (.key c) := off _ (by simp)
    have real (z') : Real C' K' z' ↔ Real C' K z' := by simp only [Real, key]
    have cell (c : Cell p) (hc : ∀ y, c ≠ .spot y) : K' c = K c := off c (hc _)
    refine ⟨fun n => (h.coins _ n).imp (fun a => ⟨a.1, fun l c hc => (cell c ?_).trans (a.2 l c hc)⟩) fun ⟨s, a, b⟩ =>
        ⟨s, a, fun l => ⟨(key _).trans (b l).1, (cell _ (by simp)).trans (b l).2⟩⟩,
      fun n => (h.kits _ n).imp (fun a => ⟨a.1, fun l c hc => (cell c ?_).trans (a.2 l c hc)⟩) fun ⟨s, a, b⟩ =>
        ⟨s, a, fun l => ⟨(key _).trans (b l).1, (key _).trans (b l).2.1, (key _).trans (b l).2.2.1, (cell _ (by simp)).trans (b l).2.2.2⟩⟩,
      fun z' => ?_, fun c o => by rw [key]; exact h.opened c o, fun z' s o g hg => ?_, fun z' o => (h.asked z' o).imp_right (Or.imp_right (Or.imp_right ?_))⟩
    · rcases hc with rfl | rfl <;> simp
    · rcases hc with rfl | rfl | rfl | rfl <;> simp
    · rw [real]
      by_cases c : z' = z
      · subst c; rw [if_pos ⟨r, e⟩, here]; exact update_self (Table.hash z') _ T
      · refine (hash_ne c _).trans ((h.hash z').trans ?_)
        split_ifs with a
        · rw [off _ fun q => c (real_unique a.1 r (Cell.spot.inj q))]
        · rfl
    · rw [key]
      by_cases c : spotOf z' = spotOf z
      · have : ∃ g' ∈ guesses z, g'.1 = g.1 := by
          have s₀ := r.2.1
          cases z <;> cases z' <;> cases c
          · rename_i v i j k k'
            have m : (guesses (.body v i j k')).map (·.1) = (guesses (.body v i j k)).map (·.1) := by
              have (α β γ : Type) (l : List α) (a b : List β) (f : α → γ) (e : a.length = b.length) :
                  (l.zip a).map (fun x => f x.1) = (l.zip b).map fun x => f x.1 := by
                refine List.ext_getElem (by simp [e]) fun n _ _ => by simp
              simp only [guesses, List.map_cons, List.map_append, List.map_map, comp_def]
              rw [this _ _ _ _ _ _ (fun n => Key.guard (kitOf v n) j) (s.1.trans s₀.1.symm),
                this _ _ _ _ _ _ (fun n => Key.rej (kitOf v n) j) (s.2.trans s₀.2.symm)]
            exact List.mem_map.1 (m ▸ List.mem_map_of_mem hg)
          · obtain rfl := List.mem_singleton.1 hg; exact ⟨_, List.mem_singleton_self _, rfl⟩
        obtain ⟨g', a, b⟩ := this
        rw [← b, r.2.2 g' a]; nofun
      · exact h.spots z' s (by rwa [off _ fun q => c (Cell.spot.inj q)] at o) g hg
    · simp only [key]; exact id
  · rw [d] at t
    rw [ro_some _ t, ro_some _ d]; exact Both.pure ⟨rfl, h⟩
/-- A read at another point is a read of the table apart. -/
theorem read_apart (h : Rel C' T S K) (r : ¬ Real C' K z) (a : Asked C' S K z) :
    Both (fun x y => x.1 = y.1.1 ∧ Rel C' x.2 y.1.2 y.2) (ro Table.law (.hash z) T) (lawWith (ro (Cell.law R)) (apartCall z S) K) := by
  have t := h.hash z
  rw [if_neg fun c => r c.1] at t
  rw [apartCall, lawWith_map, lawWith_sample, PMF.map_comp]
  rcases d : S.T z with _ | y
  · rw [ro_none _ (t.trans d), ro_none _ d, PMF.map_comp]
    refine Both.maps _ fun y => ⟨rfl, h.coins _, h.kits _, fun z' => ?_, h.opened, h.spots, fun z' o => ?_⟩
    · by_cases c : z' = z
      · subst c; rw [if_neg fun c => r c.1]; exact (update_self (Table.hash z') _ T).trans (update_self z' _ S.T).symm
      · have : update S.T z (some y) z' = S.T z' := update_of_ne c _ _
        exact (hash_ne c _).trans ((h.hash z').trans (by simp only [comp_def, this]))
    · by_cases c : z' = z
      · exact c ▸ a
      · exact h.asked z' (by rwa [← update_of_ne c (some y) S.T])
  · rw [ro_some _ (t.trans d), ro_some _ d, PMF.pure_map]; exact Both.pure ⟨rfl, h⟩
theorem Rel.logs (h : Rel C' T S K) (g : Guess R) : Rel C' T { S with log := g :: S.log } K :=
  { h with asked := fun z o => (h.asked z o).mono (fun _ => List.mem_cons_of_mem _) fun _ _ e => e }
theorem all_drawn (l : List (Guess R)) (h : ∀ g ∈ l, K (.key g.1) ≠ none) :
    lawWith (ro (Cell.law R)) (allTrue l) K = .pure (∀ g ∈ l, K (.key g.1) = some g.2, K) := by
  induction l with
  | nil => exact congrArg PMF.pure (Prod.ext (by simp) rfl)
  | cons g l ih =>
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (h g List.mem_cons_self)
    rw [allTrue, lawWith_seq, run_cell, ro_some _ e, PMF.pure_bind, lawWith_seq, ih fun g m => h g (List.mem_cons_of_mem _ m), PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (by simp [e]) rfl)

/-! ## Bad states -/
theorem cells_grow {α : Type} (c : Code R α) (K : Cells R) : ∀ r ∈ (lawWith (ro (Cell.law R)) c K).support, ∀ y v, K y = some v → r.2 y = some v :=
  fun r hr y v e => lawWith_inv (Inv := fun K => K y = some v) (fun x K e r hr => by
    obtain ⟨a, b⟩ := mem_ro _ hr
    rw [a]; by_cases c : y = x
    · subst c; rw [update_self, b v e]
    · rwa [update_of_ne c]) c e r hr
theorem leaves_seq {α β : Type} (c : Code R α) {f : α → Code R β} {P : β → Prop} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem log_grows (x : Op R) (S : Side R) : Leaves (fun r => ∀ g ∈ S.log, g ∈ r.2.log) (onCells C' true x S) := by
  cases x with
  | secrets v | kit κ => exact leaves_seq _ fun _ _ e => e
  | own y => exact leaves_seq _ fun _ => leaves_seq (cell (.spot y)) fun _ _ e => e
  | «open» v U => exact leaves_seq _ fun _ _ e => e
  | test κ j k =>
    refine leaves_seq _ fun _ => ?_
    dsimp only
    split_ifs
    · exact leaves_seq _ fun _ _ e => e
    · exact fun _ => List.mem_cons_of_mem _
  | hash z =>
    simp only [onCells]
    split_ifs
    · exact leaves_seq _ fun _ _ e => e
    split
    · exact leaves_seq _ fun _ _ => List.mem_cons_of_mem _
    · refine leaves_seq _ fun _ => ?_
      split_ifs <;> exact leaves_seq _ fun _ _ e => e
theorem bad_stays (x : Op R) (s : Side R × Cells R) (b : Bad s) : ∀ r ∈ (second C' true x s).support, Bad r.2 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨g, m, e⟩ := b
  exact ⟨g, lawWith_leaves (log_grows x s.1) _ y hy g m, cells_grow _ _ y hy _ _ e⟩
theorem bad_risk (s : Side R × Cells R) : ind (Bad s) ≤ risk s := by
  by_cases b : Bad s
  swap
  · rw [ind_neg b]; exact zero_le
  obtain ⟨g, m, e⟩ := b
  suffices ∀ (l : List (Guess R)) K, g ∈ l → K (.key g.1) = some g.2 → ∀ r ∈ (lawWith (ro (Cell.law R)) (anyTrue l) K).support, r.1 by
    rw [risk, MoulinCores.Blur.lazy_ro, ← mean_ind_true, mean_map]
    exact (ind_le_one _).trans (le_mean _ fun r hr => (ind_pos (this _ _ m e r hr)).ge)
  intro l
  induction l with
  | nil => exact fun _ m => nomatch m
  | cons a l ih =>
    intro K m e r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hx
      rw [run_cell] at hw
      exact .inl ((mem_ro _ hw).2 _ e)
    · exact .inr (ih _ m (cells_grow _ _ x hx _ _ e) y hy)

theorem swap_step (x : Op R) (T : Tbl R) (s : Side R × Cells R) (o : Owned C' x) (h : Rel C' T s.1 s.2) (nb : ¬ Bad s) :
    Both (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Rel C' r.2 r'.2.1 r'.2.2) (first x T) (second C' true x s) := by
  obtain ⟨S, K⟩ := s
  suffices Both (fun r (r' : (x.Val × Side R) × Cells R) => Bad (r'.1.2, r'.2) ∨ r.1 = r'.1.1 ∧ Rel C' r.2 r'.1.2 r'.2) (first x T)
      (lawWith (ro (Cell.law R)) (onCells C' true x S) K) by
    rw [← PMF.map_id (first x T)]; exact Both.map this
  unfold first
  cases x with
  | secrets v =>
    simp only [onTables, onCells, lawWith_map]
    rw [← PMF.map_id (lawWith tab _ T)]
    exact Both.map ((look_secrets h v).mono fun _ _ e => .inr ⟨e.1, e.2.1⟩)
  | kit κ =>
    simp only [onTables, onCells, lawWith_map]
    erw [tab_look]
    rw [← PMF.map_id (ro _ _ T)]
    exact Both.map ((look_kit h κ).mono fun _ _ e => .inr ⟨e.1, e.2.1⟩)
  | «open» v U =>
    simp only [onTables, onCells, if_true, map_eq_pure_bind, lawWith_seq, pure_bind, lawWith_pure]
    refine (look_secrets h v).seq ?_
    rintro ⟨s, T₁⟩ ⟨_, K₁⟩ ⟨rfl, h₁, l₁, a₁⟩
    refine Both.pure (.inr ⟨trivial, { h₁ with opened := fun c hc => hc.elim (h₁.opened c) fun hc => ?_ }⟩)
    cases c with
    | gate n l => obtain rfl : n = v.list.coin := hc.2; rw [(a₁.1 l).1]; nofun
    | rej κ l => obtain ⟨i, rfl⟩ := hc.2; rw [(a₁.2 i l).1]; nofun
    | acc κ l => obtain ⟨i, rfl⟩ := hc.2; rw [(a₁.2 i l).2.1]; nofun
    | guard κ l => obtain ⟨i, rfl⟩ := hc.2; rw [(a₁.2 i l).2.2.1]; nofun
  | own y =>
    simp only [onTables, onCells, if_true, lawWith_seq, pure_bind]
    refine (look_secrets h y.view).seq ?_
    rintro ⟨s, T₁⟩ ⟨_, K₁⟩ ⟨rfl, h₁, l₁, a₁⟩
    have r := real_point o a₁
    rw [lawWith_map, lawWith_map, tab_look, run_cell]
    by_cases e : S.T (y.point s) = none
    · refine Both.map ?_
      cases y <;> exact (read_spot h₁ r e).mono fun _ _ e => .inr e
    · obtain ⟨g, m, b⟩ := h₁.bad r e
      refine Both.of_forall _ fun w hw _ => .inl ?_
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
      exact ⟨g, m, cells_grow (cell (.spot y)) K₁ u (by rwa [run_cell]) _ _ b⟩
  | test κ j k =>
    simp only [onTables, onCells, if_true, map_eq_pure_bind, lawWith_seq, pure_bind, lawWith_pure]
    erw [tab_look]
    refine (look_kit h κ).seq ?_
    rintro ⟨s, T₁⟩ ⟨_, K₁⟩ ⟨rfl, h₁, l₁, a₁⟩
    split_ifs with c
    · rw [lawWith_seq, run_cell, ro_some _ (a₁ j).2.1, PMF.pure_bind]; exact Both.pure (.inr ⟨rfl, h₁⟩)
    · refine Both.pure ?_
      by_cases e : k = (s j).1.1 + (s j).1.2
      · exact .inl ⟨_, List.mem_cons_self, e ▸ (a₁ j).2.1⟩
      · exact .inr ⟨eq_false e, h₁.logs _⟩
  | hash z =>
    simp only [onTables, onCells]
    erw [tab_look]
    split_ifs with c
    · exact (read_apart h (fun r => c.elim r.1 fun n => n r.2.1) (c.elim .inl fun n => .inr (.inl n))).mono fun _ _ e => .inr e
    rw [not_or, not_not] at c
    split
    · rename_i g e
      have m := List.mem_of_find?_eq_some e
      by_cases r : Real C' K z
      · refine Both.of_forall _ fun w hw _ => .inl ?_
        obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hw
        exact ⟨g, List.mem_cons_self, cells_grow _ _ u hu _ _ (r.2.2 g m)⟩
      · exact (read_apart (h.logs g) r (.inr (.inr (.inl ⟨g, m, List.mem_cons_self⟩)))).mono fun _ _ e => .inr e
    · rename_i e
      have d (g) (m : g ∈ guesses z) : K (.key g.1) ≠ none := h.opened _ (by simpa using List.find?_eq_none.1 e g m)
      rw [lawWith_seq, all_drawn _ d, PMF.pure_bind]
      split_ifs with a
      · have r : Real C' K z := ⟨c.1, c.2, a⟩
        rw [lawWith_map, run_cell, ← PMF.map_id (ro Table.law _ T)]
        exact Both.map ((read_spot h r (by_contra fun n => nb (h.bad r n))).mono fun _ _ e => .inr e)
      · refine (read_apart h (fun r => a r.2.2) (.inr (.inr (.inr ?_)))).mono fun _ _ e => .inr e
        obtain ⟨g, m, n⟩ : ∃ g ∈ guesses z, K (.key g.1) ≠ some g.2 := by simpa using a
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (d g m)
        exact ⟨g, m, x, hx, fun q => n (q ▸ hx)⟩

theorem swap : Swap := fun p R C' E o => by
  have start : Rel C' (fun _ => none : Tbl R) {} fun _ => none :=
    ⟨fun _ => .inl ⟨rfl, fun _ _ _ => rfl⟩, fun _ => .inl ⟨rfl, fun _ _ _ => rfl⟩, fun z => by split_ifs <;> rfl, nofun, fun _ _ e => absurd rfl e,
      fun _ e => absurd rfl e⟩
  obtain ⟨a, b⟩ := until_both (Rel := fun T s => Rel C' T s.1 s.2) swap_step bad_stays E o (s := fun _ => none) (t := ({}, fun _ => none)) (.inr start)
  refine ⟨a.trans ?_, ?_⟩
  · rw [mean_add]; exact add_le_add le_rfl (mean_mono _ fun r _ => bad_risk r.2)
  · refine le_trans ?_ (add_le_add b le_rfl)
    rw [lose₂, ← mean_add]
    refine mean_mono _ fun r _ => ?_
    by_cases c : Bad r.2
    · exact (ind_le_one _).trans (((ind_pos c).ge.trans (bad_risk _)).trans le_add_self)
    · simp only [c, not_false_iff, and_true]; exact le_self_add

end MoulinTables.Wire.Locks
