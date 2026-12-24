import LargeTables.Proof.Wire.SwapTools

/-! # The relation between the cells of the two hosts -/
noncomputable section
namespace LargeTables.Wire.Swap
open Common Common.KeyOnly Finset Function Classical
open MoulinTables.Wire.Locks (Both)
variable {p : Profile} {R : Rings p}

/-- The cells that both hosts share. -/
def Base : Cell R → Prop | .table (.hash _) | .spot _ => False | _ => True
def keyVal (K : Cells R) (c : KeyAt p) : Option R.K := K (.table (.key c.use c.view c.pos c.owner))
/-- The call is at the true point. -/
def Real (K : Cells R) (z : Hash R) : Prop := Shaped z ∧ ∀ g ∈ guesses z, keyVal K g.1 = some g.2
/-- The call is at another point, for good. -/
def Off (K : Cells R) (z : Hash R) : Prop := ¬ Shaped z ∨ ∃ g ∈ guesses z, ∃ x, keyVal K g.1 = some x ∧ x ≠ g.2
structure Rel (T K : Cells R) : Prop where
  base : ∀ c, Base c → T c = K c
  hash : ∀ z, T (.table (.hash z)) = if Real K z then (K (.spot (spotOf z))).map (uncast z) else K (.table (.hash z))
  spots : ∀ z : Hash R, Shaped z → K (.spot (spotOf z)) ≠ none → ∀ g ∈ guesses z, keyVal K g.1 ≠ none
  asked : ∀ z, K (.table (.hash z)) ≠ none → Off K z
variable {T T' K K' : Cells R} {z z' : Hash R}

theorem Real.mono (r : Real K z) (h : Grows K K') : Real K' z := ⟨r.1, fun g hg => h _ _ (r.2 g hg)⟩
theorem Off.mono (a : Off K z) (h : Grows K K') : Off K' z := a.imp_right fun ⟨g, a, x, b, c⟩ => ⟨g, a, x, h _ _ b, c⟩
theorem Off.not_real (a : Off K z) (r : Real K z) : False := by
  rcases a with a | ⟨g, a, x, b, c⟩
  · exact a r.1
  · exact c (Option.some.inj (b.symm.trans (r.2 g a)))
theorem Rel.grow (h : Rel T K) (l : Grows K K') (b : ∀ c, Base c → T' c = K' c) (o : ∀ c, ¬ Base c → T' c = T c ∧ K' c = K c) : Rel T' K' := by
  have sp (y) : K' (.spot y) = K (.spot y) := (o (.spot y) id).2
  have hs (z) : K' (.table (.hash z)) = K (.table (.hash z)) := (o (.table (.hash z)) id).2
  refine ⟨b, fun z => ?_, fun z s d g hg => l.ne_none (h.spots z s (sp _ ▸ d) g hg), fun z d => (h.asked z (hs z ▸ d)).mono l⟩
  rw [(o (.table (.hash z)) id).1, h.hash, sp, hs]
  by_cases r : Real K z
  · rw [if_pos r, if_pos (r.mono l)]
  · rw [if_neg r]
    split_ifs with c
    · rcases d : K (.spot (spotOf z)) with _ | y
      · by_contra n; exact ((h.asked z n).mono l).not_real c
      · refine absurd ⟨c.1, fun g hg => ?_⟩ r
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h.spots z c.1 (by rw [d]; nofun) g hg)
        rw [hv, ← show keyVal K' g.1 = some v from l _ _ hv]; exact c.2 g hg
    · rfl
/-- Code that reads shared cells keeps the relation. -/
theorem Rel.run {α : Type} (h : Rel T K) {q : OnCells R α} (hq : Pure Base q) :
    Both (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2 ∧ Grows K r'.2 ∧ Replays Cell.law q r'.1 r'.2) (lawWith (ro Cell.law) q T) (lawWith (ro Cell.law) q K) :=
  (both_pure hq h.base).mono fun _ _ ⟨a, b, c, d, e⟩ => ⟨a, h.grow d b c, d, e⟩

theorem keys_eq (s : Shaped z) : (guesses z).map (·.1) = (spotOf z).keys := by
  cases z with
  | body v i j k =>
    have s : k.2.length = i := s
    simp only [guesses, spotOf, Spot.keys, List.map_cons, List.map_map, List.cons.injEq, true_and]
    exact List.ext_getElem (by simp [s]) fun n _ _ => by simp
  | _ => rfl
theorem real_unique (r : Real K z) (r' : Real K z') (e : spotOf z = spotOf z') : z = z' := by
  cases z <;> cases z' <;> cases e
  · rename_i v j k k'
    rw [show k = k' from Option.some.inj ((r.2 _ List.mem_cons_self).symm.trans (r'.2 _ List.mem_cons_self))]
  · rename_i v i j k k'
    rw [show k = k' from Option.some.inj ((r.2 _ List.mem_cons_self).symm.trans (r'.2 _ List.mem_cons_self))]
  · rename_i v i j k k'
    obtain ⟨a, b⟩ := k; obtain ⟨a', b'⟩ := k'
    have e₁ : a = a' := Option.some.inj ((r.2 _ List.mem_cons_self).symm.trans (r'.2 _ List.mem_cons_self))
    have s : b.length = i := r.1
    have s' : b'.length = i := r'.1
    have at' {a : R.K} {b : List R.K} (r : Real K (.body v i j (a, b))) (n) (hn : n < b.length) : keyVal K ⟨.next, home v n, n, j⟩ = some b[n] :=
      r.2 (⟨.next, home v n, n, j⟩, b[n]) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(b[n], n), List.mk_mem_zipIdx_iff_getElem?.2 (by simp [hn]), rfl⟩))
    rw [e₁, show b = b' from List.ext_getElem (s.trans s'.symm) fun n h h' => Option.some.inj ((at' r n h).symm.trans (at' r' n h'))]

theorem hash_ne (e : z' ≠ z) (y) : update T (.table (.hash z)) y (.table (.hash z')) = T (.table (.hash z')) :=
  update_of_ne (fun c => e (by cases c; rfl)) _ T
/-- A read at a true point is a read of its spot. -/
theorem read_spot (h : Rel T K) (r : Real K z) :
    Both (fun a b => a.1 = uncast z b.1 ∧ Rel a.2 b.2) (ro Cell.law (.table (.hash z)) T) (ro Cell.law (.spot (spotOf z)) K) := by
  have t := h.hash z
  rw [if_pos r] at t
  rcases d : K (.spot (spotOf z)) with _ | y
  · rw [d] at t
    have law : Cell.law (.table (.hash z)) = (Cell.law (R := R) (.spot (spotOf z))).map (uncast z) := by cases z <;> exact (PMF.map_id _).symm
    rw [ro_none _ t, ro_none _ d, law, PMF.map_comp]
    refine Both.maps _ fun y => ⟨rfl, ?_⟩
    suffices ∀ K' : Cells R, K' (.spot (spotOf z)) = some y → (∀ c, c ≠ .spot (spotOf z) → K' c = K c) →
        Rel (update T (.table (.hash z)) (some (uncast z y))) K' from this _ (update_self (Cell.spot (spotOf z)) (some y) K) fun c e => update_of_ne e _ K
    intro K' here off
    have key (c : KeyAt p) : keyVal K' c = keyVal K c := off _ (by simp)
    have real (z') : Real K' z' ↔ Real K z' := by simp only [Real, key]
    refine ⟨fun c hc => ?_, fun z' => ?_, fun z' s o g hg => ?_, fun z' o => ?_⟩
    · rw [update_of_ne (by rintro rfl; exact hc), off c (by rintro rfl; exact hc), h.base c hc]
    · rw [real]
      by_cases c : z' = z
      · subst c; rw [if_pos r, here]; exact update_self (Cell.table (.hash z')) _ T
      · refine (hash_ne c _).trans ((h.hash z').trans ?_)
        split_ifs with a
        · rw [off _ fun q => c (real_unique a r (Cell.spot.inj q))]
        · rw [off _ (by simp)]
    · rw [key]
      by_cases c : spotOf z' = spotOf z
      · obtain ⟨g', a, b⟩ : ∃ g' ∈ guesses z, g'.1 = g.1 :=
          List.mem_map.1 (by rw [keys_eq r.1, ← c, ← keys_eq s]; exact List.mem_map_of_mem hg)
        rw [← b, r.2 g' a]; nofun
      · exact h.spots z' s (by rwa [off _ fun q => c (Cell.spot.inj q)] at o) g hg
    · rw [off _ (by simp)] at o
      simpa only [Off, key] using h.asked z' o
  · rw [d] at t
    rw [ro_some _ t, ro_some _ d]; exact Both.pure ⟨rfl, h⟩
/-- A read at another point is a read of the table apart. -/
theorem read_apart (h : Rel T K) (a : Off K z) :
    Both (fun x y => x.1 = y.1 ∧ Rel x.2 y.2) (ro Cell.law (.table (.hash z)) T) (ro Cell.law (.table (.hash z)) K) := by
  have t := h.hash z
  rw [if_neg a.not_real] at t
  rcases d : K (.table (.hash z)) with _ | y
  · rw [ro_none _ (t.trans d), ro_none _ d]
    refine Both.maps _ fun y => ⟨rfl, ?_⟩
    suffices ∀ K' : Cells R, K' (.table (.hash z)) = some y → (∀ c, c ≠ .table (.hash z) → K' c = K c) →
        Rel (update T (.table (.hash z)) (some y)) K' from this _ (update_self (Cell.table (.hash z)) (some y) K) fun c e => update_of_ne e _ K
    intro K' here off
    have key (c : KeyAt p) : keyVal K' c = keyVal K c := off _ (by simp)
    have real (z') : Real K' z' ↔ Real K z' := by simp only [Real, key]
    refine ⟨fun c hc => ?_, fun z' => ?_, fun z' s o g hg => ?_, fun z' o => ?_⟩
    · rw [update_of_ne (by rintro rfl; exact hc), off c (by rintro rfl; exact hc), h.base c hc]
    · rw [real]
      by_cases c : z' = z
      · subst c; rw [if_neg a.not_real, here]; exact update_self (Cell.table (.hash z')) _ T
      · rw [hash_ne c, h.hash z', off (.spot _) (by simp), off (.table (.hash z')) fun q => c (by cases q; rfl)]
    · rw [key]; exact h.spots z' s (by rwa [off _ (by simp)] at o) g hg
    · by_cases c : z' = z
      · subst c; simpa only [Off, key] using a
      · rw [off _ fun q => c (by cases q; rfl)] at o
        simpa only [Off, key] using h.asked z' o
  · rw [ro_some _ (t.trans d), ro_some _ d]; exact Both.pure ⟨rfl, h⟩

end LargeTables.Wire.Swap
