import LargeTables.Proof.Join.Keeps.Tidy.Tools

/-! # Moves leave much in place -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
theorem Grows.refl₀ (s : F.Home × F.setting.Func) : Grows M s s :=
  ⟨fun _ B h => ⟨B, h, rfl, rfl, fun _ _ h => h, fun _ _ => rfl⟩, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ h => h,
    fun _ _ h => ⟨h, rfl⟩, ⟨id, id⟩, fun _ _ h => h⟩
theorem grows_of₀ (hw : Rewrites C' M.change) {s s'} (t : Tidy C C' X M s.2) (m : Moves C C' N X M k₀ s s') : Grows M s s' := by
  have r := Grows.refl₀ (M := M) s
  cases m with
  | same => exact r
  | key s f h => exact { r with key := fun e => by simp [e] at h }
  | share s f key y ring f' h₁ h₂ h₃ h₄ =>
    subst h₄
    exact { r with store := fun _ _ _ h => store_fold₀ _ id _ h, stored := fun j kid h => (h₃ j kid h).elim }
  | draw | spend | ready => exact { r with }
  | start s f j x next y rid priv B h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ =>
    have hj : j ∉ C := t.honest j (by simp [h₅])
    refine { r with records := fun rid' B₀ h => ?_, joined := fun i n a h => put_some₀ (t.fresh j _ (.inr ⟨rfl, by simp [h₅]⟩)) h, stored := fun i kid h => ⟨?_, rfl⟩ }
    · by_cases e : rid' = rid
      · subst e
        have eB : B = B₀ := by rw [h₇]; simp only at h; rw [h]; rfl
        subst eB
        refine ⟨{ B with priv := update B.priv j (some priv) }, by simp [joinedAt], rfl, rfl, fun i a hi => ?_, fun g hg => ?_⟩
        · have : i ≠ j := by rintro rfl; simp [h₉] at hi
          simp [update_of_ne this, hi]
        · have := (t.first _ _ g h hg).1 j hj; simp [h₉] at this
      · exact ⟨B₀, by simp only [joinedAt, update_of_ne e]; exact h, rfl, rfl, fun _ _ h => h, fun _ _ => rfl⟩
    · by_cases e : i = j
      · subst e; simp only at h; rw [h] at h₁; simp [Home.at, next_stored₀ h₁]
      · simpa [Home.at, update_of_ne e] using h
  | first s f j n g _ h | second s f j n g _ _ _ _ _ _ h | stop s f j _ _ _ _ h | opens s f j _ _ _ _ _ h | images s f j _ _ _ _ _ h =>
    exact Grows.at₀ (by simp [h]) rfl (fun _ _ => rfl) id id fun _ h => h
  | seeds s f j _ _ _ _ _ h => exact Grows.at₀ (by simp [h]) rfl (fun _ _ => rfl) (fun _ => trivial) id fun _ h => h
  | stores s f j _ _ _ _ _ h =>
    exact Grows.at₀ (by simp [h]) rfl (fun i hi => by simp [storedAt, update_of_ne hi]) id .inl fun k h => by simp [storedAt, h]
  | collect s f j n o g kid out =>
    refine { r with stored := fun i kid h => ⟨h, ?_⟩, key := fun _ k h => (held_key₀ ..).trans h }
    by_cases e : i = j
    · subst e; simp [collected, learn_key₀]
    · simp [collected, update_of_ne e]
  | desk s f W h₁ h₂ => exact { r with stored := fun i kid h => ⟨h, by simp [h₁]⟩, key := fun _ k h => h₂.trans h }
  | again s f i n rid g B h₁ h₂ h₃ => exact { r with passed := fun _ _ _ h => put_some₀ h₃ h }
  | pass s f i n rid g shift y piece B h₁ h₂ h₃ h₄ h₅ h₆ =>
    obtain ⟨o', e⟩ := pass_eq₀ hw f i n rid g B (B.prog.outs C' (valuesOf C' f B piece shift) y) (orderOf f i n = some .first)
    simp only [e]
    refine { r with records := fun rid' B₀ h => ?_, passed := fun _ _ _ h => put_some₀ h₃ h, made := fun g' o h => ?_ }
    · by_cases e : rid' = rid
      · subst e
        obtain rfl : B = B₀ := Option.some.inj (h₂.symm.trans h)
        exact ⟨{ B with first := some g }, by simp [firstAt], rfl, rfl, fun _ _ h => h, fun g hg => by simp [h₅] at hg⟩
      · exact ⟨B₀, by simp only [firstAt, update_of_ne e]; exact h, rfl, rfl, fun _ _ h => h, fun _ _ => rfl⟩
    · have : g' ≠ g := by rintro rfl; simp only at h; simp [h₆] at h
      simp only [firstAt, update_of_ne this]; exact h

/-! ## Given wires and first passes stay -/
variable {s s' : F.Home × F.setting.Func} (G : Grows M s s')
include G
theorem Grows.outs₀ {g} (h : (s.2.made g).isSome) (j : p.Party) : s'.2.outs j g = s.2.outs j g := by
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 h
  simp only [Func.outs, e, G.made g o e]
omit G in
theorem made_of_outs₀ {f : F.setting.Func} {g j ρ x} (h : (f.outs j g ρ x).isSome) : (f.made g).isSome := by
  rcases e : f.made g with _ | o
  · simp [Func.outs, e] at h
  · rfl
omit G in
theorem held_some₀ {f : F.setting.Func} {g i ρ x} (h : (f.held i g ρ x).isSome) : (∃ n, f.passed i n = some g) ∧ (f.made g).isSome := by
  unfold Func.held at h
  split_ifs at h with c
  · exact ⟨c, made_of_outs₀ h⟩
  · simp at h
theorem Grows.given₀ {P : F.setting.Program} {i ρ w} (h : (P.given i s.2.store (s.2.held i) ρ w).isSome) :
    P.given i s'.2.store (s'.2.held i) ρ w = P.given i s.2.store (s.2.held i) ρ w ∧
    ∀ j, P.given j s'.2.store (s'.2.outs j) ρ w = P.given j s.2.store (s.2.outs j) ρ w := by
  unfold Program.given at h ⊢
  split at h
  · next l _ =>
    split_ifs at h ⊢
    · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ h)
      simp [e, G.store _ _ _ e]
    · simp at h
  · next ρ' g x m _ =>
    obtain ⟨⟨n, a⟩, b⟩ := held_some₀ (f := s.2) (g := g) (i := i) (ρ := ρ') (x := x) (by
      rcases e : s.2.held i g ρ' x with _ | o
      · simp [e] at h
      · rfl)
    have e : s'.2.held i g = s.2.held i g := by rw [Func.held, Func.held, if_pos ⟨n, G.passed _ _ _ a⟩, if_pos ⟨n, a⟩, G.outs₀ b]
    exact ⟨by rw [e], fun j => by rw [G.outs₀ b]⟩
  · exact ⟨rfl, fun _ => rfl⟩
theorem Grows.givenOf₀ {P : F.setting.Program} {i} (h : ∀ ρ w, (P.given i s.2.store (s.2.held i) ρ w).isSome) : givenOf s'.2 P = givenOf s.2 P := by
  funext ρ w j; simp only [Over.givenOf, (G.given₀ (h ρ w)).2 j]
omit G in
theorem Came.made₀ (hw : Rewrites C' M.change) {f : F.setting.Func} {g B} (c : Came C' M f g B) : (f.made g).isSome := by
  obtain ⟨piece, shift, y, -, -, c⟩ := c
  simp only at c
  split_ifs at c
  · obtain ⟨f₀, a, b⟩ := c
    obtain ⟨new, e | e⟩ := hw f₀ g <;> simp [b, e, a]
  · simp [c]
theorem Grows.came₀ (hw : Rewrites C' M.change) {g B i} (h : ∀ ρ w, (B.prog.given i s.2.store (s.2.held i) ρ w).isSome) (c : Came C' M s.2 g B) :
    Came C' M s'.2 g B := by
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (c.made₀ hw)
  have e' : s'.2.made g = s.2.made g := (G.made g o e).trans e.symm
  obtain ⟨piece, shift, y, a, b, c⟩ := c
  exact ⟨piece, shift, y, a, b, by simpa only [valuesOf, G.givenOf₀ h, e'] using c⟩

end LargeTables.Run.Over
