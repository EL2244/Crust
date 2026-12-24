import LargeTables.Proof.Join.Values.Small

/-! # Rules for a sketch, wire by wire -/
noncomputable section
namespace LargeTables.Run.Rules
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinCores.Run (Lin Quad)
variable {p : Profile} {F : Frame p} {s : F.Sketch} {L : F.Layout} {ρ : Rg}

/-- The shapes on all slots. -/
def Packed (h : Shaped) : Prop := h = .laned ∨ h = .plain ∨ h = .low
theorem used_packed (ok : F.Ok) {h} (e : Packed h) : (F.shape ρ h).used = univ := by
  rw [(ok.shapes ρ h).1]; rcases e with rfl | rfl | rfl <;> rfl
theorem base_used (ok : F.Ok) (h) : F.base ∈ (F.shape ρ h).used := by rw [(ok.shapes ρ h).1]; cases h <;> simp
/-- A packed wire in use that stands before round r. -/
def Early (P : F.setting.Program) (r : ℕ) (x : F.Wires ρ) : Prop := P.role ρ x ≠ .idle ∧ P.round (ρ := ρ) x < r ∧ (P.shape ρ x).used = univ
def LineOk (P : F.setting.Program) (r : ℕ) (x : F.setting.Line ρ) : Prop := ∀ t ∈ x.terms, Early P r t.2
variable {P : F.setting.Program} {r : ℕ}
theorem Early.mono {x : F.Wires ρ} {r'} (h : Early P r x) (l : r ≤ r') : Early P r' x := ⟨h.1, h.2.1.trans_le l, h.2.2⟩
theorem LineOk.mono {x : F.setting.Line ρ} {r'} (h : LineOk P r x) (l : r ≤ r') : LineOk P r' x := fun t ht => (h t ht).mono l
theorem line_wire {x : F.Wires ρ} {c} (h : Early P r x) : LineOk P r (wire x c) := fun t ht => by
  obtain rfl := List.mem_singleton.1 ht; exact h
theorem line_one : LineOk P r (one : F.setting.Line ρ) := fun _ ht => absurd ht List.not_mem_nil
theorem reads_prod {x y : F.setting.Line ρ} (hx : LineOk P r x) (hy : LineOk P r y) (S) : P.Reads r S (.prod x y) := fun t ht => by
  have := (List.mem_append.1 ht).elim (hx t) (hy t)
  exact ⟨this.1, this.2.1, this.2.2 ▸ subset_univ _⟩
theorem reads_mono {t : F.setting.Term ρ} (h : P.Reads r univ t) (S) : P.Reads r S t := by
  cases t with
  | prod x y => exact fun t ht => ⟨(h t ht).1, (h t ht).2.1, (subset_univ _).trans (h t ht).2.2⟩
  | lifted l c => exact h
theorem line_lin {V : Type} {g : V → F.setting.Line .bit} {l : Lin Unit V} {T : V → Prop} (h : l.Reads T) (hg : ∀ v, T v → LineOk P r (g v)) :
    LineOk P r (lin g l) := fun t ht => by
  simp only [lin, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨a, ha, u, hu, rfl⟩ := ht
  exact hg _ (h a ha) u hu
theorem reads_quad {V : Type} {g : V → F.setting.Line .bit} {φ : Quad Unit V} {T : V → Prop} (h : φ.Reads T) (hg : ∀ v, T v → LineOk P r (g v)) :
    ∀ t ∈ quad g φ, P.Reads r univ t := fun t ht => by
  rcases List.mem_cons.1 ht with rfl | ht
  · exact reads_prod (line_lin h.2 hg) line_one _
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    exact reads_prod (line_lin (h.1 a ha).1 hg) (line_lin (h.1 a ha).2 hg) _
theorem quad_all {V : Type} (φ : Quad Unit V) : φ.Reads fun _ => True := ⟨fun _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩, fun _ _ => trivial⟩
theorem reads_star {x y : Entry → F.setting.Line ρ} (hx : ∀ e, LineOk P r (x e)) (hy : ∀ e, LineOk P r (y e)) (k a c) :
    ∀ t ∈ star x y k a c, P.Reads r univ t.2.2 := fun t ht => by
  simp only [Frame.star, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> exact reads_prod (hx _) (hy _) _

/-- The round of a source. -/
def roundOf (P : F.setting.Program) : F.setting.Role ρ → ℕ | .drawn | .chosen _ => 1 | .kept r => r | .parity _ l _ => P.liftRound l | _ => 0
theorem early_source (ok : F.Ok) {x : F.Wires ρ} {h a o} (e : s.made ρ x = some (h, .source a, o)) (hp : Packed h) (ha : a ≠ .idle)
    (hr : roundOf (s.program L) a < r) : Early (s.program L) r x := by
  have e1 : (s.program L).role ρ x = a := by simp only [Sketch.program, e]
  refine ⟨e1 ▸ ha, ?_, by simp only [Sketch.program, e]; exact used_packed ok hp⟩
  simp only [Program.round, e1]; cases a <;> exact hr
theorem early_gate (ok : F.Ok) {x : F.Wires ρ} {h n φ o} (e : s.made ρ x = some (h, .gate n φ, o)) (hp : Packed h) (hr : n < r) : Early (s.program L) r x := by
  have e1 : (s.program L).role ρ x = .kept n := by simp only [Sketch.program, e]
  exact ⟨by rw [e1]; nofun, by simp only [Program.round, e1]; exact hr, by simp only [Sketch.program, e]; exact used_packed ok hp⟩
theorem early_sums (ok : F.Ok) {x : F.Wires ρ} {h n g o} (e : s.made ρ x = some (h, .sums n g, o)) (hp : Packed h) (hr : n < r) : Early (s.program L) r x := by
  have e1 : (s.program L).role ρ x = .kept n := by simp only [Sketch.program, e]
  exact ⟨by rw [e1]; nofun, by simp only [Program.round, e1]; exact hr, by simp only [Sketch.program, e]; exact used_packed ok hp⟩
theorem liftRound_eq {l : F.Lifts ρ} {u} (e : s.lift ρ l = some u) : (s.program L).liftRound (ρ := ρ) l = u.round := by
  simp only [Program.liftRound, Sketch.program, e]; rfl
theorem reads_lifted {l : F.Lifts ρ} {u c} (e : s.lift ρ l = some u) (h0 : u.round ≠ 0) (hr : u.round < r)
    (hc : (2 : F.setting.V ρ) ^ ((F.setting.down ρ l).n - u.m) ∣ c) : (s.program L).Reads r univ (.lifted l c) := by
  refine ⟨liftRound_eq e ▸ h0, liftRound_eq e ▸ hr, ?_⟩
  simp only [Program.gap, Sketch.program, e]; exact hc
theorem down_short (ok : F.Ok) : F.downS.n = 17 := Nat.pow_right_injective (le_refl 2) (F.downS.size.1.symm.trans ok.messages.sizes.1)
theorem down_long (ok : F.Ok) : F.downL.n = 64 := Nat.pow_right_injective (le_refl 2) (F.downL.size.1.symm.trans ok.messages.sizes.2)

/-- What is asked of one wire. -/
def Made.Fine (P : F.setting.Program) (h : Shaped) (o : Bool) : F.Made ρ → Prop
  | .source .drawn => True
  | .source (.known _) => Packed h ∧ o = false
  | .source (.parity _ l _) => Packed h ∧ P.liftRound l ≠ 0
  | .source (.chosen feed) => ∀ j a, F.Within ρ (feed j a) h
  | .source (.kept _) => False
  | .source _ => o = false
  | .gate r φ => (h = .laned ∨ h = .low) ∧ 2 ≤ r ∧ r ≤ P.depth ∧ ∀ t ∈ φ, P.Reads r univ t
  | .sums r g => 2 ≤ r ∧ r ≤ P.depth ∧ ∀ a l, g a = some l → (∀ t ∈ l, P.Reads r univ t.2.2) ∧
      ((h = .plain ∨ h = .one) ∧ a = pos ρ (F.base, F.first) ∨ h = .lanes ∧ a.1 = F.base)
theorem once_eq {β : Type} {y l : β} {a : F.setting.Pos ρ} (h : once y a = some l) : l = y ∧ a = pos ρ (F.base, F.first) := by
  unfold once at h; split_ifs at h with e; exact ⟨(Option.some.inj h).symm, e⟩
theorem named_eq {ι β : Type} {use : ι → Prop} {g : ι → F.setting.Pos ρ} {y : ι → β} {a l} (h : named use g y a = some l) : ∃ i, use i ∧ g i = a ∧ l = y i := by
  unfold named at h; split_ifs at h with e; exact ⟨_, e.choose_spec.1, e.choose_spec.2, (Option.some.inj h).symm⟩

theorem out_single (a a' : F.setting.Pos ρ) : (F.kind ρ).out ((Pi.single a.1 ((F.kind ρ).inn (Pi.single a.2 1)) : F.σ → (F.kind ρ).P) a'.1) a'.2 =
    if a' = a then 1 else 0 := by
  by_cases h : a'.1 = a.1
  · rw [h, Pi.single_eq_same, Ring.out_inn, Pi.single_apply]
    exact if_congr ⟨fun e => Prod.ext h e, fun e => e ▸ rfl⟩ rfl rfl
  · rw [Pi.single_eq_of_ne h, map_zero, if_neg fun e : a' = a => h (e ▸ rfl)]; rfl

theorem sane_of (ok : F.Ok) (hd : 2 ≤ s.depth)
    (hm : ∀ ρ x h m o, s.made ρ x = some (h, m, o) → ρ ∈ s.rings ∧ Made.Fine (s.program L) h o m)
    (hl : ∀ ρ l u, s.lift ρ l = some u → ρ ∈ s.rings ∧ Rg.bit ∈ s.rings ∧ 1 ≤ u.m ∧ u.m ≤ (F.setting.down ρ l).n ∧ 2 ≤ u.round ∧ u.round ≤ s.depth ∧
      ∀ φ ∈ u.form, ∀ a ∈ φ, (s.program L).Reads u.round univ a) : (s.program L).Sane := by
  refine ⟨hd, fun ρ x => ?_, fun ρ v u hv => ?_, fun ρ t r φ ht => ?_, hl⟩
  · refine ⟨⟨F.base, base_used ok _⟩, ?_⟩
    rcases e : s.made ρ x with _ | ⟨h, m, o⟩
    · simp [Sketch.program, e]
    · obtain ⟨h1, h2⟩ := hm ρ x h m o e
      refine ⟨fun _ => h1, ?_⟩
      rcases m with a | ⟨r, φ⟩ | ⟨r, g⟩
      · cases a <;> simp only [Sketch.program, e, Made.Fine] at h2 ⊢
        case known => exact ⟨used_packed ok h2.1, by simp [h2.2]⟩
        case parity => exact ⟨used_packed ok h2.1, h2.2⟩
        case chosen => exact fun j a => ((ok.shapes ρ h).2 _).2 (h2 j a)
        all_goals simp [h2]
      · simp only [Sketch.program, e]; exact ⟨h2.2.1, h2.2.2.1⟩
      · simp only [Sketch.program, e]; exact ⟨h2.1, h2.2.1⟩
  · obtain ⟨x, a⟩ := v
    rcases e : s.made ρ x with _ | ⟨h, m, o⟩
    · simp [Sketch.program, e] at hv
    obtain ⟨-, h2⟩ := hm ρ x h m o e
    have sh : (s.program L).shape ρ x = F.shape ρ h := by simp only [Sketch.program, e]; rfl
    rcases m with b | ⟨r, φ⟩ | ⟨r, g⟩
    · simp [Sketch.program, e] at hv
    · have role : (s.program L).role ρ x = .kept r := by simp only [Sketch.program, e]
      have cov : (s.program L).cover ρ x = some (r, φ) := by simp only [Sketch.program, e]
      have val (a' u') (h' : (s.program L).value ρ (x, a') = some u') : (h = .low → a'.1 ∈ Set.range F.zslot) ∧
          u' = ⟨x, a', F.unit ρ a' h, .elements [(1, a', x)]⟩ := by
        simp only [Sketch.program, e] at h'; split_ifs at h' with c; exact ⟨c, (Option.some.inj h').symm⟩
      obtain ⟨c, rfl⟩ := val a u hv
      have un : F.unit ρ a h = Pi.single a.1 ((F.kind ρ).inn (Pi.single a.2 1)) := by rcases h2.1 with rfl | rfl <;> rfl
      have rd : (s.program L).round (ρ := ρ) x = r := by simp only [Program.round, role]
      refine ⟨by rw [rd]; exact role, ?_, ?_, ?_, ?_, ?_⟩
      · rw [sh, used_packed ok (by rcases h2.1 with rfl | rfl <;> simp [Packed])]; exact mem_univ _
      · show F.unit ρ a h ∈ ((s.program L).shape ρ x).domain
        rw [sh, (ok.shapes ρ h).2, un]
        rcases h2.1 with rfl | rfl
        · intro z; by_cases hz : z = a.1
          · exact ⟨_, by rw [hz, Pi.single_eq_same]⟩
          · exact ⟨0, by rw [Pi.single_eq_of_ne hz, map_zero]⟩
        · exact fun z hz => Pi.single_eq_of_ne (fun e' : z = a.1 => hz (by rw [e']; exact c rfl)) _
      · rintro ⟨x', a'⟩ u' h' e'
        have : x' = x := by
          simp only [Sketch.program] at h'; split at h'
          · split_ifs at h'; obtain rfl := Option.some.inj h'; exact e'
          · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h'; exact e'
          · cases h'
        subst this
        obtain ⟨-, rfl⟩ := val a' u' h'
        show (F.kind ρ).out (F.unit ρ a h a'.1) a'.2 = _
        rw [un, out_single]; by_cases c' : a' = a <;> simp [c']
      · intro t ht
        simp only [Program.reads, List.flatMap_cons, List.flatMap_nil, List.append_nil, cov, Option.map_some, Option.getD_some, List.mem_map] at ht
        obtain ⟨b, hb, rfl⟩ := ht
        rw [rd]; exact reads_mono (h2.2.2.2 b hb) _
      · rintro l ⟨rfl⟩ t ht
        obtain rfl := List.mem_singleton.1 ht
        exact ⟨φ, by rw [rd]; exact cov⟩
    · have role : (s.program L).role ρ x = .kept r := by simp only [Sketch.program, e]
      have val (a' u') (h' : (s.program L).value ρ (x, a') = some u') : ∃ l, g a' = some l ∧ u' = ⟨x, a', F.unit ρ a' h, .values l⟩ := by
        simp only [Sketch.program, e] at h'; obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h'; exact ⟨l, hl, rfl⟩
      obtain ⟨l, hg, rfl⟩ := val a u hv
      have rd : (s.program L).round (ρ := ρ) x = r := by simp only [Program.round, role]
      obtain ⟨c1, c2⟩ := h2.2.2 a l hg
      refine ⟨by rw [rd]; exact role, ?_, ?_, ?_, ?_, ?_⟩
      · rw [sh]; rcases c2 with ⟨-, rfl⟩ | ⟨-, c⟩
        · exact base_used ok _
        · exact c ▸ base_used ok _
      · rw [sh, (ok.shapes ρ h).2]
        rcases c2 with ⟨rfl | rfl, -⟩ | ⟨rfl, c⟩
        · exact ⟨1, fun _ => by simp [Frame.unit]⟩
        · exact ⟨1, by simp [Frame.unit]⟩
        · exact ⟨_, by rw [← c]; rfl⟩
      · rintro ⟨x', a'⟩ u' h' e'
        have : x' = x := by
          simp only [Sketch.program] at h'; split at h'
          · split_ifs at h'; obtain rfl := Option.some.inj h'; exact e'
          · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h'; exact e'
          · cases h'
        subst this
        obtain ⟨l', hg', rfl⟩ := val a' u' h'
        rcases c2 with ⟨hh, c⟩ | ⟨rfl, c⟩
        · have : a' = a := by
            rcases (h2.2.2 a' l' hg').2 with ⟨-, c'⟩ | ⟨rfl, -⟩
            · exact c'.trans c.symm
            · rcases hh with hh | hh <;> cases hh
          subst this
          rw [if_pos rfl]
          rcases hh with rfl | rfl
          · exact congrFun (F.kind ρ).out_one _
          · subst c; show (F.kind ρ).out ((Pi.single F.base 1 : F.σ → _) F.base) _ = 1
            rw [Pi.single_eq_same]; exact congrFun (F.kind ρ).out_one _
        · show (F.kind ρ).out ((Pi.single a.1 _ : F.σ → _) a'.1) a'.2 = _
          rw [out_single]; by_cases c' : a' = a <;> simp [c']
      · intro t ht; rw [rd]; exact reads_mono (c1 t ht) _
      · rintro l ⟨⟩
  · rcases e : s.made ρ t with _ | ⟨h, m, o⟩
    · simp [Sketch.program, e] at ht
    obtain ⟨h1, h2⟩ := hm ρ t h m o e
    rcases m with b | ⟨r', φ'⟩ | ⟨r', g⟩ <;> simp only [Sketch.program, e] at ht
    · cases ht
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
      exact ⟨h1, h2.2.1, h2.2.2.1, fun a ha => reads_mono (h2.2.2.2 a ha) _⟩
    · cases ht

end LargeTables.Run.Rules
