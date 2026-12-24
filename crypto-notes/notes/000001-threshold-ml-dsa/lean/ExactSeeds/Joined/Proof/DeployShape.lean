import ExactSeeds.Joined.Proof.DeployRows
/-! # A moved program keeps its sizes and layouts, and its rows separate -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Deploy
open Classical Finset Function Common Move
open SeedEngine (Setting)
open SeedEngine.Setting (Program Form)

variable {E : Setting} {C : Finset E.H} {k : SeedEngine.Kind E.H E.σ} {P : E.Program}

theorem placed {q : Prop} {w : E.Wire k} (h : P.Placed q w) : (program C P).Placed q (wire C w) :=
  ⟨fun s c e y => let ⟨a, r, z⟩ := h.1 s c e y; ⟨address C a, congrArg (Option.map _) r, z⟩, h.2⟩
theorem known {j} {w : E.Wire k} (h : P.Known j w) : (program C P).Known j (wire C w) :=
  ⟨h.1, fun s c e y => (knows_eq P s c).symm ▸ h.2 s c e y⟩
theorem all {φ : E.Form k} {T : E.Wire k → Prop} {T' : (setting E C).Wire k → Prop} (i : ∀ w, T w → T' (wire C w))
    (h : φ.All T) : (form C φ).All T' := by
  refine ⟨fun t ht => ?_, fun w hw => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨i _ (h.1 u hu).1, i _ (h.1 u hu).2.1, (h.1 u hu).2.2⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    exact i _ (h.2 u hu)
theorem panel {S} {φ : E.Form k} (h : P.Panel S φ) : (program C P).Panel S (form C φ) :=
  ⟨h.1, h.2.1, fun z => h.2.2 fun e => z (by simp [form, e])⟩
theorem checks {s} (h : P.Checks s) : (program C P).Checks s := let ⟨c, h⟩ := h; ⟨c, (Option.isSome_map ..).trans h⟩
theorem sealed (h : P.Sealed) : (program C P).Sealed := fun p => by
  have := h p
  rw [show (program C P).role p = role C (P.role p) from rfl]
  revert this
  rcases P.role p with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | ⟨_, _, _, _, _ | _⟩ <;> exact id
theorem opens {p how} (h : (program C P).Opens p how) : P.Opens p how := by
  obtain ⟨S, φ, e⟩ := h
  rw [show (program C P).role p = role C (P.role p) from rfl] at e
  unfold Program.Opens
  revert e
  cases P.role p <;> intro e <;> cases e
  exact ⟨_, _, rfl⟩
theorem weaken {q q' : Prop} {Q : (setting E C).Program} {w : (setting E C).Wire k} (i : q → q') (h : Q.Placed q w) : Q.Placed q' w :=
  ⟨h.1, fun s l e y => ⟨i (h.2 s l e y).1, (h.2 s l e y).2⟩⟩
theorem fitted {p} (h : P.Fitted p) : (program C P).Fitted p := by
  unfold Program.Fitted at h ⊢
  have keep : P.Sealed ∧ ¬ P.Opens p .fixed → (program C P).Sealed ∧ ¬ (program C P).Opens p .fixed :=
    fun y => ⟨sealed y.1, fun z => y.2 (opens (C := C) z)⟩
  rw [show (program C P).role p = role C (P.role p) from rfl]
  revert h
  cases P.role p <;> intro h
  exacts [h, h, h, ⟨h.1, panel h.2.1, all (fun _ y => weaken keep (placed y)) h.2.2.1, checks h.2.2.2⟩,
    ⟨h.1, panel h.2.1, all (fun _ y => weaken keep (placed y)) h.2.2.1, checks h.2.2.2⟩,
    ⟨h.1, panel h.2.1, all (fun _ => placed) h.2.2.1, h.2.2.2⟩,
    ⟨h.1, h.2.1, fun w hw => let ⟨_, hw, e⟩ := List.mem_map.1 hw; e ▸ placed (h.2.2.1 _ hw),
      fun z => h.2.2.2 fun e => z (by simp [e])⟩]
theorem uses_iff {j l} : (program C P).Uses j (leaf C l) ↔ P.Uses j l := by cases l <;> rfl

theorem shape {X : E.Profile} (h : P.Shape X) : (program C P).Shape (profile C X) where
  preparers := h.preparers
  places p := ⟨fitted (h.places p).1, (h.places p).2⟩
  depth := h.depth
  claims c j φ e := by
    obtain ⟨⟨j', ψ⟩, e', z⟩ := Option.map_eq_some_iff.1 e
    cases z
    obtain ⟨a, b, d⟩ := h.claims c j' ψ e'
    exact ⟨a, all (fun _ y => ⟨placed y.1, known y.2⟩) b, checks d⟩
  outputs s x u e := by
    obtain ⟨u, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨placed (h.outputs s x u e').1, fun j hj => known ((h.outputs s x u e').2 j hj)⟩
  link := h.link
  dealers j hj := by
    obtain ⟨a, b, c, d, f, g⟩ := h.dealers j hj
    refine ⟨a, b, c, fun l hl => ⟨(d l hl).1, fun i => ⟨placed ((d l hl).2 i).1, known ((d l hl).2 i).2⟩⟩, fun x l e => ?_,
      fun l u => ?_⟩
    · obtain ⟨l, e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact uses_iff.2 (f x l e')
    · rw [← leaf_forth l] at u ⊢
      obtain ⟨x, hx, one⟩ := g _ (uses_iff.1 u)
      refine ⟨x, ⟨hx.1, congrArg (Option.map _) hx.2⟩, fun y hy => one y ⟨hy.1, ?_⟩⟩
      obtain ⟨l', e, z⟩ := Option.map_eq_some_iff.1 hy.2
      exact LeftInverse.injective (f := leaf C) leaf_back z ▸ e
  sides ι := placed (h.sides ι)
  short m b j hj l hl ι _ := h.short m b j hj l hl ι _
  factors := h.factors
  unused l ι b o k e := (wire_eq ..).trans (h.unused l ι b o _ e)
  wide := h.wide
  narrow := h.narrow
  rowed s c y := h.rowed s c ((Option.isSome_map ..).symm.trans y)
  lines := ⟨h.lines.1.map (LeftInverse.injective line_back), fun l => line_forth l ▸ List.mem_map_of_mem (h.lines.2 _)⟩
  blocks := h.blocks
  folds c o W v s := by
    have := h.folds c o (world W) (seen v) s
    rw [entries_eq, products_eq]
    cases c <;> exact this
  joins c o W v s := by
    have := h.joins c o (world W) (seen v) s
    rw [entries_eq, products_eq]
    cases c <;> exact this
  packs p b e := by
    obtain ⟨a, d⟩ := h.packs p b e
    refine ⟨a, ?_⟩
    unfold Program.Packs at d ⊢
    rw [show (program C P).role p = role C (P.role p) from rfl]
    revert d
    cases P.role p <;> intro d <;> first | exact d | exact ⟨d.1, all (C := C) (fun _ y => y) d.2⟩
  late p a b := let ⟨S, φ, w, e⟩ := h.late p a b; ⟨S, form C φ, w, congrArg (role C) e⟩
  rings R e := let ⟨a, b, d⟩ := h.rings R e
    ⟨a, b, fun c y => d c (y.imp (fun ⟨s, z⟩ => ⟨s, (Option.isSome_map ..).symm.trans z⟩) id)⟩
  fair := by
    refine ⟨fun r => ?_, h.fair.2⟩
    let e : E.Coins ≃ (setting E C).Coins := ⟨coins C, coins (E := setting E C) E.corrupt, coins_back, coins_forth⟩
    rw [← unif_map_equiv e, ← h.fair.1 r, ← unif_map_equiv (e.symm.prodCongr (.refl E.Tail)), PMF.map_comp, PMF.map_comp]
    rfl

theorem separates (h : P.Separates) : (program C P).Separates := by
  intro c W v values a zero l pair
  have vals : P.Values (world W).toHand := ⟨fun s x => ⟨(values.1 s x).1, (values.1 s x).2.trans (Option.map_map ..)⟩, values.2⟩
  have sum : ∑ l with (program C P).pair l = a, (program C P).scale c l * ((program C P).row c none W v l).value =
      element C c (∑ l with P.pair l = a, P.scale c l * (P.row c none (world W) (seen v) l).value) := by
    have term (l : E.Line) : (program C P).scale c (line C l) * ((program C P).row c none W v (line C l)).value =
        element C c (P.scale c l * (P.row c none (world W) (seen v) l).value) := by
      rw [row_eq, show (program C P).scale c (line C l) = element C c (P.scale c l) from
        congrArg (fun y => element C c (P.scale c y)) (line_back (C := C) l)]
      cases c <;> rfl
    refine (sum_nbij' (line C) (line (E := setting E C) E.corrupt) (fun l hl => ?_) (fun l hl => ?_) (fun l _ => line_back l)
      (fun l _ => line_forth l) fun l _ => (term l).symm).symm.trans (by cases c <;> rfl)
    · exact mem_filter.2 ⟨mem_univ _, (congrArg P.pair (line_back (C := C) l)).trans (mem_filter.1 hl).2⟩
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2⟩
  have := h c (world W) (seen v) vals a (by rw [sum] at zero; cases c <;> exact zero) _ pair
  rw [← line_forth l, row_eq]
  cases c <;> exact this
end ExactSeeds.Joined.Proof.Deploy
