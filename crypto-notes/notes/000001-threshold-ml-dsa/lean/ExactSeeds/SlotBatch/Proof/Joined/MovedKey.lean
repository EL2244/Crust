import ExactSeeds.SlotBatch.Proof.Joined.Deploy
import ExactSeeds.Joined.Proof.MovedKey
/-! # The program of a moved order of key generation is the moved program -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Moved
open Classical Finset Function Common Move Prep.Key Prep.Key.Design
open Deploy (ite_map)

variable {K : Prep.Key.Design} {C : Finset K.base.H} {U : K.base.Sets} (y : K.Order)

theorem decode_eq : (keySets K C U).decode = K.decode := rfl
theorem since_eq : (keySets K C U).since = K.since := by funext x; cases x <;> rfl
theorem when_eq : (keySets K C U).when = K.when := by funext x; cases x <;> rfl
theorem design_ok (h : K.Ok) (within : C ⊆ U.1) : (keySets K C U).Ok :=
  let s := h.setting
  ⟨@SeedEngine.Setting.Ok.mk _ (_) s.one within s.field s.char s.order s.pointE s.slotE s.pointQ s.slotQ s.free s.sizes,
    h.rows, fun | .wide => h.unit .wide | .small => h.unit .small, h.most, h.fits, h.times, ExactSeeds.Joined.Proof.Moved.computes (C := C) (U := U) h.computes⟩

abbrev moved (C : Finset K.base.H) (U : K.base.Sets) {k} (w : K.setting.Wire k) : (keySets K C U).setting.Wire k :=
  wire (E := K.setting) C w
theorem linear_move {k} {α : Type} [Fintype α] (w : α → K.setting.Wire k) {w' : α → (keySets K C U).setting.Wire k}
    (e : ∀ a, w' a = moved C U (w a)) (c z) : linear (D := keySets K C U) w' c z = moved C U (linear w c z) := by
  obtain rfl := funext e
  unfold linear
  induction (univ : Finset α).toList with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih]; rfl
theorem combine_move (a z) : combine (D := keySets K C U) a z = moved C U (combine (D := K) a z) :=
  linear_move (K := K) (C := C) (U := U) (k := K.base.residue K.large) (Sum.elim drawn fun l => Design.kept (.square l) none)
    (fun x => by cases x <;> rfl) _ _
theorem rows_move (F a z) : rows (keyOrder C U y) F a z = moved C U (rows y F a z) := by
  exact linear_move (K := K) (C := C) (U := U) (k := K.base.residue (K.mod F)) (fun x : Fin K.n × K.ι => column y (F, x))
    (fun _ => rfl) _ _
theorem bitWire_move (ρ x) : bitWire (keyOrder C U y) ρ x = moved C U (bitWire y ρ x) := by
  unfold bitWire
  rw [since_eq]
  exact linear_move _ (fun ⟨a, _⟩ => by cases a <;> rfl) _ _
theorem out_move (s x) : out (keyOrder C U y) s x = (out y s x).map (moved C U) := by
  cases s
  · rfl
  · exact congrArg some (ite_map (moved C U) rfl (combine_move _ _))
  · exact congrArg some (ite_map (moved C U) rfl (rows_move y .small _ _))
theorem role_move (p) : Design.role (keyOrder C U y) p = Move.role (E := K.setting) C (Design.role y p) := by
  cases p <;> simp only [Design.role, bitWire_move, since_eq]
  · rename_i x
    obtain ⟨⟨_ | _, _⟩, _⟩ := x <;> exact ite_map (Move.role (E := K.setting) C) rfl rfl
  · simp only [Move.role, form, List.map_map]; rfl
  · rfl
  · rfl
  · rfl
  · rw [combine_move (K := K) (C := C) (U := U)]; erw [rows_move y .wide]; rfl
  · rfl
  · rw [combine_move (K := K) (C := C) (U := U)]; rfl
  · refine ite_map (Move.role (E := K.setting) C) ?_ rfl
    rw [keyQ, combine_move (K := K) (C := C) (U := U)]; rfl
  · refine ite_map (Move.role (E := K.setting) C) ?_ rfl
    rw [keyP]; erw [rows_move y .small]; rfl
theorem flat_move : flat (keyOrder C U y) = Move.program (E := K.setting) C (flat y) := by
  simp only [flat, Move.program, when_eq]
  congr 1
  · exact funext (role_move y)
  · exact funext fun c => c.elim
  · exact funext fun _ => funext fun c => c.elim
  · funext s x
    refine ite_map (Option.map _) ?_ rfl
    rw [out_move, Option.map_map, Option.map_map]; rfl
  · funext j l i
    exact ite_map (wire (E := K.setting) C) rfl rfl
  · funext ι
    obtain ⟨_, ⟨_ | _, x⟩, rfl⟩ := ι <;> exact ite_map (wire (E := K.setting) C) rfl rfl
theorem program_move : Design.program (keyOrder C U y) = Move.program (E := K.setting) C (Design.program y) := by
  rw [Design.program, flat_move]
  exact Deploy.laid_move (E := K.setting) C (flat y)
    ⟨y.slots.place, fun c => c.elim, fun _ x => x.elim, fun _ x => x.2, y.slots.number, fun ι => y.slots.tie ι.2.1⟩
theorem get_move (π : K.Picker) (P : K.setting.Program) :
    (keyPicker C U π).get (Move.program (E := K.setting) C P) = (π.get P).map (keyOrder C U) := by
  have back : Move.program (E := (keySets K C U).setting) K.base.corrupt (Move.program (E := K.setting) C P) = P :=
    Deploy.program_back P
  simp only [keyPicker, back]
  cases e : π.get P with
  | none => rfl
  | some y =>
    obtain ⟨rfl, -⟩ := π.ok P y e
    exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true (program_move y)⟩

variable {Γ : Profile} {G : SlotRuns.Engine Γ} {S : Suite Γ G} {D : Finset G.H} {V : SeedEngine.Sets G.H Γ.f}
theorem fits_move {e k} (h : S.Fits e ∅ k) (within : D ⊆ V.1) : (S.under D V).Fits e D k := by
  have size : #(V.1.map S.holder.toEmbedding) = S.K.base.f := (card_map _).trans (V.2.trans h.sets.1.symm)
  have plus : (S.under D V).E.plus.1 = V.1.map S.holder.toEmbedding := congrArg Subtype.val (dif_pos size)
  refine ⟨design_ok h.design (plus.symm ▸ map_subset_map.2 within :), h.matrix, ⟨h.sets.1, rfl, plus⟩, h.points, h.stands,
    ⟨h.keyed.1, fun x z e c w s k o ho => ?_⟩,
    ⟨h.rings.1, h.rings.2.1, h.rings.2.2.1, h.rings.2.2.2.1,
      fun c hc => (h.rings.2.2.2.2 c hc).trans_eq (Deploy.residues_move (E := S.E) _ c).symm⟩, fun x z e => ?_⟩
  · obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact fun y => h.keyed.2 x z e' c w s k o ho (Option.map_eq_none_iff.1 y)
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨wide, got, sh, sep, targets, preparers⟩ := h.programs x z e'
  refine ⟨le_of_eq_of_le (congrArg Finset.card (congrArg (z.prog.targets.image z.salt ∪ ·) (filter_congr fun g _ => ?_))) wide,
    fun y => got ?_, Deploy.shape (E := S.E) sh, Deploy.separates (E := S.E) sep, targets, preparers⟩
  · exact exists₂_congr fun s c => c.elim
  · exact Option.map_eq_none_iff.1 ((get_move S.π z.prog).symm.trans y)
theorem bound_move (m k) : SeedEngine.Setting.bound (S.under D V).X m k 1 = SeedEngine.Setting.bound S.X m k 1 := by
  have e : (S.under D V).X.perCall = S.X.perCall :=
    congrArg (14 * ·) (sum_congr rfl fun c _ => congrArg (fun m : ℕ => 1 / (m : ℝ)) (Deploy.residues_move (E := S.E) _ c))
  unfold SeedEngine.Setting.bound
  rw [e]; rfl
end ExactSeeds.SlotBatch.Joined.Proof.Moved
