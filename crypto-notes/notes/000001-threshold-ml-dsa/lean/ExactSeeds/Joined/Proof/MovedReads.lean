import ExactSeeds.Joined.Statement.WholeMoved
import ExactSeeds.Joined.Proof.Deploy
import Common.Tools.StatDistBind
/-! # Moved streams are read as near to uniform, and at no greater price -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Moved
open Classical Finset Function Common Move
open SeedEngine (Setting Sets)
open SeedEngine.Setting (hiddenKeys perKey)
open Shares (Engine)
open scoped BigOperators

theorem near_of_bijective {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {f : α → β} {g : β → γ} (hg : Bijective g) {δ : ℝ} (h : statDist ((unif α).map f) (unif β) ≤ δ) :
    statDist ((unif α).map fun a => g (f a)) (unif γ) ≤ δ := by
  rw [← unif_map_equiv (Equiv.ofBijective g hg)]
  refine le_trans (le_of_eq_of_le ?_ (statDist_map _ _ (Equiv.ofBijective g hg))) h
  rw [PMF.map_comp]; rfl

section Engine
variable {E : Setting} (C : Finset E.H)
theorem element_back (c) (y : (E.ring c).Λ) : element (E := setting E C) E.corrupt c (element C c y) = y := by cases c <;> rfl
theorem element_forth (c) (y : ((setting E C).ring c).Λ) : element C c (element (E := setting E C) E.corrupt c y) = y := by
  cases c <;> rfl
theorem value_bijective (u : (setting E C).Use) : Bijective (value C u) := by
  cases u with
  | seed n U =>
    refine bijective_iff_has_inverse.2 ⟨fun y => (y.1, side (E := setting E C) E.corrupt y.2.1,
      fun j c t => element (E := setting E C) E.corrupt c (y.2.2 j c t)), fun y => ?_, fun y => ?_⟩
    · simp only [value, side, element_back]; rfl
    · simp only [value, side, element_forth]
  | join => exact bijective_id
  | cover => exact bijective_id
  | pad =>
    refine bijective_iff_has_inverse.2 ⟨msg (E := setting E C) E.corrupt, fun y => funext fun x => ?_, fun y => funext fun x => ?_⟩
    · rcases x with _ | _ | _ | _ | _ | _ | ⟨_ | _ | _⟩ | ⟨_ | _ | _⟩ | _ <;> rfl
    · rcases x with _ | _ | _ | _ | _ | _ | ⟨_ | _ | _⟩ | ⟨_ | _ | _⟩ | _ <;> rfl
  | verdict =>
    exact bijective_iff_has_inverse.2 ⟨fun y c => element (E := setting E C) E.corrupt c (y c),
      fun y => funext fun c => element_back C c _, fun y => funext fun c => element_forth C c _⟩
/-- How a moved program reads a stream. -/
def readOn (K : E.Keying) (P : (setting E C).Program) (u : (setting E C).Use) (y : K.Raw (label C u)) : u.Ans :=
  value C u (K.read (program (E := setting E C) E.corrupt P) _ y)
theorem near_move (K : E.Keying) (P : E.Program) (u : (setting E C).Use) {δ : ℝ}
    (h : statDist ((unif (K.Raw (label C u))).map (K.read P _)) (unif (label C u).Ans) ≤ δ) :
    statDist ((unif (K.Raw (label C u))).map (readOn C K (program C P) u)) (unif u.Ans) ≤ δ := by
  unfold readOn
  rw [Deploy.program_back]
  exact near_of_bijective (value_bijective C u) h
theorem alike_move (K : E.Keying) {P P' : E.Program} (h : K.read P = K.read P') :
    readOn C K (program C P) = readOn C K (program C P') := by
  unfold readOn
  rw [Deploy.program_back, Deploy.program_back, h]
/-- With no corrupt holder the most keys are hidden. -/
theorem perStep_move [E.Chosen] (none : E.corrupt = ∅) (U : E.Sets) : @Setting.perStep (setting E C) ⟨U⟩ ≤ E.perStep := by
  have sub : hiddenKeys (G := setting E C) {U} ⊆ insert (.inl U) ((hiddenKeys (G := E) {E.plus}).erase (.inl E.plus)) := by
    rintro (V | a | B) h <;> replace h := (mem_filter.1 h).2
    · rw [mem_singleton.1 h]; exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_erase.2 ⟨nofun, mem_filter.2 ⟨mem_univ _, fun j _ => none ▸ notMem_empty j, h.2⟩⟩)
    · exact mem_insert_of_mem (mem_erase.2 ⟨nofun, mem_filter.2 ⟨mem_univ _, none ▸ disjoint_empty_right _, h.2⟩⟩)
  have mem : Sum.inl E.plus ∈ hiddenKeys (G := E) {E.plus} := mem_filter.2 ⟨mem_univ _, mem_singleton_self _⟩
  have same : ∀ a, perKey (G := setting E C) a = perKey (G := E) a := by rintro (_ | _ | _) <;> rfl
  calc _ = ∑ a ∈ hiddenKeys (G := setting E C) {U}, perKey (G := E) a := sum_congr rfl fun a _ => same a
    _ ≤ ∑ a ∈ insert (.inl U) ((hiddenKeys (G := E) {E.plus}).erase (.inl E.plus)), perKey (G := E) a := sum_le_sum_of_subset sub
    _ ≤ 1 + ∑ a ∈ (hiddenKeys (G := E) {E.plus}).erase (.inl E.plus), perKey (G := E) a := by
      by_cases i : Sum.inl U ∈ (hiddenKeys (G := E) {E.plus}).erase (.inl E.plus)
      · rw [insert_eq_of_mem i]; omega
      · rw [sum_insert i]; rfl
    _ = _ := add_sum_erase _ (perKey (G := E)) mem
theorem readCost_move [E.Chosen] (none : E.corrupt = ∅) (U : E.Sets) {δ : ℝ} (pos : 0 ≤ δ) (m c apart) :
    @Setting.readCost (setting E C) ⟨U⟩ m c δ apart ≤ E.readCost m c δ apart := by
  have : ((@Setting.perStep (setting E C) ⟨U⟩ : ℕ) : ℝ) ≤ E.perStep := by exact_mod_cast perStep_move C none U
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this c.cast_nonneg) pos) le_rfl
end Engine

variable {Γ : Profile} {G : Engine Γ} (U : Sets G.H Γ.f)
theorem places_bijective : Bijective (places (G := G) U) :=
  bijective_iff_has_inverse.2 ⟨places (G := toward G U) G.plus, fun y => funext fun x => by cases x <;> rfl,
    fun y => funext fun x => by cases x <;> rfl⟩
theorem runValue_bijective (u : Use (toward G U)) : Bijective (runValue U u) := by
  cases u with
  | seed => exact (places_bijective U).prodMap bijective_id
  | pad => exact (places_bijective U).comp_left
  | verdict => exact bijective_id
  | mac => exact bijective_id

variable {S : Suite Γ G} {Y : S.Keyring} (C : Finset G.H) {δ : ℝ} {apart : ℕ}
theorem key_move (h : Y.keying.Reads S.X δ apart) : (Y.under C U).keying.Reads (S.under C U).X δ apart := by
  refine ⟨h.pos, fun x z e u => ?_, h.one.imp_right fun ⟨P, a⟩ => ⟨program (E := S.E) _ P, fun x z e => ?_⟩⟩ <;>
    obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  · exact near_move (E := S.E) (C.map S.holder.toEmbedding) Y.keying z.prog u (h.near x z e' _)
  · exact alike_move (E := S.E) (C.map S.holder.toEmbedding) Y.keying (a x z e')
theorem batches_move (A) (h : (Y.batches A).Reads (S.J A).X δ apart) :
    ((Y.under C U).batches A).Reads ((S.under C U).J A).X δ apart := by
  refine ⟨h.pos, fun x z e u => ?_, h.one.imp_right fun ⟨P, a⟩ => ⟨program (E := (S.J A).E) _ P, fun x z e => ?_⟩⟩ <;>
    obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  · exact near_move (E := (S.J A).E) (C.map (S.J A).holder.toEmbedding) (Y.batches A) z.prog u (h.near x z e' _)
  · exact alike_move (E := (S.J A).E) (C.map (S.J A).holder.toEmbedding) (Y.batches A) (a x z e')
theorem reads_move (h : Y.Reads δ apart) : (Y.under C U).Reads δ apart :=
  ⟨key_move U C h.key, fun A => batches_move U C A (h.batches A), fun u => near_of_bijective (runValue_bijective U u) (h.runs _),
    h.covers⟩
end ExactSeeds.Joined.Proof.Moved
