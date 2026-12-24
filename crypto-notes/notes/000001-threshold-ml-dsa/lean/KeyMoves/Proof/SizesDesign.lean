import KeyMoves.Proof.SizesNames
import KeyMoves.Proof.SizesComb
import KeyMoves.Proof.SizesRings
import KeyMoves.Proof.Members

/-! # A whole design at the sizes of proofs/key-moves-by-rows.md -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts}

/-- A family whose members are all tops. -/
def tops (K : Com T) (F : Finset (Finset ℕ)) : Layout := ⟨F, K.f, F.toList, fun _ => none, fun W => rising (K.all \ W), fun _ _ => false⟩
/-- One choice of rings for all profiles. Odd places are named, and each epoch has 512 places. -/
def designOf (H : Word T → T.Name) (R : Rings T) (large : Bool) (σ : Setting T) : Design T where
  H := H
  rings _ := R
  large _ := large
  layout _ K kind L := tops K (match kind with | .whole => if L ⊆ K.all then powersetCard K.f K.all else ∅ | .own => powersetCard K.f L | .pairs => ∅)
  named (p : ℕ) := p % 2 = 1
  home (p : ℕ) := (σ, p / 512)
/-- The place at line `i + 1`. The first `f` lines are named. -/
def placeOf (epoch N i : ℕ) : ℕ := 512 * epoch + 2 * i + if i < (N - 1) / 3 then 1 else 0
@[inherit_doc placeOf] def comOf (σ : Setting T) (epoch N : ℕ) : Com T := ⟨σ, epoch, (List.range N).map fun i => some (placeOf epoch N i, placeOf epoch N i)⟩
theorem comOf_line (σ : Setting T) (epoch : ℕ) {N j : ℕ} (h : j ∈ Icc 1 N) :
    (comOf σ epoch N).line j = some (placeOf epoch N (j - 1), placeOf epoch N (j - 1)) := by
  have := mem_Icc.1 h
  simp [Com.line, comOf, show j ≠ 0 by omega, show j - 1 < N by omega]

theorem tops_forest {K : Com T} {F : Finset (Finset ℕ)} {L : Finset ℕ} (h : ∀ W ∈ F, #W + 2 ≤ #L) : let y := tops K F
    y.nodes.Nodup ∧ (∀ U ∈ y.family, U ∈ y.nodes) ∧ ∀ W ∈ y.nodes, (∀ W' ∈ y.parent W, W' ∈ y.nodes ∧ W ⊂ W') ∧
      (y.parent W = none → (y.order W).Nodup ∧ (y.order W).toFinset = K.all \ W ∧ 2 ≤ #(L \ W)) :=
  ⟨nodup_toList _, fun _ => mem_toList.2, fun W hW => ⟨nofun, fun _ => ⟨rising_nodup _, rising_toFinset _, by
    have := h W (mem_toList.1 hW); have := le_card_sdiff W L; omega⟩⟩⟩

theorem designOf_serves (H : Word T → T.Name) (R : Rings T) (large : Bool) (σ : Setting T) : (designOf H R large σ).Serves large R.room := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun K L ok sub hL => ?_, fun K L ok small sub hL => ?_, σ, fun epoch N h4 hr hN => ?_⟩
  · have := ok.threshold_eq.2; have := ok.2.2.1
    cases large
    · exact ⟨⟨by simp [designOf], fun _ => ⟨if_pos sub, rfl, hL⟩, nofun, nofun, tops_forest fun W hW => by
        rw [(mem_powersetCard.1 ((if_pos sub :) ▸ hW)).2]; omega⟩, fun _ => rfl⟩
    · exact ⟨⟨by simp [designOf], nofun, nofun, fun _ => rfl, tops_forest fun W hW => absurd hW (notMem_empty _)⟩, fun _ => rfl⟩
  · have := ok.threshold_eq.2
    exact ⟨by simp [designOf, small], nofun, fun _ => ⟨le_rfl, fun U hU => ⟨(mem_powersetCard.1 hU).1.trans sub, (mem_powersetCard.1 hU).2⟩,
      fun X hX => ⟨X, hX, Subset.rfl⟩, hL⟩, nofun, tops_forest fun W hW => by rw [(mem_powersetCard.1 hW).2]; omega⟩
  have size : N ≤ 128 ∧ N % 3 ≠ 0 ∧ (large = false → N ≤ 25 ∧ N % 3 = 1) := by cases large <;> simp at hN ⊢ <;> omega
  have eN : (comOf σ epoch N).N = N := by simp [Com.N, comOf]
  have ef : (comOf σ epoch N).f = (N - 1) / 3 := by
    rw [Com.f, Com.threshold, eN]
    obtain ⟨a, rfl | rfl⟩ : ∃ a, N = 3 * a + 1 ∨ N = 3 * a + 2 := ⟨N / 3, by omega⟩ <;> omega
  have all : (comOf σ epoch N).all = Icc 1 N := by rw [Com.all, eN]
  have bad : (comOf σ epoch N).bad (designOf H R large σ) = Icc 1 ((N - 1) / 3) := by
    ext j
    rw [Com.bad, all, mem_filter]
    refine ⟨fun ⟨h, x, hx, z⟩ => ?_, fun h => ?_⟩
    · rw [comOf_line σ epoch h, Option.mem_def, Option.some.injEq] at hx
      subst hx
      have := mem_Icc.1 h
      simp only [designOf, placeOf, ne_eq, not_true, false_or, decide_eq_true_eq] at z
      rw [mem_Icc]; split at z <;> omega
    · have := mem_Icc.1 h
      have h' : j ∈ Icc 1 N := mem_Icc.2 (by omega)
      refine ⟨h', _, comOf_line σ epoch h', .inr ?_⟩
      simp only [designOf, placeOf, decide_eq_true_eq]; split <;> omega
  have card : #((comOf σ epoch N).bad (designOf H R large σ)) = (comOf σ epoch N).f := by simp [bad, ef]
  refine ⟨comOf σ epoch N, rfl, rfl, eN, ef, ⟨⟨by omega, by omega, by omega, eN.trans_le hr, ?_, fun small => ?_⟩, card.le⟩, card, fun j hj => ?_⟩
  · simp only [comOf, List.filterMap_map, comp_def, id, List.filterMap_eq_map', List.map_map]
    exact List.nodup_range.map fun a b (e : placeOf epoch N a = placeOf epoch N b) => by simp only [placeOf] at e; split at e <;> split at e <;> omega
  · have := size.2.2 small; omega
  · rw [bad, all, mem_sdiff] at hj
    have := mem_Icc.1 hj.1; have := mt mem_Icc.2 hj.2
    refine ⟨_, comOf_line σ epoch hj.1, ?_, Prod.ext rfl ?_⟩ <;> simp only [designOf, placeOf, decide_eq_false_iff_not] <;> split <;> omega

/-- All members prepare and stand on each panel. -/
def profileOf (N f n : ℕ) (L : Finset ℕ) : MoulinTables.Profile := let P : Finset (Fin N) := univ.filter fun j => j.val + 1 ∈ L
  { N, f, T := 2 * f + 1, T₁ := #P, T₂ := #P, seeds := n - 1, preparers := P, wide _ _ := P, narrow _ _ := P, dev := (10 ^ 6, 10 ^ 6)
    rank _ _ j := j.castLE (by norm_num) }
theorem profileOf_ok {N f n m : ℕ} {L : Finset ℕ} (hN : N ≤ 3 * f + 1) (h25 : N ≤ 25) (sub : L ⊆ Icc 1 N) (hL : f + 1 ≤ #L) (hm : m ≤ N) (hn : n = m.choose f) :
    (profileOf N f n L).Ok := by
  have s₁ : MoulinTables.Row.three.smooth₁ ≤ 10 ^ 11 := by open MoulinTables in norm_num [Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
  have s₂ : MoulinTables.Row.three.smooth₂ ≤ 10 ^ 11 := by open MoulinTables in norm_num [Row.smooth₂, Row.step₂, Row.k₂, Row.n, q]
  have seeds : n ≤ 5200300 := hn ▸ ((Nat.choose_le_choose f (hm.trans h25)).trans (Nat.choose_le_middle f 25)).trans (by decide +kernel)
  have up : #(profileOf N f n L).preparers ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
  have low : #L ≤ #(profileOf N f n L).preparers := (card_le_card (t := image (fun j : Fin N => j.val + 1) _) fun j hj => by
    have := mem_Icc.1 (sub hj)
    exact mem_image.2 ⟨⟨j - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, by rwa [Nat.sub_add_cancel this.1]⟩, Nat.sub_add_cancel this.1⟩).trans card_image_le
  have one : (1 : ℝ) ≤ (#(profileOf N f n L).preparers - f : ℕ) := Nat.one_le_cast.2 (by omega)
  refine ⟨?_, ⟨h25.trans (by norm_num), ?_, hL.trans low, hL.trans low⟩, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, ⟨?_, ?_, ?_, ?_⟩,
    fun _ _ => Fin.castLE_injective (by norm_num)⟩
  · change _ + f < 2 * (2 * f + 1); omega
  · change n - 1 + 1 ≤ _; omega
  iterate 2 exact show (0 : ℝ) ≤ 10 ^ 6 by norm_num
  all_goals
    change _ ≤ ((#(profileOf N f n L).preparers - f : ℕ) : ℝ) * (10 ^ 6) ^ 2
    nlinarith
theorem designOf_rule (H : Word T → T.Name) (R : Rings T) (large : Bool) (σ : Setting T) : ∃ ρ : Rule T, ρ.Ok (designOf H R large σ) ∧
    ∀ K kind L, let p := ρ.profile K kind L; p.T = 2 * K.f + 1 ∧ ∀ j, j ∈ p.preparers ↔ j.val + 1 ∈ L := by
  refine ⟨⟨fun K kind L => profileOf K.N K.f #((designOf H R large σ).forest K kind L).family L, _, ⟨profileOf 1 0 1 {1}, ∅, ∅⟩⟩,
    ⟨⟨profileOf_ok (m := 1) (by simp) (by simp) (by simp) (by simp) le_rfl rfl, rfl, Subset.rfl, by simp⟩, fun K kind L => ?_⟩,
    fun K kind L => ⟨rfl, fun j => mem_filter.trans (and_iff_right (mem_univ _))⟩⟩
  intros
  have ok : K.Ok (designOf H R large σ) := ‹_›
  have fits : ((designOf H R large σ).forest K kind L).Fits (designOf H R large σ) L K kind := ‹_›
  have ne : kind ≠ .pairs := ‹_›
  have small : large = false := by cases large; exacts [rfl, absurd (fits.1.1 rfl) ne]
  obtain ⟨eN, h25⟩ := ok.2.2.2.2.2 small
  have f1 := ok.threshold_eq.2
  have key : ∃ m ≤ K.N, K.f ≤ m ∧ #((designOf H R large σ).forest K kind L).family = m.choose K.f ∧ L ⊆ K.all ∧ K.f + 1 ≤ #L := by
    cases kind
    · obtain ⟨e, -, hL⟩ := fits.2.1 rfl
      refine ⟨K.N, le_rfl, by omega, by rw [e, card_powersetCard, K.card_all], by_contra fun z => ?_, by omega⟩
      exact (powersetCard_nonempty.2 (by rw [K.card_all]; omega)).ne_empty (e.symm.trans (if_neg z))
    · obtain ⟨-, e, -, (hL : 2 * K.f + 1 ≤ #L)⟩ := fits.2.2.1 rfl
      have sub : L ⊆ K.all := fun j hj => by
        obtain ⟨U, a, b, c⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 hj) (n := K.f) (by simpa using f1) (by omega)
        exact (e U (mem_powersetCard.2 ⟨b, c⟩)).1 (a (mem_singleton_self j))
      exact ⟨#L, K.card_all ▸ card_le_card sub, by omega, card_powersetCard .., sub, by omega⟩
    · exact absurd rfl ne
  obtain ⟨m, hm, fm, e, sub, hL⟩ := key
  have mem (j) (h : j ∈ (profileOf K.N K.f #((designOf H R large σ).forest K kind L).family L).preparers) : j.val + 1 ∈ L := (mem_filter.1 h).2
  exact ⟨profileOf_ok eN.le h25 sub hL hm e, rfl, rfl, rfl, Nat.sub_add_cancel (e ▸ Nat.choose_pos fm), mem, fun _ => ⟨fun _ => mem, fun _ => mem⟩⟩

theorem Rings.Ok.mono {R : Rings T} {e₁ e₂ e₃ d₁ d₂ d₃ : ℝ} (h : R.Ok e₁ e₂ e₃) (h₁ : e₁ ≤ d₁) (h₂ : e₂ ≤ d₂) (h₃ : e₃ ≤ d₃) : R.Ok d₁ d₂ d₃ :=
  ⟨⟨h.errors.1.trans h₁, h.errors.2.1.trans h₂, h.errors.2.2.trans h₃⟩, h.zero, h.units, h.cells, h.coins, h.parts,
    fun v hv b => (h.comb v hv b).trans h₁, fun v hv => (h.weigh v hv).trans h₂, fun z hz y => (h.blind z hz y).trans h₃⟩

theorem designExists : DesignExists := fun large n hn w l room hw hl h2 hq X _ _ => by
  obtain ⟨c, hc, -⟩ := ringsExist large n hn w l room hw hl h2 hq
  obtain ⟨⟨R, reads, rfl⟩, sound⟩ := combSound _ c X Unit ℕ room fun i => (hc i).2
  obtain ⟨H, hH⟩ := namesExist (sorts c X Unit ℕ) inferInstance inferInstance inferInstance
  obtain ⟨a, b, d⟩ := sizeFigures.1 large n w l c (Nat.pos_of_dvd_of_pos hw (by omega)) hl fun i => (hc i).1
  exact ⟨c, designOf H R large ⟨0, ()⟩, fun i => (hc i).1, fun _ => reads, ⟨hH, fun _ => (sound R reads rfl).mono a.le b.le d.le⟩, designOf_serves .., designOf_rule ..⟩

end KeyMoves
