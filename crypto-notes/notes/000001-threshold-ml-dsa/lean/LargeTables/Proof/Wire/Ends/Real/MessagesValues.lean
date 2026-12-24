import LargeTables.Proof.Wire.Ends.Real.MessagesPoints

/-! # The points of a party are those of the job -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item)
open MoulinCores (Chal)
open LargeTables.Wire.Sums
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {key : Key} {t : Stock R} {s : State R} {T : Cells R} {j : p.Party}

theorem names_at {v : View p} {i : ℕ} (h : i < v.list.positions.length) :
    .attempt (position v i).attempt ∈ v.list.all ∧ .kit (position v i).kit ∈ v.list.all := by
  have m : position v i ∈ v.list.positions := by rw [position, List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
  exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, m, by simp⟩), List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, m, by simp⟩)⟩
theorem bundled_congr (v : Vec 5 Fq) {y y' : p.Party → Vec 5 Fq} (e : ∀ c ∈ C', Sums.pick R.κz 0 (y c) = Sums.pick R.κz 0 (y' c)) (j : p.Party) :
    bundled (R := R) C' v y j = bundled (R := R) C' v y' j := by
  obtain ⟨a, b, h⟩ := bundled_linear (R := R) (C' := C') j
  rw [h, h, sum_congr rfl fun c hc => congrArg (b c • ·) (e c hc)]
theorem only_masked {P : Item → Prop} {a κ : Name} (ha : P (.attempt a)) (hκ : P (.kit κ)) (m : Mine R) (c : Chal) :
    (only P m).masked a κ c = m.masked a κ c := by simp only [Mine.masked, only, if_pos ha, if_pos hκ]
theorem only_response {P : Item → Prop} {a : Name} (ha : P (.attempt a)) (m : Mine R) (c : Chal) : (only P m).response a c = m.response a c := by
  simp only [Mine.response, only, if_pos ha]

variable (hR : R.Ok) (K : Kept g C C' key s) (P : Points C' key t s T)
include hR K P
theorem mu_eq {a : Name} (h : s.desk.book.mark j (.attempt a) ≠ none) :
    ((t.desk.mine j).attempt a).μ = bundled (R := R) C' (s.vault.masks a) (fun c => ((s.desk.mine c).attempt a).μ) j := by
  obtain ⟨at', x₁, x₂, u, y, seen, b, -, -, -, e, -, o⟩ := attempt_facts K P hR h
  rw [e]
  exact bundled_congr _ (fun c hc => by simp only [(o c hc).1, attemptAt, bundled_pick _ _ hc, pick_pick]) j
theorem blind_eq {a : Name} (h : s.desk.book.mark j (.attempt a) ≠ none) : ∃ b, T (.blind a) = some b ∧
    ∀ r, ((t.desk.mine j).attempt a).blind r = R.ptsK.fill R.slotK C' (b r) (fun c => ((s.desk.mine c).attempt a).blind r) j := by
  obtain ⟨at', x₁, x₂, u, y, seen, b, -, hb, -, e, -, o⟩ := attempt_facts K P hR h
  refine ⟨b, hb, fun r => ?_⟩
  rw [e]
  exact congrFun (Points.fill_congr _ _ _ fun c hc => by simp only [(o c hc).1, attemptAt, Points.fill_mem hR.slotK _ _ hc]) j
theorem bit_eq {κ : Name} (h : s.desk.book.mark j (.kit κ) ≠ none) (b : Fin 128) : ((t.desk.mine j).kit κ).bit b =
    R.ptsK.fill R.slotK C' (if (s.vault.kits κ).Passes b.val then 1 else 0) (fun c => ((s.desk.mine c).kit κ).bit b) j := by
  obtain ⟨lane, rho, y, seen, z, -, -, e, -, o⟩ := kit_facts K P hR h
  rw [e]
  exact congrFun (Points.fill_congr _ _ _ fun c hc => by simp only [(o c hc).1, kitAt, Points.fill_mem hR.slotK _ _ hc]) j
theorem response_at {a : Name} (h : s.desk.book.mark j (.attempt a) ≠ none) (c : Chal) : (t.desk.mine j).response a c =
    bundled (R := R) C' (s.vault.masks a + modq (scale c key.2.1)) (fun l => (s.desk.mine l).response a c) j := by
  obtain ⟨at', x₁, x₂, u, y, seen, b, -, -, sh, e, -, o⟩ := attempt_facts K P hR h
  obtain ⟨k, k₁, k₂⟩ := key_facts (j := j) P sh
  let m (l : p.Party) : Mine R :=
    { key := keyPoints C' key.2 k l
      attempt := fun _ => attemptAt C' (x₁ (cutNonces seen s.vault.nonces)) (x₂ (cutNonces seen s.vault.nonces)) (u key.2 (cutNonces seen s.vault.nonces))
        (s.vault.masks a) b y l }
  have a₁ : (t.desk.mine j).response a c = (m j).response a c := by simp only [Mine.response, e, k₁, m]
  rw [a₁, response_eq hR.bundles m a c (s.vault.masks a) key.2.1 (y · |>.μ) (fun ς l => (k l).turn ς) fun l _ => ⟨rfl, fun _ => rfl⟩]
  exact bundled_congr _ (fun l hl => by simp only [Mine.response, (o l hl).1, k₂ l hl, m]) j
theorem masked_at {a κ : Name} (h : s.desk.book.mark j (.attempt a) ≠ none) (h' : s.desk.book.mark j (.kit κ) ≠ none) :
    ∃ z : LinearMap.ker R.long.tr, T (.cover κ) = some z ∧ ∀ c, (t.desk.mine j).masked a κ c =
      R.long.fill {R.base} C' (fun _ => z + (s.values key).masked a κ c) (fun l => (s.desk.mine l).masked a κ c) j := by
  obtain ⟨at', x₁, x₂, u, y, seen, b, n, -, sh, e, e', o⟩ := attempt_facts K P hR h
  obtain ⟨lane, rho, y', seen', z, n', hz, f, f', o'⟩ := kit_facts K P hR h'
  obtain ⟨k, k₁, k₂⟩ := key_facts (j := j) P sh
  refine ⟨z, hz, fun c => ?_⟩
  let m (l : p.Party) : Mine R :=
    { key := keyPoints C' key.2 k l, places := fun _ => some at', lane := fun _ => lane
      attempt := fun _ => attemptAt C' (x₁ (cutNonces seen s.vault.nonces)) (x₂ (cutNonces seen s.vault.nonces)) (u key.2 (cutNonces seen s.vault.nonces))
        (s.vault.masks a) b y l
      kit := fun _ => kitAt C' (rho (cutKits seen' s.vault.kits)) z (fun b => if (s.vault.kits κ).Passes b.val then 1 else 0) y' l }
  have a₁ : (t.desk.mine j).masked a κ c = (m j).masked a κ c := by simp only [Mine.masked, e, e', f, f', k₁, m]
  have a₂ : (s.values key).masked a κ c = varpi lane (rho (cutKits seen' s.vault.kits)) at'.u (u key.2 (cutNonces seen s.vault.nonces)) key.2 c := by
    simp only [Mine.masked, State.values, n, n', varpi, Option.map_some, Option.getD_some, zero_add]
  rw [a₁, a₂, masked_eq m a κ c lane at' z _ _ key.2 (y' · |>.cover) (y' · |>.rho) (fun i l => (y l).u i) (fun i l => (k l).gram i)
    fun l _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩]
  exact fill_congr _ (fun l hl => by simp only [Mine.masked, (o l hl).1, (o l hl).2, (o' l hl).1, (o' l hl).2, k₂ l hl, m]) j
/-- The points of the numbers, on covers that the table holds. -/
theorem numbers_eq {v : View p} (h : ∀ y ∈ v.list.all, s.desk.book.mark j y ≠ none) : ∃ z : Covers R,
    (∀ i : Fin 16, if i.val < v.list.positions.length then T (.cover (position v i).kit) = some (z i) else z i = 0) ∧ ∀ chals,
    (t.desk.mine j).numbers chals v = (s.listJob key v.list).numbersOf C' chals v ((s.listJob key v.list).masked chals z) j := by
  have one (i : Fin 16) : ∃ z : LinearMap.ker R.long.tr, (if i.val < v.list.positions.length then T (.cover (position v i).kit) = some z else z = 0) ∧
      ∀ chals, (t.desk.mine j).numbers chals v i = if i.val < v.list.positions.length then R.long.fill {R.base} C'
        (fun _ => z + (s.listJob key v.list).under i (chals.getD i 0)) (fun c => ((s.listJob key v.list).mine c).numbers chals v i) j else 0 := by
    by_cases hi : i.val < v.list.positions.length
    · obtain ⟨z, hz, e⟩ := masked_at hR K P (h _ (names_at hi).1) (h _ (names_at hi).2)
      refine ⟨z, by rwa [if_pos hi], fun chals => ?_⟩
      simp only [Mine.numbers, if_pos hi, e, State.listJob, only_masked (P := (· ∈ v.list.all)) (names_at hi).1 (names_at hi).2]
      rfl
    · exact ⟨0, by rw [if_neg hi], fun chals => by simp only [Mine.numbers, if_neg hi]⟩
  choose z hz e using one
  exact ⟨z, hz, fun chals => funext (e · chals)⟩

end LargeTables.Wire.Ends.Real
