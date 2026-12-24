import Ogive.Proof.Plan.ThreeTidy
import Common.Tools.Ring
import Common.Tools.Mean
/-! # Three signers: the sum of the hidden responses, coded halves, and seals from keys -/
noncomputable section
namespace Ogive.Three.Proof.KeysStep
open Classical Finset Function Common Three.Front
open Rime (Challenge)
variable {Γ : Setting} {S : Seats Γ}

theorem group_mem {g : Fin 3} {i : Γ.Party} : i ∈ S.group g ↔ S g = i ∨ S (g + 1) = i := by
  rw [Seats.group, mem_image]
  refine ⟨fun ⟨p, hp, e⟩ => ?_, fun h => h.elim (fun h => ⟨g, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩, h⟩) fun h => ⟨g + 1, mem_filter.2 ⟨mem_univ _, Or.inr rfl⟩, h⟩⟩
  rcases (mem_filter.1 hp).2 with h | h <;> subst h
  exacts [.inl e, .inr e]
theorem hidden_iff' {g : Fin 3} : Hidden S g ↔ S g ≠ Γ.u ∧ S (g + 1) ≠ Γ.u := by simp [Hidden, group_mem]
theorem seated_inj (h : Seated .three S) : Injective S := StrictMono.injective h
theorem hidden_at (h : Seated .three S) {p : Fin 3} (hp : S p = Γ.u) (g : Fin 3) : Hidden S g ↔ g = p + 1 := by
  simp only [hidden_iff', ← hp, (seated_inj h).ne_iff]; clear hp; revert p g; decide
theorem last_at (h : Seated .three S) {p : Fin 3} (hp : S p = Γ.u) : last S = p + 1 := by
  simp only [last, hidden_at h hp]; clear hp; revert p; decide
theorem hidden_all (h : Γ.u ∉ univ.image S) (g : Fin 3) : Hidden S g :=
  hidden_iff'.2 ⟨fun e => h (mem_image.2 ⟨_, mem_univ _, e⟩), fun e => h (mem_image.2 ⟨_, mem_univ _, e⟩)⟩
variable (r : Γ.Party → Pair) (x : Pair)
theorem outside_sum (h : Γ.u ∈ univ.image S) : ∑ v ∈ (univ.image S)ᶜ, update r Γ.u x v = ∑ v ∈ (univ.image S)ᶜ, update r Γ.u 0 v :=
  sum_congr rfl fun v hv => by
    have : v ≠ Γ.u := fun e => (mem_compl.1 hv) (e ▸ h)
    rw [update_of_ne this, update_of_ne this]
/-- The share of a known group does not read the hidden piece. -/
theorem triple_known' (h : Seated .three S) {g : Fin 3} (hg : ¬ Hidden S g) : triple (update r Γ.u x) S g = triple (update r Γ.u 0) S g := by
  have hu : Γ.u ∈ univ.image S := by_contra fun n => hg (hidden_all n g)
  obtain ⟨p, -, hp⟩ := mem_image.1 hu
  have : S (g + 2) ≠ Γ.u := by
    rw [← hp, (seated_inj h).ne_iff]; rw [hidden_at h hp] at hg; clear hp; revert p g; decide
  rw [triple, triple, outside_sum r x hu, update_of_ne this, update_of_ne this]
theorem triple_hidden (h : Seated .three S) {p : Fin 3} (hp : S p = Γ.u) : triple (update r Γ.u x) S (p + 1) = 3 • x + spare r S := by
  have hu : Γ.u ∈ univ.image S := mem_image.2 ⟨p, mem_univ _, hp⟩
  have e : p + 1 + 2 = p := by clear hu hp; revert p; decide
  have : univ.filter (Hidden S) = {p + 1} := by ext g; simp [hidden_at h hp]
  rw [spare, this, sum_singleton, triple, triple, e, hp, update_self, update_self, outside_sum r x hu, smul_zero, zero_add]
theorem triple_all (h : Γ.u ∉ univ.image S) : ∑ g, triple (update r Γ.u x) S g = 3 • x + spare r S := by
  have ne (g : Fin 3) : S g ≠ Γ.u := fun e => h (mem_image.2 ⟨_, mem_univ _, e⟩)
  have : univ.filter (Hidden S) = univ := by ext g; simp [hidden_all h g]
  have out (y : Pair) : ∑ v ∈ (univ.image S)ᶜ, update r Γ.u y v = y + ∑ v ∈ (univ.image S)ᶜ.erase Γ.u, r v := by
    rw [← add_sum_erase _ _ (mem_compl.2 h), update_self]
    exact congrArg _ (sum_congr rfl fun v hv => update_of_ne (ne_of_mem_erase hv) ..)
  simp only [spare, this, triple, update_of_ne (ne _), out, Fin.sum_univ_three]; abel
variable (c : Challenge)
theorem response_add (y y' : Vec 5 ℤ) (X X' : Pair) : response (y + y') c (X + X') = response y c X + response y' c X' := by
  funext e; simp only [response, Prod.fst_add, scale_add, Pi.add_apply]; push_cast; ring
theorem response_three (y : Vec 5 ℤ) (X : Pair) : response (y + scale c x.1) c X = response y c (3 • x + X) := by
  funext e
  have : scale c (3 • x + X).1 = scale c x.1 + scale c x.1 + scale c x.1 + scale c X.1 := by
    rw [← scale_add, ← scale_add, ← scale_add]; congr 1; simp only [Prod.fst_add, Prod.smul_fst]; abel
  have k : (699049 * 3 : ZMod p') = 1 := by decide
  simp only [response, this, Pi.add_apply]; push_cast
  linear_combination (-((scale c x.1 e : ℤ) : ZMod p')) * k
/-- The responses of all groups at a release, where the first hidden group carries the sum over the hidden ones. -/
def carried (y : Fin 3 → Pair) (g : Fin 3) : Vec 5 (ZMod p') :=
  if Hidden S g then (if g = last S then response ((∑ g, if Hidden S g then y g else 0).1 + scale c x.1) c (spare r S) else 0)
  else response (y g).1 c (triple (update r Γ.u 0) S g)
theorem carried_one (h : Seated .three S) (hu : Γ.u ∈ univ.image S) (y : Fin 3 → Pair) :
    carried (S := S) r x c y = fun g => response (y g).1 c (triple (update r Γ.u x) S g) := by
  obtain ⟨p, -, hp⟩ := mem_image.1 hu
  funext g
  by_cases hg : Hidden S g
  · have e := (hidden_at h hp g).1 hg
    have : (∑ g, if Hidden S g then y g else 0) = y (p + 1) := by simp [hidden_at h hp]
    rw [carried, if_pos hg, if_pos (e.trans (last_at h hp).symm), this, response_three, e, triple_hidden r x h hp]
  · rw [carried, if_neg hg, triple_known' r x h hg]
theorem carried_all (hu : Γ.u ∉ univ.image S) (y : Fin 3 → Pair) :
    carried (S := S) r x c y = ![∑ g, response (y g).1 c (triple (update r Γ.u x) S g), 0, 0] := by
  have l : last S = 0 := if_pos (hidden_all hu 0)
  funext g
  simp only [carried, hidden_all hu, if_true, l, response_three, ← triple_all r x hu]
  fin_cases g
  · simp [Fin.sum_univ_three, response_add]
  · rfl
  · rfl
theorem coded_carry (z : Fin 3 → Vec 5 (ZMod p')) (R : Resp) (p : Fin 3) :
    coded p ![∑ g, z g, 0, 0] (-(half 640 false (z 1) + half 640 true (z 2)) + R) = coded p z R := by
  funext e
  fin_cases p <;> simp [coded, Form.part, half, Fin.sum_univ_three] <;> ring
/-- With a uniform common mask, the halves read the sum of the responses alone. -/
theorem coded_law (z : Fin 3 → Vec 5 (ZMod p')) :
    (unif Resp).map (fun R p => coded p ![∑ g, z g, 0, 0] R) = (unif Resp).map fun R p => coded p z R := by
  conv_lhs => rw [← unif_map_add (-(half 640 false (z 1) + half 640 true (z 2)))]
  rw [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun R => funext fun p => coded_carry z R p)
end Ogive.Three.Proof.KeysStep
