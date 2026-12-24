import Rep3.Spec.EndToEnd
import Faest.Proof.AvgEnum
import Rep3.Protocol.Plain
/-! The hypothesis of the composition, from the theorems on the protocol and the listings. -/
namespace Faest.Rep3.E2E

theorem realised (h : Three.Secure) {D : Scenario} {L} (v : D.ValidMenu L) : (D.running L).Realised (D.simulation L) (170 / 2 ^ 128) :=
  fun job pk hj => by
    have := h (D.program job pk) (L.choice job pk) (L.length job) fun ident => v job pk ident hj
    cases job <;> exact this

theorem common_bound {α : Type} [Enum α] {P : α → Nat → Prop} (h : ∀ a, ∃ B₀, ∀ B, B₀ ≤ B → P a B) : ∃ B, ∀ a, P a B := by
  have all (l : List α) : ∃ B₀, ∀ B, B₀ ≤ B → ∀ a ∈ l, P a B := by
    induction l with
    | nil => exact ⟨0, fun _ _ _ h => absurd h List.not_mem_nil⟩
    | cons a l ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy⟩ := h a
      exact ⟨x + y, fun B le => List.forall_mem_cons.2 ⟨hy B (by omega), hx B (by omega)⟩⟩
  obtain ⟨B, hB⟩ := all Enum.elems
  exact ⟨B, fun a => hB B (Nat.le_refl _) a (Enum.complete a)⟩

namespace Helper
variable (h : Option Party)

def skip : Instr → Instr | .give x => .give fun j => if h = some j then none else x j | i => i

theorem step_eq (i next) : skipHelper h (.step i next) = .step (skip h i) fun v => skipHelper h (next v) := by cases i <;> rfl
theorem opens_eq (i) : (skip h i).opens = i.opens := by cases i <;> rfl

theorem branch {L : Listing} : ∀ {b}, (skipHelper h L).Branch b → ∃ a, L.Branch a ∧ b = a.map (skip h) := by
  induction L with
  | done => rintro _ ⟨⟩; exact ⟨[], .done, rfl⟩
  | step i next ih =>
    rw [step_eq]
    rintro _ (_ | ⟨v, len, rest⟩)
    obtain ⟨a, ha, rfl⟩ := ih v rest
    exact ⟨i :: a, .step v (opens_eq h i ▸ len) ha, rfl⟩

theorem run_eq (coins masks) (L : Listing) (s) : (skipHelper h L).run coins masks s = withhold h (L.run coins masks s) := by
  induction L generalizing s with
  | done => simp [skipHelper, Listing.run, withhold]
  | step i next ih =>
    have e : (skip h i).run coins masks s = i.run coins masks s := by cases i <;> rfl
    simp only [step_eq, Listing.run, opens_eq, ih, withhold, e]
    congr 1; funext j
    by_cases c : h = some j <;> cases i <;> simp [c, skip, Instr.gives, readBits]

theorem products_eq (l : List Instr) : products (l.map (skip h)) = products l := by
  simp only [products, List.flatMap_map]; congr 1; funext i; cases i <;> rfl
theorem unchecked_eq (l : List Instr) : unchecked (l.map (skip h)) = unchecked l := by
  simp only [unchecked, List.foldl_map]; congr 1; funext _ i; cases i <;> rfl
theorem mem_iff {i} (e : i.isOpening = false) (l : List Instr) : i ∈ l.map (skip h) ↔ i ∈ l := by
  have this (j) : skip h j = i ↔ j = i := by
    cases j <;> first | exact Iff.rfl | (constructor <;> rintro rfl <;> cases e)
  simp [this]
theorem defined_eq (n) (l : List Instr) : Defined n (l.map (skip h)) = Defined n l := by
  funext w
  cases w <;> simp only [Defined, products_eq, mem_iff h (i := .coin _) rfl, mem_iff h (i := .mask _ _) rfl]

theorem valid {L : Listing} {P} (v : L.Valid P) : (skipHelper h L).Valid (withholding h P) := by
  refine ⟨fun _ hb => ?_, fun x c m => (run_eq ..).trans (congrArg _ (v.computes x c m))⟩
  obtain ⟨a, ha, rfl⟩ := branch h hb
  have w := v.wellFormed a ha
  refine ⟨fun _ _ _ e => ?_, products_eq h a ▸ w.names, ?_, products_eq h a ▸ w.masks⟩
  · obtain ⟨x, _, rfl, rfl, e'⟩ := List.map_eq_append_iff.1 e
    obtain ⟨i, y, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 e'
    have := w.allowed x i y rfl
    cases i <;> simp only [skip, Instr.Allowed, Lin.Available, defined_eq, products_eq, unchecked_eq, mem_iff h (i := .mask _ _) rfl]
    case give => exact ⟨this.1, fun j => by split; exact fun _ m => absurd m List.not_mem_nil; exact this.2 j⟩
    all_goals exact this
  · obtain ⟨i, e, o⟩ := w.ends
    exact ⟨skip h i, by rw [List.getLast?_map, e]; rfl, by cases i <;> exact o⟩

end Helper

theorem qualify (hp : PresignListingValid) (hk : KeyGenListingValid) : OurListingsQualify := by
  intro D s T sk e lam shake n tuning pick ht
  have valid (job k pk) : (ourListing D e (tuning job pk k) job pk).Valid (D.program job pk) := by
    obtain ⟨C⟩ := D
    dsimp only at e
    subst e
    obtain ⟨a, -, -, b⟩ := ht job pk k
    cases job with
    | keyGen => exact Helper.valid _ (hk s T sk _ _ _ lam a (b _))
    | presign _ _ => exact hp s T sk lam ⟨_, _, _, _, _, _⟩ shake b a
  have fits (job k pk) : ∃ B₀, ∀ B, B₀ ≤ B →
      Three.Choice.Valid ⟨ourListing D e (tuning job pk k) job pk, (tuning job pk k).settings⟩ (D.program job pk) B :=
    (Three.readsBounded ⟨ourListing D e (tuning job pk k) job pk, (tuning job pk k).settings⟩ (D.program job pk).inputs).imp fun _ h _ le =>
      ⟨valid job k pk, fun _ _ _ => (ht job pk k).2.1 _, (ht job pk k).2.2.1, fun b j hb => Nat.le_trans (h b j hb) le⟩
  obtain ⟨length, h⟩ := Classical.axiomOfChoice fun job =>
    common_bound fun x : Fin n × BitVec D.C.P.nx × BitVec D.C.P.ny => fits job x.1 ⟨x.2.1, x.2.2⟩
  exact ⟨length, fun job pk ident _ => h job (pick ident, pk.x, pk.y)⟩

end Faest.Rep3.E2E
