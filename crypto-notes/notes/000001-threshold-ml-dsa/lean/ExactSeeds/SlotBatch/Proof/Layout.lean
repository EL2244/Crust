import ExactSeeds.SlotBatch.Proof.LayoutRows
import SeedEngine.Main
import SeedEngine.Plain.Main
/-! # Rules and wiring under another layout -/
noncomputable section
namespace ExactSeeds.SlotBatch
open Classical Finset Function Common
open SeedEngine (Setting Kind)
open SeedEngine.Setting
open scoped BigOperators

variable {G : Setting} [G.Chosen] {P : G.Program}
theorem wire_inSlot {k : Kind G.H G.σ} (s : G.σ) (w : G.Wire k) (a e) : P.wire (inSlot s w) none a e = P.wire w none a e := rfl
theorem form_in {k : Kind G.H G.σ} (s : G.σ) (φ : G.Form k) : SameForm P φ (formIn s φ) := fun a e => by
  simp only [Program.form, Program.linear, formIn, List.map_map, comp_def, wire_inSlot, Pi.one_apply]
/-- All wires of a form in one slot. -/
theorem all_in {k : Kind G.H G.σ} {s : G.σ} {φ : G.Form k} {T T' : G.Wire k → Prop} (h : φ.All T)
    (f : ∀ w, T w → T' (inSlot s w)) : (formIn s φ).All T' := by
  refine ⟨fun t ht => ?_, fun w hw => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    exact ⟨f _ (h.1 x hx).1, f _ (h.1 x hx).2.1, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    exact f _ (h.2 x hx)

namespace Proof
theorem sameValues : SameValues := fun _ _ _ _ h => ⟨fun _ _ _ => by rw [h.truth], fun _ _ _ _ => by rw [h.run],
  fun _ _ => by rw [h.summed, h.holds, h.gap]; exact ⟨rfl, rfl, rfl⟩, h.row⟩
theorem anyLayout : AnyLayout := fun _ _ _ _ _ _ h v shape =>
  ⟨shape, h.separates ▸ v.separates, h.meets v.meets, h.splits ▸ v.splits, h.ordered ▸ v.ordered, h.unread v.unread,
    h.cancels v.cancels, apart_of shape (h.splits ▸ v.splits) fun p => (h.loose p).2, h.gaps _ ▸ v.gaps⟩
theorem relays : Relays := fun G _ P ℓ loose => by
  refine ⟨rfl, fun p => ?_, fun c => ⟨?_, fun j φ φ' a b => ?_⟩, fun s c => ?_, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun s o u' hu => ?_⟩
  · show SameRole P (P.role p) (roleIn _ (P.role p))
    cases e : P.role p with
    | idle => trivial
    | input | note => exact ⟨rfl, rfl⟩
    | kept S φ => exact form_in _ φ
    | opened S φ a => exact ⟨form_in _ φ, rfl⟩
    | loose S φ w => exact (loose p ⟨S, φ, w, e⟩).elim
    | sum S t w c a => exact ⟨form_in _ ⟨[], w⟩, rfl, rfl, rfl, rfl⟩
  · simp only [laid, Option.map_map, comp_def]
  · simp only [laid, a, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at b
    exact b ▸ form_in _ φ
  · simp only [laid, Option.map_map, comp_def]
  · obtain ⟨u, k, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨o, u, k, rfl, rfl, fun _ _ => rfl⟩
theorem onSlots : OnSlots := fun G _ X M ok two used rowed each k one small α E c bound =>
  SeedEngine.realizes G ok X M ⟨fun x y e => let ⟨a, b, P, r, v⟩ := each x y e; ⟨anyLayout G X _ P _ r v b, a⟩, two, used, rowed⟩
    k 1 one small (.inl rfl) α E c bound

section Wired
variable {L : G.Layout} (ℓ : Placing G) (las : ∀ s, IsEmpty (G.Las s)) (loose : ∀ p, ¬ P.Loose p)
include las loose
/-- A built wire may stand in any slot. -/
theorem built_laid {view : G.Replies → G.Replies} {A B : G.Place → Prop} {k : Kind G.H G.σ} {w : G.Wire k}
    (h : P.Built L view A B w) (t : G.σ) : (laid P ℓ).Built L view A B (inSlot t w) := by
  induction h with
  | family s F g => exact .family t F g
  | ofSet s U g => exact .ofSet t U g
  | @input p j value s a r => exact .input (s := t) (value := value) a (by simp only [laid, r, roleIn])
  | @kept p S φ s a r => exact .kept (s := t) (S := S) (φ := formIn (ℓ.place p) φ) a (by simp only [laid, r, roleIn])
  | loose a r => exact (loose _ ⟨_, _, _, r⟩).elim
  | carry slot s c => exact .carry t s c
  | last s l => exact ((las s).false l).elim
  | public' s c => exact .public' t c
  | @add _ w w' _ _ _ a b => exact .add (w := inSlot t w) (w' := inSlot t w') a b rfl
  | map m r _ a => exact .map m r a
omit las loose in
/-- A plain program that reads no lasting wire and has no loose place stays plain under a layout. -/
theorem plain_laid (h : P.Plain L) (loose : ∀ p, ¬ P.Loose p) (las : ∀ s, IsEmpty (G.Las s)) : (laid P ℓ).Plain L := by
  have r := relays G P ℓ loose
  have until' {k : Kind G.H G.σ} {ρ} {w : G.Wire k} (t) (a : P.Until L ρ w) : (laid P ℓ).Until L ρ (inSlot t w) := by
    unfold Program.Until
    rw [r.pub]
    exact built_laid ℓ las loose a t
  have still {k : Kind G.H G.σ} {w : G.Wire k} (t) (a : P.Still L w) : (laid P ℓ).Still L (inSlot t w) :=
    built_laid ℓ las loose a t
  refine ⟨⟨by simpa only [Program.Laid, r.masked, r.mask] using h.1.laid, fun p => ?_, fun c j φ e => ?_,
    fun j hj l hl i => until' _ (h.1.bits j hj l hl i), fun ι => until' _ (h.1.sides ι), fun s o u e => ?_, h.1.early, h.1.late⟩,
    r.opens ▸ h.2⟩
  · have a := h.1.places p
    unfold Program.WiredAt at a ⊢
    have e : (laid P ℓ).role p = roleIn (ℓ.place p) (P.role p) := rfl
    rw [e]
    cases k : P.role p with
    | idle => trivial
    | input | note => rw [k] at a; exact a
    | kept S φ => rw [k] at a; exact all_in a fun _ => until' _
    | opened S φ how =>
      rw [k] at a
      cases how
      exacts [all_in a fun _ => still _, all_in a fun _ => until' _, all_in a fun _ => until' _]
    | loose S φ w => exact (loose p ⟨S, φ, w, k⟩).elim
    | sum S t ws c fixed =>
      rw [k] at a
      refine ⟨a.1, fun w hw => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
      have := a.2 x hx
      cases fixed
      exacts [until' _ this, still _ this]
  · obtain ⟨⟨j', φ'⟩, k, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact all_in (h.1.claims c _ _ k) fun _ => until' _
  · obtain ⟨u', k, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [r.pub]
    exact ⟨built_laid ℓ las loose (h.1.outputs s o u' k).1 _, (h.1.outputs s o u' k).2⟩
end Wired
end Proof
end ExactSeeds.SlotBatch
