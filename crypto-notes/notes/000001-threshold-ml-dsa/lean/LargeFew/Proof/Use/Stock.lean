import LargeFew.Proof.Use.Moves

/-! # What holds of the helpers, under every gate -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position)
variable {p : Profile}
namespace Book
variable (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (B : Book p)

/-- An honest helper has handed on x. -/
structure Handed (a : p.Helper) (x : p.Req) : Prop where
  (member : a ∈ x.helpers \ C) (fits : Fits x)
  batch : ∀ z ∈ bundles x, ∃ y, B.batches z.1 z.2.1 = some y ∧ y.helpers = x.helpers ∧ y.slots = x.slots
  gone : ∀ z ∈ bundles x, z ∉ B.stock a ∧ (a, z.1, z.2.1) ∈ B.passed
  (made : ∀ y, x.Has y → y ∈ B.made) (begun : x.allAttempts ⊆ B.begun)
structure Stocked : Prop where
  stock : ∀ a, ∀ z ∈ B.stock a, a ∉ C ∧ (a, z.1, z.2.1) ∈ B.passed ∧ ∃ y, B.batches z.1 z.2.1 = some y ∧ a ∈ y.helpers ∧
    ∀ s < y.slots, z.1.item (nameOf z.2.1 z.2.2 s) ∈ B.made
  handed : ∀ a x, (a, x) ∈ B.handed → B.Handed C a x
  once : ∀ a x x', (a, x) ∈ B.handed → (a, x') ∈ B.handed → ∀ z ∈ bundles x, z ∈ bundles x' → x = x'
  cap : #B.begun ≤ Q
  committed : ∀ x a, (x, a) ∈ B.committed → a ∈ x.allAttempts ∧ ∃ h, (h, x) ∈ B.handed
/-- All honest members of L have handed on x, and its attempts are committed. -/
def Full (x : p.Req) : Prop := (∀ a ∈ x.helpers \ C, (a, x) ∈ B.handed) ∧ ∀ a ∈ x.allAttempts, (x, a) ∈ B.committed

variable {C Cs Q B} {B' : Book p} {G : Call p → Prop}
theorem Next.handed (q : Next C Cs Q G B B') : B.handed ⊆ B'.handed ∧ B.committed ⊆ B'.committed ∧ B.made ⊆ B'.made := by
  cases q with
  | quiet q => cases q with
    | hand => exact ⟨Set.subset_insert .., fun _ => id, fun _ => id⟩
    | _ => exact ⟨fun _ => id, fun _ => id, fun _ => id⟩
  | made => exact ⟨fun _ => id, fun _ => id, Set.subset_insert ..⟩
  | commit => exact ⟨fun _ => id, Set.subset_insert .., fun _ => id⟩
  | _ => exact ⟨fun _ => id, fun _ => id, fun _ => id⟩
theorem Full.next {x} (h : B.Full C x) (q : Next C Cs Q G B B') : B'.Full C x := ⟨fun a e => q.handed.1 (h.1 a e), fun a e => q.handed.2.1 (h.2 a e)⟩
theorem Stocked.same (h : B.Stocked C Q) (a : B'.batches = B.batches) (b : B'.passed = B.passed) (c : B'.stock = B.stock) (d : B'.handed = B.handed)
    (e : B'.begun = B.begun) (f : B'.committed = B.committed) (g : B.made ⊆ B'.made) : B'.Stocked C Q := by
  refine ⟨fun j z m => ?_, fun j x m => ?_, d ▸ h.once, e ▸ h.cap, by rw [d, f]; exact h.committed⟩
  · obtain ⟨u, v, y, w₁, w₂, w₃⟩ := h.stock j z (c ▸ m)
    exact ⟨u, b ▸ v, y, a ▸ w₁, w₂, fun s lt => g (w₃ s lt)⟩
  · have := h.handed j x (d ▸ m)
    exact ⟨this.member, this.fits, a ▸ this.batch, by rw [b, c]; exact this.gone, fun y e => g (this.made y e), e ▸ this.begun⟩
theorem Stocked.next (h : B.Stocked C Q) (q : Next C Cs Q G B B') : B'.Stocked C Q := by
  cases q with
  | made => exact h.same rfl rfl rfl rfl rfl rfl (Set.subset_insert ..)
  | @commit x a u v => exact { h.same (B' := B) rfl rfl rfl rfl rfl rfl fun _ => id with
      handed := fun a x m => { h.handed a x m with }
      committed := fun x' a' m => m.elim (fun e => by cases e; exact ⟨v, u⟩) (h.committed _ _) }
  | quiet q => cases q with
    | @batch k b y e =>
      have up {k' b' y'} (m : B.batches k' b' = some y') : (B.filed k b y).batches k' b' = some y' := by
        simp only [filed, update_apply]; split_ifs with u
        · subst u; rw [update_of_ne, m]; rintro rfl; rw [e] at m; cases m
        · exact m
      refine ⟨fun j z m => ?_, fun j x m => { h.handed j x m with batch := fun z u => ?_ }, h.once, h.cap, h.committed⟩
      · obtain ⟨u, v, y, w₁, w⟩ := h.stock j z m; exact ⟨u, v, y, up w₁, w⟩
      · obtain ⟨y, u, v⟩ := (h.handed j x m).batch z u; exact ⟨y, up u, v⟩
    | @hold a k b e =>
      obtain ⟨e₁, e₂, y, e₃, e₄, -, -, e₅⟩ := e
      have st (j z) : z ∈ (B.holding a k b).stock j ↔ z ∈ B.stock j ∨ j = a ∧ z.1 = k ∧ z.2.1 = b ∧ z.2.2 < y.size := by
        by_cases u : j = a
        · subst u; simp [holding, show B.batches k b = some y from e₃]
        · simp [holding, u]
      refine ⟨fun j z m => ((st j z).1 m).elim (fun m => ?_) ?_, fun j x m => { h.handed j x m with gone := fun z u => ?_ }, h.once, h.cap, h.committed⟩
      · obtain ⟨u, v, w⟩ := h.stock j z m; exact ⟨u, .inr v, w⟩
      · rintro ⟨rfl, rfl, rfl, lt⟩; exact ⟨e₁, .inl rfl, y, e₃, e₄, e₅ _ lt⟩
      · obtain ⟨v, w⟩ := (h.handed j x m).gone z u
        exact ⟨fun m => ((st j z).1 m).elim v (by rintro ⟨rfl, rfl, rfl, -⟩; exact e₂ w), .inr w⟩
    | @hand a x e =>
      obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e
      have st (j z) : z ∈ (B.handing a x).stock j ↔ z ∈ B.stock j ∧ ¬ (j = a ∧ z ∈ bundles x) := by by_cases u : j = a <;> simp [handing, u]
      have bt : ∀ z ∈ bundles x, ∃ y, B.batches z.1 z.2.1 = some y ∧ y.helpers = x.helpers ∧ y.slots = x.slots := by
        rintro _ (⟨g, -, rfl⟩ | ⟨g, -, rfl⟩); exacts [e₂, e₃]
      have new : (B.handing a x).Handed C a x := by
        obtain ⟨g, hg⟩ := e₁.2.1
        have z₀ : _ ∈ bundles x := .inl ⟨g, hg, rfl⟩
        obtain ⟨u, -, y, v, w, -⟩ := h.stock a _ (e₄ z₀)
        obtain ⟨y', v', w', -⟩ := bt _ z₀
        cases v.symm.trans v'
        refine ⟨mem_sdiff.2 ⟨w' ▸ w, u⟩, e₁, bt, fun z m => ⟨fun c => ((st _ _).1 c).2 ⟨rfl, m⟩, (h.stock a z (e₄ m)).2.1⟩, fun i m => ?_, subset_union_right⟩
        obtain ⟨z, m', s, lt, rfl⟩ := has_iff.1 m
        obtain ⟨-, -, y, v, -, w⟩ := h.stock a z (e₄ m')
        obtain ⟨y', v', -, w'⟩ := bt _ m'
        cases v.symm.trans v'
        exact w s (w' ▸ lt)
      refine ⟨fun j z m => h.stock j z ((st j z).1 m).1, fun j x' m => m.elim (fun e => by cases e; exact new) fun m => { h.handed j x' m with
        gone := fun z u => ⟨fun c => ((h.handed j x' m).gone z u).1 ((st _ _).1 c).1, ((h.handed j x' m).gone z u).2⟩
        begun := (h.handed j x' m).begun.trans subset_union_left }, fun j x₁ x₂ m₁ m₂ z u₁ u₂ => ?_, e₅,
        fun x' a' m => (h.committed x' a' m).imp id fun ⟨j, e⟩ => ⟨j, .inr e⟩⟩
      rcases m₁ with m₁ | m₁ <;> rcases m₂ with m₂ | m₂
      · cases m₁; cases m₂; rfl
      · cases m₁; exact (((h.handed _ _ m₂).gone z u₂).1 (e₄ u₁)).elim
      · cases m₂; exact (((h.handed _ _ m₁).gone z u₁).1 (e₄ u₂)).elim
      · exact h.once j _ _ m₁ m₂ z u₁ u₂
    | @erase a =>
      have st {j z} (m : z ∈ update B.stock a ∅ j) : z ∈ B.stock j := by by_cases u : j = a <;> simp_all
      exact ⟨fun j z m => h.stock j z (st m), fun j x m => { h.handed j x m with
        gone := fun z u => ⟨fun c => ((h.handed j x m).gone z u).1 (st c), ((h.handed j x m).gone z u).2⟩ }, h.once, h.cap, h.committed⟩
    | _ => refine h.same ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => id) <;> dsimp only [filed, holding, handing, drawn, forgot, taken, marked, listed, completed, voided, barring, stepped, freed, restarted, numbered, asked, close, leave, put, send, note, setMarks]
  | _ => refine h.same ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => id) <;> dsimp only [filed, holding, handing, drawn, forgot, taken, marked, listed, completed, voided, barring, stepped, freed, restarted, numbered, asked, close, leave, put, send, note, setMarks]
theorem Stocked.first : Stocked C Q ({} : Book p) := by constructor <;> simp

/-- A set L that is admitted has an honest member. -/
theorem exists_honest (ok : p.Ok) (hC : #C ≤ p.f) {x : p.Req} (h : Sized x) : ∃ a, a ∈ x.helpers \ C :=
  sdiff_nonempty.2 fun s => by have := card_le_card s; have := ok.helpers _ _ h.2; omega
/-- **An item is handed by all on one name only.** -/
theorem Stocked.same_request (h : B.Stocked C Q) (ok : p.Ok) (hC : #C ≤ p.f) {x x' : p.Req} (s : Sized x) (full : B.Full C x) {a} (m : (a, x') ∈ B.handed)
    {y} (e : x.Has y) (e' : x'.Has y) : x' = x := by
  obtain ⟨b, hb⟩ := exists_honest ok hC s
  obtain ⟨z, u, u'⟩ := common_bundle e e'
  obtain ⟨y₁, v, w, -⟩ := (h.handed _ _ (full.1 b hb)).batch z u
  obtain ⟨y₂, v', w', -⟩ := (h.handed _ _ m).batch z u'
  cases v.symm.trans v'
  exact h.once a _ _ m (full.1 a (by rw [← w, w']; exact (h.handed _ _ m).member)) z u' u
theorem Stocked.fits (h : B.Stocked C Q) (ok : p.Ok) (hC : #C ≤ p.f) {x : p.Req} (s : Sized x) (full : B.Full C x) : ∃ a, B.Handed C a x :=
  let ⟨b, hb⟩ := exists_honest ok hC s; ⟨b, h.handed _ _ (full.1 b hb)⟩
/-- An attempt has at most N names. -/
theorem Stocked.names (h : B.Stocked C Q) {a : Name} {L : List p.Req} (nd : L.Nodup) (m : ∀ x ∈ L, a ∈ x.allAttempts ∧ ∃ j, (j, x) ∈ B.handed) :
    L.length ≤ p.N := by
  choose f hf using fun x : {x // x ∈ L} => (m x.1 x.2).2
  have inj : Injective f := fun x x' e => by
    obtain ⟨z, u, u'⟩ := common_bundle (y := .attempt a) (m x.1 x.2).1 (m x'.1 x'.2).1
    exact Subtype.ext (h.once _ _ _ (hf x) (e ▸ hf x') z u u')
  have := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_fin, Fintype.card_of_subtype L.toFinset (by simp), List.toFinset_card_of_nodup nd] at this
end Book

end LargeFew
