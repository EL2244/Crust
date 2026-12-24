import MoulinMajority.Witness.PackedCoordinator.ShowTie
open Moulin
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset MoulinMajority Moulin.Proof Shared.Games MoulinMajority.Packed.Prog
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G}

def movedV (V : Dealt) (E : ℕ → Fp) : Dealt := fun b n => match b with
  | false => V false n
  | true => V true n - E n

variable {V : Dealt} {E : ℕ → Fp}

theorem plain_movedV {n : ℕ} {x : Affine} (hx : Plain t n x) (s : ℕ) : x (atSlot t (movedV V E) s) = x (atSlot t V s) :=
  hx (atSlot t V s) (atSlot t (movedV V E) s) fun _ _ _ => rfl

theorem onPoints_congr {a a' : Affine → Fp} {c : List (Affine × Affine) × Affine} (hp : ∀ p ∈ c.1, a p.1 = a' p.1 ∧ a p.2 = a' p.2)
    (hl : a c.2 = a' c.2) : onPoints a c = onPoints a' c := by
  unfold onPoints
  rw [hl, List.map_congr_left fun p hp' => by rw [(hp p hp').1, (hp p hp').2]]

theorem truth_movedV {x : Relation Affine} {n : ℕ} (hp : ∀ p ∈ x.pairs, Plain t n p.1 ∧ Plain t n p.2) {l : Affine}
    (hl : Plain t n l) (hv : ∀ s, x.v (atSlot t (movedV V E) s) - l (atSlot t (movedV V E) s) =
      x.v (atSlot t V s) - l (atSlot t V s)) (s : ℕ) :
    x.truth (atSlot t (movedV V E) s) = x.truth (atSlot t V s) := by
  unfold Relation.truth
  refine onPoints_congr (fun p hp' => ⟨plain_movedV (hp p hp').1 s, plain_movedV (hp p hp').2 s⟩) ?_
  show read _ x.v = read _ x.v
  unfold read
  have := hv s
  rw [plain_movedV hl s] at this
  linear_combination this

theorem roots_movedV : Rooted t (movedV V E) ↔ Rooted t V := Iff.rfl

theorem out_movedV (n j s : ℕ) : out t n j (atSlot t (movedV V E) s) = out t n j (atSlot t V s) := rfl
theorem truth11_movedV (S : Shaped t γ) (j s : ℕ) : truthAt t (movedV V E) 11 j s = truthAt t V 11 j s := by
  unfold truthAt
  cases h : (claimsAt t 11)[j]? with
  | none => rfl
  | some x =>
    simp only [Option.elim]
    have hx : x ∈ claimsAt t 11 := List.mem_of_getElem? h
    have hm : (⟨x.pairs, x.v, 0⟩ : SlotRelation) ∈ showsAt t (γ 3) 11 := by
      simp only [showsAt, show (11 : ℕ) ≠ 3 by decide, if_false, lt_irrefl]
      exact List.mem_map.2 ⟨x, hx, rfl⟩
    obtain ⟨hl, hp⟩ := S.shows 11 (by simp) _ hm
    exact truth_movedV hp hl (fun _ => by rw [sub_self, sub_self]) s

theorem truthLow_movedV (S : Shaped t γ) {n : ℕ} (hn : 4 ≤ n) (hn' : n < 11) (j s : ℕ) :
    truthAt t (movedV V E) n j s = truthAt t V n j s := by
  unfold truthAt
  cases h : (claimsAt t n)[j]? with
  | none => rfl
  | some x =>
    simp only [Option.elim]
    have hm : (⟨x.pairs, x.v - plainValue t (start t n + j), 0⟩ : SlotRelation) ∈ showsAt t (γ 3) n := by
      simp only [showsAt, show n ≠ 3 by omega, if_false, if_pos hn', less]
      refine List.mem_append_right _ (List.mem_map.2 ⟨(x, j), ?_, rfl⟩)
      rw [List.mem_zipIdx_iff_getElem?]; exact h
    obtain ⟨hl, hp⟩ := S.shows n (by simp; omega) _ hm
    refine truth_movedV hp hl (fun s => ?_) s
    show x.v _ - (x.v _ - plainValue t (start t n + j) _) = x.v _ - (x.v _ - plainValue t (start t n + j) _)
    rw [sub_sub_cancel, sub_sub_cancel]
    rfl

theorem maskedLow_movedV (S : Shaped t γ) (M : MaskedLow t V) : MaskedLow t (movedV V E) := fun n hn j hj s hs => by
  rw [truthLow_movedV S (mem_Icc.1 hn).1 (by have := (mem_Icc.1 hn).2; omega), out_movedV]
  exact M n hn j hj s hs
end MoulinMajority.Packed.CoordinatorWitness.Show
