import Ogive.Proof.Pairs.GoodFrameLists
import Ogive.Proof.Pairs.BaseVals
/-! # Open: the sum that opens, and calls that change no rule -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (Shadow)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting}

/-- The padded parts of B and the pads of A leave the value of B. -/
theorem sum_parts (A : Mat) (y : Option Pair) (x : Γ.ρ.Wrap) {str pad : Fin 4 → Γ.ρ.Half}
    (hB : ∀ e, str (inB Γ e) = partFrom (slots := slots) A y (inB Γ e) + pad (inB Γ e)) (hA : ∀ e, str (inA Γ e) = pad (inA Γ e)) :
    (model slots Γ).sum A () () (x - (Form.pairs slots).add str) (update 0 0 (Γ.ρ.value (image A (y.getD 0)))) =
      Γ.ρ.opened (x - (Form.pairs slots).add pad) := by
  have b0 := hB 0; have b1 := hB 1; have a0 := hA 0; have a1 := hA 1
  refine congrArg Γ.ρ.opened ?_
  show x - (str 0 + str 2, str 1 + str 3) + (Γ.ρ.bracket (half 768 false (update (0 : Fin 3 → Γ.ρ.Value) 0 _ 0)),
    Γ.ρ.bracket (half 768 true (update (0 : Fin 3 → Γ.ρ.Value) 0 _ 0))) = x - (pad 0 + pad 2, pad 1 + pad 3)
  rw [update_self]
  unfold partFrom at b0 b1
  generalize Γ.ρ.value (image A (y.getD 0)) = w at b0 b1 ⊢
  have two : hidden Γ = 0 ∨ hidden Γ = 1 := by generalize hidden Γ = c; revert c; decide
  rcases two with e | e <;> simp only [inB, inA, e] at b0 b1 a0 a1
  · have c0 : str 0 = Γ.ρ.bracket (half 768 false w) + pad 0 := b0
    have c1 : str 1 = Γ.ρ.bracket (half 768 true w) + pad 1 := b1
    have d0 : str 2 = pad 2 := a0
    have d1 : str 3 = pad 3 := a1
    rw [c0, c1, d0, d1]; ext1 <;> simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub] <;> abel
  · have c0 : str 2 = Γ.ρ.bracket (half 768 false w) + pad 2 := b0
    have c1 : str 3 = Γ.ρ.bracket (half 768 true w) + pad 3 := b1
    have d0 : str 0 = pad 0 := a0
    have d1 : str 1 = pad 1 := a1
    rw [c0, c1, d0, d1]; ext1 <;> simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub] <;> abel
theorem place_either (l : Fin 4) : (∃ e, l = inB Γ e) ∨ ∃ e, l = inA Γ e := by
  by_cases h : groupOf l = hidden Γ
  exacts [.inl ((eq_inB.1 h).elim (⟨0, ·⟩) (⟨1, ·⟩)), .inr ((eq_inA.1 h).elim (⟨0, ·⟩) (⟨1, ·⟩))]
theorem inB_cases {p : Fin 4} (h : groupOf p = hidden Γ) (e : Fin 2) : inB Γ e = p ∨ inB Γ e = partner p := by
  unfold inB; rw [← h]; clear h; revert p e; decide
theorem card_block (pid : Hash) (b K : ℕ) : (block pid b K).card = K := by
  rw [block, Finset.card_image_of_injective _ fun x y e => by simpa using e, Finset.card_range]
theorem mem_block {pid : Hash} {b K : ℕ} {x} : x ∈ block pid b K ↔ ∃ j < K, x = (pid, b + j) := by
  simp only [block, Finset.mem_image, Finset.mem_range, eq_comm]

variable {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ} {σ : State slots Γ} {t : Shadow (.pairs slots) Γ}
  {x : Op slots Γ}
/-- Calls that need no witness. -/
def Silent : Op slots Γ → Prop | .check _ | .look _ | .note _ | .get _ | .mark (.void ..) => True | _ => False
theorem Silent.witness (h : Silent x) : Witness a s rest g v ℓ σ t x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | e <;> first | trivial | exact h.elim | (cases e <;> trivial)
theorem lawful_of_check {p : Prop} (h : p) : Lawful ℓ g (.check p) := ⟨h, trivial⟩
theorem shut_of_cons {h : Hd slots Γ} (m : Shut (x :: ℓ) h) (n : x ≠ .make h) : Shut ℓ h :=
  m.anti (List.subset_cons_self _ _) ((List.mem_cons.1 m.1).resolve_left n.symm)
/-- Writing commitments keeps all else shut. -/
theorem Guarded.unlock (h : Guarded ℓ) {L : List (Hd slots Γ)} (n : ∀ pid S d κ k, .shf pid S d κ k ∉ L) : Guarded (.unlock L :: ℓ) := by
  refine ⟨fun pid S p b K m l ct o pid' b' K' o' => h.1 pid S p b K (shut_of_cons m nofun) l ct ?_ pid' b' K' ?_, fun pid S d κ k m => ?_⟩
  · simpa using o
  · simpa using o'
  obtain ⟨h₁, h₂, l, h₃, h₄⟩ := h.2 pid S d κ k (shut_of_cons m nofun)
  refine ⟨fun L' u => ?_, by simpa using h₂, l, h₃, by simpa using h₄⟩
  rcases List.mem_cons.1 u with u | u
  · cases u; exact fun _ _ _ _ => n _ _ _ _ _
  · exact h₁ L' u
/-- An Open keeps all shut that was shut, if it breaks no seal. -/
theorem Guarded.opens (h : Guarded ℓ) {i l pid b K ct} (own : ∀ S p, S p = i → Shut ℓ (.com pid S p b K) → ∀ pid' b' K', .mark (.opens l i pid' b' K' ct) ∉ ℓ)
    (ne : l ≠ i) (other : ∀ pid' S p b' K', S p = l → Shut ℓ (.com pid' S p b' K') → .mark (.opens l i pid' b' K' ct) ∉ ℓ) :
    Guarded (.mark (.opens i l pid b K ct) :: ℓ) := by
  refine ⟨fun pid₁ S p b₁ K₁ m₀ l₁ ct₁ o₀ pid' b' K' o₁ => ?_, fun pid S d κ k m => ?_⟩
  · have m := shut_of_cons m₀ nofun
    rcases List.mem_cons.1 o₀ with o | o <;> rcases List.mem_cons.1 o₁ with o' | o' <;> clear m₀ o₀ o₁
    · injection o with o; injection o with e₁ e₂; injection o' with o'; injection o' with e₃ e₄; exact ne (e₂.symm.trans e₃)
    · injection o with o; injection o with e₁ e₂ e₃ e₄ e₅ e₆; subst e₂ e₃ e₄ e₅ e₆; exact own S p e₁ m _ _ _ (e₁ ▸ o')
    · injection o' with o'; injection o' with e₁ e₂ e₃ e₄ e₅ e₆; subst e₁ e₆; exact other _ S p _ _ e₂ m (e₂ ▸ o)
    · exact h.1 _ S p _ _ m _ _ o _ _ _ o'
  obtain ⟨h₁, h₂, l, h₃, h₄⟩ := h.2 pid S d κ k (shut_of_cons m nofun)
  exact ⟨fun L' u => h₁ L' (by simpa using u), by simpa using h₂, l, h₃, by simpa using h₄⟩
end Ogive.Pairs.Sym
