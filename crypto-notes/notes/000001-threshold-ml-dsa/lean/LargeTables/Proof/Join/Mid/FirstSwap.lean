import LargeTables.Proof.Join.Mid.FirstLaw
import LargeTables.Proof.Join.Values

/-! # The first batch: an exchange of the bits of the key and of the seed -/
noncomputable section
namespace LargeTables.Run.Over.First
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinCores.Circuits (Bit)
variable {p : Profile} {F : Frame p}

section Named
variable {ρ : Rg} {β : Type} (inj : Injective (F.lane · ρ)) (v : Entry → β)
include inj
theorem pos_inj : Injective (pos (F := F) ρ) := fun a b h => by
  simp only [pos, Prod.mk.injEq] at h
  exact Prod.ext h.1 (inj h.2)
theorem named_hit (e : Entry) : named (fun e' : Entry => (F.keyAt e').1 = (F.keyAt e).1) (fun e' => pos ρ (F.keyAt e').2) v (pos ρ (F.keyAt e).2) = some (v e) := by
  have h : ∃ e' : Entry, (F.keyAt e').1 = (F.keyAt e).1 ∧ pos ρ (F.keyAt e').2 = pos ρ (F.keyAt e).2 := ⟨e, rfl, rfl⟩
  rw [named, dif_pos h, F.keyAt.injective (Prod.ext h.choose_spec.1 (pos_inj inj h.choose_spec.2))]
theorem named_miss {t : F.Keys} {a : Spot F} (h : ∀ e, F.keyAt e ≠ (t, a)) :
    named (fun e' : Entry => (F.keyAt e').1 = t) (fun e' => pos ρ (F.keyAt e').2) v (pos ρ a) = none :=
  dif_neg fun ⟨e, h₁, h₂⟩ => h e (Prod.ext h₁ (pos_inj inj h₂))
end Named
theorem inj_bit : Injective (F.lane · .bit) := fun _ _ h => h
theorem inj_long : Injective (F.lane · .long) := F.downL.lane.symm.injective

variable (F) in
abbrev Slots' := (ρ : Rg) → F.Wires ρ → F.σ → (F.kind ρ).P
/-- The values with the bits of the key and the seed from r. -/
def exch (v : Slots' F) (r : Raw F) : Slots' F
  | .bit, .keyIn t b => mixed (ρ := .bit) (fun e : Entry => (F.keyAt e).1 = t) (fun e => pos .bit (F.keyAt e).2) (fun e => r.1 e b) (v .bit (.keyIn t b))
  | .bit, .seed t => Pi.single F.base (r.2 t)
  | ρ, x => v ρ x
def read (v : Slots' F) : Raw F := (fun e b => F.bits.out (v .bit (.keyIn (F.keyAt e).1 b) (F.keyAt e).2.1) (F.keyAt e).2.2, fun t => v .bit (.seed t) F.base)
/-- The wire is exchanged. -/
def Moved : (ρ : Rg) → F.Wires ρ → Prop | .bit, .keyIn .. | .bit, .seed _ => True | _, _ => False
theorem exch_other (v : Slots' F) (r : Raw F) {ρ x} (h : ¬ Moved ρ x) : exch v r ρ x = v ρ x := by
  cases ρ <;> first | rfl | (cases x <;> first | rfl | exact (h trivial).elim)
theorem out_hit (v : Slots' F) (r : Raw F) (e b) :
    F.bits.out (exch v r .bit (.keyIn (F.keyAt e).1 b) (F.keyAt e).2.1) (F.keyAt e).2.2 = r.1 e b := by
  have := named_hit (inj_bit (F := F)) (fun e => r.1 e b) e
  simp only [exch, mixed, Ring.out_inn]
  exact congrArg (Option.getD · _) this
theorem out_miss (v : Slots' F) (r : Raw F) {t} {a : Spot F} (h : ∀ e, F.keyAt e ≠ (t, a)) (b) :
    F.bits.out (exch v r .bit (.keyIn t b) a.1) a.2 = F.bits.out (v .bit (.keyIn t b) a.1) a.2 := by
  have := named_miss inj_bit (fun e => r.1 e b) h
  simp only [exch, mixed, Ring.out_inn]
  exact congrArg (Option.getD · _) this
theorem read_exch (v : Slots' F) (r : Raw F) : read (exch v r) = r :=
  Prod.ext (funext fun e => funext fun b => out_hit v r e b) (funext fun t => by simp [read, exch])
theorem exch_exch {v : Slots' F} (hk : ∀ t b, F.Within .bit (v .bit (.keyIn t b)) .laned) (hs : ∀ t, F.Within .bit (v .bit (.seed t)) .whole) (r : Raw F) :
    exch (exch v r) (read v) = v := by
  funext ρ x
  by_cases h : Moved ρ x
  swap; · rw [exch_other _ _ h, exch_other _ _ h]
  cases ρ <;> try exact h.elim
  cases x <;> try exact h.elim
  · rename_i t b
    funext s
    obtain ⟨y, hy⟩ := hk t b s
    have : ∀ l, F.bits.out (exch (exch v r) (read v) .bit (.keyIn t b) s) l = y l := fun l => by
      by_cases he : ∃ e, F.keyAt e = (t, s, l)
      · obtain ⟨e, he⟩ := he
        have := out_hit (exch v r) (read v) e b
        simp only [he] at this
        exact this.trans (by simp only [read, he, hy]; exact congrFun (Ring.out_inn _ y) l)
      · push Not at he
        rw [out_miss (a := (s, l)) _ _ he, out_miss (a := (s, l)) _ _ he, hy, Ring.out_inn]
    rw [hy, ← funext this]
    simp only [exch, mixed, Ring.out_inn]
  · rename_i t
    obtain ⟨y, hy⟩ := hs t
    simp [exch, read, hy]
theorem exch_laned (v : Slots' F) (r : Raw F) (t b) : F.Within .bit (exch v r .bit (.keyIn t b)) .laned := fun _ => ⟨_, rfl⟩
theorem exch_whole (v : Slots' F) (r : Raw F) (t) : F.Within .bit (exch v r .bit (.seed t)) .whole := ⟨_, rfl⟩

/-! ## Values on exchanged starts -/
section
variable {w w' : F.setting.Vals} {r : Raw F} (h : w'.1 = exch w.1 r)
include h
theorem drawn_hit (e : Entry) : (drawnAt w' (F.keyAt e).1 (F.keyAt e).2 : ℤ) - 4 = coef (r.1 e) := by
  simp only [drawnAt, bitAt, coef, h]
  congr 3; funext b
  exact congrArg (fun a : F.bits.A => (a.val : Bit)) (out_hit w.1 r e b)
theorem drawn_miss {t} {a : Spot F} (he : ∀ e, F.keyAt e ≠ (t, a)) : drawnAt w' t a = drawnAt w t a := by
  simp only [drawnAt, bitAt, h]
  congr 1; funext b
  exact congrArg (fun a : F.bits.A => (a.val : Bit)) (out_miss w.1 r he b)
theorem secret_eq : secretOf w' = (decode r).2 := Prod.ext (funext fun i => drawn_hit h (.inl i)) (funext fun i => drawn_hit h (.inr i))
theorem drawn_coef (e : Entry) : (drawnAt w' (F.keyAt e).1 (F.keyAt e).2 : ℤ) = coefficient (decode r).2 e + 4 := by
  have := drawn_hit h e
  cases e <;> simp only [coefficient, decode, Sum.elim_inl, Sum.elim_inr] <;> omega
end

end LargeTables.Run.Over.First
