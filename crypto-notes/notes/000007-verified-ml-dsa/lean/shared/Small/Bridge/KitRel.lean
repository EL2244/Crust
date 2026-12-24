import Small.Bridge.KitWord
/-! Writes to registers. -/
namespace Small.Bridge
open Isa Isa.Core

/-- omega, with locations as numbers. -/
macro "loc_omega" : tactic => `(tactic| ((try delta Loc.v at *); (try delta Loc at *); omega))
/-- ρ' differs from ρ in S only. -/
def Changes (S : List Loc) (ρ ρ' : Loc → W) : Prop := ∀ l, l ∉ S → ρ' l = ρ l
theorem setAll_changes : ∀ (L : List (Loc × W)) (ρ : Loc → W), Changes (L.map (·.1)) ρ (setAll ρ L)
  | [], _ => fun _ _ => rfl
  | (a, v) :: r, ρ => fun l h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [setAll, setAll_changes r _ l h.2, if_neg h.1]
theorem Changes.mono {S S' ρ ρ'} (h : Changes S ρ ρ') (k : ∀ l ∈ S, l ∈ S') : Changes S' ρ ρ' := fun l n => h l fun m => n (k l m)
/-- The first entry stands if no later one names its location. -/
theorem setAll_head {a : Loc} {v : W} {r : List (Loc × W)} (h : a ∉ r.map (·.1)) (ρ) : setAll ρ ((a, v) :: r) a = v := by
  rw [setAll, setAll_changes r _ a h, if_pos rfl]
theorem keeps_of {T : Machine.Target} {σ τ : Core.State} {S} (h : Changes S σ.reg τ.reg) (k : ∀ l ∈ S, l ∈ T.seen) : T.keeps σ τ = true :=
  decide_eq_true fun l _ => if m : l ∈ S then .inl (k l m) else .inr (.inl (h l m))
theorem reg_set {s : State} (h : s.r.size = 64) {d : Nat} (k : d < 64) (v r : Nat) : (s.set d v).reg r = if r = d then v else s.reg r := by
  simp only [State.set, State.reg, rd, wr, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, h, k, if_true]
  by_cases e : d = r
  · simp [e]
  · simp [e, Ne.symm e]
theorem size_set (s : State) (d v : Nat) : (s.set d v).r.size = s.r.size := by simp [State.set, wr]

end Small.Bridge
namespace Small.X64
open Bridge Isa Isa.Core
theorem reg_low {r : Nat} (h : r < 16) (ρ) : view.reg ρ r = (ρ r).toNat := if_pos h
theorem reg_wide {r : Nat} (h : r < 16) (ρ) : view.reg ρ (32 + r) = wide ρ r := by
  simp only [view]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem seen_low {r : Nat} (h : r < 16) : r ∈ Machine.x64.seen := by revert r; decide
theorem seen_flag {l : Loc} (h : l ∈ Machine.flags) : l ∈ Machine.x64.seen := by revert l; decide
theorem seen_lane {r : Nat} (h : r < 16) : Loc.v r 0 ∈ Machine.x64.seen ∧ Loc.v r 1 ∈ Machine.x64.seen := by revert r; decide
theorem v_eq (n k : Nat) : @Eq Nat (Loc.v n k) (32 + 8 * n + k) := rfl
theorem flag_iff {l : Nat} : l ∈ Machine.flags ↔ 16 ≤ l ∧ l < 20 := by
  simp only [Machine.flags, Loc.cf, Loc.zf, Loc.sf, Loc.of, List.mem_cons, List.not_mem_nil, or_false]; loc_omega
/-- Registers of the small machine that read no location of S keep their value. -/
theorem reg_same {S ρ ρ'} (c : Changes S ρ ρ') {r : Nat} (h : r < 16 → r ∉ S) (k : 32 ≤ r → Loc.v (r - 32) 0 ∉ S ∧ Loc.v (r - 32) 1 ∉ S) :
    view.reg ρ' r = view.reg ρ r := by
  simp only [view]
  split
  · rw [c r (h ‹_›)]
  · split
    · next a => unfold wide; rw [c _ (k a.1).1, c _ (k a.1).2]
    · rfl
variable {s t : State} {σ τ : Core.State} (h : Rel view s σ)
include h
theorem _root_.Small.Bridge.Rel.low {r : Nat} (k : r < 16) : s.reg r = (σ.reg r).toNat := (h.reg r (by omega)).trans (reg_low k _)
theorem _root_.Small.Bridge.Rel.wide {r : Nat} (k : r < 16) : s.reg (32 + r) = wide σ.reg r := (h.reg _ (by omega)).trans (reg_wide k _)
/-- General registers in D and flags change. -/
theorem regs_low (D : List Nat) (hD : ∀ d ∈ D, d < 16) (c : Changes (D ++ Machine.flags) σ.reg τ.reg)
    (e : ∀ r < 64, t.reg r = if r ∈ D then (τ.reg r).toNat else s.reg r) : (∀ r < 64, t.reg r = view.reg τ.reg r) ∧ view.T.keeps σ τ = true := by
  refine ⟨fun r k => ?_, keeps_of c fun l m => (List.mem_append.1 m).elim (fun m => seen_low (hD l m)) seen_flag⟩
  rw [e r k]
  split
  · next m => exact (reg_low (hD r m) _).symm
  · next m =>
    rw [h.reg r k]
    refine (reg_same c (fun a => ?_) fun a => ⟨?_, ?_⟩).symm <;> rw [List.mem_append, flag_iff] <;> rintro (b | b)
    · exact m b
    · omega
    all_goals first | (have := hD _ b; rw [v_eq] at this; omega) | (rw [v_eq] at b; omega)
/-- The vector register d changes. -/
theorem regs_wide {d : Nat} (hd : d < 16) (c : Changes [.v d 0, .v d 1] σ.reg τ.reg)
    (e : ∀ r < 64, t.reg r = if r = 32 + d then wide τ.reg d else s.reg r) : (∀ r < 64, t.reg r = view.reg τ.reg r) ∧ view.T.keeps σ τ = true := by
  refine ⟨fun r k => ?_, keeps_of c (by simp only [List.forall_mem_cons]; exact ⟨(seen_lane hd).1, (seen_lane hd).2, nofun⟩)⟩
  rw [e r k]
  split
  · next m => rw [m]; exact (reg_wide hd _).symm
  · next m =>
    rw [h.reg r k]
    refine (reg_same c (fun a => ?_) fun a => ⟨?_, ?_⟩).symm <;> simp only [Loc.v, List.mem_cons, List.not_mem_nil, or_false] <;> loc_omega
/-- The flags stand if no location of S is one. -/
theorem flag_kept {S : List Nat} (c : Changes S σ.reg τ.reg) (k : ∀ l ∈ S, l < 16 ∨ 20 ≤ l) :
    ∀ a b, s.flag = some (a, b) → a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ ∀ l ∈ Machine.flags, τ.reg l = compared view.borrow a b l := fun a b e =>
  have ⟨x, y, z⟩ := h.flag a b e
  ⟨x, y, fun l m => (c l fun n => by have p := k l n; have q := flag_iff.1 m; omega).trans (z l m)⟩
end Small.X64
