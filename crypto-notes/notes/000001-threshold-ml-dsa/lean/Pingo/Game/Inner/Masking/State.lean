import Pingo.Game.Inner.Masking.Draw
import Pingo.Game.Inner.Ledger.Host
import Pingo.Game.Inner.Ledger.Unique
import Pingo.Game.Inner.Ledger.Merge

/-! # Pingo: the states of stages 11 and 12, side by side

The two states agree up to the rows of the masks and the stored claims. The rows that were read are fixed on each side, and the others
are uniform. -/
noncomputable section
namespace Pingo.Game.Masking
open Classical Finset Function Real
open Common Common.Threshold Relation
open Coin (Row rows Score)
open scoped ENNReal
variable {Γ : Family}

/-- A call in the ledger has read the row. -/
def Was (l : Ledger Γ) : Masked Γ → Prop
  | .kappa pid n i _ => ∃ j, l.Has (.kappa pid n j) ∧ ∃ L ∈ l.layout pid, L.S j = i
  | .leaf pid b i _ => ∃ ct k j L, l.Has (.prove ct k j) ∧ l.place ct = some (pid, b, L) ∧ L.S j = i
  | .later ct k i _ => ∃ j, l.Has (.prove ct k j) ∧ ∃ y ∈ l.place ct, y.2.2.S j = i
theorem Was.cons {C : Finset (Party Γ)} {T pick} {l : Ledger Γ} {x : Inner Γ} {a : x.Ans} (u : l.Allows C T pick x) :
    ∀ {y}, Was l y → Was (⟨x, a⟩ :: l) y
  | .kappa .., ⟨j, h, L, e, e'⟩ => ⟨j, h.cons, L, u.layout e, e'⟩
  | .leaf .., ⟨ct, k, j, L, h, e, e'⟩ => ⟨ct, k, j, L, h.cons, u.place e, e'⟩
  | .later .., ⟨j, h, y, e, e'⟩ => ⟨j, h.cons, y, u.place e, e'⟩

section
variable (C : Finset (Party Γ)) (L : Layout Γ) (T : Tapes Γ)
/-- The pieces of a mask, where hidden sets read the row `ρ`. -/
def rowPieces (x : Masked Γ) (ρ : Spot Γ → Fin 256 → Bool) (U : Sets Γ.row.T Γ.row.f) : ℤ :=
  if Hidden (Seeds.within L.S.toEmbedding C) U then pieceOf x (ρ (.inl U)) else piecesAt T L x U
theorem pieces_lay (s : St Γ) (Z v P) (x : Masked Γ) : piecesAt ((s.lay Z v P).at C L) L x = rowPieces C L s.tapes x (Z x) :=
  funext fun U => piecesAt_merge x U
variable {C L} (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) {j : Place Γ} (hj : L.S j ∉ C) (x : Masked Γ) (ρ : Spot Γ → Fin 256 → Bool)
include r few hj
theorem value_row : value (without j (rowPieces C L T x ρ)) =
    others C L j (rowPieces C L T x ρ) + pieceOf x (ρ (.inl (keptSet r C L j))) := by
  rw [value_without_eq r few hj, rowPieces, if_pos (hidden_keptSet r few hj)]
theorem others_row (b) : others C L j (rowPieces C L T x (update ρ (.inl (keptSet r C L j)) b)) = others C L j (rowPieces C L T x ρ) :=
  others_congr fun U _ u => by
    rw [rowPieces, rowPieces, update_of_ne fun e => u ((kept_iff r few hj).2 (Sum.inl.inj e))]
end

/-- The common part of the two states, the rows `U` that were read with their values on each side, and the stored claims. -/
structure Sides (C : Finset (Party Γ)) (part : Parts Γ) where
  (l : Ledger Γ) (f : Prop) (s : St Γ) (t : Fips) (U : Set (Masked Γ)) (Z₁ Z₂ : Rows Γ) (v₁ v₂ : Vals Γ) (P : Prop)
  legal : l.Legal C
  late : ∀ pid b k j, l.Has (.leaf pid b k j) → s.late pid b k j ≠ none
  was : ∀ y ∈ U, Was l y
  kappa : ∀ pid (n j : Place Γ) a, ⟨.kappa pid n j, a⟩ ∈ l → ∃ L ∈ l.layout pid, ∀ t, .kappa pid n (L.S j) t ∈ U ∧
    a t = (part (L.S j) (L.team n)).kappa t + value (without j (rowPieces C L s.tapes (.kappa pid n (L.S j) t) (Z₁ (.kappa pid n (L.S j) t))))
variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ}
def Sides.one (i : Sides C part) : PMF (Whole Γ) :=
  (unif (Rows Γ)).map fun Z => ((i.l, i.f, i.s.lay (mix i.U i.Z₁ Z) i.v₁ i.P), i.t)
def Sides.two (i : Sides C part) : PMF (Whole Γ) :=
  (unif (Rows Γ)).map fun Z => ((i.l, i.f, i.s.lay (mix i.U i.Z₂ Z) i.v₂ i.P), i.t)

/-- What a call keeps: the tapes and the attempts that were started. -/
def Retains (s : St Γ) (x : Inner Γ) (s' : St Γ) : Prop := s'.tapes = s.tapes ∧
  ∀ pid b k j, s.late pid b k j ≠ none ∨ x = .leaf pid b k j → s'.late pid b k j ≠ none
theorem keep_late {s : St Γ} {pid b k j a p b' k' j'} (h : s.late p b' k' j' ≠ none ∨ (p, b', k', j') = (pid, b, k, j)) :
    (s.keep pid b k j a).late p b' k' j' ≠ none := by
  simp only [St.keep]; split_ifs with e
  · simp
  · exact h.resolve_right e
theorem stage_retains (l : Ledger Γ) (x : Inner Γ) (hx : ¬ Hides x) (s : St Γ) :
    Ends (fun r => Retains s x r.2) (stage C key part 11 l x s) := by
  have same {x : Inner Γ} {s' : St Γ} (h : ∀ {p b k j}, x ≠ .leaf p b k j) (e : s'.tapes = s.tapes) (e' : s'.late = s.late) :
      Retains s x s' := ⟨e, fun _ _ _ _ u => e' ▸ u.resolve_right h⟩
  have kept {x : Inner Γ} (h : ∀ {p b k j}, x ≠ .leaf p b k j) (pid b k j a) : Retains s x (s.keep pid b k j a) :=
    ⟨rfl, fun _ _ _ _ u => keep_late (.inl (u.resolve_right h))⟩
  cases x
  case kappa => exact absurd trivial hx
  case prove => exact absurd trivial hx
  all_goals simp only [stage, Nat.reduceLT, Nat.lt_irrefl, if_true, if_false]
  case leaf => exact .map_all _ fun _ => ⟨rfl, fun _ _ _ _ u => keep_late (u.imp_right fun e => by cases e; rfl)⟩
  case cells pid b k j w =>
    refine Ends.bind (P := Retains s (.cells pid b k j w)) (.elim (fun _ => same nofun rfl rfl) fun L _ => .sample fun s' m => ?_)
      fun _ u => .map_all _ fun _ => u
    simp only [St.commit, Nat.reduceLT, if_false] at m
    cases e : s.late pid b k j <;> simp only [e, Option.elim, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at m
    · cases (PMF.mem_support_pure_iff _ _).1 m; exact same nofun rfl rfl
    · obtain ⟨_, -, rfl⟩ := m; exact kept (by simp) ..
  case opens ct j last =>
    refine .elim (fun _ => same nofun rfl rfl) fun (pid, b, L) _ => ?_
    simp only [Nat.reduceLT, if_true, pure_bind]
    exact .seq _ fun _ => by cases last <;> exact same nofun rfl rfl
  case score =>
    refine .elim (fun _ => same nofun rfl rfl) fun (L, a) _ => ?_
    simp only [Nat.reduceLT, if_true]
    exact .seq _ fun _ => kept (by simp) ..
  case part =>
    refine .elim (fun _ => same nofun rfl rfl) fun (x, _, b, L) _ => .ite (fun _ => ?_) fun _ => .map_all _ fun _ => same nofun rfl rfl
    simp only [Nat.reduceLT, if_false]
    split_ifs <;> exact .seq _ fun _ => .seq _ fun _ => same (by simp) rfl rfl
  case respond => exact .elim (fun _ => same nofun rfl rfl) fun (x, _, b, L) _ => .map_all _ fun _ => same nofun rfl rfl
  all_goals first
    | exact same nofun rfl rfl
    | exact .map_all _ fun _ => same nofun rfl rfl
end Pingo.Game.Masking
