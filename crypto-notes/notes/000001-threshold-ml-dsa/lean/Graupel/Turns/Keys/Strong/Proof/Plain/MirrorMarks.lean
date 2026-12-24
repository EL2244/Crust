import Graupel.Proof.IdealKeygen.Strong.Mirrors
import Graupel.Turns.Keys.Proof.Stages
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
open Common Common.Hop Graupel.Proof
/-! # After key generation, the strong forms of Graupel: the ideal game lies below the one with no hashes in its record -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain.Mirrored
open Classical Finset Function Common.Threshold Graupel.Mirror Graupel.Mirror.Ground
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Release.Marks (Mark)
open Graupel.Release.Marks.Up (pickedVal)
open Graupel.Tamper (Change Short mm pure_of_avg)
open Graupel.Tamper.Release (Opens entries)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
attribute [local irreducible] Short

/-- The ideal game with the keys and the record, before the stages are added. -/
def recording : Game (Given E) (Moves F T N) (Forgery types) := let Γ := Graupel.ideal F T N .opened C true
  (graupel F T N C).keeping C Γ.ν (fun z => call (Sum.inr (Sum.inl z))) [] Γ.host (noting F T N Opens)
    fun f l g => (Release.Marks.ideal F T N C true).last f (g, l)
variable {F T N C} (G : Ground F T N C)
abbrev left := (recording F T N C).fix G.cells
/-- The same game with a record of entries alone. -/
abbrev unmarked := Tamper.Strong.Mirrored.left G
variable {G} {κ κ' : Keys} {c : Config (scheme F T N)} {l : Seen E} {k : List Mark}
theorem left_ask (x Φ) : avg ((left G).host x ((κ, c, l), k)) Φ =
    avg (G.leftGame.host x (c, l)) fun r => Φ (r.1, (κ, r.2), noting F T N Opens κ c x r.1 ++ k) :=
  (congrArg (avg · Φ) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ (Tamper.left_host G x κ (c, l)))))).trans
    ((Hyb.avg_map ..).trans (Hyb.avg_map ..))
theorem noting_fst (x r) : (noting F T N Opens κ c x r).map (·.1) = entries F T N Opens κ c x r := List.map_map.trans (List.map_id _)
/-- Each new entry has a hash. -/
theorem noting_some (x r) : ∀ m ∈ noting F T N Opens κ c x r, m.2.isSome := fun m u => by
  obtain ⟨e, v, rfl⟩ := List.mem_map.1 u
  clear u
  unfold entries at v
  split at v
  swap; · cases v
  dsimp only at v
  split at v
  swap; · cases v
  next was =>
  obtain ⟨a, -, u⟩ := List.mem_filterMap.1 v
  obtain ⟨y, hy, v⟩ := Option.bind_eq_some_iff.1 u
  obtain ⟨_, -, w⟩ := Option.bind_eq_some_iff.1 v
  split_ifs at w
  cases w
  show (Release.Marks.hashAt _ _ a).isSome
  simp only [Release.Marks.hashAt, was, hy, Option.map_some, Option.isSome_some]
theorem wins_blank (full : ∀ m ∈ k, m.2.isSome) {f} (h : G.WinsList c l k f) :
    G.WinsList c l (Tamper.Strong.blank (k.map (·.1))) f := by
  have e : (Tamper.Strong.blank (k.map (·.1))).map (·.1) = k.map (·.1) := List.map_map.trans (List.map_id _)
  refine ⟨⟨h.1.1, h.1.2.imp (fun ⟨y, a, b⟩ => ⟨y, a, by simpa only [pickedVal, Release.Marks.ReleasedOn, e] using b⟩)
    (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans_lt⟩, h.2⟩
  rintro _ ⟨x, ⟨y, z, r, I, a₁, a₂, a₃, a₄, a₅, a₆, j, run, a₇, u⟩, rfl⟩
  obtain ⟨m, v, same⟩ := List.mem_map.1 ((congrArg (_ ∈ ·) e).mp (List.mem_map_of_mem u))
  obtain ⟨s, w⟩ := Option.isSome_iff_exists.1 (full m v)
  exact ⟨(x.1, s), ⟨y, z, r, I, a₁, a₂, a₃, a₄, e ▸ a₅, e ▸ a₆, j, run, a₇, (Prod.ext same w : m = (_, some s)) ▸ v⟩, rfl⟩
theorem left_fin (f) : (left G).fin f ((κ, c, l), k) = G.leftList.fin f ((c, l), k) := rfl
theorem val_left (same : entries F T N Opens κ = entries F T N Opens κ') (q c) :
    val (left G).host (left G).fin q ((κ, c, []), []) ≤ val (unmarked G).host (unmarked G).fin q ((κ', c, []), []) := by
  refine val_le_rel (fun s t => s.1.1 = κ ∧ t = ((κ', s.1.2), s.2.map (·.1)) ∧ ∀ m ∈ s.2, m.2.isSome) ?_ ?_ q _ _ ⟨rfl, rfl, nofun⟩
  · rintro f ⟨⟨_, c, l⟩, k⟩ _ ⟨rfl, rfl, full⟩
    refine ((left_fin f).trans (list_fin f)).trans_le
      (le_of_le_of_eq ?_ ((Tamper.Strong.Mirrored.left_fin f).trans (list_fin f)).symm)
    by_cases win : G.WinsList c l k f
    · simp [wins_blank full win, win]
    · simp [win]
  · rintro x ⟨⟨_, c, l⟩, k⟩ _ X Y ⟨rfl, rfl, full⟩ le
    refine (left_ask ..).trans_le (le_of_le_of_eq (avg_le_avg fun r _ => le _ _ _ ⟨rfl, ?_, fun m u => ?_⟩)
      (Tamper.Strong.Mirrored.left_ask ..).symm)
    · refine congrArg (Prod.mk _) (Eq.trans ?_ List.map_append.symm)
      exact congrArg (· ++ _) ((congrArg (· c x r.1) same).symm.trans (noting_fst x r.1).symm)
    · exact (List.mem_append.1 u).elim (noting_some x r.1 m) (full m)
variable (G)
theorem left_ora (z s) : (left G).host (.oracle z) s = .pure (G.ora z, s) := by
  obtain ⟨⟨κ, c, l⟩, k⟩ := s
  exact pure_of_avg fun Φ => (left_ask ..).trans ((congrArg (avg · _) (Up.host_on ..)).trans (avg_pure ..))
abbrev leftMove (d : Change) (s : (left G).σ) : Bool × (left G).σ := (graupel F T N C).moved (fun _ u => u) d s
/-- From the choice on, the game without hashes gives no less. -/
theorem late_left (κ g q) :
    let M := (left G).late Move.isOracle (Tamper.refusal F T N) fun d s => .pure (leftMove G d s)
    let M' := (unmarked G).late Move.isOracle (Tamper.refusal F T N) (Tamper.Strong.Mirrored.leftMove G)
    val M.host M.fin q (none, (κ, g, []), []) ≤ val M'.host M'.fin q (none, (κ, g, []), []) := by
  refine Tamper.early_le' Move.isOracle (Tamper.refusal F T N) (M := left G) (M' := unmarked G)
    (fun s u => s = ((κ, g, []), []) ∧ u = ((κ, g, []), [])) (fun x s u hx _ => ?_) (fun d s u q h => ?_) _ ⟨rfl, rfl⟩
  · rcases x with y | _ | _ | _ <;> try cases hx
    exact ⟨G.ora y, left_ora G y _, Tamper.Strong.Mirrored.left_ora G y _⟩
  · obtain ⟨rfl, rfl⟩ := h
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    by_cases ok : Short (d.moved κ)
    · exact (if_pos (decide_eq_true ok)).trans_le ((val_left (κ := d.moved κ) (κ' := κ) rfl ..).trans_eq (if_pos (decide_eq_true ok)).symm)
    · exact (if_neg fun h => ok (of_decide_eq_true h)).trans_le zero_le
theorem left_start (X) : avg (left G).first X = avg (Tamper.left G).first fun y => X (y.1, y.2, []) := by
  have e : (graupel F T N C).opening C = Tamper.opening F T N C := mm ..
  refine (congrArg (avg · X) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_)
  exact congrArg (fun p : Prog Oracle Oracle.Ans _ => avg (fixed G.cells (raise (_ <$> p.via _))) _) e
end Graupel.Turns.Keys.Strong.Plain.Mirrored
