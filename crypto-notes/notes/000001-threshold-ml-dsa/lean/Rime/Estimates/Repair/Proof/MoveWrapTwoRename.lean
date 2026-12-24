import Rime.Estimates.Repair.Proof.MoveWrapTwoLevel
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (serve_via serve_fst)
variable {G : Setting} {T : Signer G}

abbrev RQ (G : Setting) := ℕ × Option (WX G) × WX G
abbrev RZ (G : Setting) := ℕ × (Option (WX G) ⊕ WX G)
abbrev RY (G : Setting) : RZ G → Type := fun _ => Dig
def rlaw : (z : RZ G) → PMF (RY G z) := fun _ => unif Dig
def renHost (b : Bool) (c : RQ G) (l : List (RQ G)) : Prog (RZ G) (RY G) (Dig × List (RQ G)) :=
  .ask (c.1, if b then .inl c.2.1 else .inr c.2.2) fun y => .ret (y, c :: l)
theorem rename_box (b : Bool) : Rename.game (T := ℕ) (L := Option (WX G)) (X := WX G) (Y := fun _ => Dig) (fun _ => unif Dig) b =
    Hop.box rlaw [] (renHost b) Rename.Matched := rfl
def nameOf (l : List (Sent G)) (m : ℕ) (x : WX G) : Option (WX G) := if Own l m x ∨ x = canon G then none else some x
def rRoute (l : List (Sent G)) : Relabel (V3 T) (Two (fun _ : RQ G => Dig) (V3 T))
  | .inl (.wrap m gid j q ct) => ⟨.inl (m, nameOf l m (gid, j, q, ct), (gid, j, q, ct)), id⟩
  | z => ⟨.inr z, id⟩
def rFalse : Relabel (V3 T) (Two (V3 T) (RY G))
  | .inl (.wrap m gid j q ct) => ⟨.inr (m, .inr (gid, j, q, ct)), id⟩
  | z => ⟨.inl z, id⟩
def rTrue (l : List (Sent G)) : Relabel (V3 T) (Two (V3 T) (RY G))
  | .inl (.wrap m gid j q ct) => ⟨.inr (m, .inl (nameOf l m (gid, j, q, ct))), id⟩
  | z => ⟨.inl z, id⟩
def rCanon : Relabel (V3 T) (Two (V3 T) (RY G))
  | .inl (.wrap m gid j q ct) => ⟨.inr (m, .inl (if (gid, j, q, ct) = canon G then none else some (gid, j, q, ct))), id⟩
  | z => ⟨.inl z, id⟩
def rBack : Z3 T ⊕ RZ G → Z3 T
  | .inl z => z
  | .inr (m, .inr x) => .inl (.wrap m x.1 x.2.1 x.2.2.1 x.2.2.2)
  | .inr (m, .inl none) => .inl (.wrap m (canon G).1 (canon G).2.1 (canon G).2.2.1 (canon G).2.2.2)
  | .inr (m, .inl (some x)) => .inl (.wrap m x.1 x.2.1 x.2.2.1 x.2.2.2)
theorem false_back (z : Z3 T) : rBack (rFalse z).1 = z := by
  rcases z with c | (o | c)
  · cases c <;> rfl
  · rfl
  · rfl
theorem canon_back (z : Z3 T) : rBack (rCanon z).1 = z := by
  rcases z with c | (o | c)
  · cases c with
    | wrap m gid j q ct =>
      simp only [rCanon]; split_ifs with h
      · simp only [rBack]; rw [← h]
      · rfl
    | _ => rfl
  · rfl
  · rfl
theorem false_law (z : Z3 T) : (laws law3 rlaw (rFalse z).1).map (rFalse z).2 = law3 z := by
  rcases z with c | (o | c)
  · cases c <;> exact PMF.map_id _
  · exact PMF.map_id _
  · exact PMF.map_id _
theorem canon_law (z : Z3 T) : (laws law3 rlaw (rCanon z).1).map (rCanon z).2 = law3 z := by
  rcases z with c | (o | c)
  · cases c <;> exact PMF.map_id _
  · exact PMF.map_id _
  · exact PMF.map_id _

theorem false_route (l : List (Sent G)) (z : Z3 T) (u : List (RQ G)) :
    Prod.fst <$> ((rRoute l).route z).serve (Hop.under (V3 T) (renHost false)) u = rFalse.route z := by
  rcases z with c | (o | c)
  · cases c <;> rfl
  · rfl
  · rfl
theorem true_route (l : List (Sent G)) (z : Z3 T) (u : List (RQ G)) :
    Prod.fst <$> ((rRoute l).route z).serve (Hop.under (V3 T) (renHost true)) u = (rTrue l).route z := by
  rcases z with c | (o | c)
  · cases c <;> rfl
  · rfl
  · rfl
end Rime.Estimates.Repair.Moves.Wrap
