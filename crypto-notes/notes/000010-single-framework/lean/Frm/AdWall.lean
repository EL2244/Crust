import Frm.AdEngMain
namespace Frm.Ad.Eng
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
set_option linter.unusedSectionVars false
variable {K Pt L X O : Type} [CommRing K] [Mod K X] [Mod K O]

/-- One record with the value x and the public data φ x, held by all. -/
def kst (Pt : Type) (φ : X → O) : Step X (Pt × Nat) (Option (O × X)) :=
  fun x q => .pure (if q.2 = 0 then some (φ x, x) else none, x)
@[reducible] def keyed (Pt : Type) (φ : X → O) (μ : Dist X) : Src Pt O X Empty Empty :=
  ⟨X, μ, kst Pt φ, fun _ e => e.elim⟩
abbrev Sm (Pt L X O : Type) := List Pt × List (Ent Pt L X O) × List (Pt × Req Pt L X O)
/-- The adversary's side of F_open reads no value. -/
noncomputable def bA : Step (Sm Pt L X O) ((BN Pt L X O ⊕ Empty) ⊕ Unit) ((BD Pt L X O ⊕ Empty) ⊕ List Pt) := fun s q => match q with
  | .inl (.inl .log) => .pure (.inl (.inl (.log s.2.1)), s)
  | .inl (.inl (.allow i r)) => if (∃ v, (i, r, v) ∈ s.2.1) ∧ ∀ j ∈ r.W, mem s.1 j = false → ∃ v, (j, r, v) ∈ s.2.1 then
      .pure (.inl (.inl (.bit true)), (s.1, s.2.1, (i, r) :: s.2.2)) else .pure (.inl (.inl (.bit false)), s)
  | .inl (.inr e) => e.elim
  | .inr _ => .pure (.inr s.1, s)
abbrev DD (Pt L X O : Type) := (ED Pt L X O ⊕ Empty) ⊕ List Pt
noncomputable def ent (K : Type) [CommRing K] [Mod K O] {C : Type} (j : Pt) : (ED Pt L X O ⊕ C) ⊕ List Pt → O
  | .inl (.inl (.tags l)) => ((l.find? fun x => x.1 = j).map (·.2.2)).getD 0
  | _ => 0
def shr (K : Type) [CommRing K] [Mod K X] {C : Type} : (ED Pt L X O ⊕ C) ⊕ List Pt → X
  | .inl (.inl (.share (some s))) => s
  | _ => 0
abbrev Sg (Pt L X O : Type) := Simu ((EN Pt L X O ⊕ Empty) ⊕ Unit) (DD Pt L X O) ((BN Pt L X O ⊕ Empty) ⊕ Unit) ((BD Pt L X O ⊕ Empty) ⊕ List Pt)

def yOf (K : Type) [CommRing K] [Mod K O] : AA Pt O L X O Empty → O | .inl (.inl (.pub (some y))) => y | _ => 0
def adv {Pb C : Type} : AA Pt Pb L X O C → (ED Pt L X O ⊕ C) ⊕ List Pt | .inr d => d | _ => .inr []

variable {S : Sch K Pt X O} {B : BoxPar Pt X O} {φ : X → O} {μ : Dist X}
noncomputable def c1 (φ : X → O) (x : X) : Cache O X := put (fun _ => none) 0 (some (φ x, x))
theorem c1_0 (x : X) : c1 φ x 0 = some (φ x, x) := put_self _ _ _
theorem keep0 (x : X) : Cache.keep (fun _ => none) 0 (φ x, x) = c1 φ x := by simp [Cache.keep, c1]
theorem keep1 (x : X) : (c1 φ x).keep 0 (φ x, x) = c1 φ x := by simp [Cache.keep, c1_0]
theorem E_read (c : Cache O X) (i : Pt) (x : X) (G) : ((read1 c i 0).run (kst Pt φ) x).E G =
    G (((c.keep 0 (φ x, x) 0).map (·.1), c.keep 0 (φ x, x)), x) := by simp only [read1, kst, Prog.run, E_bind, E_pure, if_true]
theorem E_all (i : Pt) (x : X) (G) : ((readAll i [0] (c1 φ x)).run (kst Pt φ) x).E G = G ((true, c1 φ x), x) := by
  simp only [readAll, E_run_bind, E_read, keep1, c1_0, Option.map_some, Option.isSome_some, if_true, Prog.run, E_pure]
def emb {Y : Type} (c : Cache Y X) (x : X) (s : Sm Pt L X O) : BX Pt Y L X O X := (s.1, (⟨c, s.2.1, s.2.2⟩, x))
theorem dA_emb (c : Cache O X) (x : X) (s : Sm Pt L X O) (q) (G) :
    (dA (keyed Pt φ μ) S B (emb c x s) q).E G = (bA s q).E fun r => G (r.1, emb c x r.2) := by
  rcases q with ((_ | ⟨i, r⟩) | e) | _
  · exact (dA_log _ _ _ _ _).trans (by simp only [bA, E_pure]; rfl)
  · show ((((Prog.run (keyed Pt φ μ).hon (if (∃ v, (i, r, v) ∈ s.2.1) ∧ ∀ j ∈ r.W, mem s.1 j = false → ∃ v, (j, r, v) ∈ s.2.1 then
      Prog.ret ((.bit true : BD Pt L X O), (⟨c, s.2.1, (i, r) :: s.2.2⟩ : BSt Pt O L X O)) else .ret (.bit false, ⟨c, s.2.1, s.2.2⟩)) x).map
      fun r => (r.1.1, (r.1.2, r.2))).map fun r => ((.inl r.1 : BD Pt L X O ⊕ Empty), r.2)).map
      fun r => ((.inl r.1 : (BD Pt L X O ⊕ Empty) ⊕ List Pt), (s.1, r.2))).E G = _
    by_cases h : (∃ v, (i, r, v) ∈ s.2.1) ∧ ∀ j ∈ r.W, mem s.1 j = false → ∃ v, (j, r, v) ∈ s.2.1
    · simp only [bA, eq_true h, if_true, Prog.run, E_map, E_pure]; rfl
    · simp only [bA, eq_false h, if_false, Prog.run, E_map, E_pure]; rfl
  · exact e.elim
  · exact (E_pure _ _).trans (by simp only [bA, E_pure]; rfl)

variable {i0 : Pt}
theorem m0 (j : Pt) : mem [] j = false := by simp [mem]
theorem dH_info (x : X) (G) : (dH (L := L) (keyed Pt φ μ) S B ([], (⟨fun _ => none, [], []⟩, x)) (.inl (.info i0 0))).E G =
    G (.inl (.pub (some (φ x))), ([], (⟨c1 φ x, [], []⟩, x))) := by
  rw [dH_inl, E_map, bH_info]; exact (E_read _ _ _ _).trans (by simp only [keep0, c1_0, Option.map_some])

theorem keyed_fixed : Fixed (keyed Pt φ μ) fun x _ => x :=
  ⟨fun s q r h => by
    cases supp_pure h
    exact ⟨rfl, fun z e => by dsimp only at e; split at e <;> cases e; rfl⟩, fun _ a => a.elim⟩

end Frm.Ad.Eng

namespace Frm.Ad.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Ad.Eng
set_option linter.unusedSectionVars false
variable {K Pt L X O Y α : Type} [CommRing K] [Mod K X] [Mod K O]

/-- One record with the value x. Its public data ψ x are shown to the adversary. -/
@[reducible] def told (Pt : Type) (ψ : X → Y) (μ : Dist X) : Src Pt Y X Unit Y := ⟨X, μ, kst Pt ψ, fun x _ => .pure (ψ x, x)⟩
/-- The adversary's side of F_open on this source, from y = ψ x alone. -/
noncomputable def bY (y : Y) : Step (Sm Pt L X O) ((BN Pt L X O ⊕ Unit) ⊕ Unit) ((BD Pt L X O ⊕ Y) ⊕ List Pt) := fun s q => match q with
  | .inl (.inl .log) => .pure (.inl (.inl (.log s.2.1)), s)
  | .inl (.inl (.allow i r)) => if (∃ v, (i, r, v) ∈ s.2.1) ∧ ∀ j ∈ r.W, mem s.1 j = false → ∃ v, (j, r, v) ∈ s.2.1 then
      .pure (.inl (.inl (.bit true)), (s.1, s.2.1, (i, r) :: s.2.2)) else .pure (.inl (.inl (.bit false)), s)
  | .inl (.inr _) => .pure (.inl (.inr y), s)
  | .inr _ => .pure (.inr s.1, s)
abbrev DT (Pt L X O Y : Type) := (ED Pt L X O ⊕ Y) ⊕ List Pt
abbrev SgT (Pt L X O Y : Type) :=
  Simu ((EN Pt L X O ⊕ Unit) ⊕ Unit) (DT Pt L X O Y) ((BN Pt L X O ⊕ Unit) ⊕ Unit) ((BD Pt L X O ⊕ Y) ⊕ List Pt)

variable {S : Sch K Pt X O} {B : BoxPar Pt X O} {ψ : X → Y} {μ : Dist X}
theorem dA_embY (c : Cache Y X) (x : X) (s : Sm Pt L X O) (q) (G) :
    (Eng.dA (told Pt ψ μ) S B (Eng.emb c x s) q).E G = (bY (ψ x) s q).E fun r => G (r.1, Eng.emb c x r.2) := by
  rcases q with ((_ | ⟨i, r⟩) | e) | _
  · exact (dA_log _ _ _ _ _).trans (by simp only [bY, E_pure]; rfl)
  · show ((((Prog.run (told Pt ψ μ).hon (if (∃ v, (i, r, v) ∈ s.2.1) ∧ ∀ j ∈ r.W, mem s.1 j = false → ∃ v, (j, r, v) ∈ s.2.1 then
      Prog.ret ((.bit true : BD Pt L X O), (⟨c, s.2.1, (i, r) :: s.2.2⟩ : BSt Pt Y L X O)) else .ret (.bit false, ⟨c, s.2.1, s.2.2⟩)) x).map
      fun r => (r.1.1, (r.1.2, r.2))).map fun r => ((.inl r.1 : BD Pt L X O ⊕ Y), r.2)).map
      fun r => ((.inl r.1 : (BD Pt L X O ⊕ Y) ⊕ List Pt), (s.1, r.2))).E G = _
    by_cases h : (∃ v, (i, r, v) ∈ s.2.1) ∧ ∀ j ∈ r.W, mem s.1 j = false → ∃ v, (j, r, v) ∈ s.2.1
    · simp only [bY, eq_true h, if_true, Prog.run, E_map, E_pure]; rfl
    · simp only [bY, eq_false h, if_false, Prog.run, E_map, E_pure]; rfl
  · exact (dA_src _ _ _ _ _ _).trans (by simp only [bY, E_pure]; rfl)
  · exact (E_pure _ _).trans (by simp only [bY, E_pure]; rfl)
theorem bY_falls (y : Y) (P : Prog ((BN Pt L X O ⊕ Unit) ⊕ Unit) ((BD Pt L X O ⊕ Y) ⊕ List Pt) α) (s : Sm Pt L X O) {x}
    (h : (P.run (bY y) s).Supp x) : x.2.1 = s.1 := by
  induction P generalizing s with
  | ret y => cases supp_pure h; rfl
  | coin d k ih => obtain ⟨b, _, hb⟩ := supp_bind h; exact ih b _ hb
  | ask q k ih =>
    obtain ⟨y, hy, hb⟩ := supp_bind h
    rw [ih _ _ hb]
    rcases q with ((_ | ⟨i, r⟩) | e) | _
    · cases supp_pure hy; rfl
    · simp only [bY] at hy; split at hy <;> cases supp_pure hy <;> rfl
    · cases supp_pure hy; rfl
    · cases supp_pure hy; rfl
theorem told_fixed : Fixed (told Pt ψ μ) fun x _ => x :=
  ⟨fun s q r h => by
    cases supp_pure h
    exact ⟨rfl, fun z e => by dsimp only at e; split at e <;> cases e; rfl⟩, fun _ _ _ h => by cases supp_pure h; rfl⟩

end Frm.Ad.Mut
