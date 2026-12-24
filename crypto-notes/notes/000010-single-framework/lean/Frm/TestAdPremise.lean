import Frm.TestBox
import Frm.AdPlainSch
import Frm.AdPadTop
import Frm.AdWallAllInst
/-! Tests of the premises of the theorems on shares with adaptive corruptions: objects that satisfy them, and objects that fail one clause. -/
namespace Frm.Test.AdPremise
open Arith Frm.Ad Frm.Ad.Eng

abbrev F := Zp 7
private theorem all {p : F → Prop} (h : ∀ x ∈ univ F, p x) (x : F) : p x := h x (mem_univ x)
private theorem lin0 : Lin F [0] fun v : Nat → F => v 0 := ⟨fun _ _ _ => rfl, fun _ _ h => h 0 (by simp)⟩
private theorem lin01 : Lin F [0, 1] fun v : Nat → F => v 0 := ⟨fun _ _ _ => rfl, fun _ _ h => h 0 (by simp)⟩
private theorem notLin (G) : ¬ Lin F G fun _ : Nat → F => (1 : F) := fun h => absurd (h.lin (fun _ => 0) (fun _ => 0) 1) (by decide)
/-- The points a and b of two parties. -/
def two (a b : F) (i : Bool) : F := if i then a else b

/-- The points 2 and 5 have the inverses 4 and 3. Refused are a wrong inverse, equal points, a list with a repeat or a gap, and a list that does
not span. -/
theorem setup_sides : Setup F (two 2 5) (two 4 3) (univ F) [3] ∧ ¬ Setup F (two 2 5) (two 4 5) (univ F) [3] ∧
    ¬ Setup F (two 2 2) (two 4 4) (univ F) [3] ∧ ¬ Setup F (two 2 5) (two 4 3) (0 :: univ F) [3] ∧
    ¬ Setup F (two 2 5) (two 4 3) (univ F).tail [3] ∧ ¬ Setup F (two 2 5) (two 4 3) (univ F) [0] := by
  refine ⟨⟨by decide, fun i j h => ⟨two 2 5 i, by revert i j; decide⟩, by decide, mem_univ, fun x => ⟨fun _ => 5 * x, ?_⟩⟩,
    fun h => absurd (h.hu false) (by decide), fun h => ?_, fun h => absurd h.hn (by decide), fun h => absurd (h.hx 0) (by decide), fun h => ?_⟩
  · exact all (p := fun x => x = 5 * x * 3 + 0) (by decide) x
  · obtain ⟨u, e⟩ := h.hd true false (by decide); exact all (p := fun u => u * (2 - 2) ≠ 1) (by decide) u e
  · obtain ⟨κ, e⟩ := h.hb 1; exact all (p := fun u => 1 ≠ u * 0 + 0) (by decide) _ e

/-- Coordinates are linear and separate the values in V, and need not separate others. -/
theorem coords_sides : Coords F [Prod.fst, Prod.snd] (fun _ : F × F => True) ∧ Coords F [Prod.snd] (fun p : F × F => p.1 = 3) ∧
    ¬ Coords F [Prod.snd] (fun _ : F × F => True) ∧ ¬ Coords F [id, (· + 1)] (fun _ : F => True) ∧ ¬ Coords F [id, fun x => x * x] (fun _ : F => True) ∧
    (sndCo F [(2 * ·), (3 * ·)]).map (· (5, (1 : F))) = [(2 : F), 3] := by
  refine ⟨⟨by simp; exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun a b _ _ h => Prod.ext (h _ (by simp)) (h Prod.snd (by simp))⟩,
    ⟨by simp; exact fun _ _ _ _ _ => rfl, fun a b x y h => Prod.ext (x.trans y.symm) (h _ (by simp))⟩,
    fun h => absurd (h.sep (0, 0) (1, 0) trivial trivial (by simp)) (by decide),
    fun h => absurd (h.lin (· + 1) (by simp) 0 0 1) (by decide), fun h => absurd (h.lin (fun x => x * x) (by simp) 1 1 1) (by decide), by decide⟩

/-- The solver must meet every admissible list of equations that has a solution, and may fail on the others. -/
theorem solves_sides :
    let B : BoxPar Nat Nat Nat := ⟨fun _ => false, fun _ => True, fun G φ => G = [0] ∧ φ = (· 0) ∨ G = [1] ∧ φ = (· 1), 0⟩
    let read (l : List (((Nat → Nat) → Nat) × Nat)) (g : Nat) : Nat := ((l.find? fun p => p.1 id = g).map (·.2)).getD 0
    Solves B read ∧ ¬ Solves B (fun l _ => read l 0) ∧ ¬ Solves B (fun l => read (l.take 1)) ∧ ¬ Solves B fun l => read l.tail := by
  intro B read
  have two {solve} (h : Solves B solve) := h [((· 0), 5), ((· 1), 6)] (by simp [B]) ⟨(· + 5), by simp⟩
  refine ⟨fun l a ⟨y, hy⟩ p hp => ?_, fun h => absurd (two h ((· 1), 6) (by simp)) (by decide),
    fun h => absurd (two h ((· 1), 6) (by simp)) (by decide), fun h => absurd (two h ((· 0), 5) (by simp)) (by decide)⟩
  have k : ∀ q ∈ l, ∀ v, q.1 v = v (q.1 id) := fun q hq v => by obtain ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ := a q hq <;> rw [e] <;> rfl
  rw [k p hp, ← hy p hp, k p hp y]
  cases e : l.find? fun q => q.1 id = p.1 id with
  | none => exact absurd (List.find?_eq_none.1 e p hp) (by simp)
  | some q =>
    have m := List.mem_of_find?_eq_some e
    have z := List.find?_some e
    simp only [read, e, Option.map_some, Option.getD_some, ← hy q m, k q m y, of_decide_eq_true z]

/-- Sizes of sets with distinct members: 2 d + 1 or more, more than g, and g + f + 1 or more. -/
theorem box_sets :
    let sizes (B : BoxPar Nat F F) (n : Nat) := B.Q (List.range n) ∧ B.Q (List.range (n + 1)) ∧ ¬ B.Q (List.range (n - 1)) ∧ ¬ B.Q (0 :: List.range n)
    sizes (fieldBox F 3 1 (fun _ => True) 0) 7 ∧ sizes (Pad.wideBox F 1 3) 4 ∧ sizes (All.linBox F 3 2 1) 6 := by
  simp only [fieldBox, Pad.wideBox, All.linBox]; decide

/-- The maps that open are linear and read records below m. In fieldBox all their values satisfy V. -/
theorem box_maps :
    let maps (B : BoxPar Nat F F) := B.adm [0] (· 0) ∧ ¬ B.adm [0, 1] (· 0) ∧ ¬ B.adm [0] fun _ => 1
    maps (fieldBox F 0 1 (fun _ => True) 0) ∧ maps (Pad.wideBox F 1 0) ∧ maps (All.linBox F 0 0 1) ∧ maps (All.linBox F 2 0 1) ∧
      ¬ (fieldBox (Pt := Nat) F 0 1 (· = (0 : F)) (0 : F)).adm [0] (· 0) ∧
      (fieldBox (Pt := Nat) (O := F) F 0 1 (fun _ => True) (4 : F)).x0 = 4 ∧ (Pad.wideBox (Pt := Nat) (X := F) (O := F) F 1 0).x0 = 0 ∧
      (All.linBox (Pt := Nat) (X := F) (O := F) F 0 0 1).x0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, fun h => absurd (h.2 fun _ => 1) (by decide), rfl, rfl, rfl⟩ <;>
    simp [fieldBox, Pad.wideBox, All.linBox, lin0, lin01, notLin]

/-- A box with the sets in Q and the one map φ on G. -/
def only (Q : List (List Bool)) (G : List Nat) (φ : (Nat → F) → F) : BoxPar Bool F F := ⟨fun _ => false, (· ∈ Q), fun G' φ' => G' = G ∧ φ' = φ, 0⟩

/-- Refused are a point 0, equal points, a set with a repeat, a set of g members, a map that is not linear and a record that is not below m. -/
theorem degree_sides :
    let tf := [true, false]
    Pad.Degree F (two 2 5) (only [tf] [0] (· 0)) 1 1 ∧ ¬ Pad.Degree F (two 2 0) (only [tf] [0] (· 0)) 1 1 ∧
      ¬ Pad.Degree F (two 2 2) (only [tf] [0] (· 0)) 1 1 ∧ ¬ Pad.Degree F (two 2 5) (only [tf, [true, true]] [0] (· 0)) 1 1 ∧
      ¬ Pad.Degree F (two 2 5) (only [tf, [true]] [0] (· 0)) 2 1 ∧ ¬ Pad.Degree F (two 2 5) (only [tf] [0] fun _ => 1) 1 1 ∧
      ¬ Pad.Degree F (two 2 5) (only [tf] [0, 1] (· 0)) 1 1 ∧ Pad.Degree F (two 2 5) (only [tf] [0, 1] (· 0)) 3 0 ∧
      All.Points (two 2 5) ∧ ¬ All.Points (two 2 0) ∧ ¬ All.Points (two 2 2) := by
  refine ⟨⟨by decide, by decide, by simp [only], ?_⟩, fun h => absurd h.nz (by decide), fun h => absurd h.inj (by decide),
    fun h => absurd (h.sets [true, true] (by simp [only])) (by decide), fun h => absurd (h.sets [true] (by simp [only])) (by decide),
    fun h => notLin _ (h.maps _ _ ⟨rfl, rfl⟩).1, fun h => absurd ((h.maps _ _ ⟨rfl, rfl⟩).2 1 (by simp)) (by decide),
    ⟨by decide, by decide, by simp [only], ?_⟩, ⟨by decide, by decide⟩, fun h => absurd h.nz (by decide), fun h => absurd h.inj (by decide)⟩
  · rintro _ _ ⟨rfl, rfl⟩; exact ⟨lin0, by simp⟩
  · rintro _ _ ⟨rfl, rfl⟩; exact ⟨lin01, by simp⟩

/-- With g = 2 and f = 1, three single members of a set of four. Refused are a set with a repeat or of three, a block outside the set,
a member in two blocks, two members only, and a block of two. -/
theorem blocks_sides : All.Blocks 2 1 [1, 2, 3, 4] [[1], [2], [3]] ∧ All.Blocks 2 2 [1, 2, 3, 4, 5, 6] [[1, 2], [3], [4]] ∧
    ¬ All.Blocks 2 1 [1, 2, 3, 3] [[1], [2], [3]] ∧ ¬ All.Blocks 2 1 [1, 2, 3] [[1], [2], [3]] ∧ ¬ All.Blocks 2 1 [1, 2, 3, 4] [[1], [2], [5]] ∧
    ¬ All.Blocks 2 1 [1, 2, 3, 4] [[1], [2], [2]] ∧ ¬ All.Blocks 2 1 [1, 2, 3, 4] [[1], [2]] ∧ ¬ All.Blocks 2 1 [1, 2, 3, 4] [[1, 2], [3]] :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide, by decide⟩,
    fun h => absurd h.set (by decide), fun h => absurd h.set (by decide), fun h => absurd h.sub (by decide), fun h => absurd h.nodup (by decide),
    fun h => absurd h.many (by decide), fun h => absurd h.small (by decide)⟩

/-- Shamir's scheme of degree 2 on three records under one corruption: the sharing of 1 vanishes at the corrupted point, x² shares 0 and x³ does not. -/
theorem sch_parts :
    let S := All.sch F F (id : F → F) 2 1 3
    S.m = 3 ∧ S.fit [] ∧ S.fit [3] ∧ ¬ S.fit [3, 4] ∧ [0, 1, 2, 3].map (S.ell [3]) = [1, 3, 5, 0] ∧ S.ZX (fun i => i * i) ∧ ¬ S.ZX fun i => i * i * i := by
  simp only [All.sch, shamirLe, shamir, poly, Lss.msum, List.range, List.range.loop, List.foldr, Mod.smul, id]
  refine ⟨trivial, by decide, by decide, by decide, by decide, ⟨fun j => if j = 0 then 0 else 1, all (by decide)⟩, fun ⟨ρ, h⟩ => ?_⟩
  revert h; generalize ρ 0 = a; generalize ρ 1 = b
  exact fun h => all (p := fun a => ∀ b ∈ univ F, ¬ ∀ i ∈ univ F, i * i * i = i ^ 1 * a + (i ^ 2 * b + 0)) (by decide) a b (mem_univ b) fun i _ => h i

end Frm.Test.AdPremise
