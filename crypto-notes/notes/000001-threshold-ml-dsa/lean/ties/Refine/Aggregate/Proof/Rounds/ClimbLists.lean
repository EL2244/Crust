import Refine.Aggregate.Proof.Laws
import Refine.Aggregate.Proof.Rounds.MathClimb
open Aggregate.Reader

namespace Refine.Aggregate.Rounds
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter

def known (ix : List U64) (ds : List (Array U64 4#usize)) : List (ℕ × Dig) := (ix.map (·.val)).zip (ds.map fn)
def eight (p : ℕ × Dig × Dig) : List Word := List.ofFn p.2.1 ++ List.ofFn p.2.2
def Inputs (ix flat : List U64) (P : List (ℕ × Dig × Dig)) : Prop :=
  ix.map (·.val) = P.map (·.1) ∧ wds flat = P.flatMap eight

theorem wd_inj {a b : U64} (h : wd a = wd b) : a = b := by
  have : a.val = b.val := by rw [← wd_val, ← wd_val, h]
  scalar_tac
theorem wds_inj {a b : List U64} (h : wds a = wds b) : a = b := List.map_injective_iff.2 (fun _ _ => wd_inj) h
theorem wds_append (a b : List U64) : wds (a ++ b) = wds a ++ wds b := List.map_append
theorem ofFn_fn (a : Array U64 4#usize) : List.ofFn (fn a : Dig) = wds a.val := by
  have hl : a.val.length = 4 := by simp
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < a.val.length := by simpa using h2
  simp only [List.getElem_ofFn, fn, wds, List.getElem_map, getElem!_pos a.val i hi]
theorem fn_inj {a b : Array U64 4#usize} (h : (fn a : Dig) = fn b) : a.val = b.val :=
  wds_inj (by rw [← ofFn_fn, ← ofFn_fn, h])
theorem ofFn_getD (r : List Word) (h : 4 ≤ r.length) : List.ofFn (fun i : Fin 4 => r.getD i 0) = r.take 4 := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < 4 := by simpa using h1
  simp only [List.getElem_ofFn, List.getElem_take]
  exact List.getD_eq_getElem _ _ (by omega)

theorem known_length {ix ds} (h : ds.length = ix.length) : (known ix ds).length = ix.length := by simp [known, h]
theorem known_get {ix ds} (i : ℕ) (h : i < (known ix ds).length) (h1 : i < ix.length) (h2 : i < ds.length) :
    (known ix ds)[i] = (ix[i].val, fn ds[i]) := by simp [known]

theorem eight_length (p) : (eight p).length = 8 := by simp [eight]
theorem Inputs.nil : Inputs [] [] [] := ⟨rfl, rfl⟩
theorem Inputs.len {ix flat P} (h : Inputs ix flat P) : ix.length = P.length ∧ flat.length = 8 * P.length := by
  refine ⟨by simpa using congrArg List.length h.1, ?_⟩
  rw [← wds_length, h.2, List.length_flatMap]
  simp [eight_length, Nat.mul_comm]
theorem Inputs.push {ix flat P} (h : Inputs ix flat P) (x : U64) (a b : List U64) (p : ℕ × Dig × Dig) (hx : x.val = p.1)
    (ha : wds a = List.ofFn p.2.1) (hb : wds b = List.ofFn p.2.2) : Inputs (ix ++ [x]) (flat ++ a ++ b) (P ++ [p]) :=
  ⟨by rw [List.map_append, List.map_append, h.1, List.map_singleton, List.map_singleton, hx],
   by rw [wds_append, wds_append, h.2, ha, hb, List.flatMap_append, List.flatMap_singleton, eight, List.append_assoc]⟩

theorem flat_row : ∀ (P : List (ℕ × Dig × Dig)) (j : ℕ) (h : j < P.length),
    ((P.flatMap eight).drop (j * 8)).take 8 = eight P[j]
  | p :: P, 0, _ => by
      rw [List.flatMap_cons, Nat.zero_mul, List.drop_zero, List.take_left' (eight_length p)]; rfl
  | p :: P, j + 1, h => by
      rw [List.flatMap_cons, show (j + 1) * 8 = (eight p).length + j * 8 by rw [eight_length]; omega,
        List.drop_length_add_append, flat_row P j (by simpa using h)]; rfl
theorem eight_left (p) : (fun i : Fin 4 => (eight p).getD i 0) = p.2.1 := by
  funext i; fin_cases i <;> simp [eight, List.ofFn_succ]
theorem eight_right (p) : (fun i : Fin 4 => (eight p).getD (4 + i) 0) = p.2.2 := by
  funext i; fin_cases i <;> simp [eight, List.ofFn_succ]

variable (g : Cell Srt → Val)

theorem known_nodes {ix flat P} (hP : Inputs ix flat P) (tree hh : U8) (h : ℕ) (h0 : hh ≠ 0#u8)
    (hb : byte hh = Fin.ofNat _ h) (out : List (Array U64 4#usize))
    (ho : out.map fn = ix.mapIdx fun j x => dig (g (placedCell tree hh 8 (wds flat) j x))) :
    known ix out = P.map (nodeOf g (byte tree) h) := by
  have hl := hP.len.1
  refine List.ext_getElem (by simp [known, ho, hl]) fun j h1 h2 => ?_
  have hj : j < P.length := by simpa using h2
  have hx : (ix[j]'(by omega)).val = P[j].1 := by
    have := congrArg (·[j]?) hP.1
    simpa [hj, show j < ix.length by omega] using this
  simp only [known, ho, List.getElem_zip, List.getElem_map, List.getElem_mapIdx, placedCell, if_neg h0, hP.2,
    flat_row P j hj, eight_left, eight_right, nodeOf, hx, hb]

theorem known_leaves (ix : List U64) (rows : List Word) (words : ℕ) (tree : U8) (out : List (Array U64 4#usize))
    (ho : out.map fn = ix.mapIdx fun j x => dig (g (placedCell tree 0#u8 words rows j x))) :
    known ix out = (ix.mapIdx fun j x => (x.val, (rows.drop (j * words)).take words)).map (leafOf g (byte tree)) := by
  refine List.ext_getElem (by simp [known, ho]) fun j h1 h2 => ?_
  simp only [known, ho, List.getElem_zip, List.getElem_map, List.getElem_mapIdx, placedCell, if_true, leafOf]

theorem top_iff {ix : List U64} {ds : List (Array U64 4#usize)} (h : ds.length = ix.length) (root : Array U64 4#usize) :
    ds.flatMap (·.val) = root.val ↔ (known ix ds).map Prod.snd = [fn root] := by
  have e : (known ix ds).map Prod.snd = ds.map fn := List.map_snd_zip (by simp [h])
  rw [e]
  match ds with
  | [] =>
    have : root.val ≠ [] := fun c => by have := congrArg List.length c; simp at this
    simp [this.symm]
  | [d] =>
    simp only [List.flatMap_singleton, List.map_singleton, List.cons.injEq, and_true]
    exact ⟨fun c => by funext j; simp only [fn, c], fn_inj⟩
  | a :: b :: l =>
    refine iff_of_false (fun c => ?_) (by simp)
    have := congrArg List.length c
    simp at this

end Refine.Aggregate.Rounds
