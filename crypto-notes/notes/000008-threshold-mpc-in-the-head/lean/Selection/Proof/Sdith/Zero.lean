import Selection.Proof.Sdith.Law
import Selection.Proof.Sdith.Lines
/-! All functions are 0: the min-entropy is met. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds
open Faest.Prog hiding pure bind
open Eval (ev ev_bind ev_pure avg_pos)
variable {P : Params}

def zeroFns (P : Params) : Fns P
  | .enc .. => (0 : Block)
  | .dec .. => (0 : Block)
  | .hash .. => (0 : BitVec _)

theorem ev_pure' {S : Sig} {α : Type} (F : (q : S.Q) → S.R q) (a : α) : ev F (pure a) = a := (rfl)

theorem leaf_zero (salt) (o : Opening 128 11) (j) (hj : j < P.leaves) :
    (ev (zeroFns P) (expand salt o)).2[j] = (o.outs.lookup (P.leaves + j)).getD (.replicate _ 0) := by
  simp only [expand, ev_bind, ev_pure, ev_each, Vector.getElem_ofFn]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range' hj,
    Option.map_some, Option.getD_some, Nat.one_mul]
  cases o.outs.lookup (P.leaves + j) with
  | some x => rfl
  | none =>
    simp only [Option.elim_none, leafValues, ev_encAll, Option.getD_none]
    ext b hb : 1; simp [zeroFns]

theorem streams_zero (salt) (i : Indices P) (z c) :
    (ev (zeroFns P) (expand salt (openingOf i z c (.replicate _ (.replicate _ 0))))).2.map stream = .replicate _ 0 := by
  ext j hj : 1
  rw [Vector.getElem_map, leaf_zero, Vector.getElem_replicate]
  cases h : (openingOf i z c _).outs.lookup (P.leaves + j) with
  | none => simp [stream]; rfl
  | some x =>
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
    have hx : x ∈ List.zipWith leafOf c.toList (Vector.replicate P.tau (Vector.replicate 9 0)).toList :=
      (List.of_mem_zip (a := P.leaves + j) (l₁ := i.leaves) (by rw [show i.leaves.zip _ = _ from e]; simp)).2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have (c : Com) : leafOf c (.replicate 9 0) = #v[c.1, c.2, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
    rw [List.getElem_zipWith, Vector.getElem_toList, Vector.getElem_toList, Vector.getElem_replicate, this]
    simp [stream]; rfl

theorem hidden_zero (pk salt salt') (i : Indices P) (z z' c c' y free) :
    (rebuilt (zeroFns P) pk salt i z c y free).2 = (rebuilt (zeroFns P) pk salt' i z' c' y free).2 := by
  have hr (salt z c) : rOf (ev (S := O P) (zeroFns P) (expand salt (openingOf i z c (.replicate _ (.replicate _ 0))))).2 =
      fun e j => (Vector.replicate P.leaves 0).getD (j * P.tau + e) 0 := by
    funext e j; rw [rOf, streams_zero]
  have hF (coms salt r) : fOf (zeroFns P) (verifierPub (zeroFns P) pk salt coms i r y) =
      ev (S := O P) (zeroFns P) (constraints pk 0) := rfl
  refine (congrArg Prod.snd (ev_recompute ..)).trans (Eq.trans ?_ (congrArg Prod.snd (ev_recompute ..)).symm)
  exact congrArg (#v[·, free[0], free[1], free[2]]) (by rw [hF, hF, hr, hr])

theorem minEntropyTight : MinEntropyTight := by
  intro P
  refine ⟨zeroFns P, fun p hp H => ?_⟩
  let pk : PK := ⟨0, 0⟩
  let i : Indices P := ⟨.ofNat _ ((0 : Fin _) + 1), succ_ne_zero P 0⟩
  let z := i.cover.map fun _ => (0 : Block)
  let y : Masked P := ⟨.replicate _ 0, 0, 0⟩
  let t := rebuilt (zeroFns P) pk 0 i z (.replicate _ (0, 0)) y default
  have H := H pk (some (0, i)) t.1 t.2
  rw [prob_sim, prob_sim] at H
  have hpos : 0 < ex (zeroFns P) (sim pk (some (0, i))) fun s => ind (s.1 = t.1) := by
    rw [ex_sim]
    simp only [index, pure_eq, expect_pure, nodes, ex_mapList_const, ex_vec]
    refine avg_pos (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ =>
      ind_nonneg _) 0 <|
      avg_pos (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _) (.replicate _ 0) <|
      avg_pos (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _) (.replicate _ (0, 0)) <|
      avg_pos (fun _ => avg_nonneg fun _ => ind_nonneg _) y <| avg_pos (fun _ => ind_nonneg _) default ?_
    rw [ind_true (by simp [simOut, t, z, List.map_const'])]; decide
  have heq : (ex (zeroFns P) (sim pk (some (0, i))) fun s => ind (s.1 = t.1 ∧ s.2.1 = t.2)) =
      1 / 2 ^ 384 * ex (zeroFns P) (sim pk (some (0, i))) fun s => ind (s.1 = t.1) := by
    rw [ex_sim, ex_sim]
    simp only [index, pure_eq, expect_pure, ← ex_mul_left, ← avg_mul_left]
    refine avg_congr fun salt => ex_congr _ fun z' => avg_congr fun c => avg_congr fun y' => ?_
    have (free : Vector K 3) : (simOut (zeroFns P) pk (some (0, i)) i salt z' c y' free).1 =
        (rebuilt (zeroFns P) pk salt i z' c y' default).1 := rebuilt_pub ..
    simp only [this, avg_const]
    rw [← avg_free _ default]
    refine avg_congr fun s => ind_congr (and_congr_right fun h => ⟨fun e => ?_, ?_⟩)
    · exact (rebuilt_free ..).symm.trans ((congrArg freeOf e).trans (rebuilt_free ..))
    · rintro rfl
      have : y' = y := (rebuilt_masked ..).symm.trans ((congrArg Pub.masked h).trans (rebuilt_masked ..))
      subst this
      exact hidden_zero ..
  rw [heq] at H
  exact absurd (Rat.mul_lt_mul_of_pos_right hp hpos) (Rat.not_lt.2 H)

end Selection.Sdith
