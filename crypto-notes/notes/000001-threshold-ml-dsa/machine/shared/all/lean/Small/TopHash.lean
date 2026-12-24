import Small.WalkBase
/-! The step at a hook under an oracle function. -/
namespace Small
open Threshold Threshold.Processor
open Lang

theorem xof_id (O : Oracle) (d : Dom) (x : Bytes) (n : Nat) : xof (m := Id) O d x n = stream O d x n := by
  have h : (List.range ((n + 63) / 64)).mapM (m := Id) (fun j => pure (O (d, x, j))) =
      pure ((List.range ((n + 63) / 64)).map fun j => O (d, x, j)) := List.mapM_pure
  show (fun ys : List Chunk => (ys.flatMap Chunk.bytes).take n)
    ((List.range ((n + 63) / 64)).mapM (m := Id) (fun j => pure (O (d, x, j)))) = _
  rw [h]
  show List.take n (List.flatMap Chunk.bytes (List.map _ _)) = _
  simp [stream, List.flatMap_map]

theorem hash_eq {c : Call} {O : Oracle} {s : State} (d : Dom) (k : Nat) : Id.run (c.hash (m := Id) O d k s).run =
    let fp := s.reg c.T.fp
    let x (j : Nat) := load s.mem (fp + 8 + 8 * j) 8
    (do
      let parts ← (List.range k).mapM fun j => c.read s (x (2 * j)) (x (2 * j + 1))
      guard (inside [(c.P.work, c.work)] fp (24 + 16 * k) ∧ inside c.rights.write (x (2 * k)) (x (2 * k + 1)))
      let t ← c.leave s (c.T.free ++ c.T.own) fun a => fp ≤ a ∧ a < c.P.work + c.work
      pure ([.leak (s.ip :: t.ip :: fp :: s.reg c.T.sp :: load s.mem fp 8 :: (List.range (2 * k + 2)).map x),
        .hash d (parts.map (·.length)) (x (2 * k + 1))],
        { t with mem := splice t.mem (x (2 * k)) (stream O d parts.flatten (x (2 * k + 1))).toArray }) : Option _) := by
  unfold Call.hash
  simp only [← xof_id]
  generalize ((List.range k).mapM fun j => c.read s _ _ : Option _) = A
  generalize c.leave s _ _ = B
  by_cases g : inside [(c.P.work, c.work)] (s.reg c.T.fp) (24 + 16 * k) = true ∧
      inside c.rights.write (load s.mem (s.reg c.T.fp + 8 + 8 * (2 * k)) 8) (load s.mem (s.reg c.T.fp + 8 + 8 * (2 * k + 1)) 8) = true
  · simp only [guard, if_pos g]; cases A <;> cases B <;> rfl
  · simp only [guard, if_neg g]; cases A <;> rfl

end Small
