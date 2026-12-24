import Refine.PingoHelped.Proof.Keys
import Refine.Pingo.Witness.Keys
/-! # Plans, descriptions and strings that the text accepts -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo Refine.Pingo.Witness.Keys
open Refine.Pingo.Witness (Eats)
open List (ofFn range replicate)
open pingo (Keys)

/-- Six teams among 25 holders, a pair and a triangle on stock pieces, and plans of the other forms. -/
def teams : Plan := ⟨online[17]'(by decide), 5, false, [15, 240, 3840, 61440, 983040, 32505856], 0, 0⟩
def stock : Plan := ⟨online[2]'(by decide), 3, false, [3, 28], 0, 0⟩
/-- Each form has a valid plan, and the online lines of kinds 0, 1 and 2 have an admitted signer set with party 0. -/
theorem plans : (∃ x σ α, Plan.Online x ∧ x.line.kind = 1 ∧ x.IsOpen ∧ x.Admits σ α ∧ 0 ∈ σ) ∧
    (∃ x σ α, Plan.Online x ∧ x.line.kind = 2 ∧ x.line.stock ∧ x.Admits σ α ∧ 0 ∈ σ) ∧
    (∃ x σ, Plan.Online x ∧ x.line.kind = 0 ∧ x.line.estimates ≠ [] ∧ x.Admits σ [] ∧ 0 ∈ σ) ∧
    (∃ x, Plan.Online x ∧ x.closed) ∧ (∃ x, Plan.Ahead x) ∧ ∃ x, Plan.Dealt x := by
  refine ⟨⟨teams, [0, 1, 2, 3, 4, 8, 12, 16, 20], [0, 4, 8, 12, 16, 20], ?_⟩, ⟨stock, [0, 1, 2, 3, 4], [0, 2, 3], ?_⟩,
    ⟨⟨online[0]'(by decide), 3, false, [], 0, 0⟩, [0, 1, 2, 3, 4], ?_⟩, ⟨{ teams with closed := true }, ?_⟩,
    ⟨⟨aheadLines[0]'(by decide), 0, false, [], 0, 1⟩, ?_⟩, ⟨⟨dealtLines[0]'(by decide), 13, false, [], 1, 0⟩, ?_⟩⟩ <;>
  simp only [Plan.Online, Plan.Ahead, Plan.Dealt, Plan.Parted, Plan.IsOpen, Plan.Admits, Plan.CanBeActive] <;> decide +kernel

variable {x : Plan} (hv : x.Valid)
/-- Each party has keys of one repeated byte. -/
def allKeys (x : Plan) : Bytes := (range x.row.N).flatMap keysOf
def descOf (x : Plan) : Bytes := x.head ++ allKeys x
theorem keys_length (x : Plan) : (allKeys x).length = 4160 * x.row.N := by
  rw [allKeys, Rl.flat_length keysOf 4160 _ fun _ _ => List.length_replicate, List.length_range]
theorem keys_of (x : Plan) (j : ℕ) (h : j < x.row.N) : slice (allKeys x) 4160 j = keysOf j := by
  rw [allKeys, Rl.slice_flat keysOf 4160 (range x.row.N) j (by simpa using h) fun _ _ => List.length_replicate, List.getElem_range]
def recordOn (x : Plan) : Record :=
  ⟨didOf (descOf x), replicate 64 0, replicate 64 0, replicate 64 0, replicate 32 0, replicate x.steps 0, replicate 1536 0⟩
def certOn (x : Plan) : Bytes := replicate (4627 * x.row.N) 0
theorem record_length (x : Plan) : (recordText (recordOn x)).length = x.record := by
  have := (Kg.steps_le x).2
  simp only [recordText, recordOn, List.length_append, Rl.bits_length, List.length_replicate, didOf, Rl.hashed_length, Plan.record, Plan.part]
  omega
theorem record_eats (x : Plan) : Eats (within (recordText (recordOn x)) (recorded x)) [] (recordOn x) := fun s => by
  have z (n b : ℕ) (h : 0 < b) : ∀ v ∈ replicate n 0, v < b := fun v hv => List.eq_of_mem_replicate hv ▸ h
  have i : Eats image' (putBits (replicate 1536 23) (replicate 1536 0)) (replicate 1536 0) := by
    have l : (putBits (replicate 1536 23) (replicate 1536 0)).length = 4416 := Rl.bits_length ..
    have g := Rl.bits_back 1536 23 (replicate 1536 0) List.length_replicate (z _ _ (by norm_num))
    have q := z 1536 Common.q (by norm_num [Common.q])
    unfold image'
    generalize putBits (replicate 1536 23) (replicate 1536 0) = m at l g ⊢
    generalize getBits (replicate 1536 23) = G at g ⊢
    generalize replicate 1536 0 = w at g q ⊢
    exact (Eats.take l).bind1 ((Eats.orElse g).bind0 ((Eats.need q).bind0 (.pure _)))
  have j : Eats (take (x.steps * 10 / 8) >>= fun f => orElse .Malformed (getBits (replicate x.steps 10) f))
      (putBits (replicate x.steps 10) (replicate x.steps 0)) (replicate x.steps 0) :=
    (Eats.take ((Rl.bits_length ..).trans (Kg.steps_le x).2)).bind1
      (Eats.orElse (Rl.bits_back x.steps 10 _ List.length_replicate (z _ _ (by norm_num))))
  have b : recorded x = take 64 >>= fun a => take 64 >>= fun b => take 64 >>= fun c => take 64 >>= fun d => take 32 >>= fun e =>
      (take (x.steps * 10 / 8) >>= fun f => orElse .Malformed (getBits (replicate x.steps 10) f)) >>= fun g => image' >>= fun k =>
      done >>= fun _ => pure (⟨a, b, c, d, e, g, k⟩ : Record) := by
    unfold recorded
    generalize image' = p
    simp only [bind_assoc]
  have e : (recorded x (recordText (recordOn x))).run = some (.ok (recordOn x, [])) := by
    rw [b, recordText, show (recordOn x).steps.length = x.steps from List.length_replicate]
    exact Rl.seven (Rl.hashed_length ..) List.length_replicate List.length_replicate List.length_replicate List.length_replicate j i
  rw [Refine.Pingo.run_within, e]; rfl
def partyOn (x : Plan) : Keyed := ⟨x, replicate 64 0, replicate 64 0, hashed "pingo/key-id" (recordText (recordOn x)) 64, 0, fun _ => []⟩
def seedsOn (x : Plan) : Bytes := replicate (32 * (partyOn x).held.length) 0
def storedOn (x : Plan) : Bytes := two 0 ++ recordText (recordOn x) ++ seedsOn x ++ tagOf (partyOn x).kid 0 (seedsOn x)

include hv
theorem planned_eats : Eats planned x.head x := fun s => (oneHead _ x s).2 ⟨hv, rfl⟩
theorem desc_length : (descOf x).length < 2 ^ 31 := by
  have := hv.small.lists.1; have := hv.small.row
  have c : x.line.count ≤ 25 := by unfold Line.count Plan.row at *; split_ifs <;> omega
  have f (l : List ℕ) (k) : (l.flatMap (le k)).length = k * l.length := Rl.flat_length _ k l fun a _ => le_length k a
  rw [descOf, List.length_append, keys_length, Plan.head, Plan.fixed]
  simp only [List.length_append, f, Line.numbers, List.range_succ, List.range_zero]
  simp; omega
theorem set_up : Eats (setup crypto (descOf x)) [] (x, allKeys x) := by
  have := hv.small.row
  refine (Eats.within ((planned_eats hv).bind (Eats.take (keys_length x)).last)).bind0 ((Eats.need fun j hj => ⟨rfl, fun l hl => ?_⟩).bind0 (.pure _))
  have hj : j < x.row.N := hj
  have ne : (Fin.ofNat 256 j) ≠ .ofNat 256 l := fun e => by have := congrArg Fin.val e; simp only [Fin.ofNat] at this; omega
  rw [kemOf, kemOf, identityOf, identityOf, keys_of x j hj, keys_of x l (by omega), keysOf, keysOf, List.drop_replicate, List.drop_replicate,
    List.take_replicate, List.take_replicate]
  exact ⟨Refine.Pingo.Witness.Keys.apart _ _ (by norm_num) ne, Refine.Pingo.Witness.Keys.apart _ _ (by norm_num) ne⟩
theorem begins (seed fresh : Bytes) : ∃ y, Eats (begin crypto seed (didOf (descOf x)) 0 (descOf x) fresh) [] y ∧ y.1.k.x = x ∧ y.1.round = 1 := by
  have := hv.small.row
  have e : slice (allKeys x) 4160 0 = enrolled crypto seed := by
    rw [keys_of x 0 (by omega), keysOf, enrolled]; exact List.replicate_add 2592 1568 _
  have many {ι β : Type} (l : List ι) (f : ι → P β) (h : ∀ i, ∃ v, Eats (f i) [] v) : ∃ v, Eats (l.mapM f) [] v :=
    ⟨_, Eats.mapM0 l (fun i => (h i).choose) fun i _ => (h i).choose_spec⟩
  have last {β δ : Type} {p : P β} {f : β → δ} (h : ∃ v, Eats p [] v) : ∃ v, Eats (p >>= fun x => pure (f x)) [] (f v) := ⟨_, h.choose_spec.last⟩
  obtain ⟨v, h⟩ := last (many _ _ fun j => (last ⟨_, .orElse rfl⟩).elim fun _ h => ⟨_, h⟩)
  exact ⟨_, (set_up hv).bind0 ((Eats.need rfl).bind0 ((Eats.need ⟨by omega, e⟩).bind0 h)), rfl, rfl⟩
theorem verifies : Eats (verified crypto (descOf x) (recordText (recordOn x)) (certOn x)) [] (x, recordOn x) :=
  (set_up hv).bind0 ((Eats.need ⟨record_length x, List.length_replicate⟩).bind0 ((Eats.need fun _ _ => rfl).bind0
    ((record_eats x).bind0 ((Eats.need rfl).bind0 (.pure _)))))
theorem plan_of : Eats (planOf (descOf x)) [] x := fun s => by
  have := planned_eats hv (allKeys x)
  unfold planOf descOf
  generalize planned (x.head ++ allKeys x) = z at this
  cases (show z = some (.ok (x, allKeys x)) from this); rfl
theorem stored_length : (storedOn x).length < 2 ^ 31 := by
  have := (List.length_filter_le (·.testBit 0) x.seeded).trans hv.small.seeded.2.1
  have := Kg.record_le x
  simp only [storedOn, seedsOn, List.length_append, two_length, record_length, tagOf, Rl.hashed_length, List.length_replicate, Keyed.held, partyOn]
  omega
theorem heads_ok : ∃ y, (headed (descOf x) (storedOn x)).run = some (.ok y) := by
  have l := record_length x
  have p (m) : (planOf (descOf x) m).run = some (.ok (x, m)) := plan_of hv m
  unfold storedOn headed
  generalize tagOf _ _ _ = T
  generalize recordText (recordOn x) = R at l ⊢
  rw [run_bind, p, List.append_assoc]
  simp only [Option.bind_eq_bind, Option.bind_some]
  exact ⟨_, (Eats.num (n := 0) (by norm_num)).bind (Eats.take l).last _⟩
theorem loads_ok : (loaded crypto (descOf x) (partyOn x).kid 0 (certOn x) (storedOn x)).run = some (.ok ((recordOn x,
    { partyOn x with seed := fun H => slice (seedsOn x) 32 ((partyOn x).held.idxOf H) }), [])) := by
  have := hv.small.row
  have l := record_length x
  have v := verifies hv
  have p (m) : (planOf (descOf x) m).run = some (.ok (x, m)) := plan_of hv m
  have lt : (tagOf (partyOn x).kid 0 (seedsOn x)).length = 32 := Rl.hashed_length ..
  have ls : (seedsOn x).length = 32 * (partyOn x).held.length := List.length_replicate
  have e : (storedOn x).length - (x.record + 34) = (seedsOn x).length := by
    simp only [storedOn, List.length_append, two_length, record_length, lt]; omega
  unfold loaded
  rw [run_bind, run_get]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, p]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [e, storedOn, List.append_assoc, List.append_assoc, ← List.append_nil (two _ ++ _)]
  unfold partyOn at *
  generalize seedsOn x = S at *
  generalize recordText (recordOn x) = R at *
  refine (Eats.num (by norm_num)).bind ((Eats.take l).bind ((Eats.take rfl).bind ((Eats.need rfl).bind0
    ((show Eats (underKid _ _ _) [] _ from (Eats.need rfl).bind0 v).bind0 ((Eats.take lt).bind1 ((Eats.need rfl).bind0 ?_)))))) []
  exact (Eats.need (show 0 < x.row.N by omega)).bind0 ((Eats.need ls).bind0 (.pure _))
omit hv in
/-- Messages of zeros with the lengths of round 1. -/
theorem forwards (x : Plan) : ∃ m y, (forwarded x 0 m []).run = some (.ok y) ∧ m.length = x.row.N ∧
    ∀ b ∈ m, b.length ≤ 64 + x.row.N * (1600 + 32 * x.seeded.length) := by
  let one (i j : ℕ) : Bytes := if j ≠ i then replicate (1600 + 32 * Kg.dealtTo x i j) 0 else []
  let m := (range x.row.N).map fun i => replicate 64 0 ++ (range x.row.N).flatMap (one i)
  have lm : m.length = x.row.N := by simp [m]
  have e := (Eats.need (e := .Refused) (And.intro lm (show 0 < 5 by norm_num))).bind0 (f := fun _ => (range x.row.N).mapM
      (fun i => Kg.sorted x 0 m[i]! i) >>= fun y => pure ((range x.row.N).map fun j => y.flatMap (·.1) ++ y.flatMap (·.2[j]!)))
    (Eats.mapM0 _ (fun i => (replicate 64 0, (range x.row.N).map (one i))) fun i hi => by
      rw [getElem!_pos m i (by simpa [lm] using hi)]
      simp only [m, List.getElem_map, List.getElem_range]
      refine Eats.within ((Eats.take List.length_replicate).bind (Eats.mapM _ (one i) (one i) fun j _ => ?_).last)
      simp only [one]
      by_cases c : j = i
      · simp only [c, ne_eq, not_true, false_and, if_false]; exact .pure _
      · rw [if_pos c, if_pos ⟨c, by norm_num⟩, if_pos trivial]; exact .take List.length_replicate).last []
  refine ⟨m, _, e, lm, fun b hb => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
  rw [List.length_append, List.length_replicate, List.length_flatMap]
  refine Nat.add_le_add_left ((List.sum_le_card_nsmul _ (1600 + 32 * x.seeded.length) fun n hn => ?_).trans (by simp)) _
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
  have : Kg.dealtTo x i j ≤ x.seeded.length := List.length_filter_le ..
  simp only [one]; split <;> simp; omega

end Refine.PingoHelped.Witness
