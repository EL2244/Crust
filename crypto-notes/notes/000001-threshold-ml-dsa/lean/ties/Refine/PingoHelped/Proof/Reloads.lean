import Refine.PingoHelped.Statement.Whole
import Refine.PingoHelped.Proof.Plans
import Refine.Pingo.Proof.Rounds
/-! # The string of round 5 loads -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open Refine.Pingo.Witness (Eats)
namespace Rl
open Refine.Pingo.Rl

/-- The fields have their lengths and ranges, on a plan with n steps. -/
structure Formed (n : ℕ) (y : Record) : Prop where
  (did : y.did.length = 64) (sid : y.sid.length = 64) (lst : y.lst.length = 64) (salt : y.salt.length = 64) (rho : y.rho.length = 32)
  (steps : y.steps.length = n ∧ ∀ v ∈ y.steps, v < 1024) (t : y.t.length = 1536 ∧ ∀ v ∈ y.t, v < Common.q)

theorem formed_of {a b c d e : Bytes} (n : ℕ) (f : ℕ → ℕ) (g : Common.Vec 6 Fq) (ha : a.length = 64) (hb : b.length = 64) (hc : c.length = 64)
    (hd : d.length = 64) (he : e.length = 32) : Formed n ⟨a, b, c, d, e, (range n).map fun c => f c % 1024, ofFn fun c => (g c).val⟩ := by
  have b := And.intro (fn_length g) (fn_lt g)
  generalize (ofFn fun c => (g c).val) = w at b ⊢
  exact ⟨ha, hb, hc, hd, he, ⟨by simp, fun v hv => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hv; exact Nat.mod_lt _ (by norm_num)⟩, b⟩
theorem steps_bytes (x : Plan) : (x.steps * 10 + 7) / 8 = x.steps * 10 / 8 := by unfold Plan.steps; split <;> omega
theorem Formed.length {x : Plan} {y} (h : Formed x.steps y) : (recordText y).length = x.record := by
  simp only [recordText, List.length_append, h.did, h.sid, h.lst, h.salt, h.rho, bits_length, h.steps.1, steps_bytes, Plan.record, Plan.part]
  omega
theorem Formed.read {x : Plan} {y} (h : Formed x.steps y) : Eats (within (recordText y) (recorded x)) [] y := fun s => by
  have q : Common.q < 2 ^ 23 := by norm_num [Common.q]
  have i : Eats image' (putBits (.replicate 1536 23) y.t) y.t := by
    have l : (putBits (.replicate 1536 23) y.t).length = 4416 := bits_length ..
    have g := bits_back 1536 23 y.t h.t.1 fun v hv => (h.t.2 v hv).trans q
    unfold image'
    generalize putBits (.replicate 1536 23) y.t = m at l g ⊢
    generalize getBits (.replicate 1536 23) = G at g ⊢
    exact (Eats.take l).bind1 ((Eats.orElse g).bind0 ((Eats.need h.t.2).bind0 (.pure _)))
  have j : Eats (take (x.steps * 10 / 8) >>= fun f => orElse .Malformed (getBits (.replicate x.steps 10) f))
      (putBits (.replicate x.steps 10) y.steps) y.steps :=
    (Eats.take ((bits_length ..).trans (steps_bytes x))).bind1 (Eats.orElse (bits_back _ 10 y.steps h.steps.1 h.steps.2))
  have b : recorded x = take 64 >>= fun a => take 64 >>= fun b => take 64 >>= fun c => take 64 >>= fun d => take 32 >>= fun e =>
      (take (x.steps * 10 / 8) >>= fun f => orElse .Malformed (getBits (.replicate x.steps 10) f)) >>= fun g => image' >>= fun k =>
      done >>= fun _ => pure (⟨a, b, c, d, e, g, k⟩ : Record) := by
    unfold recorded
    generalize image' = p
    simp only [bind_assoc]
  have e : (recorded x (recordText y)).run = some (.ok (y, [])) := by
    rw [b, recordText, h.steps.1]; exact seven h.did h.sid h.lst h.salt h.rho j i
  rw [run_within, e]; rfl

theorem plan_eats {desc x s} (h : (planned desc).run = some (.ok (x, s))) : Eats (planOf desc) [] x := fun m => by
  have : planned desc = some (.ok (x, s)) := h
  unfold planOf
  rw [this]; rfl
theorem setup_eats {C desc x keys} (h : (setup C desc []).run = some (.ok ((x, keys), []))) :
    Eats (setup C desc) [] (x, keys) ∧ Eats (planOf desc) [] x ∧ x.Valid := by
  unfold setup at h ⊢
  obtain ⟨⟨⟨x', keys'⟩, t⟩, e, h⟩ := Rd.inv h
  obtain ⟨_, c, h⟩ := Rd.inv h
  rw [run_pure] at h
  obtain ⟨rfl, rfl⟩ : x' = x ∧ keys' = keys := Prod.mk.inj (congrArg Prod.fst (Except.ok.inj (Option.some.inj h)))
  have c' : ∀ j < x'.row.N, C.valid (kemOf keys' j) ∧ ∀ l < j, kemOf keys' j ≠ kemOf keys' l ∧ identityOf keys' j ≠ identityOf keys' l := by
    by_contra n
    rw [run_need, if_neg n] at c
    cases c
  rw [run_within] at e
  obtain ⟨_ | v, q, e⟩ := Option.map_eq_some_iff.1 e
  · cases e
  dsimp only at e
  have z : v.2 = [] := by
    by_contra n
    rw [if_neg n] at e
    cases e
  rw [if_pos z] at e
  have ev : v.1 = (x', keys') := congrArg Prod.fst (Except.ok.inj e)
  have w : Eats (within desc do let x ← planned; pure (x, ← take (4160 * x.row.N))) [] (x', keys') := fun s => by
    rw [run_within, q, Option.map_some]; dsimp only; rw [if_pos z, ev]; rfl
  obtain ⟨p, hp, q⟩ := Rd.inv q
  obtain ⟨_, -, q⟩ := Rd.inv q
  rw [run_pure] at q
  obtain rfl : p.1 = x' := congrArg (·.1.1) (Except.ok.inj (Option.some.inj q)) |>.trans (congrArg Prod.fst ev)
  exact ⟨w.bind0 ((Eats.need c').bind0 (.pure _)), plan_eats hp, ((oneHead _ _ _).1 hp).1⟩

theorem verified_eats {C desc x keys y} {cert : Bytes} (hs : Eats (setup C desc) [] (x, keys)) (hy : Formed x.steps y) (hd : y.did = didOf desc)
    (hc : cert.length = 4627 * x.row.N)
    (hv : ∀ j < x.row.N, C.verify (identityOf keys j) context (hashed "pingo/key-id" (recordText y) 64 ++ two j) (slice cert 4627 j)) :
    Eats (verified C desc (recordText y) cert) [] (x, y) :=
  hs.bind0 ((Eats.need ⟨hy.length, hc⟩).bind0 ((Eats.need hv).bind0 (hy.read.bind0 ((Eats.need hd).bind0 (.pure _)))))

theorem loaded_ok {C desc y} {cert : Bytes} (k : Keyed) (hp : Eats (planOf desc) [] k.x) (hv : Eats (verified C desc (recordText y) cert) [] (k.x, y))
    (hy : Formed k.x.steps y) (hi : k.i < k.x.row.N) (hN : k.x.row.N < 2 ^ 16) (hl : ∀ H ∈ k.held, (k.seed H).length = 32) :
    let seeds := k.held.flatMap k.seed
    (loaded C desc (hashed "pingo/key-id" (recordText y) 64) k.i cert (two k.i ++ recordText y ++ seeds ++ tagOf (hashed "pingo/key-id" (recordText y) 64) k.i seeds)).run = some (.ok ((y,
      ⟨k.x, y.sid, y.salt, hashed "pingo/key-id" (recordText y) 64, k.i, fun H => slice seeds 32 (k.held.idxOf H)⟩), [])) := by
  intro seeds
  have ls : seeds.length = 32 * k.held.length := flat_length _ _ _ hl
  have lt : (tagOf (hashed "pingo/key-id" (recordText y) 64) k.i seeds).length = 32 := hashed_length ..
  unfold loaded
  rw [run_bind, run_get]
  simp only [Option.bind_eq_bind, Option.bind_some]
  generalize e : two k.i ++ recordText y ++ seeds ++ tagOf (hashed "pingo/key-id" (recordText y) 64) k.i seeds = m
  have lm : seeds.length = m.length - (k.x.record + 34) := by
    rw [← e]; simp only [List.length_append, two_length, hy.length, lt]; omega
  generalize m.length = n at lm ⊢
  rw [← e, List.append_assoc, List.append_assoc, ← List.append_nil (two _ ++ _)]
  refine hp.bind0 ((Eats.num (hi.trans hN)).bind ((Eats.take hy.length).bind ?_)) []
  refine (Eats.take (m := seeds) lm).bind ((Eats.need rfl).bind0 ((show Eats (Refine.Pingo.underKid _ _ _) [] _ from (Eats.need rfl).bind0 hv).bind0
    ((Eats.take lt).bind1 ((Eats.need rfl).bind0 ((Eats.need hi).bind0 ?_)))))
  exact (Eats.need ls).bind0 (.pure _)
end Rl

theorem reloads : Reloads := by
  intro C s desc msg rest record stored sig cert hs hd hi h1 h2 h3 hl hc hn hv
  obtain ⟨hs, hp, val⟩ := Rl.setup_eats hs
  have hN := val.small.row
  have y : Yields (s.certify C) fun r => ∃ y : Record, Rl.Formed s.k.x.steps y ∧ y.did = s.did ∧ y.sid = s.k.sid ∧ y.salt = s.k.salt ∧
      r.1 = recordText y ∧ r.2.1 = two s.k.i ++ recordText y ++ s.k.held.flatMap s.k.seed ++
        tagOf (hashed "pingo/key-id" (recordText y) 64) s.k.i (s.k.held.flatMap s.k.seed) := by
    unfold Run.certify
    exact .bind fun y => .bind fun _ => .bind fun _ => .pure ⟨_, Rl.formed_of _ _ _ ((congrArg _ hd).trans (Refine.Pingo.Rl.hashed_length ..)) h1
      (Refine.Pingo.Rl.hashed_length ..) h2 h3, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨x, hx, e0, e1, e2, rfl, rfl⟩ := y _ _ hc
  refine ⟨x, _, Rl.loaded_ok s.k hp (Rl.verified_eats hs hx (e0.trans hd) hn hv) hx hi (by omega) hl, rfl, rfl, rfl, e1, e2, fun H hH => ?_⟩
  have hH : H ∈ s.k.held := hH
  have := List.idxOf_lt_length_of_mem hH
  exact (Refine.Pingo.Rl.slice_flat _ 32 _ _ this hl).trans (by rw [List.getElem_idxOf])

end Refine.PingoHelped
