import Gyre.Async.Quantum.Proof.Hashed.DoomGround
import Gyre.Async.Quantum.Proof.Hashed.KeepProc
open Gyre.Async.Digests Common
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Dealing Classical
variable {L : Type} [Field L] [Algebra Fq L]
theorem singled (lifting : Lifting L) (lifts : Lifts L) : Singled L := by
  intro S h a b d d' y z ha hb e _
  have k := lifting S h
  have same (lf : Leaf ℕ (V L)) : Hidden S.p (Digests.digest S.p lf) ↔ Hidden S.p lf := by
    unfold Digests.digest
    split_ifs <;> rfl
  by_cases h1 : Hidden S.p a
  swap
  · have h2 : ¬ Hidden S.p b := fun h2 => h1 ((same a).1 (e ▸ (same b).2 h2))
    rwa [Digests.digest, Digests.digest, if_neg h1, if_neg h2] at e
  have h2 : Hidden S.p b := (same b).1 (e ▸ (same a).2 h1)
  rw [Digests.digest, Digests.digest, if_pos h1, if_pos h2] at e
  have hR := k.reach _ le_rfl
  have inv := inv_reach k.good hR
  have src {lf d y} (m : (In.leaf lf d, y) ∈ S.D) (hid : Hidden S.p lf) : ∃ x ∈ (S.O.state S.last).procs,
      lf.sid.party lf.i = some x.party ∧ ∃ keys Hd, .dealt lf.sid keys Hd ∈ x.mem ∧ Hd.b = lf.b ∧
        lf.part = if lf.h = 0 then (keyOf keys lf.l).headD 0 else S.c.evalAt lf.sid.f (keyOf keys lf.l) lf.h := by
    obtain ⟨x, hx, Hd, key, item, hm, w, hl, e', -⟩ := (lifts S h).2.2.1 lf d y m hid
    have hx' : S.O.proc x ∈ (S.O.state S.last).procs := List.mem_map_of_mem hx
    obtain ⟨j, sh, keys, hj, hd, rfl, -⟩ : MadeOk S.c₁ (S.O.proc x) lf.sid lf.l (.deal (S.O.hd Hd) key item) :=
      inv.facts _ hx' _ (List.mem_map_of_mem (f := S.O.fact x.party) hm)
    obtain ⟨w1, w2, w3⟩ : w.b = Hd.b ∧ w.i = positionOf x lf.sid ∧
        w.part = if w.h = 0 then (keyOf keys lf.l).headD 0 else S.c.evalAt lf.sid.f (keyOf keys lf.l) w.h := by
      rcases List.mem_append.1 hl with k | k
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 k
        exact ⟨rfl, rfl, (if_neg (Nat.ne_of_gt (members_bounds hn).1)).symm⟩
      · cases List.mem_singleton.1 k
        exact ⟨rfl, rfl, rfl⟩
    have posn : positionOf x lf.sid = j := by
      have : Keep.Inj S.O := Keep.inj_of k.rel
      rw [positionOf, ← Keep.joinedAt_proc (O := S.O)]
      cases e2 : (S.O.proc x).joinedAt lf.sid with
      | none => exact absurd (List.findSome?_eq_none_iff.1 e2 _ hj) (by simp)
      | some w => exact ((inv.once _ hx').2 _ _ _ _ _ (Dealing.joinedAt_mem e2) hj).1
    refine ⟨_, hx', ?_, keys, _, hd, ((congrArg Leaf.b e').trans w1).symm, ?_⟩
    · rw [(congrArg Leaf.i e').trans w2, posn]
      exact (inv.facts _ hx' _ hj).1
    · rw [show lf.h = w.h from (congrArg Leaf.h e' :)]
      exact (congrArg Leaf.part e').trans w3
  obtain ⟨x, hx, p1, ks, H1, d1, b1, v1⟩ := src ha h1
  obtain ⟨x', hx', p2, ks', H2, d2, b2, v2⟩ := src hb h2
  obtain ⟨_, _, _, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _, _, _⟩ := b
  cases e
  obtain ⟨rfl, -⟩ := S.c₁.always_oneDealing k.good _ hR x hx x' hx' (Option.some.inj (p1.symm.trans p2)) _ _ _ _ _ d1 d2
    (b1.trans b2.symm)
  exact congrArg (fun u => (⟨_, _, _, _, _, u, _⟩ : Leaf ℕ (V L))) (v1.trans v2.symm)
end Gyre.Async.Hashed.Doom
