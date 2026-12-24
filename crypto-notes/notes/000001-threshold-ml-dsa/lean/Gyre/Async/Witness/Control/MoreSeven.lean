import Gyre.Async.Proof.Model.DealingWit

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

theorem inv14_spec : ∀ k : ℕ, k < 15 → 1 ≤ k →
    (k : ZMod 101) * (((invTable ++ [70, 65]).getD k 0 : ℕ) : ZMod 101) = 1 := by
  decide +kernel

def ctxSeven : Ctx Z Z ℕ := { ctxFrom 5 with
  I := ⟨14, fun k => ((invTable ++ [70, 65]).getD k 0 : ℕ), fun k h1 h2 => inv14_spec k (Nat.lt_succ_of_le h2) h1⟩ }

theorem goodSeven : ctxSeven.Good := { goodFrom 5 with }

def sevenSid : Sd :=
  ⟨⟨0, .keygen, ⟨[0, 1, 2, 3, 4, 5, 6], 2, 5⟩, 5, 1, [some 0, some 1, some 2, some 3, some 10, some 11, some 12]⟩, []⟩

def keysSeven (a : ℕ) : List (List Z) :=
  [1, 2, 3, 4, 5, 6, 7].map fun l : ℕ => [((7 * a + l + 1 : ℕ) : Z), ((a + 3 * l : ℕ) : Z), ((2 * a + 5 * l : ℕ) : Z)]

def fiveHd : Header ℕ Z := bend (ctxSeven.mkHeader sevenSid 5 [] [1, 2] (keysSeven 5) []) 7

def saysSeven (σ : St) (j : ℕ) : Stmt ℕ Z :=
  saidBy sevenSid 1 j 1 (([0, 1, 2, 3].map fun a => some ⟨hdOf σ sevenSid 1 a, true, true⟩) ++
    [some ⟨fiveHd, true, true⟩, none, none])

def sevenPhases : List (St → List Ac) :=
  [joinBy sevenSid [0, 1, 2, 3],
    fun _ => [0, 1, 2, 3].flatMap fun a => [dl a (.deal sevenSid 1 (keysSeven a) [6, 7]),
      .inject a 5 (.frame ⟨sevenSid, 5, 10, a + 1, a, .deal fiveHd (Ctx.keyOf (keysSeven 5) (a + 1))
        (ctxSeven.mkItem sevenSid 5 [] [1, 2] (keysSeven 5) [] (a + 1))⟩)],
    fun σ => [0, 1, 2, 3].flatMap fun a => ([6, 7].map fun j => sentBy sevenSid j a (.stmt (saysSeven σ j))) ++
      testBy σ sevenSid 1 a ([1, 2, 3, 4, 5].erase (a + 1)),
    fun _ => [0, 1, 2, 3].flatMap fun a => [1, 2, 3, 4].map fun i => dl a (.ask sevenSid 1 i),
    fun _ => [0, 1, 2, 3].flatMap fun a => [1, 2, 3, 4].map fun h => dl a (.answer sevenSid 1 h),
    fun _ => [0, 1, 2, 3].flatMap fun a =>
      ([1, 2, 3, 4].map fun i => dl a (.forward sevenSid 1 i 5)) ++ [dl a (.state sevenSid 1)],
    fun σ =>
      let e : Entry ℕ Z := .deal sevenSid 1 (lastOf σ sevenSid 1 [1, 2, 3, 4] ++ [(6, saysSeven σ 6)])
      ([0, 1, 2].flatMap fun a => [.read a 0 e, .loc a (.echo sevenSid (.deal 1))]) ++
        [sentBy sevenSid 6 0 (.echo e), sentBy sevenSid 7 0 (.echo e)],
    fun _ => [.loc 0 (.hold sevenSid (.deal 1)),
      sentBy sevenSid 7 0 (.complaint 5 1 ((Ctx.rootOf fiveHd 7).take 3)), dl 0 (.confirm sevenSid 1 5 7)]]

theorem neverFails_needs_sender : ctxSeven.Fails (Faults.only .frameAnySender) ctxSeven.NeverFails :=
  fails_of_run goodSeven (preFrom 5) (ps := sevenPhases) (t := fun σ => someB σ (· = .failed sevenSid 1 5 4))
    (by rw [playK_steps]; decide +kernel) fun σ h hN => by
      obtain ⟨y, hy, e⟩ := someB_sound h
      exact absurd (hN.1 _ _ _ _ (of_decide_eq_true e ▸ hy)).1 (by decide)

end BoxD

end Gyre.Async
