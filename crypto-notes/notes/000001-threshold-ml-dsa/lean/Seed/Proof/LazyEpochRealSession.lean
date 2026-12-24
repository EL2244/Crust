import Seed.Statement.LazyEpochReal
import Seed.Proof.LazyEpochRealTools
import Seed.Proof.LazySigned
import Seed.Proof.LazyTimelock
/-! # The session on expanded secrets, with its state kept, and the sender's answers -/
noncomputable section
namespace Seed.Lz.ER
open Classical Common Function Finset Seed.Keys Seed.KeysSim Seed.EpochReal.World Seed.Session.Real
variable {w : EpochReal.World}

abbrev Out (w : EpochReal.World) := w.S × Zp × w.Root ⊕ w.O
/-- What is read at the start: the seeds of phase keys, KEM seeds, secrets and signing seeds, and what gives them. -/
abbrev Start (w : EpochReal.World) :=
  (w.Pr → w.Ss) × ((w.Pr ⊕ w.P → w.Sd) × (w.P → w.K) × (w.Pr ⊕ w.P → w.Ss)) × (w.Pr → w.Gs) × (w.P → w.Lg)
def start (y : w.Seeds) : Start w :=
  (y.1, ((expand y.2).1.1.1, (expand y.2).1.1.2.1, (expand y.2).2), y.2.2.1, y.2.2.2.1)
theorem k_start : Knows w.seedCells (3 * Fintype.card (w.Pr ⊕ w.P)) start := by
  have h1 : ∀ π, Knows w.seedCells (1 + (1 + 1)) fun y => (y.1 π, y.2.2.1 π, y.2.2.2.2.pre (w.seed.attempt π)
      (w.seed.point π) (y.2.2.1 π)) := fun π => ((knows_one w.Ss).row π).fst.pair
    (((knows_one w.Gs).row π).fst.snd.bind (f := fun g (y : w.SeedDraws) =>
      (g, y.2.2.2.pre (w.seed.attempt π) (w.seed.point π) g))
      fun g => (((((knows_one (w.Sd × w.Ss)).row g).row _).row _).fst.of _).snd.snd.snd.map (g, ·)).snd
  have h2 : ∀ a, Knows w.seedCells (1 + (1 + 1)) fun y => (y.2.1.2 (.inr a), y.2.2.2.1 a,
      y.2.2.2.2.lasting (y.2.2.2.1 a)) := fun a => ((knows_one w.Ss).row (Sum.inr a)).snd.fst.snd.pair
    (((knows_one w.Lg).row a).fst.snd.snd.bind (f := fun l (y : w.SeedDraws) => (l, y.2.2.2.lasting l))
      fun l => (((knows_one (w.Sd × w.K)).row l).snd.snd.of _).snd.snd.snd.map (l, ·)).snd
  refine (((knows_all h1).pair (knows_all h2)).of_fixes fun y y' e => ?_).mono (by rw [Fintype.card_sum]; omega)
  have e1 := fun π => congrFun (congrArg Prod.fst e) π
  have e2 := fun a => congrFun (congrArg Prod.snd e) a
  simp only [Prod.mk.injEq] at e1 e2
  simp only [start, expand, Prod.mk.injEq]
  refine ⟨funext fun π => (e1 π).1, ⟨funext fun a => ?_, funext fun a => ?_, funext fun a => ?_⟩,
    funext fun π => (e1 π).2.1, funext fun a => (e2 a).2.1⟩
  · rcases a with π | a
    exacts [congrArg Prod.fst (e1 π).2.2, congrArg Prod.fst (e2 a).2.2]
  · exact congrArg Prod.snd (e2 a).2.2
  · rcases a with π | a
    exacts [congrArg Prod.snd (e1 π).2.2, (e2 a).1]

/-- The expanded draws, with the seeds of processes that were read. -/
abbrev grown (u : Start w) (d : w.SeedDraws) := expand (d.1, u.2.2.1, u.2.2.2, d.2.2.2)
abbrev frame (u : Start w) (d : w.SeedDraws) :=
  Session.Real.World.fr (w := w.seed) ((u.2.1.1, u.2.1.2.1, (grown u d).1.1.2.2), onSeeds w.kem)
/-- The session's state and the outside messages that were signed. -/
abbrev Kept (w : EpochReal.World) := Session.Real.State w.seed w.Dg × List (w.P × Out w)
variable (pk : w.Pr → w.VK) (real : Bool)
def keptOf (d : w.SeedDraws) (xs : List w.SeedCall) : Kept w :=
  ((sState (signing pk) w.kem (expand d) (xs.filterMap XCall.signed?)).to w.seed, said (xs.filterMap XCall.signed?))
/-- The session's answer from the kept state. -/
def xKept (u : Start w) (d : w.SeedDraws) : (x : w.SeedCall) → Kept w → x.Reply w.Y w.Ss × Kept w
  | .signed x, s => let vk := keysOf (signing pk) u.2.1.2.2; let σ := s.1.to (frame u d)
    (sReply (signing pk) vk (frame u d) real (grown u d).1.2 σ u.2.1.2.2 s.2
      ((asked (signing pk) vk (frame u d) (grown u d).1.2 σ x).map fun r => signWith (signing pk) u.2.1.2.2 r.1 r.2) x,
      (sStep (signing pk) vk (frame u d) (grown u d).1.2 σ x).to w.seed, said [x] ++ s.2)
  | .pre a i g, s => (d.2.2.2.pre a i g, s)
  | .lasting l, s => (d.2.2.2.lasting l, s)
  | .coins r i g j t, s => ((d.2.2.2.post r i g).1 j t, s)
  | .part r i g, s => ((d.2.2.2.post r i g).2, s)
  | .processSeed π, s => (if π ∈ s.1.book.exposed then some (u.2.2.1 π) else none, s)
  | .longTerm a, s => (if a ∈ s.1.book.corrupt then some (u.2.2.2 a) else none, s)
theorem xKept_eq (y : w.Seeds) (xs : List w.SeedCall) (x : w.SeedCall) :
    xKept pk real (start y) y.2 x (keptOf pk y.2 xs) =
      (xAnswer (signing pk) real w.kem y.2 xs x, keptOf pk y.2 (x :: xs)) := by
  cases x with
  | signed x => exact Prod.ext rfl (Prod.ext rfl (by cases x <;> rfl))
  | _ => rfl
theorem keptOf_nil (d : w.SeedDraws) : keptOf pk d [] = ({}, []) := rfl
/-- What the session has left reads no cell. -/
def leftKept (r : w.Run) (s : Kept w) : Left w.R :=
  let kept := Session.Real.kept (Y := w.Y) (Classical.arbitrary _) s.1 r
  (parties r \ Session.dom (p := w.p) r.1 r.2, fun j => ((kept j).map tails).getD
    (((s.1.record r).map fun D => tails fun v => (column s.1 r D 0 j v).1.2).getD 0),
    {j ∈ parties r | (kept j).isSome})
theorem left_eq (r : w.Run) (d : w.SeedDraws) (xs : List w.SeedCall) : left r pk d xs = leftKept r (keptOf pk d xs) :=
  rfl

def isRound (x : w.SeedCall) : Bool := x matches .signed (.round ..)
theorem c_post (r i g j t) : Knows w.seedCells 1 fun y => (y.2.2.2.2.post r i g).1 j t :=
  (((((((knows_one w.Cn).row t).row j).fst.row g).row i).row r).fst.snd.of _).snd.snd.snd.snd
theorem c_part (r i g) : Knows w.seedCells 1 fun y => (y.2.2.2.2.post r i g).2 :=
  (((((knows_one _).snd.row g).row i).row r).fst.snd.of _).snd.snd.snd.snd
theorem entries (u : Start w) : Entries1 w.seedCells fun y => (grown u y.2).1.2 := by
  have h : Entries1 w.seedCells fun y => y.2.1.1.2 := by
    have e := (entries1 (w := w.seed) (Dg := w.Dg) (Y := w.Y)).both (c' := secretCells w.seed)
      (c'' := .table (w.Pr ⊕ w.P) (.one w.Ss))
    exact ⟨fun a => (e.hash a).fst.snd, fun r i => (e.part r i).fst.snd, fun r i => (e.blind r i).fst.snd,
      fun r v j h κ => (e.key r v j h κ).fst.snd, fun r v j h κ => (e.pad r v j h κ).fst.snd,
      fun r i j κ => (e.stream r i j κ).fst.snd, fun r i a => (e.weigh r i a).fst.snd,
      fun r a y => (e.seed r a y).fst.snd, fun r a => (e.freshSeed r a).fst.snd, fun r v => (e.freshTail r v).fst.snd⟩
  refine { h with part := fun r i => ?_, blind := fun r i => ?_ } <;> simp only [grown, expand] <;>
    rcases ownerAt r i with _ | π
  exacts [h.part r i, (c_part r i (u.2.2.1 π)).map (·.1), h.blind r i, (c_part r i (u.2.2.1 π)).map (·.2)]
theorem c_coins (u : Start w) (r i j b) : Knows w.seedCells 1 fun y => (grown u y.2).1.1.2.2 r i j b := by
  simp only [grown, expand]
  rcases ownerAt r i with _ | π
  exacts [(secret_coins r i j b).fst.fst.fst.snd, c_post r i (u.2.2.1 π) j b]
theorem k_xKept (u : Start w) (x : w.SeedCall) (s : Kept w) :
    Knows w.seedCells (cost isRound (64 * square Zp w.V) 4 x) fun y => xKept pk real u y.2 x s := by
  cases x with
  | signed x =>
    exact ((k_parts' (signing pk) (entries u) (c_coins u) u.2.1.1 u.2.1.2.1 (onSeeds w.kem) s.1
      (keysOf (signing pk) u.2.1.2.2) real u.2.1.2.2 s.2 x).map fun a => (a.2.2.1 (a.2.1.map fun r =>
        signWith (signing pk) u.2.1.2.2 r.1 r.2), a.2.2.2, said [x] ++ s.2)).mono (by cases x <;> exact le_rfl)
  | pre a i g =>
    exact ((((((knows_one (w.Sd × w.Ss)).row g).row i).row a).fst.of _).snd.snd.snd.snd.map (·, s)).mono
      (show 1 ≤ 4 by omega)
  | lasting l =>
    exact ((((knows_one (w.Sd × w.K)).row l).snd.snd.of _).snd.snd.snd.snd.map (·, s)).mono (show 1 ≤ 4 by omega)
  | coins r i g j t => exact ((c_post r i g j t).map (·, s)).mono (show 1 ≤ 4 by omega)
  | part r i g => exact ((c_part r i g).map (·, s)).mono (show 1 ≤ 4 by omega)
  | _ => exact knows_const _

theorem sealAt_eq (a h) {x : Timelock.Call w.Lb w.C} (hx : x ≠ .start) : ∃ b c t h', ∃ u : Timelock.Word → _,
    ∀ s, sealAt w.keys.kem s a h x = (Timelock.answer w.keys.kem b c t (u s.1) s.2.1 s.2.2 h x, h') := by
  let ek := (((secret (a.getD 0).1).map (w.keys.kem.keyOf (rho (a.getD 0).2))).map (·.1)).getD 0
  refine ⟨(a.getD 0).1, (a.getD 0).2, ek.2, if (secret (a.getD 0).1).isSome then x.step h else h,
    w.keys.kem.encaps ek, fun s => ?_⟩
  cases x <;> first | exact absurd rfl hx | simp only [sealAt, ek]
theorem k_sealBy (m β a h x) : Knows w.sealedCells 5 fun s => sealAt w.keys.kem (m, β, s.2.2) a h x := by
  have hT : Tabled w.sealedCells fun s => s.2.2 := tabled.snd.snd
  by_cases hx : x = .start
  · subst hx
    exact knows_const ((0, none), h)
  obtain ⟨b, c, t, h', u, e⟩ := sealAt_eq (w := w) a h hx
  simp only [e]
  exact (knows_answer w.keys.kem hT b c t (u m) β h x).map fun r => (r, h')
/-- The sender's and the readers' answers read seven cells at most. -/
theorem k_sealAt (a h x) : Knows w.sealedCells 7 fun s => sealAt w.keys.kem s a h x := by
  have e1 : Knows w.sealedCells 1 fun s => s.1 := (knows_one Timelock.Word).fst
  have e2 : Knows w.sealedCells 1 fun s => s.2.1 := (knows_one Bool).fst.snd
  have k := fun m β => k_sealBy (w := w) m β a h x
  generalize sealAt w.keys.kem = g at k ⊢
  exact e1.bind (f := fun m s => g (m, s.2) a h x) fun m => e2.bind (f := fun β s => g (m, β, s.2.2) a h x) (k m)
end Seed.Lz.ER
