import Graupel.Flat.Proof.Agree.Defs
/-! # Flat Graupel, from pads to sums: parties that send on one input agree on all earlier data -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common
open Graupel.Flat.Record
variable {E : Evaluator} {G : Ground E} {s : Record E} {k k' : Party} {S S' : Story E} {m : Masked}

theorem Good.told (a : G.Good s k S) (h : 3 ≤ S.rank) : s.Told G.F G.top G.table S.x S.first.view S.second.view S.μ S.r S.o :=
  ⟨_, (a.first (by omega)).2.2, (a.second h).2.1⟩
theorem Good.pinned (a : G.Good s k S) (h : m.rank ≤ S.rank) : s.Pinned G.F G.top G.table m (S.ctx m) S.x := by
  cases m
  · exact pinned_fix
  · exact ⟨(a.first h).1, _, _, (a.first h).2.2⟩
  · exact ⟨(a.second h).1, _, _, _, _, a.told h⟩
  all_goals obtain ⟨-, -, -, _, _, -, -, -, b, e, c, d, -⟩ := a.third h
  · exact ⟨c, _, _, _, _, _, _, a.told (le_of_lt h), b⟩
  · exact ⟨d, _, _, _, _, _, _, a.told (le_of_lt h), e ▸ b⟩
theorem Good.mem (a : G.Good s k S) : k ∈ S.x.signers \ G.C := a.born.signers ▸ a.born.mem
variable (p : Apart G.F s.listed) (a : G.Good s k S) (b : G.Good s k' S')
include p a b
theorem Good.name (h : m.rank ≤ S.rank) (h' : m.rank ≤ S'.rank) (e : S.ctx m = S'.ctx m) : S.x.name = S'.x.name :=
  Pinned.same p (a.pinned h) (e ▸ b.pinned h')
variable (e : S.x.name = S'.x.name)
include e
theorem Good.same : S.t = S'.t ∧ S.L = S'.L ∧ S.x.signers = S'.x.signers ∧ S.x.id = S'.x.id ∧ S.x.streams = S'.x.streams ∧
    S.x.block = S'.x.block := Born.same p a.born b.born e
theorem Good.same_first (h : 2 ≤ S.rank) (h' : 2 ≤ S'.rank) (v : S.first.view = S'.first.view) :
    S.first = S'.first ∧ S.μ = S'.μ ∧ S.W = S'.W := by
  obtain ⟨a1, a2, a3⟩ := a.first h; obtain ⟨b1, b2, b3⟩ := b.first h'
  obtain ⟨-, u, w⟩ := First.same p a3 (v ▸ b3)
  refine ⟨?_, u, w (congrArg Prod.snd e)⟩
  rw [← e, ← a1] at b1; rw [← a2] at b2
  revert v b1 b2; cases S.first; cases S'.first; simp +contextual
theorem Good.same_second (h : 3 ≤ S.rank) (h' : 3 ≤ S'.rank) (v : S.second.view = S'.second.view) :
    (S.first = S'.first ∧ S.μ = S'.μ ∧ S.W = S'.W) ∧ S.r = S'.r ∧ S.o = S'.o := by
  obtain ⟨-, u, -, w⟩ := Told.same p (a.told h) (v ▸ b.told h')
  exact ⟨a.same_first p b e (by omega) (by omega) u, w (congrArg Prod.snd e)⟩
omit e in
theorem Good.same_value (h : 3 ≤ S.rank) (h' : 3 ≤ S'.rank) (v : S.second = S'.second) :
    E.value k G.table.toTable S.x.block S.x.k S.o.2 = E.value k' G.table.toTable S'.x.block S'.x.k S'.o.2 :=
  HashInput.ciphertext.inj (Has.inj p (a.second h).2.2 (v ▸ (b.second h').2.2))
theorem Good.same_third (h : 4 ≤ S.rank) (h' : 4 ≤ S'.rank) (v : S.m.lock.view = S'.m.lock.view) :
    S.second.view = S'.second.view ∧ S.m.value = S'.m.value ∧ S.m.response = S'.m.response := by
  obtain ⟨-, -, a0, _, _, -, -, -, a1, a2, -, a3, a4, -⟩ := a.third h
  obtain ⟨-, -, b0, _, _, -, -, -, b1, b2, -, b3, b4, -⟩ := b.third h'
  obtain ⟨u, w⟩ := Third.same p a1 (v ▸ b1)
  refine ⟨u, w (congrArg Prod.snd e), ?_⟩
  rw [b0, ← (a.same_second p b e (by omega) (by omega) u).2.2, ← a0, ← a4] at b4
  rw [← e, ← a3] at b3; rw [← v, ← a2] at b2
  revert b2 b3 b4; cases S.m.response; cases S'.m.response; simp +contextual
theorem Good.same_lock (h : 4 ≤ S.rank) (h' : 4 ≤ S'.rank) (v : S.m.lock = S'.m.lock) : S.m = S'.m ∧ S.second = S'.second ∧
    ∀ n, (E.products G.table S.x.block S.x.k k S.m.pick.2 S.m.report S.m.value n).2 =
      (E.products G.table S'.x.block S'.x.k k' S'.m.pick.2 S'.m.report S'.m.value n).2 := by
  obtain ⟨u1, u2, u3⟩ := a.same_third p b e h h' (congrArg _ v)
  obtain ⟨⟨u4, u5, -⟩, u6, u7⟩ := a.same_second p b e (by omega) (by omega) u1
  obtain ⟨a1, a2, a3, _, _, a4, a5, a6, -, -, -, -, -, a7, _, a8, a9⟩ := a.third h
  obtain ⟨b1, b2, b3, _, _, b4, b5, b6, -, -, -, -, -, b7, _, b8, b9⟩ := b.third h'
  obtain ⟨rfl, rfl⟩ := HashInput.lock.inj (Has.inj p a8 (v ▸ b8))
  obtain ⟨-, u8, -⟩ := HashInput.request.inj (Has.inj p a6 (u4 ▸ b6))
  refine ⟨?_, ?_, fun n => HashInput.half.inj (Has.inj p (a9 n) (b9 n))⟩
  · rw [← u5, ← a1] at b1; rw [← u6, ← a2] at b2; rw [← u7, ← a3] at b3; rw [← e, ← a4] at b4
    rw [← (a.same p b e).2.2.2.2.1, ← a5] at b5
    revert b1 b2 b3 b4 b5 u2 u3 u8 v; cases S.m; cases S'.m; simp +contextual
  · have c1 := (a.second (by omega)).1.trans ((congrArg Prod.snd e).trans (b.second (by omega)).1.symm)
    have c2 := ((a.second (by omega)).2.2.2.trans (a3 ▸ a7.2).symm).trans ((b3 ▸ b7.2).trans (b.second (by omega)).2.2.2.symm)
    revert u1 c1 c2; cases S.second; cases S'.second; simp +contextual
end Graupel.Flat.Agree.Ground
