import Potluck.All
import Faest.Proof.Tables.OK
/-! The hypotheses of the threshold theorems hold together, and each rule of `Coordinated` is met on its own. -/
namespace Faest.Witness
open Prog hiding pure bind

/-! ## EM-128f, 2 of 3, party 0 corrupt, and forgers that call every oracle of the protocol -/

def G (T : Tables ParamSet.em128f.params) (records : Bool) : Group := ⟨faest .em128f T false, 3, 2, 1, records⟩
def zero (G : Group) : G.Coins := ⟨default, default, 0, default⟩
def sid (T r) : (G T r).Sid := ⟨[], #v[(0 : Fin 3), (1 : Fin 3)], [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)]⟩
def E (T r) : Static.Setup (G T r) := ⟨[(0 : Fin 3)], fun _ => [], fun _ => [], fun _ => .sketch _⟩

def busyS (T r) : Static.Forger (G T r) := fun _ _ =>
  .query (.sign [] 0) fun _ => .query (.check (sid T r).first default) fun _ =>
  .query (.presign 0 (sid T r) (.replicate _ (zero _))) fun _ =>
  .query (.round1 (sid T r) (1 : Fin 3) default [] default) fun _ =>
  .query (.round2 (sid T r) (1 : Fin 3) [] default 0) fun _ => .pure ([], [])

theorem busyS_bounded (T r) : Static.Bounded (busyS T r) ⟨fun _ => 0, 1, 1, 1, 1, 1⟩ := fun _ _ => by
  simp [busyS, AtMost, Static.Call.isRO, Static.Call.isSign, Static.Call.isCheck, Static.Call.isPresign, Static.Call.isRound1,
    Static.Call.isRound2]

example (T r H F strong) := Static.unforgeable .em128f T false 3 2 1 r (by decide) (E T r) (Nat.lt_succ_self 1)
  (fun _ => (Static.codesAreSafe .em128f T false 3 2 1 r).2) (busyS T r) _ (busyS_bounded T r) H F strong

def busy (T r) : (G T r).Forger := fun _ =>
  .query (.corrupt (0 : Fin 3)) fun _ => .query (.sign [] 0) fun _ => .query (.expand (sid T r) (0 : Fin 3) 0) fun _ =>
  .query (.presign (sid T r) default (.replicate _ (zero _))) fun _ =>
  .query (.round1 (sid T r) (1 : Fin 3) default []) fun _ =>
  .query (.round2 (sid T r) (1 : Fin 3) [] default 0) fun _ => .pure ([], [])

theorem busy_bounded (T r) : (G T r).Bounded (busy T r) ⟨fun _ => 0, 1, 1, 1, 1, 1⟩ := fun _ => by
  simp [busy, AtMost, Group.Call.isRO, Group.Call.isSign, Group.Call.isPrf, Group.Call.isPresign, Group.Call.isRound1,
    Group.Call.isRound2]

example (r strong) := thresholdUnforgeable .em128f (ParamSet.regenTables _) false 3 2 1 r (by decide) (by decide) _ _
  (busy_bounded _ r) strong 1 0 (regenTables_ok _ _) (by decide) (fun _ => Nat.zero_le _) (by decide) (by decide)

def direct (T) : Unmodified.Forger ⟨faest .em128f T false, 3, 2, 0, false⟩ := fun _ _ =>
  .query (.ro ⟨.H23, []⟩) fun _ => .query (.sign []) fun _ =>
  .query (.run #v[(0 : Fin 3), (1 : Fin 3)] default default) fun _ => .pure ([], [])

example := Unmodified.directClosed .em128f (ParamSet.regenTables _) false 3 2 (by decide) (regenTables_ok _ _) [(0 : Fin 3)]
  (by decide) (fun _ => 0) (direct _) 1 2 0
  (fun _ _ => ⟨fun t => by cases t <;> simp [direct, AtMost, Unmodified.Call.isRO], by simp [direct, AtMost, Unmodified.Call.isRunOrSign]⟩)
  (by decide) (by decide)

/-! ## The rules for single use -/

variable (C : Ctx)
abbrev g (n t : Nat) (r : Bool) : Group := ⟨C, n, t, t - 1, r⟩
def vote {G : Group} (sid : G.Sid) (Q : G.Quorum) (mu : G.C.Mu) (i : G.Party) : G.Vote := ⟨⟨sid, Q, mu⟩, i, []⟩
def s3 (r) : (g C 3 2 r).Sid := ⟨[], #v[0, 1], [0, 1, 2]⟩
def s4 (r) : (g C 4 2 r).Sid := ⟨[], #v[0, 1], [0, 1, 2, 3]⟩

/-- (a): no records, two quorums, one digest. -/
example (mu) : (g C 3 2 false).Coordinated (·.req.mu)
    { votes := [vote (s3 C _) #v[true, true, false] mu 1, vote (s3 C _) #v[true, false, true] mu 2] } (s3 C _) :=
  .inl (by simp [vote])

/-- (b): one quorum of two among three signers, two digests. -/
example (mu nu) : (g C 3 2 true).Coordinated (·.req.mu)
    { votes := [vote (s3 C _) #v[false, true, true] mu 1, vote (s3 C _) #v[false, true, true] nu 2] } (s3 C _) :=
  .inr ⟨rfl, .inl (by simp [vote])⟩

/-- (c): two quorums of three among four signers, two digests. -/
example (mu nu) : (g C 4 2 true).Coordinated (·.req.mu)
    { votes := [vote (s4 C _) #v[true, true, true, false] mu 1, vote (s4 C _) #v[true, false, true, true] nu 3] } (s4 C _) :=
  .inr ⟨rfl, .inr (by simp only [vote, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]; rintro v ⟨rfl | rfl, -⟩ <;> exact Nat.le_refl 6)⟩

/-- One signer fewer than (c) asks for: records are kept, and single use fails. -/
example (mu nu) (h : mu ≠ nu) : (g C 3 2 true).singleUse
    { corrupt := [0], votes := [vote (s3 C _) #v[true, true, false] mu 1, vote (s3 C _) #v[true, false, true] nu 2] } = false := by
  have e1 : (g C 3 2 true).members #v[true, true, false] = [0, 1] := rfl
  have e2 : (g C 3 2 true).members #v[true, false, true] = [0, 2] := rfl
  simp [Group.singleUse, Group.complete, vote, e1, e2, h]

end Faest.Witness
