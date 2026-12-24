import HostLayer.HeldCreditLaws
import LedgerRules.StreamNodeCheck
import LedgerRules.LaneFresh
import LedgerRules.LaneLightHost
import LedgerRules.TwoLaneClaim
/-! The host's block tests pass the true block only, or listed calls collide; what passes is Kept. -/
namespace LedgerRules.HostCore
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.HeaderBytes
variable {o : Ops W4} {P : Par} {Hs : Hist} {L : Lim}
def Clash (o : Ops W4) (a b : List Cl) : Prop := ∃ c ∈ a, ∃ d ∈ b, c ≠ d ∧ o.H c.1 c.2 = o.H d.1 d.2
theorem check_free {Ln : Lane W4} {C C' s x r r'} (a : checkBytes P o Hs L Ln C s x = .ok r) (b : checkBytes P o Hs L Ln C' s x = .ok r') : r = r' := by
  unfold checkBytes at a b
  split at a; · cases a
  split at a; · cases a
  split at a; rotate_left; · cases a
  split at a; · cases a
  split at a; rotate_left; · cases a
  simp only [*, ite_true] at b; split at b <;> cases a <;> cases b; rfl
/-- FULL: bytes x' that pass the host's test (no proof check) under the header of a block x that the node accepted on the same state are x, with the same result, or listed calls clash -/
theorem full_sound (n : ChainCircuits.NumInj o) (on : ∀ c, P.off c = false) (hC : 0 < P.C) {Ln : Lane W4} {C C' s hd x x' r r'}
    (a : checkBlock P o Hs L Ln C s hd x = .ok r) (b : checkBlock P o Hs L Ln C' s hd x' = .ok r') : (x = x' ∧ r = r') ∨ Clash o (calls P o x) (calls P o x') :=
  (rootOf_bind n on hC (LedgerRules.Safe.block_root a) (LedgerRules.Safe.block_root b)).imp_left fun e => ⟨e, check_free ((checkBlock_ok ..).1 a).1 (e ▸ ((checkBlock_ok ..).1 b).1)⟩
theorem ckTop {Ln : Lane W4} {C s hd x r} (a : checkTop o P Hs L Ln C s hd x = .ok r) : checkBlock P o Hs L Ln (fun _ _ => true) s hd x = .ok r := by
  unfold checkTop at a; cases e : checkBlock P o Hs L Ln (fun _ _ => true) s hd x <;> simp only [e, Except.bind] at a
  · cases a
  · split at a <;> cases a; rfl
theorem full_soundTop (n : ChainCircuits.NumInj o) (on : ∀ c, P.off c = false) (hC : 0 < P.C) {Ln : Lane W4} {C C' s hd x x' r r'}
    (a : checkTop o P Hs L Ln C s hd x = .ok r) (b : checkTop o P Hs L Ln C' s hd x' = .ok r') : (x = x' ∧ r = r') ∨ Clash o (calls P o x) (calls P o x') :=
  full_sound n on hC (ckTop a) (ckTop b)
/-- LIGHT: a stream that passes on the header's block word holds the bodies and mints of the accepted block -/
theorem light_sound (n : ChainCircuits.NumInj o) (on : ∀ c, P.off c = false) (hC : 0 < P.C) {Ln : Lane W4} {C s hd x s' b ms} {y : PS.Str}
    (a : checkBlock P o Hs L Ln C s hd x = .ok (s', b, ms)) (t : y.ok P o hd.2 = true) :
    (y.bs = b.flatten.map (·.1) ∧ y.ms = ms) ∨ Clash o (y.calls P o) ((PS.strOf P o x).calls P o) :=
  (PS.stream_bind n on hC t (PS.own_ok (LedgerRules.Safe.block_root a))).imp_left fun (e : y = _) => e ▸ PS.node_str ((checkBlock_ok ..).1 a).1
/-- the light host's kept block: the bodies ys fetched, empty ones read as mints with the one leaf mintCm -/
theorem kept_light {W} [DecidableEq W] {o : Ops W} {ys : List (Body W)} {row : Body W → Nat × W × U} {z : W} {b : Blk W} {ms}
    (m : ∀ y ∈ ys, y.n = 0 → y.leaves = [mintCm o (row y)]) (e : ys.filter (·.n != 0) = b.flatten.map (·.1)) (e' : (ys.filter (·.n == 0)).map row = ms) :
    Kept [ys.map (·, 0, z)] (b, ms.map (mintCm o)) := by
  have p : ∀ y ∈ ys, y.n = 0 → y.pairs = [] := fun y u v => by have := congrArg length (m y u v); simpa [Body.leaves] using this
  have k : ∀ y, (y ∈ ys ∧ y.n ≠ 0) ↔ ∃ t ∈ b.flatten, t.1 = y := fun y => by rw [← mem_map, ← e]; simp
  refine ⟨fun g => ?_, fun w => ?_⟩
  · simp only [prs, flatten_cons, flatten_nil, append_nil, flatMap_map, mem_flatMap]
    refine ⟨fun ⟨y, u, v⟩ => ?_, fun ⟨t, u, v⟩ => ⟨t.1, ((k _).2 ⟨t, u, rfl⟩).1, v⟩⟩
    obtain ⟨t, mt, rfl⟩ := (k y).1 ⟨u, fun q => by simp [p y u q] at v⟩; exact ⟨t, mt, v⟩
  · simp only [Blk.leaves, flatten_cons, flatten_nil, append_nil, flatMap_map, mem_flatMap, mem_append, ← e', map_map, mem_map, mem_filter, beq_iff_eq]
    refine ⟨fun ⟨y, u, v⟩ => ?_, fun h => h.elim (fun ⟨t, u, v⟩ => ⟨t.1, ((k _).2 ⟨t, u, rfl⟩).1, v⟩) fun ⟨y, ⟨u, q⟩, v⟩ => ⟨y, u, by simp [m y u q, ← v]⟩⟩
    by_cases q : y.n = 0
    · exact .inr ⟨y, ⟨u, q⟩, by simpa [m y u q, eq_comm] using v⟩
    · obtain ⟨t, mt, rfl⟩ := (k y).1 ⟨u, q⟩; exact .inl ⟨t, mt, v⟩
/-- addM: one more pack of empty bodies -/
theorem kept_full {W} [DecidableEq W] {b : Blk W} {k : Pack W} (p : ∀ y ∈ k, y.1.pairs = []) : Kept (b ++ [k]) (b, k.map (·.1.cmF)) ∧ Kept b (b, []) := by
  refine ⟨⟨fun g => ?_, fun w => ?_⟩, fun _ => Iff.rfl, by simp⟩
  · have : (k.flatMap fun y => y.1.pairs.map (y.1.x, ·)) = [] := flatMap_eq_nil_iff.2 fun y m => by simp [p y m]
    simp [prs, this]
  · have : k.flatMap (·.1.leaves) = k.map (·.1.cmF) := by rw [map_eq_flatMap]; exact flatMap_congr fun y m => by simp [Body.leaves, p y m]
    simp [Blk.leaves, this]
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.full_soundTop
#print axioms LedgerRules.HostCore.light_sound
