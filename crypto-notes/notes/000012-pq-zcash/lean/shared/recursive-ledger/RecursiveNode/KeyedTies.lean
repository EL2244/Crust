import RecursiveNode.HashSignerDeviceEnd
import RecursiveNode.PinnedKinds
import RecursiveNode.Keys
/-! The ends: the objects are of kinds that carry the computed keys and trap of (network, chain id), all headers have 10 words or more; so the loss is a keyed collision on read words or a preimage of that string. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
def Tied (net : UInt64) (chid : W4) (l : List O2) : Prop := (∀ x ∈ l, Pin kT (trap net chid 0) (trap net chid 4) x.1) ∧ ∀ a ∈ heads2 l, 10 ≤ a.1
def LostP (net : UInt64) (chid : W4) (m : Nat × (Nat → TowerField.K)) (l : List O2) : Prop :=
  (∃ a ∈ m :: heads2 l, ∃ b ∈ m :: heads2 l, kx (fV realC) 0 a.1 a.2 kA = kx (fV realC) 0 b.1 b.2 kA ∧ ∃ i, i < a.1 ∧ i < b.1 ∧ a.2 i ≠ b.2 i) ∨ ∃ x ∈ l, Pre kT (trap net chid 0) (trap net chid 4) x.1
theorem Tied.lost {net chid l ka n m} (t : Tied net chid l) (e : ka = kA) (g : 16 < n) (h : LostHeader ka (n, m) l) : LostP net chid (n, m) l :=
  lost2_pin t.1 (forall_mem_cons.2 ⟨by show 10 ≤ n; omega, t.2⟩) (e ▸ h)
section
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
variable (k : DialOk P v0)
theorem bytes_HP (hB : Tg B) (ha : a < 64) {cv re L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q))
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, ∀ z, Vf q.1 (g q.1).top ((g q.1).rk + 2) z q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk rr a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndH net chid pk Kp P a v0 sg hon ch B D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c nc z f e => (bytes_H k hB ha ob au h r c nc z f e).imp_left fun ⟨q, m, z⟩ => ⟨q, m, (ti q).lost (tk _) (r _).2 z⟩
theorem bytes_HDP (ha : a < 64) {cv re L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q))
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, ∀ z, Vf q.1 (g q.1).top ((g q.1).rk + 2) z q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk rr a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndD net chid pk Kp P a v0 sg ch s D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ :=
  fun r c nc z f e => (bytes_HD k ha ob au h r c nc z f e).imp_left fun ⟨q, m, z⟩ => ⟨q, m, (ti q).lost (tk _) (r _).2 z⟩
end
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HP
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HDP
