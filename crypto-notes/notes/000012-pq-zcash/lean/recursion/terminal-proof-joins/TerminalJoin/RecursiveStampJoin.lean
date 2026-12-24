import RecursiveNode.HashSignerRegistry
import TerminalJoin.HeaderCollision
/-! The lower half of bytes_H (the recursive design), for any block check Vs. It assumes, for each accepted stamp, header words hd that hold the stamp's root, and linked assignments ob with what their circuits give (GoodFrame), one of them under the header's hash. All their circuits carry the trapdoor constants kt, t0, t1, and all headers have lengths at which the circuits compute keyed BLAKE3. It concludes EndH, unless two headers collide or an assignment holds the trapdoor. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
variable (k : DialOk P v0)
theorem short_stamp (hB : Tg B) (ha : a < 64) {cv re L Check xs lk rr} {g : Nat → Rgy} {kt t0 t1 : Leaf.Dg} {Vs : Nat × Pack W4 × Bytes → Prop} (hd : Nat × Pack W4 × Bytes → Nat → TowerField.K) (ob : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 128 < (g t).n ∧ (g t).n ≤ 256) → (∀ q ∈ Q, (∀ y ∈ q.2.1, y.2.2 = anc o q.2.1) ∧ Vs q) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, Vs q → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk rr a 1 (g t).ka x) ∧ ((∀ x ∈ ob q, Pin kt t0 t1 x.1) ∧ ∀ x ∈ heads2 (ob q), Sized x.1) ∧ Links ((ob q).map (·.1)) ∧ ((∃ y ∈ (ob q).map (·.1), kh (fV realC) 0 (g t).n (hd q) (g t).ka = Leaf.d4 y.2 169) ∧ decW (Leaf.d4 (hd q) 6) = o.H DomainTagNumber.it [tree1 o (opens o (Pt t) q.2.1), anc o q.2.1]) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, Collide (g q.1).ka (((g q.1).n, hd q) :: heads2 (ob q)) ∨ ∃ x ∈ ob q, Pre kt t0 t1 x.1) ∨
    ∃ R0, ∀ R ≥ R0, EndH net chid pk Kp P a v0 sg hon ch B D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c nc z f e
  refine Classical.or_iff_not_imp_left.2 fun n => bytes_G k hB _ h nc z f fun q m => ?_
  have c := c q m
  obtain ⟨e1, pn, e2, ⟨⟨y, u, e3⟩, e7⟩, e4, e5, e6⟩ := e q m c.2
  have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := (r q.1).2; omega)]; exact e3)).resolve_left fun z => n ⟨q, m, z.real pn.1 (forall_mem_cons.2 ⟨.inr (r q.1).2, pn.2⟩)⟩
  have ok : (evH o (Pt q.1) q.2.1 (st q) (au q)).Ok o (Pt q.1) _ sg lk rr a 1 4094 q.2.1 := ⟨d.1, e4, c.1, by have := d.2; rwa [e7] at this, by
    have w : word2 o (fun _ => none) = word o := by funext f; cases f <;> rfl
    simp only [evH, els2, unit2, opens, w, flatten_cons, flatten_nil, append_nil, map_map, Function.comp_def]; exact Subset.refl _, nofun⟩
  refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; e6 (mem_append_right _ (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩)), fun f i => ?_⟩
  have g := (Ev.sound (k.each q.1).1 (opsQuad_num _ _ _ _) ha ⟨(r q.1).1, (k.each _).2⟩ ok).of_nc (nc.mono e6) f i
  cases f with
  | s y => obtain ⟨w, p, hd, rs, ps, a1, a2, a3, a4⟩ | ⟨_, p, -⟩ := g
           · exact ⟨w, p, hd, rs, ps, a1, a2, e6 a3, List.Subset.trans a4 e6⟩
           · cases p
  | _ => exact g
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.short_stamp
