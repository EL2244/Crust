import RecursiveNode.BlockNodeCheck
import TerminalJoin.HandoverWitness
/-! The lower half of node_U0 (the recursive design's option in which a device signs by making a key proof), for any block check Vs. It assumes, for each accepted stamp, header words hd that hold the root which that option's validator computes (rootU), and linked assignments ob with what their circuits give (GoodFrame), one of them under the header's hash. All their circuits carry the trapdoor constants kt, t0, t1, and all headers have lengths at which the circuits compute keyed BLAKE3. It concludes EndC, unless two headers collide or an assignment holds the trapdoor. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
/-- the root of a stamp: the tree over each bundle's word and then the hash of its message and blinded key, with the anchor -/
def rootU (o : Ops W4) (P : Par) (cid : W4) (cut : Nat → Bytes → List W4 × Bytes) (z : Pack W4 × Bytes) : W4 := o.H DomainTagNumber.it [(trE o (wsU o cid (stmU o P cut z))).1, anc o z.1]
/-- The option's validator checks its proof on the keyed hash of a header that holds rootU, so short_paid asks for the root that this validator computes. -/
theorem validator_root {I : Inst} {P cid cut g Vf z} (c : nodeU I.o P cid cut g Vf z = true) : (∀ y ∈ z.1, y.2.2 = anc I.o z.1) ∧
    ∃ hd, Vf g.top (g.rk + 2) (kh (fV realC) 0 g.n hd g.ka) (cut z.1.length z.2).2 = true ∧ decW (Leaf.d4 hd 6) = rootU I.o P cid cut z := by
  obtain ⟨c1, c⟩ := Bool.and_eq_true_iff.1 c
  exact ⟨fun y p => eq_of_beq (all_eq_true.1 c1 y p), hdr I.o g true (anc I.o z.1) [[(trE I.o (wsU I.o cid (stmU I.o P cut z))).1]] (cut z.1.length z.2).2, digest_eq ▸ (Bool.and_eq_true_iff.1 c).2,
    by rw [show Leaf.d4 _ 6 = encW _ from rfl, I.real.de]; rfl⟩
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {s : St W4 (Win W4 × Ch W4)} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
theorem short_paid (k : DialOk P v0) (hB : Tg B) (ha : a ≤ 6) {cv re L Check xs sg lk} {cid : Nat → W4} {cut : Nat → Bytes → List W4 × Bytes} {rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {kt t0 t1 : Leaf.Dg} {Vs : Nat × Pack W4 × Bytes → Prop} (ob : Nat × Pack W4 × Bytes → List O2) (hd : Nat × Pack W4 × Bytes → Nat → TowerField.K)
    (Rec : W4 → W4 → (W4 × W4) × W4 → Prop) (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 128 < (g t).n ∧ (g t).n ≤ 256) → (∀ q ∈ Q, (∀ y ∈ q.2.1, y.2.2 = anc o q.2.1) ∧ Vs q) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) → (∀ t f u, rr t f u → Owes o D Rec f u) →
    (∀ q ∈ Q, Vs q → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk (rr t) a 1 (g t).ka x) ∧ ((∀ x ∈ ob q, Pin kt t0 t1 x.1) ∧ ∀ x ∈ heads2 (ob q), Sized x.1) ∧ Links ((ob q).map (·.1)) ∧ ((∃ y ∈ (ob q).map (·.1), kh (fV realC) 0 (g t).n (hd q) (g t).ka = Leaf.d4 y.2 169) ∧ decW (Leaf.d4 (hd q) 6) = rootU o (Pt t) (cid t) cut q.2) ∧ (∀ s ∈ st q, s.hu) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownU o (Pt t) (cid t) cut q.2 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, Collide (g q.1).ka (((g q.1).n, hd q) :: heads2 (ob q)) ∨ ∃ x ∈ ob q, Pre kt t0 t1 x.1) ∨
    ∃ R0, ∀ R ≥ R0, EndC net chid pk Kp P a v0 (RowU Rec) ch s B D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st hn c nc z f hr e
  refine Classical.or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨R0, y⟩ := whole_C (P := P) (a := a) (v0 := v0) (s := s) (Ln := Ln) (dp := dp) (vs := vs) (as := as) (Q := Q) (Row := RowU Rec) (fun q => (st q).flatMap (·.base)) (cover h) hB nc fun q m => by
    have x := node_ctx h.toNode q.1; have f := f q.1
    obtain ⟨l, r', i, j⟩ := stamps_mem m
    refine ⟨⟨(k.each _).1, x.1, f.1, f.2.1, z, f.2.2.1, f.2.2.2, k.base.2⟩, fun b p => x.2 l r' i b (mem_flatten.2 ⟨_, j, p⟩), ?_⟩
    obtain ⟨c1, c⟩ := c q m
    obtain ⟨e1, pn, e2, ⟨⟨y, u, e3⟩, e7⟩, e4, e5, e6⟩ := e q m c
    have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := hn q.1; omega)]; exact e3)).resolve_left fun z => n ⟨q, m, z.real pn.1 (forall_mem_cons.2 ⟨.inr (hn q.1), pn.2⟩)⟩
    simp only [ownU, cons_append, cons_subset, append_subset] at e6
    obtain ⟨o1, ⟨⟨⟨o2, o3⟩, o4⟩, o5⟩, o6⟩ := e6
    obtain ⟨t1, t2, t3⟩ := soundU (opsQuad_num _ _ _ _) (k.each q.1).1 ha nc d.1 (fun s i => ⟨fun _ z => o6 (mem_flatMap.2 ⟨s, i, z⟩), e4 s i⟩) o1 (by have := d.2; rwa [e7] at this)
    have bl := fun l (i : l ∈ wsU o (cid q.1) (stmU o (Pt q.1) cut q.2)) w j => (full_op l (fun _ z => o3 (mem_flatMap.2 ⟨l, i, z⟩)) w j).trans
      ((parts_op _ (by rw [flatten_cons, flatten_nil, append_nil]; exact mem_map_of_mem i)).trans .refl o2) (Subset.refl _)
    refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; o6 (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩), fun y p j lt => ?_⟩
    obtain ⟨i, w⟩ := getElem?_of_mem p
    have mb : buOf o (Pt q.1) y.1 y.2.2 _ ∈ stmU o (Pt q.1) cut q.2 := mem_map.2 ⟨(y, i), mem_zipIdx_iff_getElem?.2 w, rfl⟩
    have mc : _ ∈ (buOf o (Pt q.1) y.1 y.2.2 ((cut q.2.1.length q.2.2).1.getD i (zero o))).cs := mem_map_of_mem (mem_range.2 lt)
    have b1 := fun w i => bl _ (mem_flatMap.2 ⟨_, mb, .head _⟩) w (mem_flatMap.2 ⟨_, mc, i⟩)
    have cs := fun w i => o4 (a := w) (mem_flatMap.2 ⟨_, mb, i⟩)
    refine ⟨?_, ju (opsQuad_num _ _ _ _) nc (hr q.1) (cs _ (.head _)) (hr _ _ _ (t3 _ _ (cs _ (.tail _ (.head _))) (bl _ (mem_flatMap.2 ⟨_, mb, .tail _ (.head _)⟩) _ (.head _))))
      (t2 _ _ (cs _ (.tail _ (.tail _ (mem_map.2 ⟨_, mc, rfl⟩)))) (b1 _ (.tail _ (.head _))))⟩
    have b2 := b1 _ (.head _); rw [c1 y p] at b2 ⊢
    refine t1 y.1 j (o5 (mem_map.2 ⟨.v _, mem_flatMap.2 ⟨y, p, mem_flatMap.2 ⟨j, mem_range.2 lt, ?_⟩⟩, rfl⟩)) b2
    rw [(k.each q.1).1.on, c1 y p]; exact .head _
  exact ⟨R0, fun R i => y R i _ (node_R h.toNode R)⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.validator_root
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.short_paid
