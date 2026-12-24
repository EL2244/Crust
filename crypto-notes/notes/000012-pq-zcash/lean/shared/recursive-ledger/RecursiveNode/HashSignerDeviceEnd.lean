import RecursiveNode.HashSignerRegistry
/-! The hash-signer registry, the end for the device theorem: ChainS, Fresh, WitClean with SgQ (alg 1, Ver = sg), for any further calls B, chosen after the units. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
def EndD (net : UInt64) (chid pk : W4) (Kp : List U → W4) (P : Par) (a : Nat) (v0 : Nat → Dial) (sg : W4 → W4 → Bool) (ch : List (Blk W4 × List (Mt W4))) (s : St W4 (Win W4 × Ch W4)) (D : Cs W4) (vs : List (View W4)) {β : Type} (Q : List (Nat × Pack W4 × β)) (us : Nat × Pack W4 × β → List (Step W4)) (R : Nat) (k : DialOk P fun t => { v0 t with R := R }) : Prop :=
  let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k
  ChainS o P (({ v0 0 with R := R } : Dial).h P) F.sch (ch.map (Fam.mb o)) s ∧ ∃ X, (∀ u ∈ X, ∃ q ∈ Q, FromH o (upP P (v0 q.1).par) a (v0 q.1).d (v0 q.1).m D vs (us q) R q.1 u) ∧
    ∀ B, Tg B → let C := clear1 F ch ++ B ++ X.flatMap (cl1 a F)
    (NC o.H (zero o) C → Fresh ch) → OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ B) X (cl1 a F)
      (Fresh ch ∧ WitClean F (SgQ o a 1 (fun p => sg p.1 p.2) C) ch C (clear2 F ch ++ X.flatMap (cl2 F))))
theorem whole_D {vs as β} {Q : List (Nat × Pack W4 × β)} (us : Nat × Pack W4 × β → List (Step W4)) (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ y, (r.length, p, y) ∈ Q) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par
    NC o.H (zero o) D → (∀ q ∈ Q, let t := q.1; Ctx o (Pt t) (v0 t).d (v0 t).m dp D vs as ∧ (∀ y ∈ q.2.1, Can o (Pt t) as y.2.2) ∧ Owed o (Pt t) sg a (v0 t).r (v0 t).d (v0 t).m dp D vs as (us q) q.2.1) →
    ∃ R0, ∀ R ≥ R0, ∀ k, NodeO o P (({ v0 0 with R := R } : Dial).h P) (famQ net chid pk Kp a k).sch Ln ch s → EndD net chid pk Kp P a v0 sg ch s D vs Q us R k := by
  intro o Pt nc g
  let l := Q.flatMap fun q => (q.2.1.facts o (Pt q.1)).map (q, ·)
  obtain ⟨R0, h⟩ := all_ge (p := fun y R => ∀ x, y.2 = .v x → HeldV o (Pt y.1.1) (v0 y.1.1).d (v0 y.1.1).m vs (quorum (v0 y.1.1).r a) (us y.1) R x) l (forall_mem_flatMap.2 fun q m => forall_mem_map.2 fun f n => by
    obtain x | _ | _ := f
    · have ⟨g1, g3, g2, g4, g5⟩ := g q m
      refine (held_loose (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_ends _ _ _ _) nc g1 g2 g4 ?_ (g5 _ n)).imp fun _ z R i x' j => Fact.v.inj j ▸ z R i
      obtain ⟨y, p, r⟩ := mem_flatMap.1 n
      simp only [Body.facts, g1.1.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at r
      obtain ⟨_, -, r | r⟩ := r <;> cases r; exact g3 y p
    all_goals exact ⟨0, fun _ _ _ => nofun⟩)
  refine ⟨R0, fun R i k n => ?_⟩
  obtain ⟨X, p, b⟩ := gather (g := fun u => AllTrue (famQ net chid pk Kp a k) (fun p => sg p.1 p.2) [u] ∧ ∃ q ∈ Q, FromH o (Pt q.1) a (v0 q.1).d (v0 q.1).m D vs (us q) R q.1 u)
    (p := fun y X => Backed (famQ net chid pk Kp a k) X y.1.1 y.2) (fun _ _ _ => back_mono _ _) l (forall_mem_flatMap.2 fun q a1 => forall_mem_map.2 fun f m => by
    have a2 := (g q a1).2.2.2.2 f m
    obtain x | y | _ := f
    · obtain ⟨b, w, ls, rows, z1, z2, z3, z4⟩ := h _ (mem_flatMap.2 ⟨q, a1, mem_map_of_mem m⟩) R i x rfl
      exact ⟨.inl (q.1, .inr (.v { x with anc := b }, .v [] { w with hist := rows })) :: ls.map .inr, forall_mem_cons.2 ⟨⟨fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨[], (R_up ..).trans z4, nofun⟩, q, a1, .inr (.inl ⟨_, _, _, z3, rfl⟩)⟩,
        forall_mem_map.2 fun l j => ⟨by simp [AllTrue], q, a1, .inl ⟨l, z1 j, rfl⟩⟩⟩, _, _, .head _, .head _, .inr ⟨x, b, ls, rfl, rfl, unlift_up ls _ ▸ z2, fun _ j => .tail _ (mem_map_of_mem j)⟩⟩
    · obtain ⟨u, z, hd, rs, ps, r, r1, r2, r3⟩ := a2
      exact ⟨[.inl (q.1, .inr (.s y, .s _))], forall_mem_singleton.2 ⟨fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨ps, (R_s ..).trans ((R_s ..).symm.trans r), r1⟩,
        q, a1, .inr (.inr ⟨y, u, hd, rs, z, r3, r2, rfl⟩)⟩, _, _, .head _, .head _, .inl rfl⟩
    · obtain ⟨_, _, m⟩ := mem_flatMap.1 m; exact (fact_vs m _ _ rfl).elim)
  have tr : AllTrue (famQ net chid pk Kp a k) (fun p => sg p.1 p.2) X := fun t y m => (p _ m).1 t y (.head _)
  exact ⟨n.split.1, X, fun u m => (p u m).2, fun B hB f => (nodeQuad k tr hB n fun nc => ⟨f nc, fun z r j y m w u =>
    let ⟨p, i, m⟩ := mem_flatten.1 m; let ⟨_, i⟩ := cv z r j p i; (b (_, w) (mem_flatMap.2 ⟨_, i, mem_map_of_mem (mem_flatMap.2 ⟨y, m, u⟩)⟩)).cover fun _ y m => trueCalls k tr nc m y⟩).imp (·.imp fun w => ⟨f w.2.1.1, w⟩)⟩
variable (k : DialOk P v0)
/-- The end on block bytes, for any back end that gives Owed -/
theorem bytes_GD {L Check xs} (us : Nat × Pack W4 × Bytes → List (Step W4)) (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, Owed o (Pt q.1) sg a (v0 q.1).r (v0 q.1).d (v0 q.1).m dp D vs as (us q) q.2.1) → ∃ R0, ∀ R ≥ R0, EndD net chid pk Kp P a v0 sg ch s D vs Q us R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as nc z f e
  obtain ⟨R0, y⟩ := whole_D (P := P) (a := a) (v0 := v0) (sg := sg) (s := s) (Ln := Ln) (dp := dp) (vs := vs) (as := as) (Q := Q) us (cover h) nc fun q m => by
    have x := node_ctx h.toNode q.1; have f := f q.1
    obtain ⟨l, r, i, j⟩ := stamps_mem m
    exact ⟨⟨(k.each _).1, x.1, f.1, f.2.1, z, f.2.2.1, f.2.2.2, k.base.2⟩, fun b p => x.2 l r i b (mem_flatten.2 ⟨_, j, p⟩), e q m⟩
  exact ⟨R0, fun R i => y R i _ (node_R h.toNode R)⟩
/-- The end for the hash-signer registry, on bytes. The node's test is the recursive back end's (nodeR: seal, one rank above the pool). r >= 2^a on every branch. lk, rr are idle: no masked word is read. -/
theorem bytes_HD (ha : a < 64) {cv re L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, ∀ z, Vf q.1 (g q.1).top ((g q.1).rk + 2) z q.2.2 → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk rr a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H sg a 1 (au q) (st q) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostHeader (g q.1).ka ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndD net chid pk Kp P a v0 sg ch s D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c nc z f e
  refine Classical.or_iff_not_imp_left.2 fun n => bytes_GD k _ h nc z f fun q m => ?_
  have c := c q m; simp only [nodeR, Bool.and_eq_true, all_eq_true, beq_iff_eq] at c
  obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m _ c.2
  have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := (r q.1).2; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, z⟩
  have ok : (evH o (Pt q.1) q.2.1 (st q) (au q)).Ok o (Pt q.1) _ sg lk rr a 1 4094 q.2.1 := ⟨d.1, e4, c.1.1, by have := d.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, re.de] at this, by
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
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.whole_D
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_GD
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.bytes_HD
