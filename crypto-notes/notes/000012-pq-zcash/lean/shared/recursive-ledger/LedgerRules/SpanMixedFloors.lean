import RecursiveNode.HashSignerHeightEnd
import LedgerRules.SpanSpreadImages
import LedgerRules.SpanBackEndIds
/-! Floors by block, for tables that mix closers. No oracle. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
variable {I : Inst} {P : Par} {Hs : Hist} {ch : List (Blk W4 × List (Mt W4))}
variable {F : Fam I.o P Hs}
/-- one body under a row with the spread S file -/
theorem blkS {X : List (ℕ × Fact W4 × Wit W4)} {V : ℕ → W4 × W4 → Prop} {r : ℕ → ℕ} {d D D2 l t y} (rl : r t.length < 2 ^ 32) (e : l :: t <:+ ch) (my : y ∈ l.1.flatten) (sh : y.1.short = true) (nc : NC I.o.H (zero I.o) D)
    (tr : ∀ x ∈ X, (∀ i l, x.2.1 ≠ .d i l) ∧ ∃ l, RS I.o (F.at' x.1) (upH Hs (F.h x.1)) (r x.1) d 1 x.2.1 x.2.2 = some l ∧ ∀ y ∈ l, V x.1 y) (sX : ∀ u ∈ X, cs1 F r d u ⊆ D ∧ cs2 F u ⊆ D2)
    (z : stmtC (o := I.o) F.at' (fun _ => {}) ch ⊆ D) (b3 : ∀ j < y.1.As.length, Lifted I.o (F.at' t.length) D (fun z => (∃ v, (t.length, v) ∈ X ∧ v.1.item I.o = z.1) ∧ ∃ v, (t.length, v) ∈ X ∧ v.1.item I.o = z.2) y.1 y.2.2 j) :
    ∀ g ∈ y.1.facts I.o (F.at' t.length) y.2.2, ∃ w, True1 I.o (F.at' t.length) (upH Hs (F.h t.length)) box (SgT I.o P ch D fun t => SgQ I.o d 1 (V t) D) (g, w) ∧
      witC (F.N t.length).sc.core (g, w) ⊆ D ∧ slotC (F.N t.length).sc (g, w) ⊆ D2 := fun g mg => by
  have c : Cx I.o (F.at' t.length) D := ⟨nc, I.num, F.ok _⟩
  have s1 := fun u m => append_subset.1 (sX u m).1
  have cf : ∀ f ∈ y.1.facts I.o (F.at' t.length) y.2.2, factC I.o f ⊆ D := fun f m _ q => have ⟨p, mp, mq⟩ := mem_flatten.1 my
    z (stmtC_sub e (mem_append_left _ (mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨f, mem_flatMap.2 ⟨y, mq, m⟩, q⟩⟩⟩)))
  obtain ⟨j, mj, m⟩ := mem_flatMap.1 mg
  simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨w, a, b⟩ := lift_two (Hs := upH Hs (F.h t.length)) (Au := spreadBare (F.at' t.length).C (r t.length) d) (Sg := fun _ => True) (N := (F.N t.length).sc) (D2 := D2)
      (e := fun y => ∃ v, (t.length, v) ∈ X ∧ v.1.item I.o = y) c (fun _ ⟨v, m, q⟩ => have ⟨n, _, u, _⟩ := tr _ m
        ⟨v, q, ⟨Option.isSome_iff_exists.2 (rs_bare u), fun _ _ _ _ => trivial⟩, n, (s1 _ m).1, (sX _ m).2⟩) b3 mg (cf _ mg)
    exact ⟨w, ⟨by have := a.1; cases w <;> exact this, nofun⟩, b⟩
  · have : Nonempty (SWit W4 UInt64 Bool) := ⟨⟨.z, .z, .z, [], 0, 0, []⟩⟩
    have ex : ∀ k < y.1.As.length, ∃ w, SpOk I.o (F.at' t.length) (upH Hs (F.h t.length)) D (r t.length) d 1 (V t.length) (y.1.spub I.o (F.at' t.length) k) w := fun k n => by
      obtain ⟨_, _, -, -, -, -, ⟨f, w⟩, m, q⟩ := b3 k n; obtain ⟨nd, s, u, v⟩ := tr _ m; have k1 := append_subset.1 (s1 _ m).1; have mf := (mem_facts (o := I.o) (a := y.2.2) c.ok n).2
      cases lane_cover c k1.1 (cf _ mf) q nd mf
      cases w with
      | s w => exact ⟨w, ⟨s, u, v⟩, k1.2, (s1 _ m).2⟩
      | _ => cases u
    choose! sw hs using ex
    have n := mem_range.1 mj; have k := hs j n; have i := k.inv c
    refine ⟨.s { sw j with auth := [] }, ⟨R_box i.1 rfl ⟨i.2.1.opn, i.2.1.rng, rfl⟩, ?_⟩, k.2.1, nil_subset _⟩
    rintro _ _ ⟨⟩ ⟨⟩
    exact ⟨_, _, _, k.2.1 (.tail _ (.tail _ (.head _))), rfl, l, t, e, ⟨y, my, rfl⟩, spread_sound c rl (by simp [Hd.short] at sh; omega) hs n⟩
end CompiledCircuits
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows List
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : Nat → W4 → W4 → Bool} {ch : List (Blk W4 × List (Mt W4))} {dp : Nat} {D : Cs W4}
/-- units for the stamps Q, in any family that reads R history rows at their heights -/
theorem heldX {vs as β} {Q : List (Nat × Pack W4 × β)} (us : Nat × Pack W4 × β → List (Step W4)) : let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par
    (Q ≠ [] → NC o.H (zero o) D) → (∀ q ∈ Q, let t := q.1; Ctx o (Pt t) (v0 t).d (v0 t).m dp D vs as ∧ (∀ y ∈ q.2.1, Can o (Pt t) as y.2.2) ∧ Owed o (Pt t) (sg t) a (v0 t).r (v0 t).d (v0 t).m dp D vs as (us q) q.2.1) →
    ∃ R0, ∀ R ≥ R0, ∀ (ρ : Nat → Nat) (k : DialOk P fun t => { v0 t with R := ρ t }), (∀ q ∈ Q, ρ q.1 = R) → ∃ X,
      (∀ u ∈ X, AllTrue (famQ net chid pk Kp a k) (fun p => sg (u.elim (·.1) fun _ => 0) p.1 p.2) [u] ∧ ∃ q ∈ Q, FromH o (Pt q.1) a (v0 q.1).d (v0 q.1).m D vs (us q) R q.1 u) ∧
      ∀ q ∈ Q, ∀ f ∈ q.2.1.facts o (Pt q.1), Backed (famQ net chid pk Kp a k) X q.1 f := by
  intro o Pt nc g
  let l := Q.flatMap fun q => (q.2.1.facts o (Pt q.1)).map (q, ·)
  obtain ⟨R0, h⟩ := all_ge (p := fun y R => ∀ x, y.2 = .v x → HeldV o (Pt y.1.1) (v0 y.1.1).d (v0 y.1.1).m vs (quorum (v0 y.1.1).r a) (us y.1) R x) l (forall_mem_flatMap.2 fun q m => forall_mem_map.2 fun f n => by
    obtain x | _ | _ := f
    · have ⟨g1, g3, g2, g4, g5⟩ := g q m
      refine (held_loose (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_ends _ _ _ _) (nc (ne_nil_of_mem m)) g1 g2 g4 ?_ (g5 _ n)).imp fun _ z R i x' j => Fact.v.inj j ▸ z R i
      obtain ⟨y, p, r⟩ := mem_flatMap.1 n
      simp only [Body.facts, g1.1.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at r
      obtain ⟨_, -, r | r⟩ := r <;> cases r; exact g3 y p
    all_goals exact ⟨0, fun _ _ _ => nofun⟩)
  refine ⟨R0, fun R i ρ k hr => ?_⟩
  obtain ⟨X, p, b⟩ := gather (g := fun u => AllTrue (famQ net chid pk Kp a k) (fun p => sg (u.elim (·.1) fun _ => 0) p.1 p.2) [u] ∧ ∃ q ∈ Q, FromH o (Pt q.1) a (v0 q.1).d (v0 q.1).m D vs (us q) R q.1 u)
    (p := fun y X => Backed (famQ net chid pk Kp a k) X y.1.1 y.2) (fun _ _ _ => back_mono _ _) l (forall_mem_flatMap.2 fun q a1 => forall_mem_map.2 fun f m => by
    have a2 := (g q a1).2.2.2.2 f m
    obtain x | y | _ := f
    · obtain ⟨b, w, ls, rows, z1, z2, z3, z4⟩ := h _ (mem_flatMap.2 ⟨q, a1, mem_map_of_mem m⟩) R i x rfl
      exact ⟨.inl (q.1, .inr (.v { x with anc := b }, .v [] { w with hist := rows })) :: ls.map .inr, forall_mem_cons.2 ⟨⟨fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨[], (R_up ..).trans (by have e := hr q a1; subst e; exact z4), nofun⟩, q, a1, .inr (.inl ⟨_, _, _, z3, rfl⟩)⟩,
        forall_mem_map.2 fun l j => ⟨by simp [AllTrue], q, a1, .inl ⟨l, z1 j, rfl⟩⟩⟩, _, _, .head _, .head _, .inr ⟨x, b, ls, rfl, rfl, unlift_up ls _ ▸ z2, fun _ j => .tail _ (mem_map_of_mem j)⟩⟩
    · obtain ⟨u, z, hd, rs, ps, r, r1, r2, r3⟩ := a2
      exact ⟨[.inl (q.1, .inr (.s y, .s _))], forall_mem_singleton.2 ⟨fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨ps, (R_s ..).trans ((R_s ..).symm.trans r), r1⟩,
        q, a1, .inr (.inr ⟨y, u, hd, rs, z, r3, r2, rfl⟩)⟩, _, _, .head _, .head _, .inl rfl⟩
    · obtain ⟨_, _, m⟩ := mem_flatMap.1 m; exact (fact_vs m _ _ rfl).elim)
  exact ⟨X, p, fun q i f m => b (q, f) (mem_flatMap.2 ⟨_, i, mem_map_of_mem m⟩)⟩
/-- one fact of a body under a recursive row -/
theorem blkY {v : Nat → Dial} (k : DialOk P v) {X E E2 z r y w} {V : Nat → W4 × W4 → Prop} : let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k
    NC o.H (zero o) E → (∀ u ∈ X, AllTrue F (fun p => sg (u.elim (·.1) fun _ => 0) p.1 p.2) [u]) → (∀ p, sg r.length p.1 p.2 → V r.length p) → X.flatMap (cl1 a F) ⊆ E → X.flatMap (cl2 F) ⊆ E2 →
    z :: r <:+ ch → y ∈ z.1.flatten → w ∈ y.1.facts o (F.at' r.length) y.2.2 → Backed F X r.length w →
    ∃ u, True1 o (F.at' r.length) (upH ((v 0).h P) (F.h r.length)) (F.Au r.length) (CompiledCircuits.SgT o P ch E fun t => SgQ o a 1 (V t) E) (w, u) ∧ witC (F.N r.length).sc.core (w, u) ⊆ E ∧ slotC (F.N r.length).sc (w, u) ⊆ E2 := by
  intro o F nc p sv s1 s2 j m u b
  obtain ⟨v, ⟨a1, a2⟩, c1, c2⟩ := b.cover (a := a) (C := []) (C2 := []) (Sg := SgQ o a 1 (V r.length) E) fun e x m mx => by
    obtain ⟨l, r, u⟩ := p _ m _ e (.head _) x mx
    refine ⟨Option.isSome_of_eq_some r, fun p w e1 e2 => ?_⟩
    obtain ⟨_, _⟩ := x; cases e1; cases e2
    exact (true_quorum ⟨nc, opsQuad_num _ _ _ _, (k.each _).1⟩ (k.each _).2 r (fun s i => sv s (u s i)) fun _ q => s1 (mem_flatMap.2 ⟨_, m, mem_append_right _ (mem_flatMap.2 ⟨_, mx, q⟩)⟩)).2 _ _ rfl rfl
  refine ⟨v, ⟨a1, fun x s e1 e2 => ?_⟩, Subset.trans c1 s1, Subset.trans c2 s2⟩
  cases e1; cases e2
  obtain ⟨_, -, u⟩ := mem_flatMap.1 u
  simp only [(F.ok r.length).on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at u
  obtain u | u := u <;> cases u
  exact ⟨_, _, _, s1 (c1 (.tail _ (.tail _ (.head _)))), rfl, z, r, j, ⟨y, m, rfl⟩, a2 _ _ rfl rfl⟩
/-- one stamp: the extractor's objects give Owed -/
theorem owed_of {sg : W4 → W4 → Bool} {r d m vs as cv re lk rr Vf ev p au} {g : Rgy} {ob : List O2} (hP : P.Ok) (ha : a < 64) (rl : 2 ^ a ≤ r ∧ r < 2 ^ 64) (gn : 16 < g.n) (tk : g.ka = kA) (ti : Tied net chid ob) :
    let o := opsQuadK net chid pk Kp; let st := ob.flatMap (·.2.2); let H := outQuad P true d m
    nodeR o P g true ev Vf p → NC o.H (zero o) D → ((∀ x ∈ ob, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ P H sg lk rr a 1 g.ka x) ∧ Links (ob.map (·.1)) ∧ (∃ y ∈ ob.map (·.1), digest o g true (anc o p) (opens o P p) ev = Leaf.d4 y.2 169) ∧
      Files o P H sg a 1 au st ∧ TwoLoose o P d m dp D vs as (st.flatMap (·.base))) → (evH o P p st au).own o P 4094 p ++ st.flatMap (·.calls o a 1) ⊆ D →
    ¬ LostP net chid (g.n, hdr o g true (anc o p) (opens o P p) ev) ob → Owed o P sg a r d m dp D vs as (st.flatMap (·.base)) p := by
  intro o st H c nc e e6 n
  simp only [nodeR, Bool.and_eq_true, all_eq_true, beq_iff_eq] at c
  obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5⟩ := e
  have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n (ti.lost tk gn z)
  have ok : (evH o P p st au).Ok o P _ sg lk rr a 1 4094 p := ⟨d.1, e4, c.1.1, by have := d.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, re.de] at this, by
    have w : word2 o (fun _ => none) = word o := by funext f; cases f <;> rfl
    simp only [evH, els2, unit2, opens, w, flatten_cons, flatten_nil, append_nil, map_map, Function.comp_def]; exact Subset.refl _, nofun⟩
  refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; e6 (mem_append_right _ (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩)), fun f i => ?_⟩
  have g := (Ev.sound hP (opsQuad_num _ _ _ _) ha rl ok).of_nc (nc.mono e6) f i
  cases f with
  | s y => obtain ⟨w, p, hd, rs, ps, a1, a2, a3, a4⟩ | ⟨_, p, -⟩ := g
           · exact ⟨w, p, hd, rs, ps, a1, a2, e6 a3, List.Subset.trans a4 e6⟩
           · cases p
  | _ => exact g
end LedgerRules.RecursiveRows.RecursiveSoundness
