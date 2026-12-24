import RecursiveVerifier.RankLadder
import RecursiveVerifier.CappedPathAim
import RecursiveNode.StampStatement
import LedgerRules.RecursiveBytes
import LedgerRules.CachedRowBackend
/-! The capped recursive design ON BYTES, as a ladder: only the chosen children are named; objects are abstract here. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.CappedTexts
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows.RecursiveSoundness _root_.RecursiveVerifier
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
/-- the tree of a list or block: the chain of the bundles' words, also for one bundle -/
def chn (p : Pack W) : W × Cs W := list o ((els o P p).map (·.1))
/-- the node's own calls -/
def nat (a : W) (p : Pack W) : Cs W := (DomainTagNumber.it, [(chn o P p).1, a]) :: (chn o P p).2 ++ (els o P p).flatMap (·.2)
/-- a unit is a lift or V leaf of the steps, or one of their S with rows whose calls are in D -/
def From (d : Nat) (D : Cs W) (us : List (Step W)) (t : Nat) (u : Ub W) : Prop := (∃ l ∈ lifts us, u = .inr l) ∨ (∃ x w, .v x w ∈ us ∧ u = .inl (t, .inr (.v x, .v [] w))) ∨
  ∃ y w hd rs, .s y w ∈ us ∧ rowsQ o d 1 (hd :: rs) ⊆ D ∧ u = .inl (t, .inr (.s y, .s { w with auth := hd :: rs }))
variable {o P}
theorem nat_t2 {a p} : T2 (nat o P a p) := T2.of (by have := st_tc (o := o) (P := P) (c := 0) (ls := []) (a := a) (p := p); simp only [stC, nat, chn, list, cons_append, Tc_cons, Tc_app, chain_tc, true_and] at this ⊢; exact ⟨this.1, this.2.2⟩)
theorem shown0 (on : ∀ c, P.off c = false) {a} {p : Pack W} (one : ∀ y ∈ p, y.2.2 = a) {f} (mf : f ∈ p.facts o P) : Shown o (nat o P a p) ((chn o P p).1, a, word o f) := by
  obtain ⟨y, my, mf⟩ := mem_flatMap.1 mf
  have q : (unit o (y.1.facts o P y.2.2)).2 ⊆ nat o P a p := fun _ z => mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem my, z⟩)
  have b := chain_op (D := nat o P a p) _ (zero o) (fun _ z => .tail _ (mem_append_left _ z)) _ (.tail _ (mem_map_of_mem (mem_map_of_mem my)))
  simp only [unit, append_subset] at q
  refine ⟨.head _, q.1 (mem_map_of_mem mf), ?_, (full_op _ q.2 _ (mem_map_of_mem (mem_map_of_mem mf))).trans b⟩
  simp only [Body.facts, on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at mf
  obtain ⟨j, -, rfl | rfl⟩ := mf <;> intro g <;> cases g <;> simp [word, dvC, dsC, tg, DomainTagNumber.DV, DomainTagNumber.DS, tsn, tls]
theorem backed {Hs} {F : Fam o P Hs} {t d r s us D a f} (nj : ChainCircuits.NumInj o) (e : F.Au t = quorum r d 1) (c : RecursiveRows.Cx o (F.at' t) (upH Hs (F.h t)) box us D) {y : Body W} (mf : f ∈ y.facts o (F.at' t) a) (q : word o f ∈ D)
    (h : Et o (F.at' t) (upH Hs (F.h t)) d 1 r s us D a (hc o (word o f))) : ∃ X, (∀ u ∈ X, AllTrue F (fun p => s p.1 p.2) [u] ∧ From o d D us t u) ∧ Backed F X t f := by
  have h := h.read c q rfl
  simp only [Body.facts, c.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at mf
  obtain ⟨j, -, rfl | rfl⟩ := mf
  · obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := h <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : DomainTagNumber.DV ∉ _)
    have := (words_inj nj (x := { y.vpub o (F.at' t) a j with anc := x.anc }) (x' := x) (k := 0) (by have : (F.at' t).C ≤ 60 := (F.ok t).C.2; simp [Body.vpub]; omega) rfl (Prod.mk.inj e).2).1
    obtain ⟨z, r⟩ := Option.isSome_iff_exists.1 (c.lv p)
    exact ⟨.inl (t, .inr (.v x, .v [] w)) :: ls.map .inr, forall_mem_cons.2 ⟨⟨fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨z, r, by cases (Option.ite_none_right_eq_some.1 r).2; simp⟩, .inr (.inl ⟨_, _, p, rfl⟩)⟩,
      forall_mem_map.2 fun i j => ⟨by simp [AllTrue], .inl ⟨i, l j, rfl⟩⟩⟩, _, _, .head _, .head _, .inr ⟨_, x.anc, ls, rfl, congrArg _ this.symm, unlift_up ls _ ▸ g, fun _ j => .tail _ (mem_map_of_mem j)⟩⟩
  · obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := h <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : DomainTagNumber.DS ∉ _)
    cases ds_inj nj e
    obtain ⟨hd, rs, ps, r0, r1, r2, r3⟩ := z
    exact ⟨[.inl (t, .inr (.s _, .s _))], forall_mem_singleton.2 ⟨fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨ps, ‹F.Au t = _› ▸ r0, r1⟩, .inr (.inr ⟨_, w, hd, rs, p, cons_subset.2 ⟨r2, r3⟩, rfl⟩)⟩, _, _, .head _, .head _, .inl rfl⟩
end
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4)} {B : Cs W4} (hB : Tg B) {hon : Hon W4} (ho : hon.Ok a (famQ net chid pk Kp a k))
  {Ob Nm Θ : Type} (ht rk : Nm → Nat) (rt : Nm → W4) (Acc : Nm → Prop) (Opens Kid BadEvent : Ob → Nm → Prop) (oh : Ob → Nat) (vw : Ob → Vw W4 Θ) (sg : Θ → W4 → W4 → Bool)
/-- the steps read off the objects of height t -/
def stepsAt (θ : Θ) (l : List Ob) (t : Nat) : List (Step W4) := (l.filter (oh · = t)).flatMap fun x => (vw x).base θ
include hB ho
/-- The capped recursive design on bytes. ν q names the object behind stamp q. lk: an object that opens an accepted name shows a bad event (a header collision, a preimage of the simulation trapdoor's constant, or a bad fold) or has the name's root and accepted children of lower rank.
    Then at most 8 x (facts) objects are named at each of R ranks, and at the end: a bad event, a BLAKE3 break inside two lists, or whole_node's conclusion on units read off the opened objects. -/
theorem bytes_L {L Check xs R} (ν : Nat × Pack W4 × Bytes → Nm) (h : AcceptedO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J); let Q := stamps F.at' xs ch
    let U := fun l : List Ob => Q.map Sum.inl ++ l.map .inr; let f := Sum.elim (fun q : Nat × Pack W4 × Bytes => nat o (F.at' q.1) (anc o q.2.1) q.2.1) fun x => (vw x).calls
    (∀ q ∈ Q, (∀ y ∈ q.2.1, y.2.2 = anc o q.2.1) ∧ Acc (ν q) ∧ ht (ν q) = q.1 ∧ rk (ν q) < R ∧ rt (ν q) = o.H DomainTagNumber.it [(chn o (F.at' q.1) q.2.1).1, anc o q.2.1]) →
    (∀ x n, Acc n → Opens x n → BadEvent x n ∨ oh x = ht n ∧ (vw x).root = rt n ∧ ∀ z ∈ (vw x).kids, ∃ m, Kid x m ∧ Acc m ∧ ht m = ht n ∧ rk m < rk n ∧ rt m = z) →
    Lad rk Acc Opens Kid (8 * (Q.flatMap fun q => q.2.1.facts o (F.at' q.1)).length) (fun l =>
      (∀ x ∈ l, Local o (F.at' (oh x)) (upH ((v 0).h P) (F.h (oh x))) a 1 (v (oh x)).r sg (vw x) ∧ T2 (vw x).calls) →
      (∃ x ∈ l, ∃ n, (n ∈ Q.map ν ∨ ∃ y ∈ l, Kid y n) ∧ BadEvent x n) ∨ OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) [] (U l) f
      (∀ θ, (∀ x ∈ l, (vw x).fine θ) → ∃ X, (∀ u ∈ X, ∃ q ∈ Q, From o a ((U l).flatMap f) (stepsAt oh vw θ l q.1) q.1 u) ∧ ((NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Fresh ch) →
        OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
          (hon.Safe o P ((v 0).h P) a (fun p => sg θ p.1 p.2) J ch))))) R (Q.map ν) [] := by
  intro o F J C Q U f st lk
  let D := fun l => (U l).flatMap f
  let Gd := fun x => Local o (F.at' (oh x)) (upH ((v 0).h P) (F.h (oh x))) a 1 (v (oh x)).r sg (vw x) ∧ T2 (vw x).calls
  let Ex := fun l : List Ob => ∃ x ∈ l, ∃ n, (n ∈ Q.map ν ∨ ∃ y ∈ l, Kid y n) ∧ BadEvent x n
  have dm : ∀ {l u}, l ⊆ u → D l ⊆ D u := fun s _ z => let ⟨y, p, q⟩ := mem_flatMap.1 z; mem_flatMap.2 ⟨y, mem_append.2 ((mem_append.1 p).imp_right fun p => map_subset _ s p), q⟩
  have dx : ∀ {l x}, x ∈ l → (vw x).calls ⊆ D l := fun m _ z => mem_flatMap.2 ⟨.inr _, mem_append_right _ (mem_map_of_mem m), z⟩
  have dq : ∀ {l q}, q ∈ Q → nat o (F.at' q.1) (anc o q.2.1) q.2.1 ⊆ D l := fun m _ z => mem_flatMap.2 ⟨.inl _, mem_append_left _ (mem_map_of_mem m), z⟩
  have cx : ∀ {l θ} t, (∀ x ∈ l, Gd x) → NC o.H (zero o) (D l) → (∀ x ∈ l, (vw x).fine θ) → RecursiveRows.Cx o (F.at' t) (upH ((v 0).h P) (F.h t)) box (stepsAt oh vw θ l t) (D l) := fun t g n i =>
    ⟨(F.ok t).on, n, fun s m => let ⟨x, p, q⟩ := mem_flatMap.1 m; have p := (mem_filter.1 p).1; Subset.trans (((g x p).1.1 _).1 s q) (dx p),
      fun m => let ⟨x, p, q⟩ := mem_flatMap.1 m; have ⟨p, e⟩ := mem_filter.1 p; of_decide_eq_true e ▸ ((g x p).1.1 _).2 (i x p) _ _ q⟩
  let as := Q.flatMap fun q => (q.2.1.facts o (F.at' q.1)).map fun z => (ν q, (((chn o (F.at' q.1) q.2.1).1, anc o q.2.1, word o z) : Am W4))
  refine ((ladder (Aim := Nm × Am W4) (·.1) (fun y => wt y.2) (fun l y => Shown o (D l) y.2 ∧ rt y.1 = y.2.top o ∧ (y.1 ∈ Q.map ν ∨ ∃ x ∈ l, Kid x y.1))
    (fun l y => ∀ θ, (∀ x ∈ l, (vw x).fine θ) → Et o (F.at' (ht y.1)) (upH ((v 0).h P) (F.h (ht y.1))) a 1 (v (ht y.1)).r (sg θ) (stepsAt oh vw θ l (ht y.1)) (D l) y.2.2.1 (hc o y.2.2.2))
    (fun l => ¬ ((∀ x ∈ l, Gd x) ∧ NC o.H (zero o) (D l) ∧ ¬ Ex l)) (fun y => by unfold wt; split <;> decide) (fun s y => ⟨y.1.mono (dm s), y.2.1, y.2.2.imp_right fun ⟨x, p, q⟩ => ⟨x, s p, q⟩⟩)
    (fun s => mt fun y => ⟨fun x m => y.1 x (s m), y.2.1.mono (dm s), fun ⟨x, p, n, q, e⟩ => y.2.2 ⟨x, s p, n, q.imp_right fun ⟨x, p, q⟩ => ⟨x, s p, q⟩, e⟩⟩)
    (fun l y x m lv ac op nb => ?_) R as [] ?_ ?_).more ?_).imp fun l _ z g => ?_
  · have nb := Classical.not_not.1 nb
    obtain ⟨e1, e2, e3⟩ := (lk x _ ac op).resolve_left fun e => nb.2.2 ⟨x, m, _, lv.2.2, e⟩
    obtain ⟨bs, b1, b2, b3⟩ := (nb.1 x m).1.2 _ y.2 nb.2.1 (dx m) (e2.trans lv.2.1) lv.1
    have : ∀ b, ∃ n, b ∈ bs → Kid x n ∧ Acc n ∧ ht n = ht y.1 ∧ rk n < rk y.1 ∧ rt n = b.top o := fun b => (Classical.em (b ∈ bs)).elim (fun i => (e3 _ (b2 b i).1).imp fun _ z _ => z) fun i => ⟨y.1, fun j => (i j).elim⟩
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice this
    refine ⟨bs.map fun b => (c b, b), by simpa only [ws, map_map, Function.comp_def] using b1, forall_mem_map.2 fun b i => let ⟨p1, p2, _, p4, p5⟩ := hc b i; ⟨⟨(b2 b i).2, p5, .inr ⟨x, m, p1⟩⟩, p2, p4, p1⟩, fun u s n t θ i => ?_⟩
    have n := Classical.not_not.1 n
    rw [← e1]
    exact b3 θ _ _ (i x (s m)) (fun _ z => mem_flatMap.2 ⟨x, mem_filter.2 ⟨s m, decide_eq_true rfl⟩, z⟩) (dm s) (cx _ n.1 n.2.1 i) fun b j => by have := t _ (mem_map_of_mem j) θ i; rwa [(hc b j).2.2.1, ← e1] at this
  · have : ∀ l : List (Nm × Am W4), ws (fun y => wt y.2) l ≤ 8 * l.length := fun l => by
      induction l with | nil => exact Nat.le_refl _ | cons y l i => have : wt y.2 ≤ 8 := (by unfold wt; split <;> decide); simp only [ws, map_cons, sum_cons, length_cons] at *; omega
    simpa only [as, length_flatMap, length_map] using this as
  · exact forall_mem_flatMap.2 fun q m => forall_mem_map.2 fun z i => let ⟨p1, p2, _, p4, p5⟩ := st q m; ⟨⟨(shown0 (F.ok _).on p1 i).mono (dq m), p5, .inl (mem_map_of_mem m)⟩, p2, p4⟩
  · exact fun _ z => by obtain ⟨y, p, rfl⟩ := mem_map.1 z; obtain ⟨q, m, p⟩ := mem_flatMap.1 p; obtain ⟨_, -, rfl⟩ := mem_map.1 p; exact mem_map_of_mem m
  refine Classical.or_iff_not_imp_left.2 fun ne => (orBad fun nc θ i => ?_).enc (fun a => a.1 < 64 ∨ 128 ≤ a.1 ∧ a.1 < 2000) (fun a d => opsQuad_other _ _ _ _ (by omega) a.2)
    (fun _ _ x y e => have := input_inj (by omega) (by omega) (congrArg (·.flatMap w4.enc) e); Prod.ext this.2.2.2.1 this.2.2.2.2) nofun
    (forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => nat_t2, forall_mem_map.2 fun x m => (g x m).2⟩)
  have z := z.resolve_left fun n => n ⟨g, nc, ne⟩
  obtain ⟨X, p, b⟩ := gather (g := fun u => AllTrue F (fun p => sg θ p.1 p.2) [u] ∧ ∃ q ∈ Q, From o a (D l) (stepsAt oh vw θ l q.1) q.1 u) (p := fun y X => Backed F X y.1 y.2) (fun _ _ _ => back_mono _ _)
    (Q.flatMap fun q => (q.2.1.facts o (F.at' q.1)).map (q.1, ·)) (forall_mem_flatMap.2 fun q m => forall_mem_map.2 fun w j => by
      have := z _ (mem_flatMap.2 ⟨q, m, mem_map_of_mem j⟩) θ i; rw [(st q m).2.2.1] at this
      obtain ⟨y, my, mf⟩ := mem_flatMap.1 j; rw [(st q m).1 y my] at mf
      exact (backed (opsQuad_num _ _ _ _) rfl (cx _ g nc i) mf (dq m (shown0 (F.ok _).on (st q m).1 j).2.1) this).imp fun _ y => ⟨fun u n => ⟨(y.1 u n).1, q, m, (y.1 u n).2⟩, y.2⟩)
  exact ⟨X, fun u m => (p u m).2, fun fr => whole_node k (fun t y m => (p _ m).1 t y (.head _)) hB ho h.toNode fun nc => ⟨fr nc, fun z r j y m w u =>
    let ⟨p, i, m⟩ := mem_flatten.1 m; let ⟨_, i⟩ := cover h z r j p i; b (_, w) (mem_flatMap.2 ⟨_, i, mem_map_of_mem (mem_flatMap.2 ⟨y, m, u⟩)⟩)⟩⟩
end LedgerRules.RecursiveRows.CappedTexts
#print axioms LedgerRules.RecursiveRows.CappedTexts.bytes_L
