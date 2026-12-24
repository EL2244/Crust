import LedgerRules.RecursiveBytes
import LedgerRules.CachedRowBackend
/-! Row back end: the typed lists of 'joined', sgt_app and kept come from one linked list, by the ids that the frames list; the cached back end on bytes. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits
variable {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {S : K → Bool}
theorem ten_eq {f g : Nat → Dg} {a b : Nat → K} : ∀ l : List Nat, ten (l.flatMap fun o => (f o).l ++ (g o).l ++ [a o, b o]) = l.map fun o => (g o).l ++ [a o, b o]
  | [] => rfl
  | _ :: l => congrArg (_ :: ·) (ten_eq l)
def Framed (Lg : Calls) (x : Ob) : Prop := x.Sat Lg ∧ check x.1.g x.1.b x.1.cap x.1.p x.1.L = true
include hL
theorem Link.typed {x l} (g : ∀ y ∈ x :: l, Framed Lg y) (s : ∀ i ∈ x.1.g.ids.flatten, S i) (h : Link x l) : Link x (l.filter (S ·.1.g.id)) := fun z m => by
  obtain ⟨y, u, e⟩ := h z m
  have ⟨a, b⟩ := g x (.head _); have ⟨c, d⟩ := g y (.tail _ u)
  rw [(fr hL a b).2.2] at m
  obtain ⟨o, n, rfl⟩ := List.mem_map.1 (ten_eq _ ▸ m :)
  refine ⟨y, List.mem_filter.2 ⟨u, ?_⟩, e⟩
  have i := ((frame_rows hL a.1 a.2.1 a.2.2 b).2.2.2.2.2.2.1 o n).2.2
  simp only [D.l, List.cons_append, List.nil_append, List.cons.injEq] at e
  rw [← (frame_rows hL c.1 c.2.1 c.2.2 d).2.1, ← e.2.2.2.2.1]
  rw [List.getD_eq_getElem?_getD] at i
  cases q : x.1.g.ids[o / 1000 - 1]? <;> rw [q] at i
  · cases i
  · exact s _ (List.mem_flatten.2 ⟨_, List.mem_of_getElem? q, i⟩)
/-- S = a set of ids closed under the children of its members with pub -/
theorem Links.typed : ∀ l : List Ob, (∀ y ∈ l, Framed Lg y ∧ (S y.1.g.id → y.1.pub → ∀ i ∈ y.1.g.ids.flatten, S i)) → Links l → Links (l.filter (S ·.1.g.id))
  | [], _, _ => trivial
  | x :: l, g, h => by
    have ih := typed l (fun y m => g y (.tail _ m)) h.2
    rw [List.filter_cons]; split
    · exact ⟨fun p => (h.1 p).typed hL (fun y m => (g y m).1) ((g x (.head _)).2 ‹_› p), ih⟩
    · exact ih
end CompiledCircuits.FrameRows
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
theorem stamps_mem {Pt q} : ∀ {xs} {ch : List (Blk W4 × β)}, q ∈ stamps Pt xs ch → ∃ l r, l :: r <:+ ch ∧ q.2.1 ∈ l.1
  | _ :: _, l :: r, m => (mem_append.1 m).elim (fun m => let ⟨_, u, e⟩ := mem_map.1 m; ⟨l, r, suffix_refl _, e ▸ (of_mem_zip u).1⟩) fun m => let ⟨a, b, c, d⟩ := stamps_mem m; ⟨a, b, c.trans (suffix_cons ..), d⟩
  | [], _, m | _ :: _, [], m => nomatch m
/-- End theorem for the row back end with cached history, on bytes. The objects are Good for V without the child; each V leaf has Val, Kid or Sem (val_app, kid_of, sem_x), each S leaf Ver; D holds the calls; files fit. -/
theorem bytes_V {net chid pk Kp P a} {v0 : Nat → Dial} (k : DialOk P v0) {Ver : W4 × W4 → Prop} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln ch B dp D} (hB : Tg B)
    {Lg} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {cv re L Check xs} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List Ob)
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let v := fun R t => { v0 t with R := R }; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let ws := fun q : Nat × Pack W4 × Bytes => opens o (Pt q.1) q.2.1
    let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, ∀ z, Vf q.1 (g q.1).top ((g q.1).rk + 2) z q.2.2 → let t := q.1; let us := steps (ob q); let d := (v0 t).d; let m := (v0 t).m
      (∀ x ∈ ob q, FrameRows.Good Lg ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) (outQuad (Pt t) true d m) (quorum (v0 t).r a) (g t).n (g t).ka x) ∧ Links (ob q) ∧ (∃ y ∈ ob q, z = Leaf.d4 y.2 169) ∧
      ((∀ u ∈ us, u.calls o ⊆ D) ∧ liftC o (lifts us) ⊆ D ∧ ∀ x w, .v x w ∈ us → CachedHistory.Val o (Pt t) true d dp D x.anc w.e (w.hist.take m) ∨ CachedHistory.Kid o (Pt t) true d D w.hr (w.hist.take m) false ∨
        Sem o (Pt t) vs as x.anc w.e (w.hist.take m)) ∧ stC o (Pt t) 4094 [(ws q).map fun l => (RecursiveRows.full o false l).1] (anc o q.2.1) q.2.1 ⊆ D ∧
      ∀ y w, .s y w ∈ us → ∀ p ∈ SIn.ports (val o) (Pt t) (quorum (v0 t).r a) (y, w), Ver p) →
    (∃ q ∈ Q, Lost (g q.1).n (g q.1).ka (hdr o (g q.1) true (anc o q.2.1) (ws q) q.2.2) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, let F := famQ net chid pk Kp a (v := v R) ⟨k.base, k.each⟩; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J)
      hon.Ok a F → ∃ X, (∀ u ∈ X, ∃ q ∈ Q, u ∈ units q.1 (steps (ob q)) ∨ ∃ x w rows, Got o (Pt q.1) (v0 q.1).d (v0 q.1).m vs (steps (ob q)) R x w rows ∧ u = .inl (q.1, .inr (.v x, .v [] { w with hist := rows }))) ∧
        ((NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Fresh ch) → OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
          (hon.Safe o P ((v R 0).h P) a Ver J ch))) := by
  intro o v Pt Q ws vs as c nc z f e
  refine Classical.or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨R0, y⟩ := whole_V (P := P) (a := a) (v0 := v0) (Ver := Ver) (s := s) (hon := hon) (Ln := Ln) (c := 4094) (dp := dp) (vs := vs) (as := as) (Q := Q)
    (fun q => (steps (ob q), [(ws q).map fun l => (RecursiveRows.full o false l).1], anc o q.2.1)) (cover h) hB nc fun q m => by
    have c := c q m; simp only [nodeR, form, Bool.and_eq_true, all_eq_true, beq_iff_eq] at c
    obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m _ c.2
    have d := (derived hL e1 e2 u (digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, z⟩
    have x := node_ctx h.toNode q.1; have f := f q.1
    obtain ⟨l, r, i, j⟩ := stamps_mem m
    obtain ⟨b, p⟩ := exists_mem_of_ne_nil q.2.1 fun w => by simp [opens, w] at c
    refine ⟨⟨(k.each _).1, x.1, f.1, f.2.1, z, f.2.2.1, f.2.2.2, k.base.2⟩, ⟨d.1, e4⟩, c.1.1 b p ▸ x.2 l r i b (mem_flatten.2 ⟨_, j, p⟩), e5, c.1.1, d.2, by simp +zetaDelta [els, opens, unit, Function.comp_def], e6⟩
  exact ⟨R0, fun R i ho => y R i ⟨k.base, k.each⟩ ho (node_R h.toNode R)⟩
end LedgerRules.RecursiveRows
#print axioms CompiledCircuits.FrameRows.Links.typed
#print axioms LedgerRules.RecursiveRows.bytes_V
