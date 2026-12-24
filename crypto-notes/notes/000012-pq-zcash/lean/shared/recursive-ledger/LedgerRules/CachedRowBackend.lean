import LedgerRules.RecursiveStatement
import LedgerRules.CachedHistory
/-! Cached row back end: leaves val (cache) beside pay (child). Stamps are derived for V without the child; at an anchor of the chain each V leaf gets the back end's rows for every large R. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows List
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (d m dp : Nat) (D : Cs W) (vs : List (View W)) (as : List (Anc W)) (Au : Auth) (us : List (Step W))
/-- the chain's views and anchors; D holds their calls -/
def Ctx : Prop := P.Ok ∧ (∃ K s, Run o P (hQuad P false true d m K) vs s ∧ Ancs o P (hQuad P false true d m K) vs as) ∧ ancsC o P as ⊆ D ∧ filesCQuad o false (setOf P false vs) (P.x vs.length) ⊆ D ∧
  (∀ k < 3 + dp, ca (emp o k) (emp o k) ∈ D) ∧ (∀ y, (setOf P false vs y).length / 3 < 4 ^ (d + 1)) ∧ P.C ≤ m ∧ P.dH - P.lgE ≤ 24
/-- at an anchor of the chain, Nf is absent on each port in use -/
def Sem (a : W) (e : U) (ports : Rows W) : Prop := Can o P as a → ∀ r ∈ ports, r.b (val o) 0 = true → Span o P true (setOf P false vs) (r.w (val o) 0) (r.n (val o) 0).toNat e.toNat
/-- the steps are true without the child; each V leaf has a cache, the child's rows, or Sem (sem_px: a cache with service steps); D holds all calls -/
def Two : Prop := valid o P (outQuad P true d m) Au us ∧ (∀ s ∈ us, s.calls o ⊆ D) ∧ liftC o (lifts us) ⊆ D ∧
  ∀ x w, .v x w ∈ us → Val o P true d dp D x.anc w.e (w.hist.take m) ∨ CachedHistory.Kid o P true d D w.hr (w.hist.take m) false ∨ Sem o P vs as x.anc w.e (w.hist.take m)
-- The history inputs ps are only said to exist, and their calls enter the collision alternative, which makes that alternative loose. RecursiveNode/FixedHistoryInputs fixes them by the leaf.
def Got (R : Nat) (x : VPub W U Bool) (w : VWit W U Bool) (rows : Rows W) : Prop := .v x w ∈ us ∧ ∃ ps, buildQuad o P false true d m R (setOf P false vs) w.e.toNat ps = some rows
def HeldV (R : Nat) (x : VPub W U Bool) : Prop := ∃ b w ls rows, ls ⊆ lifts us ∧ unlift o P x.anc ls = some b ∧
  Got o P d m vs us R { x with anc := b } w rows ∧ ChainCircuits.R o P (hQuad P false true d m R) Au (.v { x with anc := b }) (.v [] { w with hist := rows }) = some []
theorem R_up {Q d' m' R R' x w} : ChainCircuits.R o (upP P Q) (upH (hQuad P false true d' m' R') (hQuad (upP P Q) false true d m R)) Au (.v x) (.v [] w) = ChainCircuits.R o (upP P Q) (hQuad (upP P Q) false true d m R) Au (.v x) (.v [] w) := rfl
theorem back_mono {Hs} {F : Fam o P Hs} {X Y t f} (s : X ⊆ Y) : Backed F X t f → Backed F Y t f :=
  fun ⟨e, y, m, t, z⟩ => ⟨e, y, s m, t, z.imp_right fun ⟨x, b, ls, p, q, r, u⟩ => ⟨x, b, ls, p, q, r, fun l i => s (u l i)⟩⟩
/-- the child's rows, from a full witness -/
theorem kid_of {K x rs} {w : VWit W U Bool} (l : w.hist.length = m + P.C) (c : rowsC o d rs ⊆ D) (h : (ChainCircuits.R o P (hQuad P false true d m K) Au (.v x) (.v [] { w with hist := w.hist ++ rs })).isSome) : CachedHistory.Kid o P true d D w.hr (w.hist.take m) false := by
  simp only [ChainCircuits.R, unlift, Option.bind_some, Option.isSome_ite, Bool.and_eq_true] at h
  have h := h.2; rw [V, ok_appQ, Bool.and_eq_true] at h
  have h : P.ok (chkQuad ..) = true := h.2
  rw [chkQuad, ok_appQ, Bool.and_eq_true, take_append_of_le_length (by omega), drop_left' l] at h; exact ⟨rs, h.2, c⟩
variable {o P d m dp D vs as Au us} (ho : Gap.Ord o.lt) (hn : Safe.NumInj o) (en : Ends o) (nc : NC o.H (zero o) D) (c : Ctx o P d m dp D vs as) (u : Two o P d m dp D vs as Au us)
include ho hn en nc c u
theorem leaf_R {x w} (h : .v x w ∈ us) (k : Can o P as x.anc) : ∃ R0, ∀ R ≥ R0, ∃ rows, Got o P d m vs us R x w rows ∧ ChainCircuits.R o P (hQuad P false true d m R) Au (.v x) (.v [] { w with hist := rows }) = some [] := by
  obtain ⟨hP, ⟨K, s, rn, an⟩, aD, fD, eD, fit, hm, hw⟩ := c
  obtain ⟨_, r⟩ := leaf_ok u.1 _ h
  simp only [Step.ok, ChainCircuits.R, unlift, Option.bind_some, Option.isSome_ite, Bool.and_eq_true, beq_iff_eq] at r
  obtain ⟨⟨l, sh⟩, ok⟩ := r
  have c : ChainCircuits.ancC o w.e w.rt w.hr w.sp ∈ D := u.2.1 _ h (.tail _ (.tail _ (.head _)))
  obtain v | v := u.2.2.2 x w h
  · exact (val_R hP ho hn en nc rn an aD fD eD fit hm hw Au k c l sh ok v).imp fun _ g R e => (g R e).imp fun _ y => ⟨⟨h, y.1⟩, y.2⟩
  simp only [VWit.shape, outQuad, hQuad, Bool.and_eq_true, beq_iff_eq, replicate_zero, append_nil] at sh
  have lh : w.hist.length = m + P.C := by simpa using congrArg length sh.2
  rw [V, ok_appQ, Bool.and_eq_true] at ok
  have a : x.anc = ancOf (val o) P w.e w.rt w.hr w.sp := by
    have := all_eq_true.1 ok.1 _ (.head _); simpa [hP.on, Chk.ok, Alg.tt, show (val o).cB true = true from rfl] using this
  obtain ⟨j, le, lt, e1, e2⟩ := (a ▸ k).opn hP hn nc rn an aD c
  have x24 : j ≤ 2 ^ 24 := Nat.le_trans (Nat.le_of_lt lt) (Nat.pow_le_pow_right (by omega) hw)
  obtain ⟨o1, o2⟩ := ok
  generalize hp : map _ (zip _ w.pos) = ps at o2
  have lp : ps.length = P.C := by simp [← hp, VPub.on, l, sh.1.1]
  replace o2 : P.ok (outerQuad (val o) false true (.ofNat j) (w.hist.take m) (ps.zip (w.hist.drop m))) = true := e1 ▸ o2
  rw [outerQuad_iff o false true hP (by omega)] at o2
  obtain ⟨rs, e⟩ := pool_some ho (d := d) (m := m) (n := j) (files := setOf P false vs) (cv := true) (P := P) ps.zipIdx fun p mp s z a b => by
    have hi := mk_mem_zipIdx_iff_getElem?.1 mp
    have il := (List.getElem?_eq_some_iff.1 hi).1
    have := o2 _ (mem_of_getElem? (getElem?_zip_eq_some (z := (_, _)).2 ⟨hi, getElem?_eq_getElem (by simp; omega)⟩))
    obtain ⟨y, my, t⟩ := this.1 (by simp only [owesQuad, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨s, Nat.lt_of_le_of_lt a b⟩)
    obtain ⟨u1, u2, u3⟩ := this.2 y my t
    have t : Span o P true _ (y.1.w (val o) 0) (y.1.n (val o) 0).toNat (UInt64.ofNat j).toNat := v.symm.elim (fun v => e1 ▸ v k _ (fst_mem_of_mem_zipIdx my) u1) fun v => Kid.tr (cv := true) (sv := false) hP ho hn en nc (by omega) (fun _ q => let ⟨i, p, q⟩ := mem_flatMap.1 q; fD (mem_flatMap.2 ⟨i, mem_range.2 (Nat.lt_of_lt_of_le (mem_range.1 p) le), q⟩)) (e2 ▸ v)
      (fst_mem_of_mem_zipIdx my) u1
    exact u2 ▸ t z (Nat.le_trans u3 a) (by simp only [UInt64.toNat_ofNat']; omega)
  refine ⟨rs.length, fun R g => ?_⟩
  obtain ⟨rows, b⟩ : ∃ y, buildQuad o P false true d m R (setOf P false vs) j ps = some y := ⟨_, by simp only [buildQuad, e, Option.bind_some]; exact ite_eq_left g⟩
  have q := buildQuad_ok o false true d m hP fit x24 lp hm b
  refine ⟨rows, ⟨h, ps, by rw [e1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact b⟩, ?_⟩
  have : P.ok (V (val o) P (hQuad P false true d m R) { x with anc := x.anc } { w with hist := rows }) = true := by
    rw [V, ok_appQ, Bool.and_eq_true]; exact ⟨o1, by have := q.2; rw [← e1, show j - false.toNat = j from rfl, ← e2, ← hp] at this; exact this⟩
  simp only [ChainCircuits.R, unlift, Option.bind_some, this, VWit.shape, l, sh.1.1, sh.1.2, q.1, BEq.rfl, Bool.and_self, ite_true]
/-- a V fact held at an anchor of the chain: its leaf stands at one too -/
theorem held_R {x} (k : Can o P as x.anc) (h : Held o P (outQuad P true d m) Au us (.v x)) : ∃ R0, ∀ R ≥ R0, HeldV o P d m vs Au us R x := by
  obtain ⟨b, w, ls, p, l, e, -⟩ := h
  have ⟨hP, ⟨_, _, _, an⟩, aD, _⟩ := c
  have z : b ≠ zero o := by
    obtain ⟨_, r⟩ := leaf_ok u.1 _ p
    simp only [Step.ok, ChainCircuits.R, unlift, Option.bind_some, Option.isSome_ite, Bool.and_eq_true] at r
    exact fun q => nc.nz _ (u.2.1 _ p (.tail _ (.tail _ (.head _)))) ((((V_ok hP.on r.2).1.trans (ancOf_eq hP ..)).symm.trans q :))
  exact (leaf_R ho hn en nc c u p (k.low hP nc an aD ⟨ls, fun _ q => let ⟨i, p, q⟩ := mem_flatMap.1 q; u.2.2.1 (mem_flatMap.2 ⟨i, l p, q⟩), e⟩ z)).imp fun _ g R y => let ⟨r, g⟩ := g R y; ⟨b, w, ls, r, l, e, g⟩
omit u in
theorem sem_val {a e ports} (v : Val o P true d dp D a e ports) : Sem o P vs as a e ports := fun k r i b w p q =>
  let ⟨hP, ⟨_, _, rn, an⟩, aD, fD, eD, _⟩ := c; let ⟨_, _, _, dr, mc, lf, un⟩ := v; let ⟨z, tr⟩ := dr.tr hP ho hn en nc rn an aD fD eD mc rfl; let ⟨_, le, y⟩ := un r i b
  (y.tr hn nc (tr (k.low hP nc an aD lf z)).2 : Span ..) w (Nat.le_trans (UInt64.le_iff_toNat_le.1 le) p) q
omit ho hn en nc c u
/-- o with any function g at tag 1044 (the service's keyed step) -/
def px (o : Ops W) (g : List W → W) : Ops W := { o with H := fun t xs => if t = 1044 then g xs else o.H t xs }
theorem emp_px {g} : ∀ k, emp (px o g) k = emp o k
  | 0 => rfl
  | k + 1 => by rw [emp, emp, emp_px k]; simp [CachedHistory.hc, ca, px]
set_option smartUnfolding false in
theorem Ctx.px {g} (c : Ctx o P d m dp D vs as) (e : filesCQuad (px o g) false (setOf P false vs) (P.x vs.length) ⊆ D) : Ctx (px o g) P d m dp D vs as := by
  obtain ⟨a, ⟨K, s, rn, an⟩, b, -, f, h⟩ := c
  have r : ∀ {vs s}, Run o P (hQuad P false true d m K) vs s → Run (RecursiveRows.px o g) P (hQuad P false true d m K) vs s := fun r => by induction r with | nil => exact .nil | snoc _ f e ih => exact .snoc ih f e
  exact ⟨a, ⟨K, s, r rn, an.len, fun n y e => let ⟨a, b, ⟨s, c, d⟩, e⟩ := an.opn n y e; ⟨a, b, ⟨s, r c, d⟩, e⟩⟩, b, e, fun k l => by rw [emp_px]; exact f k l, h⟩
theorem inner_px {g hr ports rs} : innerQuad (val (px o g)) P true d hr ports rs = innerQuad (val o) P true d hr ports rs := by
  have h : ∀ (l : Nat) xs, (val (px o g)).H (if l = 0 then DomainTagNumber.leaf else DomainTagNumber.quad) xs = (val o).H (if l = 0 then DomainTagNumber.leaf else DomainTagNumber.quad) xs := fun l xs => by split <;> rfl
  have r : ∀ c r, rowQuad (val (px o g)) P true d c r = rowQuad (val o) P true d c r := fun c r => by simp only [rowQuad, h]; rfl
  have s : ∀ rs a b c, runsQuad (val (px o g)) P true d hr a b c rs = runsQuad (val o) P true d hr a b c rs := fun rs => by
    induction rs with | nil => exact fun _ _ _ => rfl | cons _ _ i => intros; simp only [runsQuad, r, i]; rfl
  simp only [innerQuad, s]; rfl
/-- a cache derived with hv and bd, off collisions that count the keyed step -/
theorem sem_px {g a e ports} (ho : Gap.Ord o.lt) (hn : Safe.NumInj o) (en : Ends o) (c : Ctx o P d m dp D vs as) (f : filesCQuad (px o g) false (setOf P false vs) (P.x vs.length) ⊆ D)
    (nc : NC (px o g).H (zero o) D) (v : Val (px o g) P true d dp D a e ports) : Sem o P vs as a e ports :=
  sem_val (o := px o g) ho hn en nc (c.px f) v
end
theorem all_ge {p : α → Nat → Prop} : ∀ l : List α, (∀ y ∈ l, ∃ n, ∀ R ≥ n, p y R) → ∃ n, ∀ y ∈ l, ∀ R ≥ n, p y R
  | [], _ => ⟨0, nofun⟩
  | y :: l, h => let ⟨a, u⟩ := h y (.head _); let ⟨b, v⟩ := all_ge l fun z m => h z (.tail _ m)
    ⟨a + b, forall_mem_cons.2 ⟨fun R e => u R (by omega), fun z m R e => v z m R (by omega)⟩⟩
theorem gather {g : β → Prop} {p : α → List β → Prop} (mo : ∀ y X Y, X ⊆ Y → p y X → p y Y) : ∀ l : List α, (∀ y ∈ l, ∃ X, (∀ u ∈ X, g u) ∧ p y X) → ∃ X, (∀ u ∈ X, g u) ∧ ∀ y ∈ l, p y X
  | [], _ => ⟨[], nofun, nofun⟩
  | y :: l, h => let ⟨X, a, u⟩ := h y (.head _); let ⟨Y, b, v⟩ := gather mo l fun z m => h z (.tail _ m)
    ⟨X ++ Y, forall_mem_append.2 ⟨a, b⟩, forall_mem_cons.2 ⟨mo _ _ _ (subset_append_left ..) u, fun z m => mo _ _ _ (subset_append_right ..) (v z m)⟩⟩
/-- Soundness for the cached back end, on any instance (also one whose tag 1044 is the service's keyed step): at an anchor of the chain every fact is held, V with the back end's rows, for every large R -/
theorem cached {W} [DecidableEq W] {o : Ops W} {P d m dp D vs as Au us c ls a} {p : Pack W} (ho : Gap.Ord o.lt) (hn : Safe.NumInj o) (en : Ends o) (nc : NC o.H (zero o) D) (x : Ctx o P d m dp D vs as) (u : Two o P d m dp D vs as Au us)
    (k : Can o P as a) (s : stC o P c ls a p ⊆ D) (one : ∀ y ∈ p, y.2.2 = a) (r : o.H DomainTagNumber.it [(parts o c ls).1, a] ∈ us.map (·.root o)) (b : (els o P p).map (·.1) ⊆ ls.flatten) :
    ∃ R0, ∀ f ∈ p.facts o P, ∀ R ≥ R0, Held o P (outQuad P true d m) Au us f ∧ ∀ y, f = .v y → HeldV o P d m vs Au us R y := all_ge _ fun f n => by
  have h := (sound x.1 hn u.1 one r b).of_nc (nc.mono (append_subset.2 ⟨s, fun _ z => let ⟨s, i, z⟩ := mem_flatMap.1 z; u.2.1 s i z⟩)) f n
  obtain ⟨y, q, n⟩ := mem_flatMap.1 n
  simp only [Body.facts, x.1.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at n
  obtain ⟨_, -, rfl | rfl⟩ := n
  · exact (held_R ho hn en nc x u (one y q ▸ k :) h).imp fun _ z R i => ⟨h, fun _ j => Fact.v.inj j ▸ z R i⟩
  · exact ⟨0, fun _ _ => ⟨h, nofun⟩⟩
/-- End theorem for the cached back end. v R = the dials with R rows. Off collisions in D there is R0 such that, for a node with R >= R0 (no rule reads R), units X made of the steps and of the back end's rows meet whole_node. -/
theorem whole_V {net chid pk Kp P a} {v0 : Nat → Dial} {Ver : W4 × W4 → Prop} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln ch B c dp D vs as β} {Q : List (Nat × Pack W4 × β)} (e : Nat × Pack W4 × β → List (Step W4) × List (List W4) × W4)
    (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ y, (r.length, p, y) ∈ Q) (hB : Tg B) : let o := opsQuadK net chid pk Kp; let v := fun R t => { v0 t with R := R }; let Pt := fun t => upP P (v0 t).par
    NC o.H (zero o) D → (∀ q ∈ Q, let t := q.1; Ctx o (Pt t) (v0 t).d (v0 t).m dp D vs as ∧ Two o (Pt t) (v0 t).d (v0 t).m dp D vs as (quorum (v0 t).r a) (e q).1 ∧ Can o (Pt t) as (e q).2.2 ∧
      stC o (Pt t) c (e q).2.1 (e q).2.2 q.2.1 ⊆ D ∧ (∀ y ∈ q.2.1, y.2.2 = (e q).2.2) ∧ o.H DomainTagNumber.it [(parts o c (e q).2.1).1, (e q).2.2] ∈ (e q).1.map (·.root o) ∧ (els o (Pt t) q.2.1).map (·.1) ⊆ (e q).2.1.flatten ∧
      ∀ y w, .s y w ∈ (e q).1 → ∀ p ∈ SIn.ports (val o) (Pt t) (quorum (v0 t).r a) (y, w), Ver p) →
    ∃ R0, ∀ R ≥ R0, ∀ k : DialOk P (v R), let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J)
      hon.Ok a F → NodeO o P ((v R 0).h P) F.sch Ln ch s → ∃ X, (∀ u ∈ X, ∃ q ∈ Q, u ∈ units q.1 (e q).1 ∨ ∃ x w rows, Got o (Pt q.1) (v0 q.1).d (v0 q.1).m vs (e q).1 R x w rows ∧ u = .inl (q.1, .inr (.v x, .v [] { w with hist := rows }))) ∧
        ((NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Fresh ch) → OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
          (hon.Safe o P ((v R 0).h P) a Ver J ch))) := by
  intro o v Pt nc g
  let l := Q.flatMap fun q => (q.2.1.facts o (Pt q.1)).map (q, ·)
  have H : ∀ y ∈ l, y.1 ∈ Q ∧ Held o (Pt y.1.1) (outQuad (Pt y.1.1) true (v0 y.1.1).d (v0 y.1.1).m) (quorum (v0 y.1.1).r a) (e y.1).1 y.2 ∧ (∀ i w, y.2 ≠ .d i w) ∧ ∀ x, y.2 = .v x → x.anc = (e y.1).2.2 :=
    forall_mem_flatMap.2 fun q m => forall_mem_map.2 fun f n => by
      obtain ⟨g1, g2, -, g4, g5, g6, g7, -⟩ := g q m
      obtain ⟨y, p, r⟩ := mem_flatMap.1 n
      refine ⟨m, (sound g1.1 (opsQuad_num _ _ _ _) g2.1 g5 g6 g7).of_nc (nc.mono (append_subset.2 ⟨g4, fun _ z => let ⟨s, i, z⟩ := mem_flatMap.1 z; g2.2.1 s i z⟩)) f n, fact_vs r, ?_⟩
      rintro x rfl; simp only [Body.facts, g1.1.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at r
      obtain ⟨_, -, r | r⟩ := r <;> cases r; exact g5 y p
  obtain ⟨R0, h⟩ := all_ge (p := fun y R => ∀ x, y.2 = .v x → HeldV o (Pt y.1.1) (v0 y.1.1).d (v0 y.1.1).m vs (quorum (v0 y.1.1).r a) (e y.1).1 R x) l fun y m => by
    obtain ⟨q, x | _ | _⟩ := y
    · have ⟨a1, a2, _, a4⟩ := H _ m; have ⟨g1, g2, g3, _⟩ := g q a1
      exact (held_R (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_ends _ _ _ _) nc g1 g2 (a4 x rfl ▸ g3) a2).imp fun _ z R i x' j => Fact.v.inj j ▸ z R i
    all_goals exact ⟨0, fun _ _ _ => nofun⟩
  refine ⟨R0, fun R i k ho n => ?_⟩
  obtain ⟨X, p, b⟩ := gather (g := fun u => AllTrue (famQ net chid pk Kp a k) Ver [u] ∧ ∃ q ∈ Q, u ∈ units q.1 (e q).1 ∨ ∃ x w rows, Got o (Pt q.1) (v0 q.1).d (v0 q.1).m vs (e q).1 R x w rows ∧ u = .inl (q.1, .inr (.v x, .v [] { w with hist := rows })))
    (p := fun y X => Backed (famQ net chid pk Kp a k) X y.1.1 y.2) (fun _ _ _ => back_mono _ _) l fun y m => by
    obtain ⟨a1, a2, a3, -⟩ := H y m
    obtain ⟨q, x | y | _⟩ := y
    · obtain ⟨b, w, ls, rows, z1, z2, z3, z4⟩ := h _ m R i x rfl
      exact ⟨.inl (q.1, .inr (.v { x with anc := b }, .v [] { w with hist := rows })) :: ls.map .inr, forall_mem_cons.2 ⟨⟨fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨[], (R_up ..).trans z4, nofun⟩, q, a1, .inr ⟨_, _, _, z3, rfl⟩⟩,
        forall_mem_map.2 fun l j => ⟨by simp [AllTrue], q, a1, .inl (mem_append_left _ (mem_map_of_mem (z1 j)))⟩⟩, _, _, .head _, .head _, .inr ⟨x, b, ls, rfl, rfl, unlift_up ls _ ▸ z2, fun _ j => .tail _ (mem_map_of_mem j)⟩⟩
    · obtain ⟨w, z, r⟩ := a2; obtain ⟨ps, r⟩ := Option.isSome_iff_exists.1 r
      refine ⟨[.inl (q.1, .inr (.s y, .s w))], forall_mem_singleton.2 ⟨fun _ _ j => ?_, q, a1, .inl (mem_append_right _ (mem_flatMap.2 ⟨_, z, .head _⟩))⟩, _, _, .head _, .head _, .inl rfl⟩
      cases mem_singleton.1 j; refine forall_mem_singleton.2 ⟨ps, (R_s ..).trans ((R_s ..).symm.trans r), ?_⟩
      cases (Option.ite_none_right_eq_some.1 r).2; rw [(g q a1).1.1.on]; exact (g q a1).2.2.2.2.2.2.2 y w z
    · exact (a3 _ _ rfl).elim
  exact ⟨X, fun u m => (p u m).2, fun f => whole_node k (fun t y m => (p _ m).1 t y (.head _)) hB ho n fun nc => ⟨f nc, fun z r j y m w u =>
    let ⟨p, i, m⟩ := mem_flatten.1 m; let ⟨_, i⟩ := cv z r j p i; b (_, w) (mem_flatMap.2 ⟨_, i, mem_map_of_mem (mem_flatMap.2 ⟨y, m, u⟩)⟩)⟩⟩
variable {net chid pk Kp P a} {v : Nat → Dial} {k : DialOk P v} {Ln ch} {s : St W4 (Win W4 × Ch W4)} (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s)
include h
/-- the node gives whole_V's premises on the chain: the run and anchors in Ctx, and Can (node_R gives the node at every R) -/
theorem node_ctx (t) : let o := opsQuadK net chid pk Kp; let c := ch.map (Fam.mb o); let Q := upP P (v t).par; let as := (archS o P ((v 0).h P) (famQ net chid pk Kp a k).sch c).ancs
    (∃ K s, Run o Q (hQuad Q false true (v t).d (v t).m K) (viewsM o P c) s ∧ Ancs o Q (hQuad Q false true (v t).d (v t).m K) (viewsM o P c) as) ∧ ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, Can o Q as y.2.2 := by
  intro o c Q as
  have sp := h.split.1.spec (Fam.sch_ok _) (v t).par ((v t).h Q)
  have r : ∀ {vs s}, Run o Q (((v 0).h P).re ((v t).h Q)) vs s → Run o Q ((v t).h Q) vs s := fun r => by induction r with | nil => exact .nil | snoc _ f e ih => exact .snoc ih f e
  refine ⟨⟨_, _, r sp.run, sp.anc.len, fun n y e => let ⟨a, b, ⟨s, c, d⟩, e⟩ := sp.anc.opn n y e; ⟨a, b, ⟨s, r c, d⟩, e⟩⟩, ?_⟩
  rintro l z ⟨p, rfl⟩ y m
  have q := h.split.1; rw [map_append] at q
  obtain ⟨_, _ | ⟨q1, q2⟩, -⟩ := q.suffix
  obtain ⟨an, e, u⟩ := (q1.body (Fam.sch_ok _) q2 y m).known
  rw [map_cons, append_cons] at q
  obtain ⟨_, -, w, q⟩ := q.suffix
  exact ⟨_, an, by simp only [as, c]; rw [map_append, map_cons, append_cons, ← q, getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, u.symm⟩
omit h in
theorem node_re {W} [DecidableEq W] {o : Ops W} {P Hs G Ln ch s} {c c' : Sched} (e : ∀ t, (c t).1 = (c' t).1) (h : NodeO o P Hs c Ln ch s) : NodeO o P (Hs.re G) c' Ln ch s := by
  induction h with
  | nil => exact .nil
  | @cons _ s l _ _ z _ a ih => rw [e] at a; exact NodeO.cons (Hs := Hs.re G) (sch := c') (l := l) (s' := z) ih a
theorem node_R (R) : NodeO (opsQuadK net chid pk Kp) P ({ v 0 with R := R }.h P) (famQ net chid pk Kp a (v := fun t => { v t with R := R }) ⟨k.base, k.each⟩).sch Ln ch s :=
  (node_re (G := Dial.h { v 0 with R := R } P) (c := (famQ net chid pk Kp a k).sch) (c' := (famQ net chid pk Kp a (v := fun t => { v t with R := R }) ⟨k.base, k.each⟩).sch) (fun _ => rfl) h :)
end LedgerRules.RecursiveRows
#print axioms LedgerRules.RecursiveRows.cached
#print axioms LedgerRules.RecursiveRows.sem_px
#print axioms LedgerRules.RecursiveRows.node_ctx
#print axioms LedgerRules.RecursiveRows.node_R
#print axioms LedgerRules.RecursiveRows.whole_V
