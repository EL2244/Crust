import Gyre.Async.Proof.Keys.CoverText
import Gyre.Async.Quantum.Proof.Hashed.LocAct
import Gyre.Async.Quantum.Proof.Hashed.Plan
open Gyre.Async.Coupling Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Near
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling.Cover Classical Filter
open Gyre.Async.Base.Cover (Loc)
variable {L : Type} [Field L] [Algebra Fq L] {T : Type} {l : Filter T} {t₀ : T} {H : Bytes → Common.Out}
  {h h' : T → In (V L) → Ans L} {τ : T → Place (V L) → V L} {ς : T → SaltName (V L) → ℕ} {π : T → PadName L → V L}
  (p : Game.Setup L) (u : Public)

theorem findSome_loc {α β : Type} {f : T → α → Option β} {ys : List α} (h : ∀ y, Loc l t₀ fun t => f t y) :
    Loc l t₀ fun t => ys.findSome? (f t) := by
  simpa only [List.findSome?_map, Function.comp_def, id] using (Loc.map (L := ys) h).comp fun z => z.findSome? id
theorem filterMap_loc {α β : Type} {f : T → α → Option β} {ys : List α} (h : ∀ y, Loc l t₀ fun t => f t y) :
    Loc l t₀ fun t => ys.filterMap (f t) := by
  filter_upwards [Loc.list (L := ys) fun y _ => h y] with t e
  exact List.filterMap_congr e
theorem field_loc {X : Type} (sid : X → Sd L) {a : T → X → V L} (ha : ∀ x, Loc l t₀ fun t => a t x) (x) :
    Loc l t₀ fun t => inField sid (a t) x := (ha x).comp fun v c => (onto L (degree (sid x).committee) (v c) : L)
abbrev bare : Game.Setup L := { p with cor := fun _ => true }
def quiet (z : Circ Fq (V L) ℕ) : Ctx Fq (V L) ℕ := { calm (bare p) u z with cor := p.cor }
theorem params_orc (h τ π strm) {z₀ z : Circ Fq (V L) ℕ} (e : z = orcC z₀ z) :
    params p u h τ π z strm = orc (quiet p u z₀) (params p u h τ π z strm) := by
  rw [e]
  rfl
theorem orcC_self (z : Circ Fq (V L) ℕ) : z = orcC z z := rfl
theorem game_orc (h τ π) : game p u H h τ π = orc (quiet p u (p.circuit u H)) (game p u H h τ π) := by
  unfold game
  exact params_orc p u h τ π _ (orcC_self _)
section
variable (hh : ∀ x, Loc l t₀ fun t => h t x)
include hh
theorem link_loc : ∀ (v : List (V L)) y k, Loc l t₀ fun t => link (h t) y k v
  | _ :: _ :: v, _, k => Loc.app (fun t y' => link (h t) y' (k + 1) v) (hh _) (link_loc v _ _)
  | [], _, _ | [_], _, _ => .const _
theorem linkPts_loc : ∀ (v : List (V L)) y k, Loc l t₀ fun t => linkPts (h t) y k v
  | _ :: _ :: v, _, k => (Loc.app (fun t y' => linkPts (h t) y' (k + 1) v) (hh _) (linkPts_loc v _ _)).comp (_ :: ·)
  | [], _, _ | [_], _, _ => .const _
theorem calls_loc (hτ : ∀ x, Loc l t₀ fun t => τ t x) (x) : Loc l t₀ fun t => calls (h t) (τ t) x := by
  cases x
  case deal s i n Hd =>
    exact Loc.app (fun t (y : Ans L) => (if n = 0 then y else link (h t) (h t (.totals y.1 (Hd.roots.drop s.n))) 2 Hd.masked).2)
      (hh _) ((Loc.ite (.const _) (Loc.app (fun t y => link (h t) y 2 Hd.masked) (hh _) (link_loc hh ..))).comp Prod.snd)
  case kings dg => exact (hh _).comp Prod.snd
  case check s st j b pf =>
    simp only [calls]
    cases pf.dg with
    | none => exact .const _
    | some dg =>
      exact (Loc.app (fun t y => link (h t) y 1 pf.masked) (Loc.app (fun t (y : Ans L) => h t (.check s st j dg.deal y.1 pf.ts))
        (hh _) (hh _)) (link_loc hh ..)).comp Prod.snd
  all_goals exact hτ _
theorem muls_loc (x) : Loc l t₀ fun t => muls (h t) x :=
  Loc.app (fun t (y : Ans L) => (if x.n = 0 then y else link (h t) (h t (.next y.1 1 x.pf.ts)) 2 x.pf.masked).2) (hh _)
    ((Loc.ite (.const _) (Loc.app (fun t y => link (h t) y 2 x.pf.masked) (hh _) (link_loc hh ..))).comp Prod.snd)
theorem digs_loc (hh' : ∀ x, Loc l t₀ fun t => h' t x) : DigsLoc l t₀ fun t => digs p (h t) (h' t) where
  leaf z n := by
    simp only [digs]
    split
    exacts [(hh' _).comp fun y => (y.1 : ℕ), (hh _).comp fun y => (y.1 : ℕ)]
  list z := (hh _).comp fun y => (y.1 : ℕ)
  node a b := (hh _).comp fun y => (y.1 : ℕ)
  vec s st j k e := by
    simp only [digs]
    split
    exacts [(hh' _).comp fun y => (y.1 : ℕ), (hh _).comp fun y => (y.1 : ℕ)]
theorem ptsD_loc (s i Hd) : Loc l t₀ fun t => ptsD (h t) s i Hd :=
  Loc.app (fun t (y : Ans L) => In.deal s i { Hd with roots := Hd.roots.take s.n, masked := [], shown := [] } ::
      In.totals y.1 (Hd.roots.drop s.n) :: linkPts (h t) (h t (.totals y.1 (Hd.roots.drop s.n))) 2 (Hd.masked.take 58)) (hh _)
    ((Loc.app (fun t y => linkPts (h t) y 2 (Hd.masked.take 58)) (hh _) (linkPts_loc hh ..)).comp fun z => _ :: _ :: z)
theorem ptsK_loc (s st j pf) : Loc l t₀ fun t => ptsK (h t) s st j pf := by
  unfold ptsK
  cases pf.dg with
  | none => exact .const _
  | some dg =>
    exact Loc.app (fun t (y : Ans L) => In.kings dg :: In.check s st j dg.deal y.1 pf.ts ::
        linkPts (h t) (h t (.check s st j dg.deal y.1 pf.ts)) 1 (pf.masked.take 58)) (hh _)
      ((Loc.app (fun t y => linkPts (h t) y 1 (pf.masked.take 58)) (hh _) (linkPts_loc hh ..)).comp fun z => _ :: _ :: z)
theorem ptsM_loc (s ds st j pf) : Loc l t₀ fun t => ptsM (h t) s ds st j pf :=
  Loc.app (fun t (y : Ans L) => In.prove s ds st j pf.hashes :: In.next y.1 1 pf.ts ::
      linkPts (h t) (h t (.next y.1 1 pf.ts)) 2 (pf.masked.take 58)) (hh _)
    ((Loc.app (fun t y => linkPts (h t) y 2 (pf.masked.take 58)) (hh _) (linkPts_loc hh ..)).comp fun z => _ :: _ :: z)
theorem nodePts_loc : ∀ d ds, Loc l t₀ fun t => nodePts p (h t) d ds
  | 0, _ => .const _
  | d + 1, _ => Cover.Loc.append (Cover.Loc.append (nodePts_loc d _) (nodePts_loc d _))
      (Loc.comp₂ (fun a b => [In.node a b]) ((digs_loc p hh hh).tree ..) ((digs_loc p hh hh).tree ..))
theorem leafPts_loc (lf) : Loc l t₀ fun t => leafPts p (h t) lf :=
  ((digs_loc p hh hh).stub lf).comp fun z => [In.list { lf with part := 0 }, stubIn z]
theorem rootPts_loc (s lvs) : Loc l t₀ fun t => rootPts p (h t) s lvs :=
  Cover.Loc.append (Cover.Loc.append (Coupling.Cover.Loc.flatMap (leafPts_loc p hh))
    (Loc.app (fun t ds => nodePts p (h t) (Plan.lg s.m) ds) (Loc.map (L := lvs.dropLast) (digs_loc p hh hh).leafDig)
      (nodePts_loc p hh ..))) (Coupling.Cover.Loc.flatMap fun z => Loc.comp₂ (fun a b => [In.leaf z 0, .node a b])
    ((digs_loc p hh hh).leaves _ _) ((digs_loc p hh hh).leaf z 0))
theorem sumPts_loc (s zs) : Loc l t₀ fun t => sumPts p (h t) s zs :=
  Cover.Loc.append (.const _) (Loc.app (fun t ds => nodePts p (h t) (Plan.lg s.m) ds)
    ((digs_loc p hh hh).totalDigs zs) (nodePts_loc p hh ..))
theorem pathPts_loc : ∀ ws v n, Loc l t₀ fun t => pathPts (h t) v n ws
  | [], _, _ => .const _
  | _ :: ws, _, n => (Loc.app (fun t (y : Ans L) => pathPts (h t) y.1 (n / 2) ws) (hh _) (pathPts_loc ws ..)).comp (_ :: ·)
theorem msgPts_loc (m) : Loc l t₀ fun t => msgPts (h t) m := by
  unfold msgPts
  split
  exacts [ptsK_loc hh .., .const _]
variable {c : Ctx Fq (V L) ℕ} {o : T → Ctx Fq (V L) ℕ} {sup : Sd L → List Shape → List Val} (R : Reads l t₀ sup o) (x : Proc ℕ (V L))
include R
theorem chainPts_loc (b) : Loc l t₀ fun t => chainPts p (h t) (orc c (o t)) x b := by
  unfold chainPts
  split
  · rename_i s b keys N
    exact (Loc.bind (Loc.ofilter (.const (c.live x s)) fun _ => (R.actDeal (c := c) x b keys N).comp Option.isSome) fun y =>
      Loc.omap (.const (c.prevFor .none x s b)) fun prev => Loc.app (fun t Hd => ptsD (h t) s y.1 Hd)
        ((digs_loc p hh hh).header (c := c) R y.1 prev N keys y.2) (ptsD_loc hh ..)).comp (·.getD [])
  · exact ptsD_loc hh ..
  iterate 4 exact (Loc.omap (.const _) fun Hd => ptsD_loc hh _ _ Hd).comp (·.getD [])
  · rename_i s st
    exact (Loc.bind (.const (c.live x s)) fun y => Loc.bind (R.mulOn x st 1) fun pub => Loc.omap (.const _) fun dg =>
      Loc.app (fun t pf => ptsK (h t) s st y.1 pf) (R.checkOn (c := c) (s := s) (pt := fun _ => c.myPt x s)
        (fun _ _ _ => .const _) pub st y.1 dg) (ptsK_loc hh ..)).comp (·.getD [])
  · exact .const _
  · exact (Loc.omap (.const _) fun pf => ptsK_loc hh _ _ _ pf).comp (·.getD [])
  · rename_i s st salts
    refine Loc.comp (fun z : Option (List _) => z.getD []) (Loc.bind ((digs_loc p hh hh).mulSend R x st salts) fun r =>
      Loc.bind (R.gate x st 2) fun pub => ?_)
    refine findSome_loc fun y => ?_
    cases y
    case proved => exact (ptsM_loc hh ..).comp some
    all_goals exact .const _
  · rename_i s st j
    exact (Loc.bind (R.mulOn x st 2) fun pub => Loc.omap (.const _) fun pf => ptsM_loc hh _ _ _ _ pf).comp (·.getD [])
  · exact .const _
omit R in
theorem wayPts_loc (way b) : Loc l t₀ fun t => wayPts p (h t) (orc c (o t)) x way b := by
  have path (y n ws) : Loc l t₀ fun t => pathPts (h t) (h t y).1 n ws :=
    Loc.app (fun t (y : Ans L) => pathPts (h t) y.1 n ws) (hh _) (pathPts_loc hh ..)
  simp only [wayPts, tested_orc, summed_orc]
  exact Cover.Loc.append (Cover.Loc.append
    (Coupling.Cover.Loc.flatMap fun ⟨s, i, Hd, j, lf⟩ => Loc.ite (Cover.Loc.append (leafPts_loc p hh lf)
      (Loc.app (fun t z => pathPts (h t) (h t (stubIn z)).1 (s.members.idxOf lf.h) ((way.leaf j lf.h).take 8))
        ((digs_loc p hh hh).stub lf) (path ..))) (.const _))
    (Coupling.Cover.Loc.flatMap fun ⟨s, i, Hd, j, z⟩ => Loc.ite ((path ..).comp (_ :: ·)) (.const _)))
    (Coupling.Cover.Loc.flatMap fun ⟨s, i, Hd, j⟩ => (path ..).comp (_ :: ·))
theorem woodPts_loc (way b) : Loc l t₀ fun t => woodPts p (h t) (orc c (o t)) x way b := by
  simp only [woodPts, keyed_orc]
  refine Loc.app (fun t (g : Prop) => if g then _ ++ (trees (orc c (o t)) x b).flatMap fun z => rootPts p (h t) z.1 z.2.2.2.2 else [])
    ((digs_loc p hh hh).guard (c := c) R x way b) (Loc.ite (Cover.Loc.append (.const _) ?_) (.const _))
  exact Loc.app (fun t (z : List _) => z.flatMap fun z => rootPts p (h t) z.1 z.2.2.2.2)
    (trees_loc R x b) (Coupling.Cover.Loc.flatMap fun _ => rootPts_loc p hh ..)
theorem actPts_loc (way b) : Loc l t₀ fun t => actPts p (h t) (orc c (o t)) x way b := by
  have ch := chainPts_loc (c := c) p hh R x b
  have tot : Loc l t₀ fun t => totPts p (h t) (orc c (o t)) x b := by
    simp only [totPts]
    exact Loc.app (fun t (z : List _) => z.flatMap fun z => sumPts p (h t) z.1 z.2.2.2.2)
      (sums_loc (c := c) R x (digs_loc p hh hh) b) (Coupling.Cover.Loc.flatMap fun _ => sumPts_loc p hh ..)
  have vec : Loc l t₀ fun t => vecPts (orc c (o t)) x b :=
    (vecs_loc (c := c) R x b).comp fun z => z.map fun y => In.vec (y.1, y.2.1, y.2.2.1, y.2.2.2.1) y.2.2.2.2
  exact Cover.Loc.append (Cover.Loc.append (Cover.Loc.append (Cover.Loc.append (Loc.ite ch (.const _))
    (wayPts_loc p hh x way b)) (woodPts_loc p hh R x way b)) vec) (Loc.ite (.const _)
      (Cover.Loc.append (Cover.Loc.append (ch.comp (List.take 1)) tot) (ch.comp (List.drop 1))))

end
theorem named_loc (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hς : ∀ x, Loc l t₀ fun t => ς t x) (σ a) :
    Loc l t₀ fun t => named p (τ t) (ς t) σ a := by
  unfold named
  split
  exacts [.const _, .const _, resolve_loc p hτ hς σ _]
theorem move_loc (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hς : ∀ x, Loc l t₀ fun t => ς t x) (a σ)
    {step : T → Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))} (k : ∀ a', Loc l t₀ fun t => step t a' σ) :
    Loc l t₀ fun t => move p (τ t) (ς t) (step t) a σ :=
  Loc.comp (Option.filter _) (Loc.bind (named_loc p hτ hς σ a) k)
theorem see_loc {D : T → Digs ℕ (V L)} (d : DigsLoc l t₀ D) {c : Ctx Fq (V L) ℕ} {o : T → Ctx Fq (V L) ℕ} {sup}
    (R : Reads l t₀ sup o) (σ) : Loc l t₀ fun t => see p (D t) (orc c (o t)) σ := by
  simp only [see]
  refine Loc.comp (Prod.mk _) (Coupling.Cover.Loc.flatMap fun x => ?_)
  refine filterMap_loc fun y => ?_
  split
  · next s j Hd key item =>
    exact (Cover.Loc.append (Loc.app (fun t ds => levels (D t) (Plan.lg s.m) ds)
      (Loc.map (L := (c.mkRoot s (positionOf x s) Hd.prev Hd.N j key item).dropLast) d.leafDig) (d.levels ..))
      (Loc.map (L := (c.mkRoot s (positionOf x s) Hd.prev Hd.N j key item).getLast?.toList) fun z => d.leaf z 0)).comp
        fun z => some (z, ([] : List (List (V L))))
  · next s keys Hd =>
    exact Loc.omap (.const _) fun y => Loc.app (fun t (zs : List (Leaf ℕ (V L))) =>
        (levels (D t) (Plan.lg s.m) (totalDigs (D t) zs), zs.map (·.frag)))
      (DigsLoc.totals (c := c) R (fun u => R.weighs (c := c) (s := s) y.1 Hd u) y.1 Hd.prev Hd.N keys y.2)
      ((Loc.app (fun t ds => levels (D t) _ ds) (d.totalDigs _) (d.levels ..)).comp (·, _))
  · exact .const _

variable (hh : ∀ x, Loc l t₀ fun t => h t x) (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hς : ∀ x, Loc l t₀ fun t => ς t x)
  (hπ : ∀ x, Loc l t₀ fun t => π t x)
include hh hτ hπ
theorem params_reads (z₀) {z : T → Circ Fq (V L) ℕ} (hz : CircReads l t₀ z) (e : ∀ t, z t = orcC z₀ (z t))
    {strm : T → Sd L → ℕ → ℕ → ℕ → V L → Use → V L} (hs : ∀ s b i j key v, Loc l t₀ fun t => strm t s b i j key v) :
    Reads l t₀ (quiet p u z₀).layout fun t => params p u (h t) (τ t) (π t) (z t) (strm t) := by
  have R := proved_reads (c := Cover.still (bare p).toSetup u.1 z₀ 0) (bare p) (field_loc sidOf (calls_loc hh hτ))
    (field_loc (·.s) (muls_loc hh)) (padded_reads (bare p) u (field_loc sidOf (calls_loc hh hτ)) hπ hz hs)
  simp only [← padded_orc (bare p) u _ _ _ (e _), ← params_eq] at R
  exact ⟨R.strm, R.colW, R.coefW, R.masked, R.forms, R.digestW, R.chkMasked, R.chkForms, R.mulForms, R.weight, R.mulMasked, R.cforms, R.prods,
    R.runs, R.live, R.accepts, R.result, R.pad, R.omega, R.tee, R.bits, R.maskedDealt, R.formsDealt⟩
theorem game_reads : Reads l t₀ (quiet p u (p.circuit u H)).layout fun t => game p u H (h t) (τ t) (π t) := by
  unfold game
  exact params_reads p u hh hτ hπ _ (.const _) (fun _ => orcC_self _) fun _ _ _ _ _ _ => hτ _
theorem step_loc (way a σ) : Loc l t₀ fun t => step (digs p (h t) (h t)) (game p u H (h t) (τ t) (π t)) way a σ := by
  have := (digs_loc p hh hh).step (c := quiet p u (p.circuit u H)) (game_reads (H := H) p u hh hτ hπ) way a σ
  simpa only [← game_orc] using this
include hς
theorem reply_loc (x σ) : Loc l t₀ fun t => reply p u H (h t) (τ t) (ς t) (π t) x σ := by
  cases x with
  | stream => exact (hτ _).comp (·, σ)
  | hash x => exact (hh x).comp (·, σ)
  | fips => exact .const _
  | act a way =>
    exact Loc.app (fun t (r : Option (State ℕ (V L))) =>
        (r.map (see p (digs p (h t) (h t)) (game p u H (h t) (τ t) (π t))), r.getD σ))
      (move_loc p hτ hς a σ fun a' => step_loc p u hh hτ hπ way a' σ)
      ((Loc.omap (.const _) fun σ' => by
        have := see_loc p (digs_loc p hh hh) (c := quiet p u (p.circuit u H)) (game_reads (H := H) p u hh hτ hπ) σ'
        simpa only [← game_orc] using this).comp (·, _))
theorem reads_loc (x σ) : Loc l t₀ fun t => reads p u H (h t) (τ t) (ς t) (π t) x σ := by
  cases x
  case act a way =>
    refine Loc.app (fun t (r : Option (Act ℕ (V L))) => match r with
      | some (.loc pid b) => (σ.running pid).elim [] fun x => actPts p (h t) (game p u H (h t) (τ t) (π t)) x way b
      | some (.arrive _ n) => σ.net[n]?.elim [] fun y => msgPts (h t) y.x.2
      | some (.inject _ _ m) => msgPts (h t) m
      | _ => []) (named_loc p hτ hς σ a) ?_
    split
    · rename_i pid b _
      cases σ.running pid with
      | none => exact .const _
      | some x =>
        have := actPts_loc (c := quiet p u (p.circuit u H)) p hh (game_reads (H := H) p u hh hτ hπ) x way b
        simpa only [← game_orc, Option.elim] using this
    · rename_i n _
      cases σ.net[n]? with
      | none => exact .const _
      | some y => exact msgPts_loc hh _
    · exact msgPts_loc hh _
    · exact .const _
  all_goals exact .const _
theorem kept_loc (M x z) : Loc l t₀ fun t => (look p u H (τ t) (ς t) (π t) M).kept oracle (h t) x z :=
  Loc.comp₂ (fun (r : x.Reply × State ℕ (V L)) (y : List (In (V L))) => (r.1, r.2, if oracle x then z.2 else y ++ z.2))
    (reply_loc p u hh hτ hς hπ x z.1) (reads_loc p u hh hτ hς hπ x z.1)
end Gyre.Async.Hashed.Near
