import Frm.AdRunLow
import Frm.AdPadLive
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Ev
open Frm.Mod (smul)
open Frm.Ad.Sum (Par net tot ofMod)

open Frm.Ad.Run (top low0 out_top up_low)
set_option linter.unusedSectionVars false
section
variable {K Pt N G Gt In HX Nm : Type} [CommRing K] [Mod K G] {B : BoxPar Pt K G}
  [IntModule N] [IntModule (Fin 1 → Unit → K)] [IntModule (Unit → G)]
abbrev BL (Pt In Nm : Type) := Lab (Nm × List Pt) In
abbrev BQ (In Nm : Type) (B : BoxPar Pt K G) := (EA Pt (Rq (BL Pt In Nm) B) ⊕ Std.SA Pt) ⊕ Unit
abbrev BA (In Nm : Type) (B : BoxPar Pt K G) := (EC Pt (Rq (BL Pt In Nm) B) (Fin 1 → Unit → K) (Unit → G) ⊕ (G ⊕ Bool)) ⊕ List Pt
abbrev BT (In HX Nm : Type) (B : BoxPar Pt K G) (α : Type) :=
  GP Pt G In HX G (((Pt × Act (Nm × List Pt) In) ⊕ Pt) ⊕ (BQ In Nm B ⊕ HX))
    ((Unit ⊕ Option (Late.Phs Pt G In (Nm × List Pt) K G)) ⊕ (BA In Nm B ⊕ G)) α
/-- The set [i, j] and the maps x ↦ x h of record 0 are admitted. -/
structure Duo (K : Type) [CommRing K] [Mod K G] (B : BoxPar Pt K G) (i j : Pt) : Prop where
  ne : i ≠ j
  set : B.Q [i, j]
  map : ∀ c : G, B.adm [0] fun v => smul (v 0) c
variable {i j : Pt} (h : Duo K B i j) (nm : Nm) (a : In)
def rqB (c : G) : Rq (BL Pt In Nm) B := ⟨⟨((nm, [i, j]), a, 1), [i, j], [0], fun v => smul (v 0) c⟩, h.set, h.map c⟩
def sentB {α β : Type} : α ⊕ β ⊕ (BA In Nm B ⊕ G) → G | .inr (.inr (.inl (.inl (.inl (.msg (some u)))))) => u () | _ => 0
/-- i and j get the key, approve a and begin. The network reads both messages and adds them. No party is corrupted. The output tells
whether the verifier accepts the sum. -/
noncomputable def signB (P : G) (enc : G → In → HX) (e : G → G → Gt) : BT In HX Nm B Bool :=
  .ask (.inr (.inr (.inl (.inl (.inr (.give i)))))) fun _ => .ask (.inr (.inr (.inl (.inl (.inr (.give j)))))) fun _ =>
  .ask (.inl (.inl (.key i))) fun b => match b with
  | .inl (.inl (.key (some y))) => .ask (.inr (.inr (.inr (enc y a)))) fun b => match b with
    | .inr (.inr (.inr c)) =>
      .ask (.inl (.inl (.approve (i, a, none)))) fun _ => .ask (.inl (.inl (.approve (j, a, none)))) fun _ =>
      .ask (.inr (.inl (.inl (i, .begin (nm, [i, j]) a)))) fun _ => .ask (.inr (.inl (.inl (j, .begin (nm, [i, j]) a)))) fun _ =>
      .ask (.inr (.inr (.inl (.inl (.inl (.msg i (rqB h nm a c))))))) fun u =>
      .ask (.inr (.inr (.inl (.inl (.inl (.msg j (rqB h nm a c))))))) fun w =>
        hashA (blsVf P enc e y a (some (sentB u + sentB w)))
    | _ => Prog.fail
  | _ => Prog.fail

variable (gen : Dist K) (P : G) (mk : List Pt → G)
noncomputable def earlyB := stdEarly (Pt := Pt) gen (fun x : K => smul x P) (fun _ => .pure 0) mk 0
noncomputable def bH : Step (Early Pt K K) (Pt × Nat) (Option (G × K)) := (earlyB gen P mk).hon
noncomputable def bA : Step (Early Pt K K) (Std.SA Pt) (G ⊕ Bool) := (earlyB gen P mk).adv
@[reducible] noncomputable def srcB : Src Pt G K (Std.SA Pt) (G ⊕ Bool) := ⟨Early Pt K K, (earlyB gen P mk).init, bH gen P mk, bA gen P mk⟩
theorem fixB : Fixed (srcB gen P mk) stdVal := stdEarly_fixed gen (fun x : K => smul x P) (fun _ => .pure 0) mk 0
theorem bH_key (s : Early Pt K K) (k) : bH gen P mk s (k, 0) = .pure (if k ∈ s.given then some (smul s.k P, s.k) else none, s) := rfl
theorem bA_give (s : Early Pt K K) (k) : bA gen P mk s (.give k) = .pure (.inr true, { s with given := k :: s.given }) := rfl
abbrev BS (In Nm N : Type) (B : BoxPar Pt K G) :=
  List Pt × (N × Table (Rq (BL Pt In Nm) B) (Pads Pt (Unit → G))) × BSt Pt G (BL Pt In Nm) K G × Early Pt K K
variable (Z : Par Pt (Rq (BL Pt In Nm) B) N (Fin 1 → Unit → K) (Unit → G)) (fit ok : List Pt → Prop) (ps : List (Pads Pt (Unit → G)))
  (enc : G → In → HX) (once : Bool) (uY : List G)
noncomputable def hnB : Step (BS In Nm N B) (BH Pt (BL Pt In Nm) K G ⊕ Pt) (BB G G ⊕ Unit) :=
  (engine Z fit .zero ps (asks _ B 1 (fixB gen P mk))).hon
noncomputable def adB : Step (BS In Nm N B) (BQ In Nm B) (BA In Nm B) := (engine Z fit .zero ps (asks _ B 1 (fixB gen P mk))).adv
noncomputable def bxB : Step (BS In Nm N B) (BH Pt (BL Pt In Nm) K G) (BB G G) := fun s q =>
  (wrap (box (par B s.1)).hon (bH gen P mk) s.2.2 q).map fun r => (r.1, (s.1, s.2.1, r.2))
theorem hnB_box (s q F) : (hnB gen P mk Z fit ps s (.inl q)).E F = (bxB gen P mk s q).E fun r => F (.inl r.1, r.2) := by
  show (((wrap (box (par B s.1)).hon (bH gen P mk) s.2.2 q).map fun r => (r.1, (s.2.1, r.2))).map
    fun r => ((.inl r.1 : BB G G ⊕ Unit), (s.1, r.2))).E F = _
  simp only [bxB, E_map]; rfl
theorem adB_src (s : BS In Nm N B) (q F) : (adB gen P mk Z fit ps s (.inl (.inr q))).E F =
    (bA gen P mk s.2.2.2 q).E fun r => F (.inl (.inr r.1), (s.1, s.2.1, s.2.2.1, r.2)) := by
  show ((((bA gen P mk s.2.2.2 q).map fun r => (r.1, (s.2.2.1, r.2))).map fun r => ((.inr r.1 : _ ⊕ (G ⊕ Bool)), (s.2.1, r.2))).map
    fun r => ((.inl r.1 : BA In Nm B), (s.1, r.2))).E F = _
  simp only [E_map]
theorem adB_own (s : BS In Nm N B) (e F) : (adB gen P mk Z fit ps s (.inl (.inl e))).E F =
    (draw ps s.2.1.2 (label s.1 (adm B (Mac.Vs.names s.2.2.1)) e)).E fun y => F (.inl (.inl (answer Z s.1 (adm B (Mac.Vs.names s.2.2.1))
      (fun i => Z.sh s.2.1.1 i + Z.base i fun g _ => stdVal s.2.2.2 g) y.1 (fun _ _ => 0) e)), (s.1, (s.2.1.1, y.2), s.2.2)) := by
  show (((draw ps s.2.1.2 (label s.1 (adm B (Mac.Vs.names s.2.2.1)) e)).map fun y => ((.inl (answer Z s.1 (adm B (Mac.Vs.names s.2.2.1))
      (fun i => Z.sh s.2.1.1 i + Z.base i fun g _ => stdVal s.2.2.2 g) y.1 (fun _ _ => 0) e) : _ ⊕ (G ⊕ Bool)), ((s.2.1.1, y.2), s.2.2))).map
    fun r => ((.inl r.1 : BA In Nm B), (s.1, r.2))).E F = _
  simp only [E_map]
noncomputable def tpB : Step (PS Pt G In (Nm × List Pt) K G × (BS In Nm N B × Table HX G))
    ((SH Pt In HX ⊕ Pt) ⊕ (((Pt × Act (Nm × List Pt) In) ⊕ Pt) ⊕ (BQ In Nm B ⊕ HX)))
    ((SB G G ⊕ Unit) ⊕ ((Unit ⊕ Option (Late.Phs Pt G In (Nm × List Pt) K G)) ⊕ (BA In Nm B ⊕ G))) :=
  top (W.runA ((bls gen P enc).prg once 0) ok) uY (hnB gen P mk Z fit ps) (adB gen P mk Z fit ps)
section
variable (p : PS Pt G In (Nm × List Pt) K G) (s : BS In Nm N B) (H : Table HX G)
theorem tb_src (q F) : (tpB gen P mk Z fit ok ps enc once uY (p, (s, H)) (.inr (.inr (.inl (.inl (.inr q)))))).E F =
    (bA gen P mk s.2.2.2 q).E fun r => F (.inr (.inr (.inl (.inl (.inr r.1)))), (p, ((s.1, s.2.1, s.2.2.1, r.2), H))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (adB_src gen P mk Z fit ps s q _)))
theorem tb_own (e F) : (tpB gen P mk Z fit ok ps enc once uY (p, (s, H)) (.inr (.inr (.inl (.inl (.inl e)))))).E F =
    (draw ps s.2.1.2 (label s.1 (adm B (Mac.Vs.names s.2.2.1)) e)).E fun y => F (.inr (.inr (.inl (.inl (.inl (answer Z s.1 (adm B (Mac.Vs.names s.2.2.1))
      (fun i => Z.sh s.2.1.1 i + Z.base i fun g _ => stdVal s.2.2.2 g) y.1 (fun _ _ => 0) e))))), (p, ((s.1, (s.2.1.1, y.2), s.2.2), H))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (adB_own gen P mk Z fit ps s e _)))
theorem tb_hash (x F) : (tpB gen P mk Z fit ok ps enc once uY (p, (s, H)) (.inr (.inr (.inr x)))).E F =
    (lazy uY H x).E fun r => F (.inr (.inr (.inr r.1)), (p, (s, r.2))) := (E_map _ _ _).trans ((E_map _ _ _).trans (E_map _ _ _))
theorem tb_act (q F) : (tpB gen P mk Z fit ok ps enc once uY (p, (s, H)) (.inr (.inl (.inl q)))).E F =
    (((W.run ((bls gen P enc).prg once 0) (pol ok p.2)).net p.1 q).run (low0 uY (bxB gen P mk)) (s, H)).E
      fun r => F (.inr (.inl (.inl r.1.1)), ((r.1.2, p.2), r.2)) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_run_map _ _ _ _ _).trans (up_low uY _ (hnB_box gen P mk Z fit ps) _ _ _))))
theorem tb_hon (q F) : (tpB gen P mk Z fit ok ps enc once uY (p, (s, H)) (.inl (.inl q))).E F =
    (((W.run ((bls gen P enc).prg once 0) (pol ok p.2)).hon p.1 q).run (low0 uY (bxB gen P mk)) (s, H)).E
      fun r => F (.inl (.inl r.1.1), ((r.1.2, p.2), r.2)) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_run_map _ _ _ _ _).trans (up_low uY _ (hnB_box gen P mk Z fit ps) _ _ _)))
end
theorem E_signB (hZ : ∀ l, Z.W l = l.1.W ∧ ∀ x, Z.φ l x = fun o => l.1.fn (ext K (x · o))) (ad : ∀ u w : Unit → G, u () + w () = (u + w) ()) (hok : ok [i, j])
    (hp : ps ≠ []) (hY : uY ≠ []) {e : G → G → Gt} (he : ∀ (x : K) c, e (smul x c) P = e c (smul x P)) (ω k t) :
    ((signB h nm a P enc e).run (tpB gen P mk Z fit ok ps enc once uY)
      ((fun _ => {}, []), (([], (ω, []), ⟨fun _ => none, [], []⟩, { k := k, tbl := t }), []))).E (fun r => ind (id r.1)) = 1 := by
  have ne := h.ne
  have ne' := ne.symm
  simp only [signB, E_ask, tb_src, bA_give, E_pure]
  rw [tb_hon]
  simp [W.run, run, low0, bxB, box, read1, Cache.keep, bH_key, E_ask, E_ret, E_run_bind, wrap, put, Prog.bind, Prog.map]
  rw [tb_hash, E_lazy_none rfl]
  refine (E_congr (g := fun _ => 1) _ fun c => ?_).trans (mass_unif hY)
  simp only [E_ask, tb_hon, W.run, run, E_ret]
  rw [tb_act]
  simp [ne, ne', W.run, E_run_map, pol, mem, W.party, W.pstep, Run.nmOf, Prg.name, Lev.prg, bls, Std.hbind, infos, low0, bxB, box, read1, readAll,
    Cache.keep, hok, Approved, advance, opn, inR, HP.prog, par, h.set, h.map, bH_key, E_ask, E_ret, E_run_bind, wrap, put, Prog.bind, Prog.map,
    lazy, look]
  rw [tb_act]
  simp [ne, ne', W.run, E_run_map, pol, mem, W.party, W.pstep, Run.nmOf, Prg.name, Lev.prg, bls, Std.hbind, infos, low0, bxB, box, read1, readAll,
    Cache.keep, hok, Approved, advance, opn, inR, HP.prog, par, h.set, h.map, bH_key, E_ask, E_ret, E_run_bind, wrap, put, Prog.bind, Prog.map,
    lazy, look]
  generalize hb : (⟨_, [(j, _, _), (i, _, _)], []⟩ : BSt Pt G (BL Pt In Nm) K G) = b
  have nb : Mac.Vs.names b = [(j, (rqB h nm a c).1), (i, (rqB h nm a c).1)] := by rw [← hb]; rfl
  have mi : (i, rqB h nm a c) ∈ adm B (Mac.Vs.names b) := mem_adm.2 (by simp [nb])
  have mj : (j, rqB h nm a c) ∈ adm B (Mac.Vs.names b) := mem_adm.2 (by simp [nb])
  simp only [tb_own, label, mi, if_true, draw]
  rw [@E_lazy_none _ _ (fun a b => propDecidable (a = b)) _ _ _ rfl]
  refine (E_congr (g := fun _ => 1) _ fun y => ?_).trans (mass_unif hp)
  simp only [tb_own, label, mj, if_true, draw]
  rw [@E_lazy_some _ _ (fun a b => propDecidable (a = b)) _ _ _ y (by simp [look])]
  simp only [answer, mi, mj, if_true, sentB, ad]
  generalize hx : (fun (g : Fin 1) (_ : Unit) => stdVal (Pt := Pt) { k := k, tbl := t, given := [j, i] } g) = x
  have s : Z.ψ (rqB h nm a c) i (Z.sh ω i + Z.base i x) + net (Z.W (rqB h nm a c)) y i + 0 +
      (Z.ψ (rqB h nm a c) j (Z.sh ω j + Z.base j x) + net (Z.W (rqB h nm a c)) y j + 0) = Z.φ (rqB h nm a c) x := by
    have := Sum.complete Z (ω, fun _ => y) x (rqB h nm a c)
    rw [← this]
    simp only [(hZ _).1, Sum.msg, Sum.share, show (rqB h nm a c).1.W = [i, j] from rfl, tot, List.foldr]; grind
  rw [s, (hZ _).2, ← hx]
  simp only [blsVf, hashA, E_ask]
  rw [tb_hon]
  simp [W.run, run, low0, inR, call, E_ask, E_ret, E_run_bind, Prog.bind, Prog.map, lazy, look, hashA, rqB, ext, stdVal, he]
theorem signB_run (hZ : ∀ l, Z.W l = l.1.W ∧ ∀ x, Z.φ l x = fun o => l.1.fn (ext K (x · o))) (ad : ∀ u w : Unit → G, u () + w () = (u + w) ())
    (hok : ok [i, j]) (hp : ps ≠ []) (hY : uY ≠ []) {e : G → G → Gt} (he : ∀ (x : K) c, e (smul x c) P = e c (smul x P))
    (mg : gen.mass = 1) {D : Dist N} (mD : D.mass = 1) :
    Ev.pr (W.schemeA ((bls gen P enc).prg once 0) ok uY (engine Z fit D ps (asks _ B 1 (fixB gen P mk)))) (signB h nm a P enc e) = 1 := by
  refine (out_top _ uY _ _ _).trans ?_
  show (((((gen.bind fun k => (Dist.pure fun _ => k).map fun t => ({ k := k, tbl := t } : Early Pt K K)).map
    fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt G (BL Pt In Nm) K G), s)).bind fun s => D.map fun ω =>
      (((ω, []), s) : (N × Table _ _) × _)).map fun s => (([] : List Pt), s)).E fun s : BS In Nm N B =>
      ((signB h nm a P enc e).run (tpB gen P mk Z fit ok ps enc once uY) ((fun _ => {}, []), (s, []))).E fun r => ind (id r.1)) = 1
  simp only [E_map, E_bind, E_pure, E_signB h nm a gen P mk Z fit ok ps enc once uY hZ ad hok hp hY he]
  unfold mass at mD mg
  simp only [mD, mg]
end

open Arith Unif
variable {K Pt G Gt In HX Nm : Type} [Field K] [Mod K G] [FinT K] [FinT Pt] [FinT G] {pt : Pt → K}
omit [FinT K] [FinT Pt] [FinT G] in
theorem duo_wide {i j : Pt} (ne : i ≠ j) {g : Nat} (hg : g ≤ 1) : Duo K (wideBox K 1 g : BoxPar Pt K G) i j :=
  ⟨ne, ⟨by simpa using ne, Nat.lt_succ_of_le hg⟩, fun c => ⟨⟨fun a b r => by
    rw [Mod.mul_smul r (b 0) c |>.symm, ← Mod.add_smul]; rfl, fun a b e => by simp only [e 0 (by simp)]⟩, by simp⟩⟩
/-- **A session of one-round BLS signing on shares under pads completes**: two honest signers approve, and the sum of their messages
passes the verifier with probability 1. -/
theorem bls_session (gen : Dist K) (P : G) (enc : G → In → HX) (e : G → G → Gt) (he : ∀ (x : K) c, e (smul x c) P = e c (smul x P))
    (nz : ∀ i, pt i ≠ 0) (inj : ∀ i j, pt i = pt j → i = j) {f g : Nat} (hg : g ≤ 1) (once : Bool) (mk : List Pt → G) {i j : Pt} (ne : i ≠ j)
    (nm : Nm) (a : In) {ok : List Pt → Prop} (hok : ok [i, j]) {uY : List G} (hY : uY ≠ []) (mg : gen.mass = 1) :
    let h : Degree K pt (wideBox K 1 g : BoxPar Pt K G) 1 g := wide_degree nz inj
    Ev.pr (W.schemeA ((bls gen P enc).prg (Nm := Nm) once 0) ok uY
      (plainSums _ h (stdEarly_fixed gen (bls (G₁ := G) gen P enc).pub (fun _ => .pure 0) mk 0) f)) (signB (duo_wide ne hg) nm a P enc e) = 1 := by
  intro h
  letI := ofMod K K; letI := ofMod K G
  exact signB_run (duo_wide ne hg) nm a gen P mk (shamir _ Unit h) (·.length ≤ f) ok (univ _) enc once uY (fun _ => ⟨rfl, fun _ => rfl⟩)
    (fun _ _ => rfl) hok (List.ne_nil_of_mem (mem_univ fun _ _ => 0)) hY he mg (unifT_mass _ (h := ⟨0⟩))
end Frm.Ad.Pad
