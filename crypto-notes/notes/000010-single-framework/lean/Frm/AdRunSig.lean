import Frm.AdRunLow
import Frm.AdPadLive
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
open Frm.Ad.Sum (Par net tot ofMod)
open Frm.Ad.Run (top low0 out_top up_low)
set_option linter.unusedSectionVars false
section
variable {K Pt Pb L N X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {m : Nat} {B : BoxPar Pt X O} {S : Src Pt Pb X A C}
  {val : S.σ → Nat → X} [IntModule N] [IntModule (Vals m Pt X)] [IntModule (Option Pt → O)]
  (P : Par Pt (Rq L B) N (Vals m Pt X) (Option Pt → O)) (fit : List Pt → Prop) (ps : List (Pads Pt (Option Pt → O))) (hS : Fixed S val) (d : Nat)
abbrev LS (K L N : Type) (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (m : Nat) :=
  List Pt × (N × Table (Rq L B) (Pads Pt (Option Pt → O))) × (Pt → K) × MS L O S m
noncomputable def hnS : Step (LS K L N B S m) (BH Pt L X O ⊕ Pt) (BB Pb O ⊕ Unit) := (engine P fit .zero ps (host B m d hS .zero .zero [])).hon
noncomputable def adS : Step (LS K L N B S m) ((EA Pt (Rq L B) ⊕ MA Pt L X O A) ⊕ Unit)
    ((EC Pt (Rq L B) (Vals m Pt X) (Option Pt → O) ⊕ MC m K Pt L X O C) ⊕ List Pt) := (engine P fit .zero ps (host B m d hS .zero .zero [])).adv
noncomputable def bxS : Step (LS K L N B S m) (BH Pt L X O) (BB Pb O) := fun s q =>
  (hon B S m s.1 s.2.2.2 q).map fun r => (r.1, (s.1, s.2.1, s.2.2.1, r.2))
theorem hn_box (s q G) : (hnS (K := K) P fit ps hS d s (.inl q)).E G = (bxS s q).E fun r => G (.inl r.1, r.2) := by
  show ((((hon B S m s.1 s.2.2.2 q).map fun r => (r.1, (s.2.2.1, r.2))).map fun r => (r.1, (s.2.1, r.2))).map
    fun r => ((.inl r.1 : BB Pb O ⊕ Unit), (s.1, r.2))).E G = _
  simp only [bxS, E_map]
theorem hn_fall (s i) : hnS (K := K) P fit ps hS d s (.inr i) = if fit (i :: s.1) then .pure (.inr (), (i :: s.1, s.2)) else .zero := rfl
theorem ad_host (s q G) : (adS (K := K) P fit ps hS d s (.inl (.inr q))).E G =
    (adv B S val m d [] s.2.2.1 s.1 s.2.2.2 q).E fun r => G (.inl (.inr r.1), (s.1, s.2.1, s.2.2.1, r.2)) := by
  show (((((adv B S val m d [] s.2.2.1 s.1 s.2.2.2 q).map fun r => (r.1, (s.2.2.1, r.2))).map
    fun r => ((.inr r.1 : EC Pt (Rq L B) (Vals m Pt X) (Option Pt → O) ⊕ _), (s.2.1, r.2))).map
    fun r => ((.inl r.1 : _ ⊕ List Pt), (s.1, r.2)))).E G = _
  simp only [E_map]
theorem ad_own (s e G) : (adS (K := K) P fit ps hS d s (.inl (.inl e))).E G =
    (draw ps s.2.1.2 (label s.1 (adm B (Mac.Vs.names s.2.2.2.b)) e)).E fun p => G (.inl (.inl (answer P s.1 (adm B (Mac.Vs.names s.2.2.2.b))
      (fun i => P.sh s.2.1.1 i + P.base i (vals S val m s.2.2.2)) p.1 (fun _ _ => 0) e)), (s.1, (s.2.1.1, p.2), s.2.2)) := by
  show (((draw ps s.2.1.2 (label s.1 (adm B (Mac.Vs.names s.2.2.2.b)) e)).map fun p => ((.inl (answer P s.1 (adm B (Mac.Vs.names s.2.2.2.b))
      (fun i => P.sh s.2.1.1 i + P.base i (vals S val m s.2.2.2)) p.1 (fun _ _ => 0) e) : _ ⊕ MC m K Pt L X O C), ((s.2.1.1, p.2), s.2.2))).map
    fun r => ((.inl r.1 : _ ⊕ List Pt), (s.1, r.2))).E G = _
  simp only [E_map]
end

section
open Frm.Sig
variable {K Pt N X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] {m : Nat} (S : Sigma K X Y In HX HY) {B : BoxPar Pt X (Y × X)}
  [IntModule N] [IntModule (Vals m Pt X)] [IntModule (Option Pt → Y × X)]
  (P : Par Pt (Rq (Lab Nat In) B) N (Vals m Pt X) (Option Pt → Y × X)) (i j : Pt) (a : In)
/-- The set [i, j] and the two maps of slot 0 are admitted. -/
structure Pair (B : BoxPar Pt X (Y × X)) (i j : Pt) : Prop where
  ne : i ≠ j
  set : B.Q [i, j]
  com : B.adm [0, 1] fun v => (S.φ (v 1), 0)
  resp : ∀ c : K, B.adm [0, 1] fun v => (0, v 1 + smul c (v 0))
variable {S i j} (h : Pair S B i j)
def rq1 : Rq (Lab Nat In) B := ⟨⟨(0, a, 1), [i, j], [0, 1], fun v => (S.φ (v 1), 0)⟩, h.set, h.com⟩
def rq2 (y : HY) : Rq (Lab Nat In) B := ⟨⟨(0, a, 2), [i, j], [0, 1], fun v => (0, v 1 + smul (S.chal y) (v 0))⟩, h.set, h.resp _⟩
abbrev LQ (In : Type) (B : BoxPar Pt X (Y × X)) := (EA Pt (Rq (Lab Nat In) B) ⊕ MA Pt (Lab Nat In) X (Y × X) (Std.SA Pt)) ⊕ Unit
abbrev LA (m : Nat) (K In : Type) (B : BoxPar Pt X (Y × X)) := (EC Pt (Rq (Lab Nat In) B) (Vals m Pt X) (Option Pt → Y × X) ⊕
  MC m K Pt (Lab Nat In) X (Y × X) (Pub Pt Y ⊕ Bool)) ⊕ List Pt
abbrev SA' (m : Nat) (K In HY : Type) (B : BoxPar Pt X (Y × X)) := (Unit ⊕ Option (Late.Phs Pt (Pub Pt Y) In Nat X (Y × X))) ⊕ (LA m K In B ⊕ HY)
abbrev TS (m : Nat) (K In HX HY : Type) (B : BoxPar Pt X (Y × X)) (α : Type) :=
  GP Pt (Pub Pt Y) In HX HY (((Pt × Act Nat In) ⊕ Pt) ⊕ (LQ In B ⊕ HX)) (SA' m K In HY B) α
def src (q : Std.SA Pt) : TS m K In HX HY B Unit := .ask (.inr (.inr (.inl (.inl (.inr (.src q)))))) fun _ => .ret ()
def act (k : Pt) (q : Act Nat In) : TS m K In HX HY B Unit := .ask (.inr (.inl (.inl (k, q)))) fun _ => .ret ()
def approve (k : Pt) : TS m K In HX HY B Unit := .ask (.inl (.inl (.approve (k, a, none)))) fun _ => .ret ()
def own (e : EA Pt (Rq (Lab Nat In) B)) : TS m K In HX HY B (EC Pt (Rq (Lab Nat In) B) (Vals m Pt X) (Option Pt → Y × X)) :=
  .ask (.inr (.inr (.inl (.inl (.inl e))))) fun b => match b with | .inr (.inr (.inl (.inl (.inl x)))) => .ret x | _ => Prog.fail
def sent : EC Pt (Rq (Lab Nat In) B) (Vals m Pt X) (Option Pt → Y × X) → Option Pt → Y × X | .msg (some u) => u | _ => 0
/-- The message that j would send, from its share and its pads. -/
def would (l : Rq (Lab Nat In) B) (j : Pt) : EC Pt (Rq (Lab Nat In) B) (Vals m Pt X) (Option Pt → Y × X) →
    EC Pt (Rq (Lab Nat In) B) (Vals m Pt X) (Option Pt → Y × X) → Option Pt → Y × X
  | .share (some s), .pad (some p) => P.ψ l j s + (p.1 - p.2)
  | _, _ => 0
/-- Both parties get the key and slot 0, approve a and begin. -/
def start (i j : Pt) : TS m K In HX HY B Unit :=
  (src (.give i)).bind fun _ => (src (.give j)).bind fun _ => (src (.new 0 [i, j])).bind fun _ => (src (.hand 0 i)).bind fun _ =>
    (src (.hand 0 j)).bind fun _ => (approve a i).bind fun _ => (approve a j).bind fun _ => (act i (.begin 0 a)).bind fun _ => act j (.begin 0 a)
/-- The sums of the first round are delivered to i. The result is R. -/
def round1 : TS m K In HX HY B Y :=
  (own (.msg i (rq1 a h))).bind fun u => (own (.msg j (rq1 a h))).bind fun w =>
    .ask (.inr (.inr (.inl (.inl (.inr (.dlv i (rq1 a h).1 ((sent u + sent w) none) ((sent u + sent w) (some i)))))))) fun _ =>
      .ret ((sent u + sent w) none).1
/-- The message of i in the second round and the share and pads of j give z. -/
def round2 (y R : Y) : TS m K In HX HY B X :=
  .ask (.inr (.inr (.inr (S.enc y R a)))) fun b => match b with
    | .inr (.inr (.inr c)) => (own (.msg i (rq2 a h c))).bind fun u => (own (.share j)).bind fun s => (own (.pad j i (rq2 a h c))).map fun p =>
        ((sent u + would P (rq2 a h c) j s p) none).2
    | _ => Prog.fail
/-- A session in which j is corrupted between the two rounds. The output tells whether the verifier accepts the signature. -/
noncomputable def session : TS m K In HX HY B Bool :=
  (start a i j).bind fun _ => (round1 a h).bind fun R => .ask (.inl (.inr j)) fun _ => (act i (.next 0 a)).bind fun _ =>
    .ask (.inl (.inl (.key i))) fun b => match b with
      | .inl (.inl (.key (some (.key y)))) => (round2 P a h y R).bind fun z => hashA (S.vf (Pt := Pt) (.key y) a (R, z))
      | _ => .ret false

variable (fit ok : List Pt → Prop) (ps : List (Pads Pt (Option Pt → Y × X))) (n d : Nat) (uY : List HY)
noncomputable def early' (S : Sigma K X Y In HX HY) (Pt : Type) (n : Nat) :=
  stdEarly S.gen (S.alg (Pt := Pt)).pub (fun _ => Dist.unif S.uX) mkSlot n
noncomputable def sH (S : Sigma K X Y In HX HY) (n : Nat) : Step (Early Pt X X) (Pt × Nat) (Option (Pub Pt Y × X)) := (early' S Pt n).hon
noncomputable def sA (S : Sigma K X Y In HX HY) (n : Nat) : Step (Early Pt X X) (Std.SA Pt) (Pub Pt Y ⊕ Bool) := (early' S Pt n).adv
@[reducible] noncomputable def srcS (S : Sigma K X Y In HX HY) (Pt : Type) (n : Nat) : Src Pt (Pub Pt Y) X (Std.SA Pt) (Pub Pt Y ⊕ Bool) :=
  ⟨Early Pt X X, (early' S Pt n).init, sH S n, sA S n⟩
theorem fixS (S : Sigma K X Y In HX HY) (n : Nat) : Fixed (srcS S Pt n) stdVal :=
  stdEarly_fixed S.gen (S.alg (Pt := Pt)).pub (fun _ => Dist.unif S.uX) mkSlot n
noncomputable def tp : Step (PS Pt (Pub Pt Y) In Nat X (Y × X) × (LS K (Lab Nat In) N B (srcS S Pt n) m × Table HX HY))
    ((SH Pt In HX ⊕ Pt) ⊕ (((Pt × Act Nat In) ⊕ Pt) ⊕ (LQ In B ⊕ HX))) ((SB (Pub Pt Y) HY ⊕ Unit) ⊕ SA' m K In HY B) :=
  top (W.runA (late S) ok) uY (hnS P fit ps (fixS S n) d) (adS P fit ps (fixS S n) d)
section
variable (p : PS Pt (Pub Pt Y) In Nat X (Y × X)) (s : LS K (Lab Nat In) N B (srcS S Pt n) m) (H : Table HX HY)
theorem tp_host (q G) : (tp P fit ok ps n d uY (p, (s, H)) (.inr (.inr (.inl (.inl (.inr q)))))).E G =
    (adv B (srcS S Pt n) stdVal m d [] s.2.2.1 s.1 s.2.2.2 q).E fun r =>
      G (.inr (.inr (.inl (.inl (.inr r.1)))), (p, ((s.1, s.2.1, s.2.2.1, r.2), H))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (ad_host P fit ps _ d s q _)))
theorem tp_own (e G) : (tp P fit ok ps n d uY (p, (s, H)) (.inr (.inr (.inl (.inl (.inl e)))))).E G =
    (draw ps s.2.1.2 (label s.1 (adm B (Mac.Vs.names s.2.2.2.b)) e)).E fun y => G (.inr (.inr (.inl (.inl (.inl (answer P s.1 (adm B (Mac.Vs.names s.2.2.2.b))
      (fun i => P.sh s.2.1.1 i + P.base i (vals (srcS S Pt n) stdVal m s.2.2.2)) y.1 (fun _ _ => 0) e))))),
        (p, ((s.1, (s.2.1.1, y.2), s.2.2), H))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (ad_own P fit ps _ d s e _)))
theorem tp_hash (x G) : (tp P fit ok ps n d uY (p, (s, H)) (.inr (.inr (.inr x)))).E G =
    (lazy uY H x).E fun r => G (.inr (.inr (.inr r.1)), (p, (s, r.2))) := (E_map _ _ _).trans ((E_map _ _ _).trans (E_map _ _ _))
theorem tp_act (q G) : (tp P fit ok ps n d uY (p, (s, H)) (.inr (.inl (.inl q)))).E G =
    (((W.run (late S) (pol ok p.2)).net p.1 q).run (low0 uY bxS) (s, H)).E fun r => G (.inr (.inl (.inl r.1.1)), ((r.1.2, p.2), r.2)) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_run_map _ _ _ _ _).trans (up_low uY _ (hn_box P fit ps _ d) _ _ _))))
theorem tp_hon (q G) : (tp P fit ok ps n d uY (p, (s, H)) (.inl (.inl q))).E G =
    (((W.run (late S) (pol ok p.2)).hon p.1 q).run (low0 uY bxS) (s, H)).E fun r => G (.inl (.inl r.1.1), ((r.1.2, p.2), r.2)) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_run_map _ _ _ _ _).trans (up_low uY _ (hn_box P fit ps _ d) _ _ _)))
theorem tp_fall (k G) (f : fit (k :: s.1)) : (tp P fit ok ps n d uY (p, (s, H)) (.inl (.inr k))).E G =
    G (.inl (.inr ()), ((p.1, k :: p.2), ((k :: s.1, s.2), H))) := by
  refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_ask _ _ _ _ _).trans ((E_map _ _ _).trans ?_)))
  rw [hn_fall, if_pos f, E_pure]; exact E_ret _ _ _ _
end
theorem src_hon (s : Early Pt X X) (q) : sH S n s q = .pure (match q.2 with
    | 0 => if q.1 ∈ s.given then some (.key (S.φ s.k), s.k) else none
    | g + 1 => if (g, q.1) ∈ s.handed then (s.ws g).map fun W => (.slot W none, s.tbl g) else none, s) := rfl
theorem src_adv (s : Early Pt X X) (q) : sA S n s q = .pure (match q with
    | .pub => (.inl (.key (S.φ s.k)), s)
    | .give i => (.inr true, { s with given := i :: s.given })
    | .new g W => if g < n ∧ s.ws g = none then (.inr true, { s with ws := put s.ws g (some W) }) else (.inr false, s)
    | .hand g i => if ∃ W, s.ws g = some W ∧ i ∈ W then (.inr true, { s with handed := (g, i) :: s.handed }) else (.inr false, s)) := rfl
noncomputable def cc (S : Sigma K X Y In HX HY) (i j : Pt) (k x : X) : Cache (Pub Pt Y) X :=
  put (put (fun _ => none) 0 (some (.key (S.φ k), k))) 1 (some (.slot [i, j] none, x))
noncomputable def s1 (i j : Pt) (k : X) (t : Nat → X) : Early Pt X X :=
  { k := k, tbl := t, given := [j, i], ws := put (fun _ => none) 0 (some [i, j]), handed := [(0, j), (0, i)] }
include h
theorem E_start (hn : 0 < n) (hok : ok [i, j]) (k t) : ∃ p v, (p i).ph (0, none) = .wait [.key (S.φ k), .slot [i, j] none] a [] (rq1 a h).1 ∧
    ∀ co α M H G, ((start a i j).run (tp (S := S) P fit ok ps n d uY)
      ((fun _ => {}, []), (([], co, α, { M := M, s := { k := k, tbl := t } }), H))).E G =
    G ((), ((p, []), (([], co, α, { M := M, b := ⟨cc S i j k (t 0), [(j, (rq1 a h).1, v), (i, (rq1 a h).1, v)], []⟩, s := s1 i j k t }), H))) := by
  have ne := h.ne
  have ne' := ne.symm
  refine ⟨?_, ?_, ?_, fun co α M H G => ?_⟩
  rotate_right
  · simp only [start, src, approve, act, Prog.bind, E_ask, E_ret, tp_host, adv, src_adv, E_map, E_pure, hn, true_and, if_true, put, tp_hon,
      W.run, run, Option.some.injEq, exists_eq_left', List.mem_cons, true_or, or_true]
    rw [tp_act]
    simp [ne, ne', W.run, E_run_map, pol, mem, W.party, W.pstep, Run.nmOf, Prg.name, late, infos, low0, bxS, hon, box, read1, readAll, Cache.keep,
    hok, Approved, advance, opn, inR, HP.prog, par, h.set, h.com, src_hon, E_ask, E_ret, E_run_bind, wrap, put, Prog.bind, Prog.map]
    rw [tp_act]
    simp [ne, ne', W.run, E_run_map, pol, mem, W.party, W.pstep, Run.nmOf, Prg.name, late, infos, low0, bxS, hon, box, read1, readAll, Cache.keep,
    hok, Approved, advance, opn, inR, HP.prog, par, h.set, h.com, src_hon, E_ask, E_ret, E_run_bind, wrap, put, Prog.bind, Prog.map]
    rfl
  · simp [put, ne, rq1]
theorem two_msgs (hP : Opens K P) (l : Rq (Lab Nat In) B) (hW : l.1.W = [i, j]) (s : Pt → Vals m Pt X) (p : Pads Pt (Option Pt → Y × X)) :
    P.ψ l i (s i) + net (P.W l) p i + 0 + (P.ψ l j (s j) + net (P.W l) p j + 0) = (tot l.1.W fun k => P.ψ l k (s k) + net (P.W l) p k) ∧
    P.ψ l i (s i) + net (P.W l) p i + 0 + (P.ψ l j (s j) + (p j i - p i j)) = tot l.1.W fun k => P.ψ l k (s k) + net (P.W l) p k := by
  simp only [(hP l).1, hW, tot, net, List.foldr]; grind
theorem E_round1 (hL : Below K B m) (hP : Opens K P) (hd : 0 < d) (p ω α M c v s H G) :
    ((round1 a h).run (tp (S := S) P fit ok ps n d uY) (p, (([], (ω, []), α,
      { M := M, b := ⟨c, [(j, (rq1 a h).1, v), (i, (rq1 a h).1, v)], []⟩, s := s }), H))).E G =
    (unif ps).E fun y => G (S.φ (s.tbl 0), (p, (([], (ω, [(rq1 a h, y)]), α, ⟨M, 1, [(i, (rq1 a h).1, (S.φ (s.tbl 0), 0))],
      ⟨c, [(j, (rq1 a h).1, v), (i, (rq1 a h).1, v)], []⟩, s⟩), H))) := by
  generalize hs : (⟨M, 0, [], ⟨c, [(j, (rq1 a h).1, v), (i, (rq1 a h).1, v)], []⟩, s⟩ : MS _ _ (srcS S Pt n) m) = z
  have nm : Mac.Vs.names z.b = [(j, (rq1 a h).1), (i, (rq1 a h).1)] := by rw [← hs]; rfl
  have mi : (i, rq1 a h) ∈ adm B (Mac.Vs.names z.b) := mem_adm.2 (by simp [nm])
  have mj : (j, rq1 a h) ∈ adm B (Mac.Vs.names z.b) := mem_adm.2 (by simp [nm])
  simp only [round1, own, Prog.bind, E_ask, tp_own, label, mi, mj, if_true, draw, answer]
  rw [@E_lazy_none _ _ (fun a b => propDecidable (a = b)) _ _ _ rfl]
  refine E_congr _ fun y => ?_
  simp only [E_ask, tp_own, label, mi, mj, if_true, draw, answer, Prog.bind]
  rw [@E_lazy_some _ _ (fun a b => propDecidable (a = b)) _ _ _ y (by simp [look])]
  simp only [E_ask, tp_host, sent, Prog.bind, 
    (two_msgs P h hP (rq1 a h) rfl (fun k => P.sh ω k + P.base k (vals _ stdVal m z)) y).1]
  have k := sums_pass (val := stdVal) hL hP α z ω y (rq1 a h) i
  generalize (tot (rq1 a h).1.W fun k => P.ψ (rq1 a h) k (P.sh ω k + P.base k (vals _ stdVal m z)) + net (P.W (rq1 a h)) y k) = u at k
  have cn : Can B d z.n [] (Mac.Vs.names z.b) i (rq1 a h).1 :=
    ⟨List.not_mem_nil, by simp [nm], ⟨fun k hk _ => by simpa [nm, rq1, or_comm] using hk, i, by simp [rq1], List.not_mem_nil⟩,
      by rw [← hs]; exact hd, h.com⟩
  simp only [adv]
  rw [if_pos cn, if_pos ⟨k.2, fun n => nomatch n⟩, E_pure, E_ret, k.1, ← hs]
  rfl
theorem E_round2 (hL : Below K B m) (hP : Opens K P) (hp : ps ≠ []) (p ω y α) (z : MS _ _ (srcS S Pt n) m) (H Yk R c) (hH : look H (S.enc Yk R a) = some c)
    (hz : (i, (rq2 a h c).1) ∈ Mac.Vs.names z.b) (g : X → Rat) (F) (hF : ∀ r, r.2.2.2 = H → F r = g r.1) :
    ((round2 P a h Yk R).run (tp (S := S) P fit ok ps n d uY) (p, (([j], (ω, [(rq1 a h, y)]), α, z), H))).E F =
      g (z.s.tbl 0 + smul (S.chal c) z.s.k) := by
  have mi : (i, rq2 a h c) ∈ adm B (Mac.Vs.names z.b) := mem_adm.2 hz
  have ne : rq1 a h ≠ rq2 a h c := fun e => by have := congrArg (·.1.lab.2.2) e; simp [rq1, rq2] at this
  simp only [round2, E_ask, tp_hash, E_lazy_some hH, own, Prog.bind, tp_own, label, mi, if_true, draw, answer]
  rw [@E_lazy_none _ _ (fun a b => propDecidable (a = b)) _ _ _ (by simp [look, ne])]
  refine (E_congr (g := fun _ => 1 * _) _ fun u => ?_).trans (by rw [E_mul_right, show (unif ps).E (fun _ => 1) = 1 from mass_unif hp, Rat.one_mul])
  simp only [E_ask, tp_own, label, draw, answer, Prog.bind, Prog.map, E_pure, List.mem_singleton, if_true]
  rw [@E_lazy_some _ _ (fun a b => propDecidable (a = b)) _ _ _ u (by simp [look])]
  simp only [E_ret, sent, would, (two_msgs P h hP (rq2 a h c) rfl (fun k => P.sh ω k + P.base k (vals _ stdVal m z)) u).2,
    (sums_pass (val := stdVal) hL hP α z ω u (rq2 a h c) i).1, Rat.one_mul]
  exact hF _ rfl
theorem E_session (hL : Below K B m) (hP : Opens K P) (hd : 0 < d) (hn : 0 < n) (hok : ok [i, j]) (hf : fit [j]) (hp : ps ≠ []) (hY : uY ≠ [])
    (ω α M k t) : ((session P a h).run (tp (S := S) P fit ok ps n d uY)
      ((fun _ => {}, []), (([], (ω, []), α, { M := M, s := { k := k, tbl := t } }), []))).E (fun r => ind (id r.1)) = 1 := by
  have ne := h.ne
  have ne' := ne.symm
  obtain ⟨p, v, hp1, e⟩ := E_start (m := m) P a h fit ok ps n d uY hn hok k t
  rw [session, E_run_bind, e, E_run_bind, E_round1 P a h fit ok ps n d uY hL hP hd]
  refine (E_congr (g := fun _ => 1) _ fun y => ?_).trans (mass_unif hp)
  rw [E_ask, tp_fall _ _ _ _ _ _ _ _ _ _ _ _ hf]
  simp only [act, Prog.bind, E_ask]
  rw [tp_act]
  simp [ne, ne', W.run, E_run_map, pol, mem, W.party, W.pstep, Run.nmOf, Prg.name, late, hp1, low0, bxS, hon, box, read1, readAll, Cache.keep,
    advance, opn, inR, HP.prog, par, h.set, h.resp, src_hon, E_ask, E_ret, E_run_bind, wrap, put, Prog.bind, Prog.map, rq1, s1, cc, lazy, look]
  refine (E_congr (g := fun _ => 1) _ fun c => ?_).trans (mass_unif hY)
  rw [tp_hon]
  simp [W.run, run, low0, bxS, hon, box, read1, Cache.keep, src_hon, E_ask, E_ret, E_run_bind, wrap, put, Prog.bind, Prog.map]
  refine (E_round2 P a h fit ok ps n d uY hL hP hp _ ω y α _ _ _ _ c (by simp [look]) (by simp [Mac.Vs.names, rq2])
    (fun z => ind (decide (S.φ z = S.φ (t 0) + smul (S.chal c) (S.φ k)))) _ fun ⟨z, q, s, H⟩ e => ?_).trans (by simp [S.lin])
  cases e
  simp only [Sigma.vf, hashA, E_ask]
  rw [tp_hon]
  simp [W.run, run, low0, inR, call, E_ask, E_ret, E_run_bind, Prog.bind, Prog.map, lazy, look, hashA]
theorem session_run (hL : Below K B m) (hP : Opens K P) (hd : 0 < d) (hn : 0 < n) (hok : ok [i, j]) (hf : fit [j]) (hp : ps ≠ []) (hY : uY ≠ [])
    (hg : S.gen.mass = 1) (hX : S.uX ≠ []) {D : Dist N} {DK : Dist (Pt → K)} {DM} (mD : D.mass = 1) (mK : DK.mass = 1) (mM : DM.mass = 1) :
    Ev.pr (W.schemeA (late S) ok uY (engine P fit D ps (host B m d (fixS S n) DK DM []))) (session P a h) = 1 := by
  refine (out_top _ uY _ _ _).trans ?_
  show ((((S.gen.bind fun k => (prodF (fun _ => unif S.uX) (fun _ => k) (List.range n)).map fun t => ({ k := k, tbl := t } : Early Pt X X)).bind
    fun s => DK.bind fun α => DM.map fun M => ((α, { M := M, s := s }) : (Pt → K) × MS _ _ (srcS S Pt n) m)).bind fun s => D.map fun ω =>
      (((ω, []), s) : (N × Table _ _) × _)).map fun s => (([] : List Pt), s)).E (fun s : LS K (Lab Nat In) N B (srcS S Pt n) m =>
      ((session P a h).run (tp P fit ok ps n d uY) ((fun _ => {}, []), (s, []))).E fun r => ind (id r.1)) = 1
  simp only [E_map, E_bind, E_session P a h fit ok ps n d uY hL hP hd hn hok hf hp hY]
  have t := fun k => prodF_mass (k := fun _ : Nat => unif S.uX) (fun _ => k) (fun _ => mass_unif hX) (List.range n)
  unfold mass at mD mK mM t hg
  simp only [mD, mK, mM, t, hg]
end

open Arith Unif Frm.Sig
variable {K Pt X Y In HX HY : Type} [Field K] [Mod K X] [Mod K Y] [FinT K] [FinT Pt] [FinT X] [FinT Y] {pt : Pt → K}
omit [FinT K] [FinT Pt] [FinT X] [FinT Y] in
theorem pair_wide (S : Sigma K X Y In HX HY) {i j : Pt} (ne : i ≠ j) (n : Nat) : Pair S (wideBox K (n + 1 + 1) 1) i j :=
  ⟨ne, ⟨by simpa using ne, Nat.lt_succ_self _⟩, (late_adm (Pt := Pt) S (Nat.succ_pos n) 1 0).1, fun c => (late_adm (Pt := Pt) S (Nat.succ_pos n) 1 c).2⟩
/-- **A session of two-round Schnorr signing on shares completes**: one of two signers is corrupted between the rounds, and the adversary
obtains a signature that the verifier accepts, with probability 1. -/
theorem schnorr_session (S : Sigma K X Y In HX HY) (nz : ∀ i, pt i ≠ 0) (inj : ∀ i j, pt i = pt j → i = j) {i j : Pt} (ne : i ≠ j) (a : In)
    {ok : List Pt → Prop} (hok : ok [i, j]) (n d : Nat) {uY : List HY} (hY : uY ≠ []) (hg : S.gen.mass = 1) (hX : S.uX ≠ []) :
    let h : Degree K pt (wideBox K (n + 1 + 1) 1 : BoxPar Pt X (Y × X)) (n + 1 + 1) 1 := wide_degree nz inj
    letI := ofMod K X; letI := ofMod K (Y × X)
    Ev.pr (W.schemeA (late S) ok uY (shares _ h (stdEarly_fixed S.gen (S.alg (Pt := Pt)).pub (fun _ => Dist.unif S.uX) mkSlot (n + 1)) 1 (d + 1)))
      (session (shamir _ (Option Pt) h) a (pair_wide S ne n)) = 1 := by
  intro h
  letI := ofMod K X; letI := ofMod K (Y × X)
  exact session_run (shamir _ (Option Pt) h) a (pair_wide S ne n) (·.length ≤ 1) ok (univ _) (n + 1) (d + 1) uY h.maps
    (fun _ => ⟨rfl, fun _ => rfl⟩) (Nat.succ_pos d) (Nat.succ_pos n) hok (Nat.le_refl 1) (List.ne_nil_of_mem (mem_univ fun _ _ => 0)) hY hg hX
    (unifT_mass _ (h := ⟨0⟩)) keys_one (unifT_mass _ (h := ⟨fun _ _ => 0⟩))
end Frm.Ad.Pad
