import LedgerRules.BuiltFilePrivacy
import LedgerRules.BuiltSlotDesign
/-! Laws of the built slot hQuads, from those of hQuad (cv = true) under a hash oS whose H_nf is split by definition; hQuad's other fields never call H_nf. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
/-- closes a = b by Eq.refl; the kernel checks it -/
local elab "krefl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, _, b) := (← Lean.instantiateMVars (← g.getType)).eq? | failure
  g.assign (← Lean.Meta.mkEqRefl b)
def oS (o : Ops W) : Ops W := { o with H := fun t xs => if t = DomainTagNumber.nf then (match xs with | [mk, _, j] => o.H DomainTagNumber.fin [o.H DomainTagNumber.ka [mk], j] | _ => o.H t xs) else o.H t xs }
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {two : Bool} {d m R : Nat}
/-- where the hash splits, the one field that differs agrees; on bytes, read with ends, all of the slot's fields are hQuad's -/
theorem hQuads_same (sp : Split o P true) : (hQuads P two d m R).Nf (val o) = (hQuad P two true d m R).Nf (val o) := funext fun mk => funext (sp mk)
theorem blt_same (t : StrictTotal o.lt) (e : Ends o) (sp : Split o P true) : let a := (hQuads P two d m R).ended; let b := hQuad P two true d m R
    a.Nf (val o) = b.Nf (val o) ∧ a.chk (val o) = b.chk (val o) ∧ a.step o = b.step o ∧ a.root o = b.root o ∧ a.build o = b.build o ∧ a.store o = b.store o ∧ a.pub o = b.pub o := by
  obtain ⟨x, y⟩ := ended_same t e
  simp only [Hist.ended, x, y]; exact ⟨hQuads_same sp, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem blt_bytes (net chid pk Kp) (hP : P.Ok) : Ends (opsQuadK net chid pk Kp) ∧ Split (opsQuadK net chid pk Kp) P true := ⟨opsQuad_ends net chid pk Kp, opsQuad_split net chid pk Kp hP⟩
namespace BuiltLaws
theorem step : (hQuad P two true d m R).step (oS o) = (hQuads P two d m R).step o := by krefl
theorem root : (hQuad P two true d m R).root (oS o) = (hQuads P two d m R).root o := by krefl
theorem build : (hQuad P two true d m R).build (oS o) = (hQuads P two d m R).build o := by krefl
theorem store : (hQuad P two true d m R).store (oS o) = (hQuads P two d m R).store o := by krefl
theorem pub : (hQuad P two true d m R).pub (oS o) = (hQuads P two d m R).pub o := by krefl
theorem file : fileW (oS o) = fileW o := by krefl
theorem rows : chkW (oS o) = chkW o := by krefl
theorem row (c r) : rowQuad (val (oS o)) P true d c r = rowQuad (val o) P true d c r :=
  congrArg₂ (· ++ ·) rfl (flatMap_congr fun l _ => by cases l <;> rfl)
theorem runs (hr) : ∀ rs lv pv k, runsQuad (val (oS o)) P true d hr lv pv k rs = runsQuad (val o) P true d hr lv pv k rs
  | [], _, _, _ => rfl
  | _ :: rs, _, _, _ => by rw [runsQuad, runsQuad, row, runs hr rs]; rfl
theorem chk : (hQuad P two true d m R).chk (val (oS o)) = (hQuads P two d m R).chk (val o) := by
  funext hr x ps rs
  show chkQuad _ _ _ _ _ _ _ _ _ _ = chkQuad _ _ _ _ _ _ _ _ _ _
  unfold chkQuad innerQuad; rw [runs]; rfl
theorem split (hP : P.Ok) : Split (oS o) P true := fun _ _ => by simp only [nfOf, uN, hP.on]; rfl
theorem nf (hP : P.Ok) : (hQuad P two true d m R).Nf (val (oS o)) = (hQuads P two d m R).Nf (val o) := funext fun mk => funext fun j => (split hP mk j).symm
theorem dn {vs s} (r : Run o P (hQuads P two d m R) vs s) : Run (oS o) P (hQuad P two true d m R) vs s := by
  induction r with | nil => exact .nil | snoc _ f e i => exact .snoc i f (by rw [step]; exact e)
theorem ok {s x ps rs} : HistOk (oS o) P (hQuad P two true d m R) s x ps rs ↔ HistOk o P (hQuads P two d m R) s x ps rs := by
  unfold HistOk; rw [chk, root]; rfl
theorem closed {Q} (c : Closed o Q) : Closed (oS o) Q := ⟨fun t xs h => by
  show Q (ite _ _ _); split
  · split
    · exact c.h2 (c.h1 (h _ (by simp))) (h _ (by simp))
    · exact c.H _ _ h
  · exact c.H _ _ h, c.num⟩
theorem nc {D} (h : NC o.H (zero o) D) : NC (oS o).H (zero (oS o)) (D.filter (·.1 != DomainTagNumber.nf)) :=
  have e : ∀ c ∈ D.filter (·.1 != DomainTagNumber.nf), (oS o).H c.1 c.2 = o.H c.1 c.2 := fun _ q => if_neg (bne_iff_ne.1 (mem_filter.1 q).2)
  ⟨fun a x b y q => h.1 a (mem_filter.1 x).1 b (mem_filter.1 y).1 ((e a x).symm.trans (q.trans (e b y))), fun a x q => h.2 a (mem_filter.1 x).1 ((e a x).symm.trans q)⟩
theorem keep {L D : List (Safe.Call W)} (s : L ⊆ D) (f : ∀ c ∈ L, 64 ≤ c.1 ∧ c.1 ≤ 66) : L ⊆ D.filter (·.1 != DomainTagNumber.nf) := fun c q =>
  mem_filter.2 ⟨s q, bne_iff_ne.2 fun e => absurd (e ▸ (f c q).1) (by decide)⟩
theorem fam (o : Ops W) (rs vs) : ∀ c ∈ fileW o P two vs ++ chkW o P d m rs, 64 ≤ c.1 ∧ c.1 ≤ 66 := hQuad_family o _ _ _
theorem lim (j : U) : limbs j 0 0 0 < 2 ^ 256 := by have := j.toNat_lt; simp only [limbs, UInt64.toNat_zero]; omega
def sc (o : Ops W) (P : Par) (two : Bool) (d m R : Nat) : SC o P (hQuads P two d m R) where
  nfC mk j := [(DomainTagNumber.fin, [o.H DomainTagNumber.ka [mk], (val o).n j]), (DomainTagNumber.ka, [mk])]
  chkC _ _ _ rs := chkW o P d m rs
  fileC := fileW o P two
variable (h : P.QuadOk two true d m R) (ho : Gap.Ord o.lt) (hn : NumInj o)
def sound : Sound o P (hQuads P two d m R) := let N := hQuad_soundW (o := oS o) h.ok h.start ho hn (split h.ok); let S := sc o P two d m R
  { cut := N.cut, nfC := S.nfC, chkC := S.chkC, fileC := S.fileC, exp := N.exp
    nf_tag := fun _ _ => ⟨_, _, .head _, rfl, .inr (by decide)⟩
    nf_inj := fun c a b e => by
      have q := c.1 _ (a (.head _)) _ (b (.head _)) e
      simp only [Prod.mk.injEq, cons.injEq, and_true, true_and] at q
      have p := c.1 _ (a (.tail _ (.head _))) _ (b (.tail _ (.head _))) q.1
      exact ⟨by simpa using p, UInt64.toNat_inj.1 (by have := hn _ _ (lim _) (lim _) q.2; simpa [limbs, val] using this)⟩
    once := fun {_ vs _} r c f z => (N.once (dn r) (nc c) (keep (L := fileW (oS o) P two vs) (by rw [file]; exact f) fun x q => fam (d := d) (m := m) _ [] vs x (mem_append_left _ q)) z).imp
      fun k mk b n sn ps rs a1 a2 a3 a4 a5 a6 a7 a8 g u => k mk b n sn ps rs (by unfold Shows; rw [nf h.ok]; exact a1) (by unfold Shows; rw [nf h.ok]; exact a2) a3 a4 a5 (dn a6) a7 a8
        (keep (L := chkW (oS o) P d m rs) (by rw [rows]; exact g) fun x q => fam (two := two) _ rs [] x (mem_append_right _ q)) (ok.2 u) }
abbrev lawStart := hQuad_law (oS o) h.ok (hQuad_start h.start).1 d m R ho hn (split h.ok) (hQuad_start h.start).2.1 (hQuad_start h.start).2.2.1
def law : Law o P (hQuads P two d m R) := let L := lawStart h ho hn
  ⟨sound h ho hn, L.back, L.size, L.cap, L.wide, fun r a b c => by rw [← step]; exact L.live (dn r) a b c, fun r a b c e => ok.1 (L.build_ok (dn r) a b (by rw [build]; exact c) e),
    fun r a b c => by rw [← build]; exact L.build_some (dn r) a (by rw [nf h.ok]; exact b) c, fun r a b => L.undo (dn r) a (by rw [step]; exact b), fun r => L.small (dn r)⟩
theorem prune : DeclP (law h ho hn) := have k : DeclP (lawStart h ho hn) := hQuad_prune (o := oS o) h.ok _ ho hn _ _ _ h.wid.1; ⟨k.kept, k.size, by rw [← store]; exact k.store⟩
theorem decl (e : Ends o) {Q : W → Nat → Prop} (q : ∀ t xs, o.H t xs ≠ zero o ∧ o.H t xs ≠ oneQuad (val o)) : Decl (law h ho hn) Q :=
  have k : Decl (lawStart h ho hn) Q := hQuad_declA (o := oS o) h.ok _ ho hn _ _ _ e (hQuad_start h.start).2.2.2 fun _ _ _ => q _ _
  ⟨k.early, k.kept, k.cap, k.wide⟩
theorem pubL : PubLaw o P (hQuads P two d m R) := have l := hQuad_pub (o := o) (P := P) two true d m R
  ⟨fun c _ _ q => c.h2 (c.h1 q) (c.n _), l.root, fun c _ _ r => (hQuad_pub ..).state (closed c) (dn r), l.same, l.build, l.store, l.pub⟩
include h ho in
theorem sync : SyncLaw o P (hQuads P two d m R) := have l := hQuad_sync (o := oS o) (R := R) (d := d) (m := m) h.ok ho (hQuad_start h.start).1 (split h.ok) h.wid.2
  ⟨l.kept, fun r => by rw [← store, ← pub]; exact l.len (dn r), l.asks, fun c _ _ _ _ _ _ _ r z b p q g => l.rows (closed c) (dn r) z (by rw [build]; exact b) p q (by
    unfold Got at g ⊢; rw [store, pub, nf h.ok]; exact g)⟩
end BuiltLaws
/-- The built slot: split tag, order with ends -/
abbrev hB (P two d m R) := (hQuads P two d m R).ended
instance [f : Flo P (hQuad P two true d m R)] : Flo P (hQuads P two d m R) := ⟨f.n, f.v, f.life⟩
theorem duties_blt (h : P.QuadOk two true d m R) {lt} (t : StrictTotal lt) : ∃ law : Law (symOps lt) P (hB P two d m R),
    (∀ ok, Decl law ok) ∧ DeclP law ∧ PubLaw (symOps lt) P (hB P two d m R) :=
  have e := Nd.sym_ends t; have ho := ord_of e.1
  ⟨(BuiltLaws.law h ho (numInj_sym lt)).ended, fun _ => (BuiltLaws.decl h ho _ e.2 fun _ _ => ⟨nofun, nofun⟩).ended, (BuiltLaws.prune h ho _).ended, BuiltLaws.pubL.ended⟩
theorem sync_blt (h : P.QuadOk two true d m R) {lt} (t : StrictTotal lt) : SyncLaw (oE (symOps lt)) P (hQuads P two d m R) := BuiltLaws.sync h (ord_of (Nd.sym_ends t).1)
theorem open_blt (nv : P.vt.on = false) (lt p) : Key.Open (symOps lt) P (hB P two d m R) (Key.Pub p) :=
  have k := Key.open_hGap lt p nv two 0; ⟨k.H, k.co, k.al, k.num, fun _ _ => Key.pub_h (lt := lt) (t := DomainTagNumber.fin) (by decide), k.vt⟩
theorem wire_blt : Wire (coreV o P true (hB P two d m R) (fun _ => 0) (arch o P _)) :=
  X.wireV (X.wireS (core_wire o P (hB P two d m R) (fun _ => 0) (arch o P _) (hQuad_doc (P := P) (two := two) (cv := true) (d := d) (m := m) (R := R))))
def BuiltFileCheck.sB (P two d m R) : BuiltFileCheck.Lists P (hB P two d m R) := fun _ _ o => let S := BuiltLaws.sc (oE o) P two d m R; ⟨S.nfC, S.chkC, S.fileC, S.aC, S.gC⟩
theorem BuiltFileCheck.owesB (h : P.QuadOk two true d m R) : BuiltFileCheck.Owes (BuiltFileCheck.sB P two d m R) := fun _ _ o n t =>
  have ho := ord_of (oE_ok t fun e => absurd (n 0 (limbs (0 - 1) (0 - 1) (0 - 1) (0 - 1)) (by decide) (by decide) e) (by decide)).1
  ⟨⟨.plain (BuiltLaws.sound (o := oE o) h ho n).ended (by rw [h.live.vt]; rfl), rfl⟩, (BuiltLaws.law (o := oE o) h ho n).ended, (BuiltLaws.prune h ho n).ended, BuiltLaws.pubL.ended⟩
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.blt_same
#print axioms LedgerRules.ChainCircuits.duties_blt
#print axioms LedgerRules.ChainCircuits.sync_blt
#print axioms LedgerRules.ChainCircuits.BuiltFileCheck.owesB
