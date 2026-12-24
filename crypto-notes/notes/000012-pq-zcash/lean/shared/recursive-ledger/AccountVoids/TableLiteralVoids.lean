import AccountVoids.TableOwnPrivacy
import AccountVoids.LiteralVoidCore
import AccountVoids.WeakDutyPrivacy
import AccountVoids.EndedSlotLit
/-! Literal voids on the table's objects: tabB, tabA (built slot, signD, public disk, no ask) paying pk = 0. The disk is the object's own, unmapped. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.LiteralVoids
open LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.SortingForm LedgerRules.Sort LedgerRules.Priv.TallyMatch LedgerRules.SettingsPrivacy LedgerRules.ChainCircuits.BuiltSettings LedgerRules.SharedClauses List
section
variable [LedgerRules.ChainCircuits.Stream] (P : Par) (Hs : Hist) (z : Acct)
noncomputable abbrev LB : Design := fun W _ o => let v := put (.adv 0) (o.num 0)
  lit (o.num 0) v (objM P Hs false W o) (swN (o.num 0) v) (swQ (o.num 0) v) (swP (o.num 0) v) (keyN P z) (idl z)
noncomputable abbrev LA : Design := fun W _ o => let v := put (.adv 0) (o.num 0)
  lit (o.num 0) v (objN P Hs false W o) (swN (o.num 0) v) (swQ (o.num 0) v) (swP (o.num 0) v) (keyN P z) (idl z)
abbrev YV : Design := fun _ _ o => yV o P Hs
abbrev YN : Design := fun _ _ o => yN o P Hs
noncomputable abbrev LYV : Design := fun _ _ o => lyV o P Hs (put (.adv 0) (o.num 0)) (keyN P z) (idl z)
noncomputable abbrev LYN : Design := fun _ _ o => lyN o P Hs (put (.adv 0) (o.num 0)) (keyN P z) (idl z)
end
section
variable {W : Type} [DecidableEq W] {c : Core W}
def wrap (X : Cached c) (sg z v n q p key idle) : Cached (lit z v { c with sign := sg } n q p key idle) :=
  ⟨X.D, X.d0, X.doc, X.accept, fun ks d ch r co => X.part ks d ch (swR z v r) co, X.prove, X.ask, X.absorb⟩
theorem wrap_law {X : Cached c} {I} (L : X.Law false I) (sg z v n q p key idle) : (wrap X sg z v n q p key idle).Law false I :=
  have u : ∀ {ch s}, HostCore.Valid (lit z v { c with sign := sg } n q p key idle) ch s → HostCore.Valid c ch s := fun v => by induction v with | nil => exact .nil | cons _ e i => exact .cons i e
  ⟨L.unit, L.bare, L.inv0, fun b x i v => L.accept b x i (u v), fun b x i v => L.acceptAny b x i (u v), fun _ co i v => L.part _ co i (u v),
    fun p sg hs fee dp co i v => L.prove p sg hs fee dp co i (u v), fun x pol e co i v => L.ask x pol e co i (u v), fun fs i v => L.absorb fs i (u v)⟩
def triv (c : Core W) : Cached c := ⟨c.Disk, c.disk0, c.docDisk, c.accept, c.part, c.prove, c.ask, c.absorb⟩
theorem triv_law (u : ∀ a b : c.Disk, a = b) (d : ∀ x, (c.docDisk x).words = []) : (triv c).Law false fun _ _ => True :=
  have s : ∀ x l, ((triv c).doc x).words ⊆ l := fun x l => by rw [show ((triv c).doc x).words = [] from d x]; exact nil_subset _
  ⟨u, ⟨d _, d _⟩, fun _ => trivial, fun {_ k _ _} _ _ _ _ _ => ⟨u k c.disk0 ▸ rfl, trivial, s _ _⟩, fun {_ k _ _} _ _ _ _ => u k c.disk0 ▸ rfl, fun {_ k _ _} _ _ _ _ => ⟨u k c.disk0 ▸ rfl, fun _ _ => ⟨trivial, s _ _⟩⟩,
    fun {_ k _ _} _ _ _ _ _ _ _ _ => ⟨u k c.disk0 ▸ rfl, fun _ _ => ⟨trivial, s _ _⟩⟩, fun {_ k _ _} _ _ _ _ _ _ => ⟨u k c.disk0 ▸ rfl, fun _ _ => ⟨trivial, s _ _⟩⟩, fun _ _ _ => ⟨trivial, s _ _⟩⟩
end
variable {P : Par} {z : Acct} {a : List Acct} {C : List Role} {mde : Mode} {B adm : List Ev → Bool} {L : Leak}
section
variable [LedgerRules.ChainCircuits.Stream] (hP : P.Ok) (Hs : Hist)
include hP
theorem like_y (ok) : Like (YV P Hs) (DV P Hs true) a C ok (own false) ∧ Like (YN P Hs) (node P Hs true none) a C ok (own false) :=
  have v := fun W [DecidableEq W] o => triv_law (c := DV P Hs true W o) (fun _ _ => rfl) fun _ => rfl
  have n : HostCore.Fam.Law (D := node P Hs true none) (fun _ _ _ => triv _) false := fun W _ o => ⟨_, triv_law (c := node P Hs true none W o) (fun _ _ => rfl) fun _ => rfl⟩
  ⟨like_obj (D := DV P Hs true) (fun _ _ _ => triv _) (fun W _ o => ⟨_, v W o⟩) (fun _ _ o => ⟨signD o P, StrictDevice.spoil o P⟩) (fun W _ o => ⟨rfl, fun _ =>
    ⟨_, StrictDevice.law_K (X := Vw.kind P Hs true W o) Variants.lvV hP (v W o) _ (StrictDevice.spoil_sign hP) StrictDevice.spoil_words fun _ _ h => ite_eq_left h⟩⟩) (fun _ _ _ _ _ _ _ _ _ _ => LedgerRules.ChainCircuits.noAsk) nofun,
   like_obj (D := node P Hs true none) (fun _ _ _ => triv _) n _ (devN_law hP n) (fun _ _ _ _ _ _ _ _ _ _ => LedgerRules.ChainCircuits.noAsk) nofun⟩
theorem like_d : Like (LB P Hs z) (LYV P Hs z) a C ends (own false) ∧ Like (LA P Hs z) (LYN P Hs z) a C ends (own false) :=
  ⟨like_of fun lt _ _ => let ⟨_, l⟩ := dkB_law (Hs := Hs) hP false Term (symOps lt); have b := bisD (E := symEnv a C lt) (ak := false) (wrap_law l (signD (symOps lt) P) (.num 0) (put (.adv 0) (.num 0)) (swN (.num 0) (put (.adv 0) (.num 0))) (swQ (.num 0) (put (.adv 0) (.num 0))) (swP (.num 0) (put (.adv 0) (.num 0))) (keyN P z) (idl z)); ⟨b⟩,
   like_of fun lt _ _ => let ⟨_, l⟩ := dkM_law (Hs := Hs) hP false Term (symOps lt); have b := bisD (E := symEnv a C lt) (ak := false) (wrap_law l (signD (symOps lt) P) (.num 0) (put (.adv 0) (.num 0)) (swN (.num 0) (put (.adv 0) (.num 0))) (swQ (.num 0) (put (.adv 0) (.num 0))) (swP (.num 0) (put (.adv 0) (.num 0))) (keyN P z) (idl z)); ⟨b⟩⟩
theorem like_l : Like (LB P Hs.ended z) (LYV P Hs z) a C ends (own false) ∧ Like (LA P Hs.ended z) (LYN P Hs z) a C ends (own false) :=
  ⟨(like_d hP _).1.trans (like_of fun l t e => ⟨bisE (lyV_end (o := symOps l) P Hs _ _ _ t e)⟩), (like_d hP _).2.trans (like_of fun l t e => ⟨bisE (lyN_end (o := symOps l) P Hs _ _ _ t e)⟩)⟩
omit hP in
theorem lits_y {two d m R} (hv : P.vt = .empty) : Lit P z (LYV P (hQuads P two d m R) z) (YV P (hQuads P two d m R)) ∧ Lit P z (LYN P (hQuads P two d m R) z) (YN P (hQuads P two d m R)) := by
  have k : ∀ p (x : Term), (if idl z (Term.seed p) then .seed p else x) = if p = z.1 then .seed p else x := fun p x => by simp only [idl_eq, decide_eq_true_eq]
  have : TermBytesModel.Emp P := ⟨hv⟩
  refine ⟨⟨fun lt => ?_, hv, fun _ _ => rfl, fun _ => key_eq, fun _ _ _ => k .., fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩, ⟨fun lt => ?_, hv, fun _ _ => rfl, fun _ => key_eq, fun _ _ _ => k .., fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩ <;> letI : TermBytesModel.Src := ⟨lt, z, P⟩
  · have : ∃ _ : TermBytesModel.CM (lyV TermBytesModel.Src.o P (hQuads P two d m R) (.adv 0) (keyN P z) (idl z)) fun t => yV t.o P (hQuads P two d m R), TermBytesModel.Laws (lyV TermBytesModel.Src.o P (hQuads P two d m R) (.adv 0) (keyN P z) (idl z)) := ⟨_, TermBytesModel.lawsB.1⟩
    rw [← put_eq (.adv 0) (.num 0)] at this; exact this
  · have : ∃ _ : TermBytesModel.CM (lyN TermBytesModel.Src.o P (hQuads P two d m R) (.adv 0) (keyN P z) (idl z)) fun t => yN t.o P (hQuads P two d m R), TermBytesModel.Laws (lyN TermBytesModel.Src.o P (hQuads P two d m R) (.adv 0) (keyN P z) (idl z)) := ⟨_, TermBytesModel.lawsB.2⟩
    rw [← put_eq (.adv 0) (.num 0)] at this; exact this
end
/-- adm, and no ask is served (none is made) -/
abbrev unserved (adm : List Ev → Bool) : List Ev → Bool := fun x => adm x && x.all VoidPrivacy.noAbs
theorem chain_lit {X0 ρ X Y Z X' Z' A g} (ft : SplitTag.Fit X0 ρ (SplitTag.mute X) (SplitTag.mute Y)) (y : Like Z Y a C ends (own false)) (F : Fit P X' X a C z ends mde B (VoidMachine.vq g z (unserved adm)))
    (l : Lit P z Z' Z) (j : ∀ o, (Z Term o).joint = false) (j' : ∀ o, (Z' Term o).joint = false) (k : Like A Z' a C ends (own false)) (h : QuadSorting.All X mde B L a C) :
    QuadSorting.All A mde (on (VoidMachine.voided g z (unserved adm) B) (own false)) L a C := by
  have an := @Bool.and_eq_true_iff
  have tx : ∀ u : Play Z a C, ends u.lt → own false u.act.1 = true → Nil u → ∃ w : Play X a C, ends w.lt ∧ w.x = u.x ∧ w.act = u.act ∧ ∀ mde B, w.good mde B = u.good mde B := fun u e o n => by
    obtain ⟨v, p⟩ := (y.trans like_mute.2).1 u e o
    obtain ⟨w, q⟩ := SplitTag.down ft v fun m i => by obtain ⟨m', i', e⟩ := mem_map.1 (p.inp ▸ mem_map_of_mem (f := Move.input) i); exact e ▸ n m' i'
    have e' := q.ok.1 (p.lt ▸ e); obtain ⟨t, r⟩ := (like_mute (ok := ends)).1.1 w e' (q.act ▸ p.act ▸ o)
    exact ⟨t, r.lt ▸ e', r.x.symm.trans (q.x.trans p.x.symm), r.act.symm.trans (q.act.trans p.act.symm), fun _ _ => (r.good ..).symm.trans ((q.good ..).trans (p.good ..).symm)⟩
  have G : VoidPrivacy.Fit P Z' Z a C z ends mde (on B (own false)) (VoidMachine.vq g z (unserved adm)) := by
    refine ⟨l, j, fun x b => F.cl x (an.1 b).1, F.push, F.pull, fun x b => F.id x (an.1 b).1, j', fun x q => (an.1 (an.1 (an.1 (an.1 q).1).1).2).2, F.q,
      fun u x _ _ _ _ _ _ _ e b q ev sf n gd => ?_, fun q u e e' gd o ac n n' => ?_⟩
    · obtain ⟨w, w1, w2, _, w4⟩ := tx u e (all_eq_true.2 fun i m => all_eq_true.1 (an.1 b).2 i (by
        simp only [Play.act, Play.x, ev, map_reverse, mem_reverse] at m ⊢; exact (sf.map Ev.req).subset m)) n
      exact F.vd w x _ _ _ _ _ _ _ w1 (an.1 b).1 q ((reverse_inj.1 w2).trans ev) sf (good_fair ((w4 ..).trans gd)).1
    · have gd := UnseenMerges.good_and.1 gd
      obtain ⟨w, w1, w2, w3, w4⟩ := tx q e gd.2 n; obtain ⟨t, t1, t2, t3, _⟩ := tx u e' (ac ▸ gd.2) n'
      exact t2 ▸ F.fl w t w1 t1 ((w4 ..).trans gd.1) (w2 ▸ o) (t3.trans (ac.trans w3.symm))
  have h := all_split ft y F.cl h
  have := SharedClauses.allQuad k (show QuadSorting.All Z' mde _ L a C from ⟨⟨VoidPrivacy.priv_v G h.1.1, VoidPrivacy.count_v G h.1.2⟩, VoidPrivacy.whole_v G h.2⟩)
  refine (funext fun x => ?_ : on _ _ = on _ _) ▸ this
  simp only [on, VoidMachine.voided]; cases own false (x.map Ev.req) <;> simp
/-- TRANSFER, any dials: from the cores on hQuad to tabB and tabA on the built slot, with literal voids -/
theorem carry_lit [LedgerRules.ChainCircuits.Stream] {two d m R} (h : P.QuadOk two false d m R) [Flo P (hQuad P two false d m R)] (cl : ∀ x, B x = true → inPool (dialOf P two R) x = true)
    (k : QuadSorting.Cores P two d m R true (QuadSorting.All · mde · L a C) C B) : let vo := VoidMachine.voided (dialOf P two R) z (unserved adm)
    QuadSorting.All (LB P (hB P two d m R) z) mde (on (vo (cut B)) (own false)) L a C ∧ QuadSorting.All (LA P (hB P two d m R) z) mde (on (vo (dim C B)) (own false)) L a C :=
  have f := SharedClauses.fits h.ok h.live.vt two d m R (fun _ _ o => o) (ρ := fun _ => id) (fun _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => rfl
  have F := fitsQuad h cl; have l := lits_y h.live.vt
  ⟨chain_lit f.1 (like_y h.ok ..).1 F.1 l.1 (fun _ => rfl) (fun _ => rfl) (like_l h.ok _).1 k.2.1, chain_lit f.2 (like_y h.ok ..).2 F.2 l.2 (fun _ => rfl) (fun _ => rfl) (like_l h.ok _).2 k.2.2⟩
noncomputable abbrev litB (z : Acct) : Design := fun W _ o => let v := put (.adv 0) (o.num 0)
  lit (o.num 0) v (tabB W o) (swN (o.num 0) v) (swQ (o.num 0) v) (swP (o.num 0) v) (keyN .stdFour z) (idl z)
noncomputable abbrev litA (z : Acct) : Design := fun W _ o => let v := put (.adv 0) (o.num 0)
  lit (o.num 0) v (tabA W o) (swN (o.num 0) v) (swQ (o.num 0) v) (swP (o.num 0) v) (keyN .stdFour z) (idl z)
/-- tabB and tabA paying voids on pk = 0: leakK, L0 on the chain, L0 with the anchor's block -/
theorem table_lit (mde a C z adm) : let s := SettingsGames.stdSetting; let g := dialOf .stdFour false 16384; let vo := VoidMachine.voided g z (unserved adm)
    let T B L := QuadSorting.All (litB z) mde (on (vo (cut B)) (own false)) L a C ∧ QuadSorting.All (litA z) mde (on (vo (dim C B)) (own false)) L a C
    T (inPool g) (leakK g) ∧ T (inBase s C g) (leakBaseD s.decl) ∧ T (inBlock g s.decl C) (leakBaseAnd .ancBlock s.decl) := by
  intro s g vo T; have an := @Bool.and_eq_true_iff; have h := built s mde a C fun _ => true; letI : LedgerRules.ChainCircuits.Stream := ⟨true⟩
  exact ⟨carry_lit (P := s.par) (two := s.two) (s.quadOk false 16384) (fun _ => id) h.2.2.1, carry_lit (P := s.par) (two := s.two) (s.quadOk false 16384) (fun _ h => (an.1 (an.1 h).1).1) (h.2.2.2.2.2 rfl).2.2,
    carry_lit (P := s.par) (two := s.two) (s.quadOk false 16384) (fun _ h => (an.1 (an.1 h).1).1) (block_ s mde a C rfl).2⟩
end LedgerRules.LiteralVoids
#print axioms LedgerRules.LiteralVoids.carry_lit
#print axioms LedgerRules.LiteralVoids.table_lit
