import LedgerRules.QuadSlotFurtherDuties
import LedgerRules.QuadCallCollisions
import LedgerRules.LiveAny
import LedgerRules.LikeCoreGames
import LedgerRules.SafeSplit
import LedgerRules.SafeKey
import LedgerRules.RefeeGame
import LedgerRules.DesignLaws
/-! The games on slot hQuad. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {two cv : Bool} {d m R : Nat}
def designQuad (P : Par) (two cv : Bool) (d m R : Nat) : Design := fun _ _ o => core o P (hQuad P two cv d m R) fun _ => 0
instance (r : Row W U Bool) : Decidable (r.Wid o) := inferInstanceAs (Decidable (_ ∧ _))
/-- the slot's own calls (tags 64..66); rows out of range are never read -/
def chkW (o : Ops W) (P : Par) (d m : Nat) (rows : Rows W) : List (Safe.Call W) :=
  rowsC o d ((rows.drop (m + P.C)).filter fun r => decide (r.Wid o))
def fileW (o : Ops W) (P : Par) (two : Bool) (vs : List (View W)) : List (Safe.Call W) :=
  filesCQuad o two (setOf P two vs) (min (P.x vs.length) (2^24))
/-- the call lists as a program; the slot's own calls drop out where D2 has them -/
def hQuadCalls (o : Ops W) (P : Par) (two cv : Bool) (d m R : Nat) (D2 : List (Safe.Call W)) : SC o P (hQuad P two cv d m R) where
  nfC mk j := [(DomainTagNumber.nf, [mk, zero o, (val o).n j])]
  chkC _ _ _ rows := if chkW o P d m rows ⊆ D2 then [] else chkW o P d m rows ++ D2
  fileC vs := if fileW o P two vs ⊆ D2 then [] else fileW o P two vs ++ D2
def hQuad_soundW (hP : P.Ok) (st : (hQuad P two cv d m R).start = true) (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) :
    Sound o P (hQuad P two cv d m R) :=
  have hl := (hQuad_start st).1
  { hQuad_sound o hP hl d m R ho hn sp with
    chkC := fun _ _ _ rows => chkW o P d m rows
    fileC := fileW o P two
    once := fun {D vs _} r nc f _ => by
      obtain ⟨_, r', _⟩ := runQuad_hist o hP hl r
      have x := Nat.le_trans (Nat.le_of_lt (PrunedWindows.x_lt hP (PrunedWindows.run_inv o two hP r').len)) (Nat.pow_le_pow_right (by omega) (hQuad_start st).2.2.1)
      rw [fileW, Nat.min_eq_left x] at f
      refine (hQuad_once o hP hl ho hn sp r nc f).imp fun k mk b n sn ps rows a1 a2 a3 a4 a5 a6 a7 a8 c ok =>
        k mk b n sn ps rows a1 a2 a3 a4 a5 a6 a7 a8 ?_ ok
      have e := ok.2; simp only [hQuad] at e
      rw [chkQuad, ok_appQ, Bool.and_eq_true, innerQuad_iff o cv d hP] at e
      rwa [chkW, filter_eq_self.2 fun r q => decide_eq_true (e.2.1.1 r q)] at c }
/-- dials -/
structure Par.QuadOk (P : Par) (two cv : Bool) (d m R : Nat) : Prop where
  ok : P.Ok
  live : P.Live
  start : (hQuad P two cv d m R).start = true
  wid : P.lgE + 1 < P.dH ∧ P.lgE + P.dI ≤ 2 * P.dH
theorem quadOk_std {cv R} : Par.stdLag.QuadOk false cv 13 8 R ∧ Par.stdTwo.QuadOk true cv 13 8 R :=
  ⟨⟨stdLag_ok, ⟨rfl, by decide, by decide, by decide⟩, by simp only [hQuad]; decide, by decide⟩,
   ⟨stdTwo_ok, ⟨rfl, by decide, by decide, by decide⟩, by simp only [hQuad]; decide, by decide⟩⟩

variable (h : P.QuadOk two cv d m R) {E : Env W} (ev : EnvOk o E) (sp : Split o P cv) {D2 : List (Safe.Call W)} (nc2 : NC o.H (zero o) D2)
def slotQuad : Slot o P (hQuad P two cv d m R) :=
  (Slot.plain (hQuad_soundW h.ok h.start (ord_of ev.ord) ev.num sp) (by rw [h.live.vt]; rfl)).split D2 nc2
include h ev sp nc2
/-- integrity and graft, for any like extension Y (hypothesis ly): plain, with the real signer, with a profile -/
theorem safeQuadX {Y : X.Ext o P (hQuad P two cv d m R)} (ly : X.Like Y) {ms w} (r : run E (World.start (X.coreX Y)) ms = some w)
    (nc : NC o.H (zero o) (X.runB (hQuadCalls o P two cv d m R D2) E w (ghost E ms) ++ (wits w).flatMap (Y.wit (hQuadCalls o P two cv d m R D2))))
    (mde) : ∀ g ∈ .graft :: integrity, win mde E w g = false :=
  X.no_win (N := slotQuad h ev sp nc2) ly ⟨nc, ev.num, h.ok⟩ (Subset.refl _) (run_inv r) ev mde
variable {ms : List (Move (designQuad P two cv d m R W o))} {w : World (designQuad P two cv d m R W o)}
omit ev sp nc2 h
/-! The slot's own calls as named lists (hQuadAll), and basic laws of the design. -/
def hQuadAll (o : Ops W) (P : Par) (two cv : Bool) (d m R : Nat) : SC o P (hQuad P two cv d m R) :=
  { hQuadCalls o P two cv d m R [] with chkC := fun _ _ _ rows => chkW o P d m rows, fileC := fileW o P two }
def Sp {α} (L a b c : List α) : Prop := a ⊆ L → b = c
theorem Sp.app {α} {L a b c a' b' c' : List α} (x : Sp L a b c) (y : Sp L a' b' c') : Sp L (a ++ a') (b ++ b') (c ++ c') :=
  fun s => by rw [x (append_subset.1 s).1, y (append_subset.1 s).2]
theorem Sp.flat {α β} {L : List α} {l : List β} {f g k} (x : ∀ y, Sp L (f y) (g y) (k y)) : Sp L (l.flatMap f) (l.flatMap g) (l.flatMap k) :=
  fun s => flatMap_congr fun y q => x y fun _ u => s (mem_flatMap.2 ⟨y, q, u⟩)
theorem hQuad_doc : Laws.Inj ((hQuad P two cv d m R).doc (W := W)) := fun (a, .mk b1 b2 b3) (c, .mk e1 e2 e3) => by
  have t : ∀ u v : Option W, u.toList = v.toList ↔ u = v := fun u v => by cases u <;> cases v <;> simp
  have := Laws.hGapdoc P two 0 a c
  show Doc.list _ = Doc.list _ ↔ (_, _) = (_, _)
  rw [Prod.mk.injEq, ← show _ ↔ a = c from this]
  simp only [hGap, Doc.list, Doc.cons.injEq, Laws.ws _ _, t, Ch.mk.injEq]; tauto
theorem designQuad_wire : Wire (designQuad P two cv d m R W o) := core_wire o P _ _ _ hQuad_doc
theorem designQuad_post : PostLaw (designQuad P two cv d m R W o) := core_post o P _ _ _
theorem meets_keyQuad (hv : P.vt.on = false) (mde) : LedgerRules.Solo (designQuad P two cv d m R) mde .key := fun lt _ _ _ _ _ r =>
  Key.key_K (Hs := hQuad P two cv d m R) (fun p => have k := Key.open_hGap lt p hv two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) r
theorem meets_refeeQuad (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) (mde) :
    LedgerRules.Solo (designQuad P two false d m R) mde .refee := fun lt _ _ _ _ t r =>
  Key.refee_K (Hs := hQuad P two false d m R) hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) (fun _ c ch a => (archOk hP (hQuad_sound _ hP hl d m R
    (ord_of t) (numInj_sym lt) (split_plain _ _)) ch).storeQ c (hQuad_pub ..) (archQ a).1 (archQ a).2) r
/-- any order can be given ends -/
def ended (lt : W → W → Bool) (z u x y : W) : Bool := x != y && (x == z || y == u || (y != z && x != u && lt x y))
theorem ended_ok {lt : Term → Term → Bool} (t : StrictTotal lt) : let l := ended lt (zero (symOps lt)) (oneQuad (val (symOps lt)))
    StrictTotal l ∧ Ends (symOps l) := by
  have n : zero (symOps lt) ≠ oneQuad (val (symOps lt)) := fun e => by injection e with e; exact absurd e (by simp only [val]; decide)
  have e : ∀ l, Ends (symOps l) ↔ ∀ x, (x ≠ zero (symOps lt) → l (zero (symOps lt)) x = true) ∧
    (x ≠ oneQuad (val (symOps lt)) → l x (oneQuad (val (symOps lt))) = true) := fun _ => Iff.rfl
  simp only [e]
  generalize zero (symOps lt) = z at *; generalize oneQuad (val (symOps lt)) = u at *
  obtain ⟨t1, t2, t3⟩ := t
  refine ⟨⟨fun a => by simp [ended], fun a b c => ?_, fun a b => ?_⟩, fun x => ⟨fun h => by simp [ended, h.symm], fun h => by simp [ended, h]⟩⟩
  · have := t2 a b c; have := t1 c; simp only [ended]; grind
  · have := t3 a b; simp only [ended]; grind

variable (net : UInt64) (chid pk : W4) (Kp : List U → W4)
/-- on bytes the slot's own calls are well formed, whatever the rows -/
theorem slot_wf (rows vs) : ∀ c ∈ fileW (opsQuadK net chid pk Kp) P two vs ++ chkW (opsQuadK net chid pk Kp) P d m rows, WfQuad c.1 c.2 :=
  calls_wf' net chid pk Kp (Nat.min_le_right ..) fun _ q => of_decide_eq_true (mem_filter.1 q).2
def wfB (c : Safe.Call W4) : Bool := match c.2 with
  | [_, _, _, _] => c.1 == DomainTagNumber.leaf || c.1 == DomainTagNumber.quad
  | [_, x, _, _, _, _] => c.1 == DomainTagNumber.record && decide (x.d = 0 ∧ x.a.toNat < 2^24 ∧ x.b.toNat < 2^24 ∧ x.c.toNat < 2^8)
  | _ => false
theorem wfB_iff (c : Safe.Call W4) : wfB c = true ↔ WfQuad c.1 c.2 := by
  obtain ⟨t, xs⟩ := c
  refine ⟨fun h => ?_, fun h => by cases h <;> simp_all [wfB]⟩
  simp only [wfB] at h; split at h
  · rcases Bool.or_eq_true_iff.1 h with h | h <;> cases eq_of_beq h <;> constructor
  · next x _ _ _ _ =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨_, _, _, _⟩ := x
    obtain ⟨rfl, b⟩ := of_decide_eq_true b
    cases eq_of_beq a; exact .link _ _ _ _ _ _ _ _ b
  · cases h
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.designQuad_wire
