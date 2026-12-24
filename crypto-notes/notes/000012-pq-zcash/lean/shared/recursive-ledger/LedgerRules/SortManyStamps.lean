import LedgerRules.ActivePrivacyNoVerdict
import LedgerRules.PendingLifts
import LedgerRules.PlainRunClass
import LedgerRules.WireOrderSimLemmas
import LedgerRules.WireOrderAdmit
/-! Privacy of the SORTING core designS (stamps and blocks in txid order), any number of stamps a block.
    Here `design` is a proof device: agg, mkBlk sort as coreS does, a block is shown as a set; coreS overrides these three fields. -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion
structure Dials (P : Par) (two : Bool) : Prop where
  vt : P.vt = .empty
  win : P.win.toNat < 2 ^ 63
  ok : P.Ok
  lag : two = true → P.lag = 0
/-- the 16 standard settings, with pending lifts off or on -/
theorem std_variants (two own win four pend : Bool) : Dials { (if two then Par.stdTwo else Par.stdLag) with
    own, pend, win := if win then 2 else 0, C := if four then 4 else 3 } two := by
  cases two <;> cases own <;> cases win <;> cases four <;> cases pend <;>
    exact ⟨rfl, by decide, by constructor <;> first | (intro _; rfl) | decide, by decide⟩
theorem stdFour : Dials .stdFour false := std_variants false false true true false
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) (mde : Mode)
/-- A, B, Count and whole runs -/
def All (D : Design) (mde : Mode) (B : List Ev → Bool) (L : Leak) : Prop := (PrivOn D mde B L ∧ Count D mde B L) ∧ Whole D mde B L
include d
theorem law_at {B L a C} (h : LawAt (design P two R) mde B L a C) : LawAt (designS P two R) mde B L a C :=
  have s := UnseenMerges.sim_K (R := R) d.ok d.vt d.lag; ⟨UnseenMerges.priv_S s h.1, UnseenMerges.count_S s h.2⟩
theorem all {B L} (h : All (design P two R) mde B L) : All (designS P two R) mde B L :=
  ⟨⟨fun a C => (law_at d R mde ⟨h.1.1 a C, h.1.2 a C⟩).1, fun a C => (law_at d R mde ⟨h.1.1 a C, h.1.2 a C⟩).2⟩, UnseenMerges.whole_S (UnseenMerges.sim_K d.ok d.vt d.lag) h.2⟩
/-- Oblivious and Admit, all moves, no stolen disk -/
theorem oblivious : Oblivious (designS P two R) := UnseenMerges.obl_S (UnseenMerges.sim_K d.ok d.vt d.lag) (oblivious_K d.ok d.vt d.lag R)
theorem admits_all_plays : Admit (designS P two R) := UnseenMerges.admit_S (UnseenMerges.sim_K d.ok d.vt d.lag) (admit_K d.vt)
/-- The four notions with merged stamps, own = false, hostile moves in. Classes: the fixed ones with wide for plain (strangers merge,
    lift and cut; forks; any anchor depth), while strangers, and miners of two or more stamps, read what the coalition C has seen or offered (rigid). Leak: shapeM. -/
theorem four (ow : P.own = false) (adm : List Ev → Bool) (a C) :
    let Law (B : List Ev → Bool) := LawAt (designS P two R) .fresh (fun x => adm x && B x && rigid C x.reverse) shapeM a C
    Law (wide hostileEv) ∧ Law (wide fun _ => false) ∧
    Law (wide fun | .reveal (.note (.chg ..)) => false | .reveal (.note _) => true | e => hostileEv e) ∧
    Law (fun x => pastLists x && wide (fun | .ask _ _ _ _ _ _ ok => ok | .absorb .. => true | e => hostileEv e) x) ∧ Law (wide allowAll) := by
  intro Law
  have f : ∀ B : List Ev → Bool, (∀ x, B x = true → inPlain x = true) → Law B := fun B m => law_at d R .fresh (wide_K d.ok d.vt d.lag ow R fun x h => by
    simp only [Bool.and_eq_true] at h; exact ⟨m x h.1.2, h.2⟩)
  refine ⟨f _ fun _ => wide_mono fun _ _ => hostile_all, f _ fun _ => wide_mono fun _ _ => nofun, f _ fun _ => wide_mono fun e _ v => ?_, f _ fun x h => ?_, f _ fun _ => id⟩
  · cases e with
    | reveal y => cases y with | note n => cases n <;> exact v | _ => exact hostile_all v
    | _ => exact hostile_all v
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    refine wide_mono (fun e u v => ?_) b
    cases e with
    | ask _ _ _ n pol =>
      exact Bool.and_eq_true_iff.2 ⟨v, (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 a).2 (n, pol) (List.mem_filterMap.2 ⟨_, u, rfl⟩))).1⟩
    | absorb => rfl
    | _ => exact hostile_all v
/-- without strangers, one stamp an honest block: the fixed shape, every coalition; forks and deep anchors stay in (extends the four notions on the wire) -/
theorem forks (ow : P.own = false) : let B x := wide allowAll x && (noAgg x && lone x)
    PrivOn (designS P two R) .fresh B shape ∧ Count (designS P two R) .fresh B shape :=
  have h := count_K d.ok d.vt d.lag ow R (B := fun x => wide allowAll x && (noAgg x && lone x)) fun _ h => (Bool.and_eq_true_iff.1 h).imp_right Bool.and_eq_true_iff.1
  ⟨fun a C => (law_at d R .fresh ⟨h.1 a C, h.2 a C⟩).1, fun a C => (law_at d R .fresh ⟨h.1 a C, h.2 a C⟩).2⟩
/-- the passive theorem for the sorting core: unseen merges, lifts, cuts, forks, blocks of unseen stamps -/
theorem passive [Lives P two R] (hp : P.pend = false) (dc) : let g := dialOf P two R; let D := designS P two R
    All D mde (inPas g) (leakK g) ∧ All D mde (fun x => inPas g x && Priv.TallyMatch.corBase g dc x) (Priv.TallyMatch.leakC g dc) ∧
    All D mde (fun x => inPas g x && Priv.TallyMatch.corBase g dc x && Priv.TallyMatch.plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  have h := passive_K d.ok d.vt d.lag d.win hp R mde dc; ⟨all d R mde h.1, all d R mde h.2.1, all d R mde h.2.2⟩
/-- pending: pool packs keep their first anchors -/
theorem pending [Lives P two R] (dc) : let g := dialOf P two R; let D := designS P two R
    All D mde (inPend g) (leakK g) ∧ All D mde (fun x => inPend g x && Priv.TallyMatch.corBase g dc x && Priv.TallyMatch.plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  have h := pend_K R d.ok d.vt d.lag d.win mde dc; ⟨all d R mde h.1, all d R mde h.2.2⟩
/-- active, for each coalition (rigid binds miners of two or more stamps too) -/
theorem active [Lives P two R] [Rich P] (dc) (a C) : let g := dialOf P two R; ∀ F, F = inFree g ∨ F = inLed g → let Law B L := LawAt (designS P two R) mde B L a C
    Law (pinned F a C) (leakK g) ∧ Law (fun x => pinned F a C x && Priv.TallyMatch.corBase g dc x) (Priv.TallyMatch.leakC g dc) ∧
    Law (fun x => pinned F a C x && Priv.TallyMatch.corBase g dc x && Priv.TallyMatch.plain0 g dc x) (leakBaseAnd .ancBlock dc) := fun F e =>
  have h := (e.elim (· ▸ free_K d.ok d.vt d.lag d.win R mde dc) (· ▸ led_K d.ok d.vt d.lag d.win R mde dc) : Active _ mde _ dc F).1 a C
  ⟨law_at d R mde h.1, law_at d R mde h.2.1, law_at d R mde h.2.2⟩
/-- the corollary, for the sorting core -/
theorem corollary [Lives P two R] (ow : P.own = false) (hp : P.pend = false) (dc) : let g := dialOf P two R
    All (designS P two R) mde (fun x => inPas g x && Priv.TallyMatch.decl g dc x && Priv.TallyMatch.pAll g dc x.reverse) (leakBaseAnd .ancBlock dc) := by
  intro g; refine all d R mde ?_; generalize hB : (fun x => inPas g x && Priv.TallyMatch.decl g dc x && Priv.TallyMatch.pAll g dc x.reverse) = B
  have an := @Bool.and_eq_true_iff; have mx := P.MAX.toNat_lt
  have t := (twins_K d.ok d.vt d.lag d.win hp R mde).sub (B := B) fun _ h => (an.1 (an.1 (hB ▸ h :)).1).1
  have c := fun x (h : B x = true) => And.intro (Priv.TallyMatch.cor_of_decl mx ow (an.1 (an.1 (hB ▸ h :)).1).2) (Priv.TallyMatch.plain_of_decl mx ow (an.1 (an.1 (hB ▸ h :)).1).2 (an.1 (hB ▸ h :)).2)
  have k := fun C x y a b n => Priv.TallyMatch.hk_of_A (C := C) ⟨rfl, rfl, fun _ => rfl⟩ (c x a).1 (c y b).1 (Priv.TallyMatch.hbit_pasv (t.cls x a).2.2 (t.cls y b).2.2 n) (c x a).2 (c y b).2
  exact ⟨t.law (dial_ok d.ok d.vt R) k, t.whole (dial_ok d.ok d.vt R) k⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.four
#print axioms LedgerRules.Sort.forks
#print axioms LedgerRules.Sort.passive
#print axioms LedgerRules.Sort.pending
#print axioms LedgerRules.Sort.active
#print axioms LedgerRules.Sort.corollary
#print axioms LedgerRules.Sort.oblivious
#print axioms LedgerRules.Sort.admits_all_plays
