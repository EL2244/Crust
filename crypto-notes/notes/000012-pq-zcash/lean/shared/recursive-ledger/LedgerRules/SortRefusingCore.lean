import LedgerRules.SortDarkCoalition
import LedgerRules.NearestNodeModel
/-! Privacy of designV, the sorting core that also REFUSES blocks out of txid order (Blk.sorted, the check of the node on bytes) and stamps out of
    order at the pool's door; em = true: empty stamps too, on runs whose honest cuts keep a payment (uncut; no limit at em = false).
    designN: the same with pool parts, for coalitions shown no pool pack. -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) (em : Bool) (mde : Mode)
abbrev cook (em : Bool) (B : List Ev → Bool) : List Ev → Bool := fun x => B x && RefuseUnsorted.uncut em x
theorem cook_false (B) : cook false B = B := funext fun x => by
  rw [cook, show RefuseUnsorted.uncut false x = true from rfl, Bool.and_true]
theorem node_eq (C B) : (fun x => cook em B x && NearestNode.dk em C x) = chain C (cook em B) := funext fun x => by
  simp only [cook, chain, NearestNode.dk]; cases RefuseUnsorted.uncut em x <;> simp
include d
theorem law_rej {B L a C} (h : LawAt (design P two R) mde B L a C) :
    LawAt (designV P two R em) mde (cook em B) L a C ∧ LawAt (designN P two R em none) mde (chain C (cook em B)) L a C :=
  have s := RefuseUnsorted.sim (R := R) (em := em) d.ok d.vt d.lag; have t := NearestNode.sim (R := R) (em := em) d.ok d.vt d.lag
  ⟨⟨RefuseUnsorted.priv_S s h.1, RefuseUnsorted.count_S s h.2⟩, node_eq em C B ▸ ⟨NearestNode.priv_S t (RefuseUnsorted.priv_S s h.1), NearestNode.count_S t (RefuseUnsorted.count_S s h.2)⟩⟩
/-- the refusing form for all coalitions, the node's model for those that see the chain only -/
def Nodes (P : Par) (two : Bool) (R : Nat) (em : Bool) (mde : Mode) (B : List Ev → Bool) (L : Leak) : Prop :=
  All (designV P two R em) mde (cook em B) L ∧ ∀ a C, AllAt (designN P two R em none) mde (chain C (cook em B)) L a C
theorem all_rej {B L} (h : All (design P two R) mde B L) : Nodes P two R em mde B L :=
  have k := fun a C => law_rej d R em mde (a := a) (C := C) ⟨h.1.1 a C, h.1.2 a C⟩; have w := RefuseUnsorted.whole_S (RefuseUnsorted.sim (em := em) d.ok d.vt d.lag) h.2
  ⟨⟨⟨fun a C => (k a C).1.1, fun a C => (k a C).1.2⟩, w⟩, fun a C => ⟨(k a C).2, node_eq em C B ▸ NearestNode.whole_S (NearestNode.sim d.ok d.vt d.lag) (w a C)⟩⟩
/-- the second privacy clause, all moves, runs without a stolen disk -/
theorem admits_all_plays_rej {a C} (p q : Play (designV P two R em) a C) (h : cook em noDisk p.x = true) (h' : cook em noDisk q.x = true) : RefuseUnsorted.BAt p q := by
  have s := RefuseUnsorted.sim (R := R) (em := em) d.ok d.vt d.lag a C
  obtain ⟨n, o⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨n', o'⟩ := Bool.and_eq_true_iff.1 h'
  obtain ⟨u, x⟩ := s.1 p o; obtain ⟨v, y⟩ := s.1 q o'
  exact RefuseUnsorted.b_tr x y (admit_K d.vt a C u v (x.ev.1 ▸ n) (y.ev.1 ▸ n'))
theorem four_rej (ow : P.own = false) (adm : List Ev → Bool) (a C) : let B x := adm x && wide allowAll x && rigid C x.reverse
    LawAt (designV P two R em) .fresh (cook em B) shapeM a C ∧ LawAt (designN P two R em none) .fresh (chain C (cook em B)) shapeM a C :=
  law_rej d R em .fresh (wide_K d.ok d.vt d.lag ow R fun x h => by simp only [Bool.and_eq_true] at h; exact ⟨h.1.2, h.2⟩)
theorem forks_rej (ow : P.own = false) (a C) : let B x := wide allowAll x && (noAgg x && lone x)
    LawAt (designV P two R em) .fresh (cook em B) shape a C ∧ LawAt (designN P two R em none) .fresh (chain C (cook em B)) shape a C :=
  have h := count_K d.ok d.vt d.lag ow R (B := fun x => wide allowAll x && (noAgg x && lone x)) fun _ h => (Bool.and_eq_true_iff.1 h).imp_right Bool.and_eq_true_iff.1
  law_rej d R em .fresh ⟨h.1 a C, h.2 a C⟩
theorem passive_rej [Lives P two R] (hp : P.pend = false) (dc) : let g := dialOf P two R; let N := Nodes P two R em mde
    N (inPas g) (leakK g) ∧ N (fun x => inPas g x && Priv.TallyMatch.corBase g dc x) (Priv.TallyMatch.leakC g dc) ∧
    N (fun x => inPas g x && Priv.TallyMatch.corBase g dc x && Priv.TallyMatch.plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  have h := passive_K d.ok d.vt d.lag d.win hp R mde dc; ⟨all_rej d R em mde h.1, all_rej d R em mde h.2.1, all_rej d R em mde h.2.2⟩
theorem pending_rej [Lives P two R] (dc) : let g := dialOf P two R; let N := Nodes P two R em mde
    N (inPend g) (leakK g) ∧ N (fun x => inPend g x && Priv.TallyMatch.corBase g dc x && Priv.TallyMatch.plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  have h := pend_K R d.ok d.vt d.lag d.win mde dc; ⟨all_rej d R em mde h.1, all_rej d R em mde h.2.2⟩
theorem active_rej [Lives P two R] [Rich P] (dc) (a C) : let g := dialOf P two R; ∀ F, F = inFree g ∨ F = inLed g →
    let Law B L := LawAt (designV P two R em) mde (cook em B) L a C ∧ LawAt (designN P two R em none) mde (chain C (cook em B)) L a C
    Law (pinned F a C) (leakK g) ∧ Law (fun x => pinned F a C x && Priv.TallyMatch.corBase g dc x) (Priv.TallyMatch.leakC g dc) ∧
    Law (fun x => pinned F a C x && Priv.TallyMatch.corBase g dc x && Priv.TallyMatch.plain0 g dc x) (leakBaseAnd .ancBlock dc) := fun F e =>
  have h := (e.elim (· ▸ free_K d.ok d.vt d.lag d.win R mde dc) (· ▸ led_K d.ok d.vt d.lag d.win R mde dc) : Active _ mde _ dc F).1 a C
  ⟨law_rej d R em mde h.1, law_rej d R em mde h.2.1, law_rej d R em mde h.2.2⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.admits_all_plays_rej
#print axioms LedgerRules.Sort.four_rej
#print axioms LedgerRules.Sort.forks_rej
#print axioms LedgerRules.Sort.passive_rej
#print axioms LedgerRules.Sort.pending_rej
#print axioms LedgerRules.Sort.active_rej
