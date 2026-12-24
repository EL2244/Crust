import LedgerRules.SpanBranchTable
import LedgerRules.TableFit
/-! The salt of a closed stamp is chain data: the first word of the top, ep, is the newest anchor of the table, i.e. the least anchor that the stamp names. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
/-- The rule, for the caller of Check; the blob is 1 | ep | proof -/
def saltTop (q : Ask) : Bool := (openTop q.2).any fun b => q.1.table.getLast?.any fun a => (TowerProofs.GSeal.ImagePinning.d32 ⟨b.toArray⟩ 0).l == (encW a).l
theorem AccS.all {I P Hs sch L Lb Ck Ck' ls ch s A} (h : AccS I P Hs sch L Lb Ck ls ch s A) (k : ∀ q ∈ A, Ck' q.1 q.2 = true) : AccS I P Hs sch L Lb Ck' ls ch s A := by
  induction h with
  | nil => exact .nil
  | cons _ a ih =>
    have k := forall_mem_append.1 k; obtain ⟨a, b⟩ := (withLane_ok ..).1 a
    exact .cons (ih k.2) ((withLane_ok ..).2 ⟨checkTop_ok.2 ⟨(checkTop_ok.1 a).1, forall_mem_map.1 k.1⟩, b⟩)
/-- the salted node's chains are chains of span_all, and the ep of each object in Down3 is that anchor -/
theorem AccS.salt {I P Hs L Lb ls ch s A} {F : Fam I.o P Hs} {Ck : ℕ → Ask → Bool} {bl : LedgerRules.Bytes → LedgerRules.Bytes} (h : AccS I P Hs F.sch L Lb (fun t q => saltTop (q.1, bl q.2) && Ck t q) ls ch s A) :
    AccS I P Hs F.sch L Lb Ck ls ch s A ∧ ∀ q ∈ A, ∀ J, ∃ a ∈ q.2.1.table.getLast?, (TowerProofs.GSeal.ImagePinning.d32 (obC J (q.2.1, bl q.2.2)).2.2.2 0).l = (encW a).l :=
  have k := fun q m => Bool.and_eq_true_iff.1 (h.node.1 q m).1
  ⟨h.all fun q m => (k q m).2, fun q m _ => by
    obtain ⟨b, e, z⟩ := (Option.any_eq_true ..).1 (k q m).1; obtain ⟨a, f, z⟩ := (Option.any_eq_true ..).1 z
    exact ⟨a, f, by rw [obC, e]; exact eq_of_beq z⟩⟩
/-! On a reached state the last word of the table is the least anchor named -/
section
variable {W : Type} {P : Par}
theorem last_of {as : List (Nat × W)} (d : as.Pairwise (·.1 > ·.1)) (E : 0 < P.E) {k : Pack W} {y} (u : y ∈ k) (lo : ∀ z ∈ k, y.2.1 ≤ z.2.1) (m : y.2 ∈ as)
    (ix : y.1.x.toNat ≤ P.x y.2.1) (lf : ∀ z ∈ k, P.x z.2.1 ≤ P.x y.2.1 + 1) : (k.table P as).getLast? = some y.2.2 := by
  have e : k.map (·.2.1) ≠ [] := ne_nil_of_mem (mem_map_of_mem u)
  obtain ⟨i, p⟩ := Option.isSome_iff_exists.1 (isSome_min?_of_ne_nil e); obtain ⟨j, q⟩ := Option.isSome_iff_exists.1 (isSome_max?_of_ne_nil e)
  have i1 : i = y.2.1 := by
    obtain ⟨z, p', rfl⟩ := mem_map.1 (min?_mem p); have := min?_getD_le_of_mem (k := 0) (mem_map_of_mem (f := (·.2.1)) u); rw [p] at this; exact Nat.le_antisymm this (lo _ p')
  obtain ⟨z, q', rfl⟩ := mem_map.1 (max?_mem q)
  have x1 := (min?_getD_le_of_mem (k := 0) (mem_map_of_mem (f := (·.1.x.toNat)) u)).trans ix
  rw [Pack.table, p, q, getLast?_reverse, head?_map, head?_take, if_neg (by omega), head?_filter]
  obtain ⟨a, b, rfl⟩ := append_of_mem m
  rw [find?_append, find?_eq_none.2, Option.none_or, find?_cons_of_pos]; rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.getD_some]; exact ⟨⟨by omega, lf _ q'⟩, x1⟩
  · intro w mw; have := (pairwise_append.1 d).2.2 w mw _ (.head _); simp only [Bool.and_eq_true, decide_eq_true_eq, Option.getD_some]; omega
end
theorem last_spec {W : Type} [DecidableEq W] {o : LedgerRules.Ops W} {P : Par} {Hs : Hist} {vs as} {s : St W (Hs.S W)} (N : Sound o P Hs) (h : Spec o P Hs vs as s) (E : 0 < P.E) {k : Pack W}
    (a : ∀ y ∈ k, y.2 ∈ s.ancs ∧ y.1.x.toNat ≤ P.x y.2.1) {y} (u : y ∈ k) (lo : ∀ z ∈ k, y.2.1 ≤ z.2.1) : (k.table P s.ancs).getLast? = some y.2.2 := by
  refine last_of ?_ E u lo (a _ u).1 (a _ u).2 fun z m => ?_
  · have e : as.map (·.n) = range as.length := ext_getElem (by simp) fun i _ _ => by simp [(h.anc.opn i _ (getElem?_eq_getElem (by simpa using ‹i < (as.map _).length›))).1]
    have : (as.map (·.n)).Pairwise (· < ·) := e ▸ pairwise_lt_range
    rw [h.ancs, pairwise_reverse, pairwise_map]; exact (pairwise_map.1 this).sublist filter_sublist
  · have := (near N h (a _ m).1).1; have := (near N h (a _ u).1).2.1
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; show _ < (_ + 2) * _; omega))
#print axioms last_spec
#print axioms AccS.salt
end CompiledCircuits
