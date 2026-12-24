import LedgerRules.AssignmentsLedger
import LedgerRules.SpreadNodePlans
/-! The floor with lifts for the spread quorum: decoded units of V and of the S file witness the chain, with SgQ for every cell. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam TowerProofs.SliceQuantum List
variable {I : Inst} {P : Par} {Hs : Hist} {G : Stm} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Hs.S W4)} {r d : Nat}
variable (I P Hs G r d) in
def UOkS (y : W4) (e : Fact W4 × Wit W4) (sg : List (Nat → K)) : Prop :=
  e.1.item I.o = y ∧ (∀ i l, e.1 ≠ .d i l) ∧ ∃ l, RS I.o P Hs r d 1 e.1 e.2 = some l ∧ Signed G sg l
def spU (o : LedgerRules.Ops W4) (P : Par) (r d : Nat) : Fact W4 × Wit W4 → List (Call W4) | (.s x, .s w) => spC o P r d 1 x w | _ => []
theorem floorS (hP : P.Ok) (N : Slot I.o P Hs) (rl : r < 2 ^ 32) {U : Type} {rd : U → Fact W4 × Wit W4} {sg : U → List (Nat → K)} {W : List U} {E : U → Leaf.Dg → Prop} {B0} {Vr : U → W4 × W4 → Prop}
    (vr : ∀ w y, Signed G (sg w) [y] → Vr w y)
    (ok : ∀ w ∈ W, ∀ y, E w (encW y) → UOkS I P Hs G r d y (rd w) (sg w)) (h : LedT I P Hs Ln ch s B0 fun _ y => ∃ w ∈ W, E w y) :
    ∃ X ⊆ W, (∀ w ∈ X, ∃ y, UOkS I P Hs G r d y (rd w) (sg w)) ∧ ∀ B, B0 ⊆ B → (NC I.o.H (zero I.o) B → Fresh ch) →
      let C2 := N.fileC (viewsM I.o P (ch.map (mb I.o))); let f2 := fun w => Un.slotC N.sc (.inr (rd w)); let f := fun w => Un.calls N.sc.core (.inr (rd w)) ++ spU I.o P r d (rd w)
      let C := clear (o := I.o) (P := P) (Hs := Hs) (fun _ => (P, Hs)) (fun _ _ => []) ch ++ stmtC (o := I.o) (fun _ => P) (fun _ => { two := true }) ch ++ B
      OrBad I.o.H (zero I.o) C2 X f2 (OrBad I.o.H (zero I.o) C X f (WitClean (.const box N hP)
        (SgQ I.o d 1 (fun y => ∃ w ∈ X, Vr w y) (C ++ X.flatMap f)) ch (C ++ X.flatMap f) (C2 ++ X.flatMap f2))) := by
  classical
  have g : ∀ w, w ∈ W.filter (fun w => ∃ y, E w (encW y)) ↔ w ∈ W ∧ ∃ y, E w (encW y) := fun _ => by simp
  generalize W.filter _ = X at g
  refine ⟨X, fun w m => ((g w).1 m).1, fun w m => ((g w).1 m).2.imp (ok w ((g w).1 m).1), fun B b fr => ?_⟩
  intro C2 f2 f C
  refine orBad fun n => orBad fun nc => ⟨n, witO (F := .const box (N.split _ n) hP) ⟨nc, I.num, hP⟩ h.1 (fr (nc.mono fun _ a => mem_append_left _ (mem_append_right _ a)))
    (clear_sub (fun _ a => mem_append_left _ (mem_append_left _ (mem_append_left _ a))) fun _ _ _ a => ?_) fun l t e y my => ?_⟩
  · exact nomatch (file_split (N := N) (nc2 := n) (subset_append_left ..)).subst (motive := (_ ∈ ·)) a
  have c : Cx I.o P (C ++ X.flatMap f) := ⟨nc, I.num, hP⟩
  have m := e.subset (.head _)
  have u : ∀ w ∈ X, laneC (N.split _ n).sc (rd w) ⊆ C ++ X.flatMap f ∧ spU I.o P r d (rd w) ⊆ C ++ X.flatMap f := fun w m => by
    have : f w ⊆ C ++ X.flatMap f := fun _ a => mem_append_right _ (mem_flatMap.2 ⟨w, m, a⟩)
    refine ⟨?_, (append_subset.1 this).2⟩
    show Un.calls _ (.inr (rd w)) ⊆ _
    rw [Un.split fun _ q => mem_append_right _ (mem_flatMap.2 ⟨w, m, q⟩)]; exact (append_subset.1 this).1
  have k : ∀ y, (∃ w ∈ W, E w (encW y)) → ∃ w ∈ X, UOkS I P Hs G r d y (rd w) (sg w) := fun y ⟨w, m, a⟩ => ⟨w, (g w).2 ⟨m, y, a⟩, ok w m y a⟩
  have sb : B0 ⊆ C ++ X.flatMap f := fun _ a => mem_append_left _ (mem_append_right _ (b a))
  refine refine_S (r := r) (N := N.split _ n) c rl (NodeO.short (F := .const box N hP) h.1 l m y my) fun q v => ?_
  have cf : factC I.o q ⊆ C ++ X.flatMap f := fun _ a => have ⟨p, mp, mq⟩ := mem_flatten.1 my
    mem_append_left _ (mem_append_left _ (mem_append_right _ (stmtC_sub e (mem_append_left _
      (mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨q, mem_flatMap.2 ⟨y, mq, v⟩, a⟩⟩⟩)))))
  obtain ⟨j, mj, mf⟩ := mem_flatMap.1 v
  simp only [hP.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at mf
  rcases mf with rfl | rfl
  · have i : ∀ y, (∃ w ∈ W, E w (encW y)) → y ∈ (X.map rd).map (·.1.item I.o) := fun y z => have ⟨_, x, z⟩ := k y z; mem_map.2 ⟨_, mem_map_of_mem x, z.1⟩
    obtain ⟨w, a, cs⟩ := lift_tab (Au := spreadBare P.C r d) (Sg := fun _ => True) (N := N.split _ n) (X := X.map rd) c (forall_mem_map.2 fun w x => by
        obtain ⟨a, y, z⟩ := (g w).1 x; obtain ⟨-, nd, _, z, -⟩ := ok w a y z
        refine ⟨⟨?_, fun _ _ _ _ => trivial⟩, nd, (u w x).1⟩
        generalize rd w = e at z; obtain ⟨_ | _ | _, _ | _ | _⟩ := e <;>
          first | exact Option.isSome_of_eq_some z | exact Option.isSome_of_eq_some (RS_s.1 z).1)
      (fun k z => have ⟨_, _, x1, x2, x3, x4⟩ := h.2 l m y my k z; ⟨_, _, x1, List.Subset.trans x2 sb, sb x3, i _ x4.1, i _ x4.2⟩) v cf
    obtain ⟨z, a⟩ := Option.isSome_iff_exists.1 a.1
    cases w with
    | v ls w =>
      refine ⟨.v ls w, z, a, ?_, append_subset.2 ⟨cs, nil_subset _⟩⟩
      obtain ⟨_, -, a⟩ := Option.bind_eq_some_iff.1 a; split at a <;> cases a; nofun
    | s => cases a
    | d => cases a
  · obtain ⟨_, _, -, -, -, -, x⟩ := h.2 l m y my j (mem_range.1 mj)
    obtain ⟨w, x, a, nd, z, t, sg⟩ := k _ x
    have u := u w x; have a := lane_cover c (append_subset.1 u.1).1 cf a nd v
    refine ⟨(rd w).2, z, a ▸ t, fun q mq => ⟨w, x, vr _ _ (forall_mem_singleton.2 (sg q mq))⟩, ?_⟩
    rw [← a]; generalize rd w = e at u
    refine append_subset.2 ⟨(append_subset.1 u.1).2, ?_⟩
    obtain ⟨_ | _ | _, _ | _ | _⟩ := e <;> exact u.2
#print axioms floorS
end CompiledCircuits
