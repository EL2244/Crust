import LedgerRules.StandardDeviceExample
import LedgerRules.SpreadFileLiveness
/-! The spread statement at the standard dials (2 signature rows a group), for any hash and family: a deposit to a 3-of-3 account, and a payment from it in two groups.
    Decidable premises give a witnessed chain under SgQ, and Hon.safe. -/
namespace LedgerRules.Safe.Demo.Standard
open LedgerRules.ChainCircuits List Fam
set_option linter.unusedSectionVars false
variable (o : Ops W4) {Hs Hs0 : Hist} (F : Fam o Pst Hs) (F0 : Fam o Pst Hs0) (j : Nat)
def R3 : Roster W4 := let R : Roster W4 := ⟨o.num 5, zero o, 3, (sds o).map (myLeaf o (KL o) · (o.num 5)), []⟩
  { R with cs := (sds o).map (myShare o · R) }
def k3 (i : Nat) : PK W4 := pakV o (((R3 o).quo o).au o 4) ((R3 o).vr o) i
def wide : Option Acc := do
  let A := quorum 2 4; let hot (i : Nat) := pak o A (o.num 1) i; let pk (i : Nat) := (k3 o i).pk o Pst
  let ar (ch : List (Blk W4)) := archS o Pst Hs F.sch (ch.map (·, []))
  let own (t : Nat) (l : List (Stp W4)) := l.filterMap fun | .own f w => some (t, f, w) | _ => none
  let d ← draft o Pst (fun _ => true) (hot ·.2) 0 (pay kit4 [] [(pk 1, 60)] (-70) 10 ((hot 0).pk o Pst) 2) (o.num 77)
  let p ← d.close o Pst A low [0]; let tk := o.H DomainTagNumber.key [p.tmp]
  let r0 ← ChainCircuits.prove o (F.at' 0) (upH Hs (F.h 0)) (ar []) (hot · |>.nk) p [] 3 0
  let n ← d.outs[0]?
  let e ← draft o Pst (fun _ => true) (k3 o ·.2) 0 (pay kit4 [(1, n)] [((hot 1).pk o Pst, 41), (pk 0, 10), (pk 2, 3), (pk 3, 1)] 0 5 (pk 0) 0) (o.num 78)
  let q0 ← e.close o Pst A low (range e.acts.length); let s (i : Nat) := min i 2; let q := q0.spread o Pst 2 (tight 2 s)
  let Lg ← (sds o).mapM fun sd => do
    let c ← enrol o Pst (KL o) 16 4 sd (R3 o)
    pure (⟨2, sd, c.1, c.2, q.q⟩, (← press o Pst 4 sd (chkPayee o) c.1 c.2 none q.q).2.2)
  let r1 ← ChainCircuits.prove o (F.at' 2) (upH Hs (F.h 2)) (ar [[], [r0.1]]) (k3 o · |>.nk) q [] 2 2
  let y ← r1.1.head?
  pure ⟨[([], [r1.1], []), ([], [], []), ([], [r0.1], [])], own 0 (setS (p.rowsS o Pst 2 4 (solo o p.tmp tk) (fun _ => 0) fun _ => 0) r0.2) ++
    own 2 (setS (q0.rowsAt o Pst 2 4 ((R3 o).quo o) s (tight 2 s)) r1.2), Lg, tk, y, y, n, [], []⟩
variable (s : Acc)
def hon3 : Hon W4 := ⟨[((k3 o 1, s.n), (R3 o).quo o)], s.Lg.map fun x => ((2, x.1.c.key), (k3 o 0).au, x.1.q)⟩
abbrev DW := clear1 F s.ch ++ (hon3 o s).calls 4 F (JQ s) ++ s.X.flatMap fun x => witSp 2 4 1 (F.N x.1).sc.core x.2
def TrW : Prop := ∀ x ∈ s.X, (ChainCircuits.RS o (F.at' x.1) (upH Hs (F.h x.1)) 2 4 1 x.2.1 x.2.2).any (·.all (Ver s ·)) = true
/-- accepted, every fact has a witness, three devices signed, the payment has two groups and shows the note's nullifier -/
def PreW : Prop := (runL o F s.ch).isSome = true ∧ (OneUse (s.ch.map (·.1)) ∧ ((mints s.ch).map (·.1)).Nodup) ∧
  sufAll (fun l r => l.1.flatten.all fun y => (y.1.facts o (F.at' r.length) y.2.2).all fun f => s.X.any fun u => u.1 == r.length && u.2.1 == f) s.ch = true ∧
  (∀ r ∈ (hon3 o s).runs, (ChainCircuits.sign o (F.at' r.1.1) byWord (fun _ _ => true) r.2.1 r.2.2).isSome = true) ∧ (s.Lg.map (·.1.c.key)).Nodup ∧ s.Lg.length = 3 ∧
  s.n.pk = (k3 o 1).pk o Pst ∧ s.n.cm o ∈ leafs o s.ch ∧ s.y.1 ∈ bodies (s.ch.map (·.1)) ∧ s.y.1.As.length = 2 ∧ ∃ g ∈ s.y.1.pairs, HN.hit o Pst Hs (JQ s) (k3 o 1, s.n) g = true
instance : Decidable (TrW o F s) := by unfold TrW; infer_instance
set_option synthInstance.maxSize 1000 in
instance : Decidable (PreW o F s) := by unfold PreW OneUse; infer_instance
def listsW : List (List (Call W4)) := [DW o F (pad o j s), EP o F F0 j (s := s)]
def okW (t : BT W4) : Bool := (wide o F0).any fun s => PreW o F (pad o j s) && TrW o F0 s && (listsW o F F0 j s).all (clean o o.H t)
def tabW : BT W4 := ((wide o F0).map fun s => tabOf o.H (listsW o F F0 j s).flatten).getD .nil
variable {o F s}
theorem k3_au {i} : (k3 o i).au = ((R3 o).quo o).au o 4 := rfl
theorem RS_pad {j t f w l} (h : ChainCircuits.RS oQ ((FS 0).at' t) (upH ((dialS 0 0).h Pst) ((FS 0).h t)) 2 4 1 f w = some l) :
    ChainCircuits.RS oQ ((FS j).at' t) (upH ((dialS j 0).h Pst) ((FS j).h t)) 2 4 1 f (padW oQ j w) = some l ∧
    slotC ((FS j).N t).sc (f, padW oQ j w) ⊆ slotC ((FS 0).N t).sc (f, w) ++ rowCQuad oQ 13 (idleQuad oQ 13 8) := by
  cases f <;> cases w <;> first | exact R_pad (t := t) (f := .v _) (w := .v _ _) h | exact ⟨h, nil_subset _⟩
theorem resW {j t} (h : okW oQ (FS j) (FS 0) j t = true) : ∃ s D2, (∃ s0, wide oQ (FS 0) = some s0 ∧ s = pad oQ j s0) ∧ PreW oQ (FS j) s ∧ TrW oQ (FS j) s ∧ WitClean (FS j).boxed (SgQ oQ 4 1 (Ver s) (DW oQ (FS j) s)) s.ch (DW oQ (FS j) s) D2 ∧
    (hon3 oQ s).Ok 4 (FS j).boxed ∧ (hon3 oQ s).calls 4 (FS j).boxed (JQ s) ⊆ DW oQ (FS j) s ∧ Pst.x s.ch.length < JQ s ∧ (hon3 oQ s).Safe oQ Pst ((dialS j 0).h Pst) 4 (Ver s) (JQ s) s.ch := by
  obtain ⟨s0, e0, h⟩ := (Option.any_eq_true ..).1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, listsW, all_cons, all_nil, and_true] at h
  obtain ⟨⟨p, q⟩, n1, n2⟩ := h
  have nc := clean_nc n1; have nc2 := clean_nc n2
  have tr : ∀ x ∈ (pad oQ j s0).X, (ChainCircuits.RS oQ ((FS j).at' x.1) (upH _ ((FS j).h x.1)) 2 4 1 x.2.1 x.2.2).any (·.all (Ver (pad oQ j s0) ·)) = true ∧
      slotC ((FS j).N x.1).sc x.2 ⊆ EP oQ (FS j) (FS 0) j (s := s0) := forall_mem_map.2 fun x m =>
    let ⟨_, e, v⟩ := (Option.any_eq_true ..).1 (q x m)
    ⟨(Option.any_eq_true ..).2 ⟨_, (RS_pad e).1, v⟩, fun _ u => mem_append_right _ ((mem_append.1 ((RS_pad e).2 u)).elim
      (fun u => mem_append_left _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, u⟩)) (mem_append_right _))⟩
  have f2 : clear2 (FS j) (pad oQ j s0).ch ⊆ EP oQ (FS j) (FS 0) j (s := s0) := subset_append_left ..
  generalize EP oQ (FS j) (FS 0) j (s := s0) = D2 at *
  generalize es : pad oQ j s0 = s at *
  refine ⟨s, D2, ⟨s0, e0, es.symm⟩, p, fun x m => (tr x m).1, ?_⟩
  obtain ⟨r, fr, cv, dv, _, _, pk, _⟩ := p
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r
  have nd : NodeO oQ Pst _ (FS j).boxed.sch (lane0 Pst) s.ch st.1 := runL_ok (F := FS j) r
  have c : Cx oQ Pst (DW oQ (FS j) s) := ⟨nc, opsQuad_num _ _ _ _, stdFour_ok⟩
  have w : WitClean (FS j).boxed (SgQ oQ 4 1 (Ver s) (DW oQ (FS j) s)) s.ch (DW oQ (FS j) s) D2 := ⟨nc2, witO (F := (FS j).boxed.split _ nc2) c nd fr
    (clear_sub (fun _ a => mem_append_left _ (mem_append_left _ a)) fun t m _ a => by
      cases file_split (N := (FS j).N t) (nc2 := nc2) (fun _ q => f2 (mem_eraseDups.2 (mem_flatMap.2 ⟨t, m, q⟩))) ▸ a)
    fun l r e y my => refine_S (N := ((FS j).N r.length).split _ nc2) (cx c _) (r := 2) (by decide) (nd.short l (e.subset (.head _)) y my) fun f mf => by
      obtain ⟨⟨i, g, w⟩, mu, k⟩ := any_eq_true.1 (all_eq_true.1 (all_eq_true.1 (sufAll_ok cv e) y my) f mf)
      simp only [Bool.and_eq_true, beq_iff_eq] at k; obtain ⟨rfl, rfl⟩ := k
      obtain ⟨l, e, v⟩ := (Option.any_eq_true ..).1 (tr _ mu).1
      refine ⟨w, l, e, fun y m => of_decide_eq_true (all_eq_true.1 v y m), fun a q => mem_append_right _ (mem_flatMap.2 ⟨_, mu, ?_⟩)⟩
      revert q; unfold witSp; rw [witC_split (tr _ mu).2]; exact id⟩
  have ho : (hon3 oQ s).Ok 4 (FS j).boxed := ⟨forall_mem_singleton.2 ⟨pk, k3_au.symm⟩, fun r m => ⟨byWord, _, _, _, (Option.isSome_iff_exists.1 (dv r m)).choose_spec, rfl⟩⟩
  have hk : (hon3 oQ s).calls 4 (FS j).boxed (JQ s) ⊆ DW oQ (FS j) s := fun _ q => mem_append_left _ (mem_append_right _ q)
  have hJ : Pst.x s.ch.length < JQ s := Nat.lt_add_of_pos_right (by decide)
  exact ⟨w, ho, hk, hJ, Hon.safe ho (Hon.words ho hk hJ w)⟩
end LedgerRules.Safe.Demo.Standard
