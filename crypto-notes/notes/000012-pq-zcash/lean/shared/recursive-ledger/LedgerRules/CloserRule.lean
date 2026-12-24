import LedgerRules.SortGrid
/-! The closers' rule meets ruled for observers of the chain. -/
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.AllowedLeakage LedgerRules.Priv
variable (G : Nat) (C : List LedgerRules.Role)
def noAnc : LEv → Bool | .send .. | .block .. | .job .. => false | .both x y => noAnc x && noAnc y | _ => true
/-- the block at height G floor(h / G) on the path q to a block of height h -/
def phi (q : List Nat) : Nat := q.getD ((q.length - 1) / G * G) 0
/-- ps: paths from the first block, by block number. Every stamp of a block names phi of the parent; nothing else that is seen holds an anchor. -/
def closes0 : List (List Nat) → List LEv → Bool
  | _, [] => true
  | ps, .both (.both (.block _ p _ ss) m) k :: T => ss.all (·.anchor = phi G (ps.getD p [])) && noAnc m && noAnc k && closes0 (ps ++ [ps.getD p [] ++ [ps.length]]) T
  | ps, x :: T => (!seen (.chain :: C) x || noAnc x) && closes0 ps T
def closes (d : Decl) (x : List Ev) : Bool := closes0 G C [[0]] (lower onAnchor x d)
variable {G C} {f : Doc Unit → Nat} {H J : Nat}
local notation "rE" => ruleE G H J fun _ => 0
theorem er_no : ∀ {x}, noAnc (er x) = noAnc x ∧ (noAnc x = true → er x = x) := by
  intro x; induction x with
  | both _ _ i j => exact ⟨by rw [er, noAnc, noAnc, i.1, j.1], fun h => by rw [er, i.2 (Bool.and_eq_true_iff.1 h).1, j.2 (Bool.and_eq_true_iff.1 h).2]⟩
  | _ => exact ⟨rfl, fun h => by first | rfl | cases h⟩
theorem er_same {x y} (e : er x = er y) (n : noAnc x = true) : y = x := (er_no.2 (by rw [← er_no.1, ← e, er_no.1, n])).symm.trans (e.symm.trans (er_no.2 n))
theorem sp_list {α} : ∀ l : List (Doc α), sp f (.list l) = .list (l.map (sp f)) | [] => by simp only [Doc.list, sp, List.map] | _ :: l => by simp only [Doc.list, sp, List.map, sp_list l]
theorem sp_stamp {s t : Stamp} (e : ({ s with anchor := 0 } : Stamp) = { t with anchor := 0 }) : sp f (stamp onCoreOrd true s) = setAnc s.anchor (sp f (stamp onCoreOrd true t)) := by
  cases s; cases t; cases e; unfold stamp; dsimp only; (repeat' split) <;> simp only [Doc.tup, Doc.list, sp, num, setAnc, ite_true]
theorem rule_id {ps x} (n : noAnc x = true) : rE ps (sp f (ev onCoreOrd C x)) = (ps, sp f (ev onCoreOrd C x)) := by
  cases x with
  | both a => cases a with
    | both b => cases b with
      | both c => cases c <;> simp only [ev, Doc.tup, sp] <;> rfl
      | _ => first | (cases n; done) | (simp only [ev, Doc.tup, sp]; rfl)
    | _ => simp only [ev, Doc.tup, sp]; rfl
  | _ => simp only [ev, Doc.tup, sp]; rfl
theorem rule_blk {ps} {p : Nat} {ss r m k} : rE ps (.cons (.cons (.cons (.n 41) (.cons (.n p) (.cons ss r))) m) k) = (ps ++ [ps.getD p [] ++ [ps.length]],
    .cons (.cons (.cons (.n 41) (.cons (.n p) (.cons (.list ((elems ss).map (setAnc (phi G (ps.getD p []))))) r))) m) k) := rfl
theorem closes_fold : ∀ (T U : List LEv) ps l m, T.map er = U.map er → closes0 G C ps T = true → l.flatMap Doc.words = m.flatMap Doc.words → ∀ p0,
    (m.map (sp f)).foldl (fun (a : _ × List _) e => let y := rE a.1 e; (y.1, a.2 ++ [y.2])) p0 = (ps, l.map (sp f)) →
    (((U.foldl (stepE onCoreOrd (.chain :: C)) m).map (sp f)).foldl (fun (a : _ × List _) e => let y := rE a.1 e; (y.1, a.2 ++ [y.2])) p0).2 =
      (T.foldl (stepE onCoreOrd (.chain :: C)) l).map (sp f)
  | [], [], _, _, _, _, _, _, _, h => congrArg (·.2) h
  | x :: T, y :: U, ps, l, m, e, c, w, p0, h => by
    obtain ⟨e, e'⟩ := List.cons.inj e
    have go : ∀ {ps' a b}, closes0 G C ps' T = true → stepE onCoreOrd (.chain :: C) l x = l ++ [a] → stepE onCoreOrd (.chain :: C) m y = m ++ [b] → a.words = b.words →
        rE ps (sp f b) = (ps', sp f a) → _ := fun {ps' a b} c p q r s =>
      closes_fold T U ps' (stepE onCoreOrd (.chain :: C) l x) (stepE onCoreOrd (.chain :: C) m y) e' c (by rw [p, q, List.flatMap_append, List.flatMap_append, w]; simp [r]) p0 (by
        rw [p, q, List.map_append, List.foldl_append, h, List.map_append]; simp only [List.map, List.foldl, s])
    unfold closes0 at c; split at c
    · rename_i q; cases q
    · rename_i q; cases q
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c
      match y, e, @go with
      | .both (.both (.block _ _ _ ts) _) _, e, go =>
        simp only [er, LEv.both.injEq, LEv.block.injEq] at e
        obtain ⟨⟨⟨rfl, rfl, rfl, z⟩, u⟩, v⟩ := e; cases er_same u c.1.1.2; cases er_same v c.1.2
        refine go c.2 rfl rfl ((ne_ev _).1.words.symm.trans (Eq.trans ?_ (ne_ev _).1.words)) ?_
        · simp only [er, z]
        show rE _ (sp f (.cons (.cons (.tup 41 [.n _, .list (ts.map (stamp onCoreOrd true))]) _) _)) = (_, sp f (.cons (.cons (.tup 41 [.n _, .list (List.map (stamp onCoreOrd true) _)]) _) _))
        simp only [Doc.tup, Doc.list, sp, sp_list, ite_true, List.map_map, show onCoreOrd .parent = true from rfl]
        erw [rule_blk, elems_list, List.map_map]
        have := MoveVerdicts.map_eq.1 (MoveVerdicts.imp (MoveVerdicts.map_eq.2 z) fun s i t _ k => (sp_stamp (f := f) k).trans (by rw [c.1.1.1 s i]))
        erw [this]; rfl
    · rename_i q; cases q
      obtain ⟨c1, c⟩ := Bool.and_eq_true_iff.1 c
      have sn : seen (.chain :: C) y = seen (.chain :: C) x := by rw [← (ne_ev y).2, ← e, (ne_ev x).2]
      cases s : seen (.chain :: C) x
      · exact go (a := .nil) (b := .nil) c (by simp [stepE, s]) (by simp [stepE, sn, s]) rfl (by simp only [sp]; rfl)
      · rw [s] at c1; cases er_same e c1
        refine go c rfl (by unfold stepE; rw [← w]) rfl ?_
        rw [s, if_neg nofun]; split
        · simp only [ev, Doc.tup, sp]; rfl
        · simp only [ev, Doc.tup, sp]; rfl
        · exact rule_id c1
theorem lower_er (d x) : (lower onAnchor x d).map er = (lower onCoreOrd x d).map er ∧ ∀ y ∈ lower onAnchor x d, nk y := by
  have s : ∀ (l : List Ev) t u, strip t = strip u → strip (l.foldl (lowerEv onAnchor) t) = strip (l.foldl (lowerEv onCoreOrd) u) := fun l => by
    induction l with | nil => exact fun _ _ => id | cons e _ i => exact fun _ _ h => i _ _ (strip_step h e)
  have n : ∀ (l : List Ev) (t : AllowedLeakage.Tab), (∀ x ∈ t.out, nk x) → ∀ x ∈ (l.foldl (lowerEv onCoreOrd) t).out, nk x := fun l => by
    induction l with | nil => exact fun _ => id | cons e _ i => exact fun t p => i _ (nk_step p e)
  have ne : ∀ x, nk (er x) ↔ nk x := fun x => by induction x with | both _ _ i j => exact and_congr i j | _ => rfl
  have o : (x.foldl (lowerEv onAnchor) { d }).out.map er = (x.foldl (lowerEv onCoreOrd) { d }).out.map er := congrArg Tab.out (s x _ _ rfl)
  have z : ∀ on, (lower on x d).map er = ((((x.foldl (lowerEv on) { d }).out.map er).reverse).zip x).map fun y => .both y.1 (.own (kind y.2)) := fun on => by
    rw [lower, ← List.map_reverse, List.zip_map_left, List.map_map, List.map_map]; rfl
  have e : (lower onAnchor x d).map er = (lower onCoreOrd x d).map er := by rw [z, z, o]
  refine ⟨e, List.forall_mem_map.2 fun y m => ⟨(ne _).1 ?_, trivial⟩⟩
  obtain ⟨u, v, w⟩ := List.mem_map.1 (o ▸ List.mem_map_of_mem (List.mem_reverse.1 (List.of_mem_zip m).1) :)
  exact w ▸ (ne u).2 (n x { d } (fun _ q => nomatch q) u v)
theorem ruled_of_closes {d x} (h : closes G C d x = true) : ruled f (rule G H J fun _ => 0) d C x = true := by
  obtain ⟨e, n⟩ := lower_er d x
  have a := (ne_all (C := .chain :: C) _).symm.trans (e ▸ ne_all (lower onCoreOrd x d))
  obtain ⟨_, _, z, _, k⟩ := a.inv; cases z
  have k : Doc.bag (kno onCoreOrd (.chain :: C) (lower onAnchor x d)) = .bag (kno onCoreOrd (.chain :: C) (lower onCoreOrd x d)) := by
    unfold Doc.bag at k ⊢; generalize Doc.list _ = u at k; generalize Doc.list _ = v at k; cases k; rfl
  rw [ruled, beq_iff_eq, leakNm, leakNm, AllowedLeakage.leakN_eq n, leakN_eq _ _ std_0, leakN_eq _ _ std_0, ← (dm_rename _ _ 0).sp.1, ← (dm_rename _ _ 0).sp.1, all, all, k]
  simp only [body, Doc.list, sp, sp_list, rule, elems_list, es]
  erw [closes_fold (f := f) (H := H) (J := J) _ _ _ [] [] e h rfl ([[0]], []) rfl]
end LedgerRules.Priv.TallyMatch
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Priv.TallyMatch
/-- The CLOSERS' RULE (G = 16), observers shown no pack, job or read: Count and whole runs at L0. decl bars lifts over an index turn;
    relFn bars two closers lifting one release over empty blocks. -/
theorem closers {P two} (d : Dials P two) (R em mde G) [Lives P two R] (ow : P.own = false) (dc) (a C) : let g := dialOf P two R
    Cores P two R em mde (fun x => inPool g x && decl g dc x && (noAsk g C x && relFn g C dc x x && Priv.TallyMatch.closes G C dc x)) (leakBaseD dc) a C :=
  ruled_of d R em mde (fun _ => 0) (rule G 1 0 fun _ => 0) dc a C fun x h => by
    simp only [policy, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, cor_of_decl P.MAX.toNat_lt ow h.1.2, h.2.1, ruled_of_closes h.2.2⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.closers
