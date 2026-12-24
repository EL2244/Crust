import LedgerRules.IndexTurnStamps
/-! phi reads a run with lifts over an index turn as a run of the tally: a form is lifted to the last anchor of its epoch
    on the branch, and a stamp that holds forms of two epochs is mined as two. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch.AnchorStamps
open LedgerRules.Priv LedgerRules.AllowedLeakage
/-- t: the tally on the rewritten run; ex: for a pack, the packs that the tally could not merge into it -/
def phiE (t : AllowedLeakage.Tab) (ex : List (Nat × List Nat)) : Ev → Ev × List (Nat × List Nat)
  | .agg v s tip (.lift d) [u] ok => let path := (t.node tip).path; let e := (t.node (t.pack u).1.anchor).tag
    (.agg v s tip (.lift (if (t.node (path.getD d 0)).tag ≤ e then d else path.findIdx fun a => (t.node a).tag = e)) [u] ok, (v, (ex.lookup u).getD []) :: ex)
  | .agg v s tip .merge args ok => let l := args.flatMap fun u => u :: (ex.lookup u).getD []; let c u := (t.node (t.pack u).1.anchor).cls
    (.agg v s tip .merge (l.takeWhile (c · = c (l.headD 0))) ok, (v, l.dropWhile (c · = c (l.headD 0))) :: ex)
  | .agg v s tip .cut [k, u] ok => let l := (ex.lookup k).getD []   -- cutting a pack that was never merged in: no step
    (if l.contains u then .agg v s tip .merge [k] ok else .agg v s tip .cut [k, u] ok, (v, l.erase u) :: ex)
  | .block b p e vs fs hon ok => (.block b p e (vs.flatMap fun u => u :: (ex.lookup u).getD []) fs hon ok, ex)
  | e => (e, ex)
def phiL (t : AllowedLeakage.Tab) (ex : List (Nat × List Nat)) : List Ev → List Ev
  | [] => [] | e :: r => let y := phiE t ex e; y.1 :: phiL (lowerEv onCoreOrd t y.1) y.2 r
def phi (dc : Decl) : List Ev → List Ev := phiL { d := dc } []
/-- phi adds no event; it changes only steps of strangers (never shown) and the stamps of a block -/
def blank : Ev → Ev | .agg v s t _ _ ok => .agg v s t .merge [] ok | .block b p e _ f h ok => .block b p e [] f h ok | e => e
theorem phi_blank (dc x) : (phi dc x).map blank = x.map blank := by
  unfold phi; generalize ({ d := dc } : AllowedLeakage.Tab) = t; generalize ([] : List (Nat × List Nat)) = ex
  induction x generalizing t ex with
  | nil => rfl
  | cons e _ i => rw [phiL, List.map_cons, List.map_cons, i]; congr 1; unfold phiE; split <;> first | rfl | (dsimp only; split <;> rfl)
/-- L0 of the rewritten run -/
def leakX (dc : Decl) : Leak := fun C x => leakBaseD dc C (phi dc x)
/-- the tally takes the rewritten run: its verdicts are those of the recursive design -/
def takes (dc : Decl) (x : List Ev) : Bool := ((phi dc x).foldl (lowerEv onCoreOrd) { d := dc }).nos.all fun y => (y.1 == 0) == y.2
variable (f : Doc Unit → Nat) (F : Doc Unit → List Nat) (ix : Nat → Nat → Nat) (g : CoreLeakView.Dial) (dc : Decl) (C : List LedgerRules.Role)
/-- events of the tally, the stamps of a block as one, the anchor of event k the k-th value of F on the numbers that L0 shows to C -/
@[reducible] def src : Ix := ⟨fun dc xs => let l := F (sp f (leakNm onCoreOrd C xs dc)); mvL (l.getD · 0) ((xs.foldl (lowerEv onCoreOrd) { d := dc }).out.reverse.map du), ix⟩
def eqC (z y : LEv) : Bool := nrm z = nrm y || !seen (.chain :: C) z && !seen (.chain :: C) y && (flat z).flatMap notesOf = (flat y).flatMap notesOf && (flat z).flatMap feeF = (flat y).flatMap feeF
/-- corL against src on phi x, for what C sees; a form's index is ix of its anchor's index and its expiry; then noAsk, relFn -/
def turnL (x : List Ev) : List Bool := let _ := src f F ix C; let xs := phi dc x
  let s := CoreLeakView.run g x; let U := uBase g dc x xs; let l := U.zip (zs s); let T := U.map (·.1); let v := seen (.chain :: C)
  [RenOK (nu0 g dc x xs) (nU (uBase0 g dc x xs)).eraseDups (zTally g dc x xs) && s.seeds.all fun y => s.t.out.all fun z => !v z || (ev onA [] z).words.all (·.2 ≠ .rcm (4 * y.2)),
   CoreLeakView.agrees g x, s.t.nodes.map (·.cls) = (((x.map DeliverySim.PostAnswers.hbit).zip T).foldl cstep2 [(0, 0, [])]).map (·.1) && NamB (bF T),
   U.length = (zs s).length && l.all fun y => eqC C y.2.1 (cv g (CoreLeakView.cls s) y.1.2.2 y.1.1),
   l.all fun y => !v y.1.1 || ok0 (fun a => ix (g.x (CoreLeakView.ht s a))) y.1.1, l.all fun y => !v y.1.1 || exOk (y.1.1, y.1.2.1) y.2.2,
   noAsk g C x, relFn g C dc x xs]
def turn (x : List Ev) : Bool := (turnL f F ix g dc C x).all id
variable {f F ix g dc C}
theorem eqv_C {z y} (h : eqC C z y = true) (o : seen (.chain :: C) y = true → noOr y) : Eqv onA (.chain :: C) z y := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact eqv_of (Bool.or_eq_true_iff.2 (.inl h)) o
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    unfold Eqv; simp only [List.map_flatMap]
    exact ⟨by rw [h.1.1.1, h.1.1.2], h.1.2, h.2, fun v => by simp [h.1.1.1] at v⟩
theorem hk_turn {x y} (D : DOk g) (a : turn f F ix g dc C x = true) (b : turn f F ix g dc C y = true) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    (h : LeakEq (leakX dc C x) (leakX dc C y)) : HK g C x y := by
  let _ := src f F ix C
  obtain ⟨Q, B, h⟩ := dm_number h
  have k : ∀ {x}, turn f F ix g dc C x = true → (Same0 g dc (.chain :: C) x (phi dc x) ∧ Ex0 g dc (.chain :: C) x (phi dc x)) ∧ relFn g C dc x (phi dc x) = true ∧
      (zs (CoreLeakView.run g x)).map (fun z => askOf (exS (.chain :: C) z)) = List.replicate x.length none := fun {x} h => by
    simp only [turn, turnL, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h0, h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8, _⟩ := h
    have o := fun y m (v : seen (.chain :: C) y.1.1 = true) => (h5 y m).resolve_left (by simp [v])
    refine ⟨⟨⟨by simpa using congrArg List.length (phi_blank dc x), fun y m z u v k w => (h0.2 y m z u).elim (by simp [v]) (· _ (words_C z ▸ w) rfl),
      by simpa only [RenOK, List.mem_eraseDups] using h0.1, h1, h2, MoveVerdicts.of_zip h3 fun y m => ⟨eqv_C (h4 y m) fun v => ok_noOr (o y m (seen_cv _ ▸ v)), o y m⟩⟩,
      MoveVerdicts.of_zip h3 fun y m v => (h6 y m).resolve_left (by simp [v])⟩, h8,
      List.eq_replicate_iff.2 ⟨?_, List.forall_mem_map.2 fun z u => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 h7 z u)⟩⟩
    have := run_h g x.reverse; have := run_len g x.reverse; simp_all [zs]
  have e : ∀ {x xs}, Same0 g dc (.chain :: C) x xs → let V := mvL ((F (sp f (leakNm onCoreOrd C xs dc))).getD · 0) ((lower onCoreOrd xs dc).map dl)
      tTally (uBase0 g dc x xs) = V ∧ (∀ z ∈ V, seen (.chain :: C) z = true → noOr z) ∧ (∀ a ∈ vis onA (.chain :: C) V, nb a) ∧
      leakNm onCoreOrd C xs dc = leakN onA (.chain :: C) (lower onCoreOrd xs dc) := fun {x xs} a => by
    intro V
    have l := run_len g x.reverse; rw [List.reverse_reverse, List.length_reverse] at l
    have q : tTally (uBase0 g dc x xs) = V := by
      refine List.ext_getElem? fun i => ?_
      have : xs[i]?.isSome = true → (CoreLeakView.run g x).t.out.reverse[i]?.isSome = true := by simp [l, a.len]
      rw [uBase0, show Ix.out dc xs = mvL _ _ from rfl]
      simp only [V, tTally, mvL, lower, List.getElem?_map, List.getElem?_zipIdx, List.zip_eq_zipWith, List.getElem?_zipWith, Nat.zero_add]
      revert this
      cases (xs.foldl (lowerEv onCoreOrd) { d := dc }).out.reverse[i]? <;> cases xs[i]? <;> cases (CoreLeakView.run g x).t.out.reverse[i]? <;> intro this <;> first | rfl | cases this rfl
    have O : ∀ u ∈ uBase0 g dc x xs, seen (.chain :: C) u.1 = true → ok0 _ u.1 = true := fun u m v =>
      let ⟨_, _, q⟩ := MoveVerdicts.mem a.ev _ (List.mem_map_of_mem m); (ok0_rn _).symm.trans (q.2 ((seen_rn _).trans v))
    have n : ∀ (l : List Ev) (t : AllowedLeakage.Tab), (∀ x ∈ t.out, nk x) → ∀ x ∈ (l.foldl (lowerEv onCoreOrd) t).out, nk x := fun l => by
      induction l with | nil => exact fun _ => id | cons e _ i => exact fun t p => i _ (nk_step p e)
    refine ⟨q, q ▸ fun z m v => ?_, q ▸ fun a m => (vis_0K (g := g) (cl := id) std_anc O).2 (.inl m), (AllowedLeakage.leakN_eq ?_).symm⟩
    · obtain ⟨u, y, rfl⟩ := List.mem_map.1 m; have := O u y v; cases e : u.1 <;> simp [e, ok0, noOr] at this ⊢
    · exact List.forall_mem_map.2 fun y m => ⟨n xs { d := dc } (fun _ q => nomatch q) _ (List.mem_reverse.1 (List.of_mem_zip m).1), trivial⟩
  obtain ⟨a, r, z⟩ := k a; obtain ⟨b, r', z'⟩ := k b
  obtain ⟨e1, e2, e3, e4⟩ := e a.1; obtain ⟨f1, f2, f3, f4⟩ := e b.1
  have s : sp f (leakNm onCoreOrd C (phi dc x) dc) = sp f (leakNm onCoreOrd C (phi dc y) dc) := h.sp.1
  rw [← s] at f1 f2 f3
  replace h : DM Q (leakNm onCoreOrd C (phi dc x) dc) (leakNm onCoreOrd C (phi dc y) dc) := h
  rw [e4, f4] at h
  obtain ⟨_, _, d, _⟩ := dl_of_dm std_anc B h
  obtain ⟨_, _, d⟩ := dl_mv (d.du (kno_mv (e := .nil) (all2_mv _) e2 e3).1 (kno_mv (e := .nil) (all2_mv _) f2 f3).1) e2 e3 f2 f3
  rw [← e1, ← f1] at d
  exact hk_of_R D a.1 b.1 hb d r r' a.2 b.2 (by rw [z, z', show x.length = y.length by simpa using congrArg List.length hb])
/-! The recursive design's rule: a block's stamp names height G floor(h / G) below its parent of height h, always; a stamp sent, as in the grid rule. -/
def ancE (G T : Nat) (ps : List (List Nat)) : Doc Unit → List (List Nat) × Nat
  | .cons (.cons (.cons (.n 41) (.cons p _)) _) _ => let q := ps.getD (val p) []; (ps ++ [q ++ [ps.length]], q.getD ((q.length - 1) / G * G) 0)
  | .cons (.cons (.cons (.n 40) (.cons _ (.cons s _))) _) _ => let q := ps.foldl (fun a b => if a.length < b.length then b else a) []
    let b := val (at' s [3, 3, 1]) - T; let u := (ps.getD (val (at' s [1])) []).length - 1
    (ps, q.getD (if u ≤ b then b else (u + G - 1) / G * G) 0)
  | _ => (ps, 0)
def always (G T : Nat) (d : Doc Unit) : List Nat :=
  ((elems (at' d [0])).foldl (fun (a : _ × List Nat) e => let y := ancE G T a.1 e; (y.1, a.2 ++ [y.2])) ([[0]], [])).2
end LedgerRules.Priv.TallyMatch.AnchorStamps
