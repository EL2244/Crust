import LedgerRules.CorrespondencePacksBlocks
/-! Which runs pass corBase: a class stated on moves and verdicts. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable (g : CoreLeakView.Dial) (dc : Decl) (op : Bool)
def runTally (x : List Ev) : AllowedLeakage.Tab := x.foldl (lowerEv onA) { d := dc }
/-- newest first -/
def dAll : List Ev → Bool | [] => true | e :: l => dE g op (runTally dc l.reverse) (CoreLeakView.run g l.reverse) e && dAll l
/-- Honest moves only, fresh tapes and seeds, solo plans; tally and design accept every plan and join, and agree on every proof, lift, merge, cut, read and block (dE);
    the recursive design's verdicts are those of its ledger; shown forms have the index of their anchor. -/
def declO (x : List Ev) : Bool := dAll g dc op x.reverse && CoreLeakView.agrees g x && ((runTally dc x).out.map du).all fun u => !pubE u || ok0 (fun a => g.x (CoreLeakView.ht (CoreLeakView.run g x) a)) u
def decl := declO g dc false
variable {g dc op}
theorem inv0 : InvRun { d := dc } {} := by
  refine ⟨ok_start, ⟨rfl, fun _ m => absurd m List.not_mem_nil, fun k => ?_⟩, ⟨rfl, rfl, fun k => ?_⟩, ⟨rfl, by simp, Nat.zero_lt_one, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Tab.plan, List.getElem?_nil, Option.getD_none]
    exact ⟨rfl, rfl, rfl, rfl, ⟨fun h => absurd h (Nat.lt_irrefl 0), .rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun h => absurd h Nat.one_ne_zero⟩
  · simp only [Tab.pack, List.getElem?_nil, Option.getD_none, List.getD_nil]
    exact ⟨.rfl, rfl, rfl, fun h => absurd h Nat.one_ne_zero⟩
def RunDial (g : CoreLeakView.Dial) (dc : Decl) (op : Bool) (x : List Ev) : Prop := InvRun (runTally dc x) (CoreLeakView.run g x) ∧ (runTally dc x).out.length = x.length ∧ (∀ e ∈ x, DeliverySim.PostAnswers.hbit e = none) ∧
  All2 (fun u z => u.2.2 = rlOf u.1 z.1 ∧ Rl (CoreLeakView.run g x) g op u.1 u.2.1 z.1 z.2) (uBase0 g dc x x) (zs (CoreLeakView.run g x))
theorem run2L (mx : g.MAX < 2 ^ 64) (ow : g.own = false) (l : List Ev) (d : dAll g dc op l = true) : RunDial g dc op l.reverse := by
  induction l with
  | nil => exact ⟨inv0, rfl, fun _ m => absurd m List.not_mem_nil, .nil⟩
  | cons e l ih =>
    simp only [dAll, Bool.and_eq_true] at d
    obtain ⟨h, n, hb, a⟩ := ih d.2
    obtain ⟨k, le⟩ := PassiveNames.step_ok mx h.ok (evk h d.1)
    obtain ⟨u, z, x, m, o, o', ex, nd, p, q, r, b, rl⟩ := nx_all h ow d.1 le
    have e1 : runTally dc (e :: l).reverse = lowerEv onA (runTally dc l.reverse) e := by simp [runTally]
    have e2 : CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e := by simp [CoreLeakView.run]
    have n' := run_len g l
    have hb0 : DeliverySim.PostAnswers.hbit e = none := by have := d.1; unfold DeliverySim.PostAnswers.hbit; split; simp [dE] at this; rfl
    refine ⟨by rw [e1, e2]; exact ⟨k, p, q, r, b⟩, by rw [e1, o]; simp [n], by rw [List.reverse_cons]; exact List.forall_mem_append.2 ⟨hb, List.forall_mem_singleton.2 hb0⟩, ?_⟩
    · unfold uBase0 zs at a ⊢; rw [show List.foldl _ _ (e :: l).reverse = _ from e1, e2, o, o', ex, List.reverse_cons, List.reverse_cons, List.reverse_cons,
        List.zip_append (by simp [n]), List.zip_append (by simp [n, n']), List.map_append, List.zip_cons_cons (a := z), List.reverse_cons]
      exact MoveVerdicts.app (MoveVerdicts.imp a fun _ _ _ _ y => ⟨y.1, y.2.mono le nd⟩) (.cons ⟨rfl, rl.mono le nd⟩ .nil)
theorem namB {s F} (k : SOk s) (h : ∀ f ∈ F, Fo0 s f) : NamB F := by
  have q : ∀ f ∈ F, ∃ r, (s.t.plan r).no = 0 ∧ f.skip = [] ∧ Full f.p ∧ f.p = qK s r ∧ f.chg = CoreLeakView.chgAt (qK s r) f.fee ∧ f.fee ≤ (qK s r).cap := fun f m => by
    obtain ⟨r, c, e, b⟩ := h f m; have p : f.p = qK s r := congrArg Form.p e
    have o := (k.plan r c.1).ord; rw [c.2, if_pos rfl] at o
    exact ⟨r, c.1, congrArg Form.skip e, p ▸ fun _ i l => o.mem_iff.2 (List.mem_range.2 l), p, congrArg Form.chg e, b⟩
  intro f m; obtain ⟨r, n, a, b, p, c, l⟩ := q f m
  refine ⟨a, b, fun f' m' => ?_⟩; obtain ⟨r', n', _, _, p', c', l'⟩ := q f' m'
  have P := k.plan r n; have P' := k.plan r' n'; obtain ⟨_, _, e⟩ := P.chg; obtain ⟨_, _, e'⟩ := P'.chg
  refine ⟨⟨fun i => ?_, fun ⟨i, j⟩ => ?_⟩, fun x u i => ?_⟩
  · rw [c, c', CoreLeakView.chgAt, CoreLeakView.chgAt, atFee, atFee, e, e'] at i; simp only [mkNote] at i
    have i := cp_inj (Nat.eq_of_mul_eq_mul_left (by decide) i); have j := (cp_inj i.1).1; have := (cp_inj i.2).1
    obtain rfl : r = r' := by omega
    exact ⟨by rw [p, p'], by omega⟩
  · rw [p, p', P.f.1, P'.f.1] at i; obtain rfl : r = r' := by omega
    rw [c, c', j]
  · obtain ⟨j, u⟩ := List.getElem?_of_mem (p' ▸ u); obtain ⟨_, _, sp, _, o⟩ := P'.act j x u
    unfold n0 at i; split at i
    · cases i
    · obtain ⟨_, _, _, _, _, o, _⟩ := o (by simpa [sp] using ‹¬x.spend = true›)
      rw [c, CoreLeakView.chgAt, atFee, e, o] at i; simp only [mkNote, AllowedLeakage.Nm.cm.injEq] at i
      have := (cp_inj (cp_inj (Nat.eq_of_mul_eq_mul_left (by decide) i)).1).1; omega
theorem MoveVerdicts.zip {S : α → β → Prop} {l m} (h : All2 S l m) : ∀ y ∈ List.zip l m, S y.1 y.2 := by
  induction h with | nil => nofun | cons p _ ih => exact List.forall_mem_cons.2 ⟨p, ih⟩
theorem rn_id : ∀ x, rn id x = x := by
  have a : rnA id = id := rfl
  have p : rnP id = id := funext fun p => by simp [rnP, a]
  have f : rnF id = id := funext fun f => by simp [rnF, p]
  have s : rnS id = id := funext fun s => by simp [rnS, f]
  have q : rnQ id = id := funext fun ⟨_, q⟩ => by cases q <;> rfl
  intro x; induction x <;> simp [rn, *]
theorem cor_of_declO (mx : g.MAX < 2 ^ 64) (ow : g.own = false) {x} (d : declO g dc op x = true) : corI g dc id x = true ∧ (op = false → corBase g dc x = true) := by
  simp only [declO, Bool.and_eq_true, List.all_eq_true] at d; obtain ⟨⟨d, ag⟩, ok⟩ := d
  have R := run2L mx ow _ d; rw [List.reverse_reverse] at R; obtain ⟨h, n, hb, a⟩ := R; have n' := run_len g x.reverse; have ex := (run_h g x.reverse).2.1
  simp only [List.reverse_reverse, List.length_reverse, List.mem_reverse] at n' ex
  have T : (uBase0 g dc x x).map (·.1) = ((runTally dc x).out.map du).reverse := by
    unfold uBase0; rw [List.map_map, ← List.map_reverse]; show List.map (du ∘ Prod.fst ∘ Prod.fst) _ = _
    rw [← List.map_map, ← List.map_map, List.map_fst_zip (by simp [n']; omega), List.map_fst_zip (by simp [← n, runTally])]; rfl
  have o : ∀ u ∈ uBase0 g dc x x, pubE u.1 = false ∨ ok0 (fun a => g.x (CoreLeakView.ht (CoreLeakView.run g x) a)) u.1 = true := fun u m => by
    simpa using ok u.1 (List.mem_reverse.1 (T ▸ List.mem_map_of_mem m))
  have b := MoveVerdicts.imp a fun u m z _ y => (show eqB z.1 (cv g (CoreLeakView.cls (CoreLeakView.run g x)) u.2.2 u.1) = true from y.1 ▸ y.2.1 _ fun _ _ => rfl)
  have nu : nu0 g dc x x = id := by
    have e : ((CoreLeakView.run g x).t.out.reverse.flatMap flat).flatMap notesOf = nU (uBase0 g dc x x) := by
      rw [← show (zs (CoreLeakView.run g x)).map (·.1) = (CoreLeakView.run g x).t.out.reverse by rw [zs, List.map_reverse, List.map_fst_zip (by rw [ex]; exact Nat.le_refl _)]]
      have c := MoveVerdicts.imp b fun u m z _ y => (eqv_of (C := []) y fun v => ok_noOr ((o u m).resolve_left (by simp [seen_pub (seen_cv _ ▸ v)]))).2.1
      have nc : ∀ cl rl x, notesOf (cv g cl rl x) = notesOf x := fun _ _ x => by
        cases x <;> simp [cv, cvS, notesOf, forms, plans, List.flatMap_map, List.map_flatMap, List.flatMap_assoc, Function.comp_def, cvF, cvG, Plan.notes]
      unfold nU tTally; generalize uBase0 g dc x x = U at c; generalize zs _ = Z at c
      induction c with
      | nil => rfl
      | cons p _ ih => simp only [List.map_cons, List.flatMap_cons, List.flatMap_append, ih, p, flat_cv]; simp [List.flatMap_map, nc, flat, show ∀ k, notesOf (.own k) = [] from fun _ => rfl]
    unfold nu0; rw [e, List.filter_eq_nil_iff.2 fun y m => by
      have : ∀ l : List Nt, ∀ y ∈ l.zip l, y.1 = y.2 := fun l => by induction l with | nil => nofun | cons a l ih => exact List.forall_mem_cons.2 ⟨rfl, ih⟩
      simp [this _ y m]]; rfl
  have U : uBase g dc x x = uBase0 g dc x x := by unfold uBase; rw [nu]; simp [rU, rn_id]
  have Z : zTally g dc x x = [] := List.flatMap_eq_nil_iff.2 fun u m => List.filterMap_eq_nil_iff.2 fun y f => by
    obtain ⟨_, _, q⟩ := MoveVerdicts.mem a u m; split; exact absurd f (q.2.2.2.2 _); rfl
  have cs : ∀ (T : List LEv) (H : List (Option (Nat × Bool))) l, T.length ≤ H.length → (∀ y ∈ H, y = none) → (H.zip T).foldl cstep2 l = T.foldl cstep l := fun T => by
    induction T with
    | nil => simp
    | cons z T ih => intro H l n e; cases H; cases n; cases e _ (.head _); exact ih _ _ (by simpa using n) fun y m => e y (.tail _ m)
  simp only [corBase, corS, corI, corL, List.take, id, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', nu, U, Z, T, h.b.2.2.2.2]
  refine (fun k => ⟨k, fun e => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, fun y m => ?_, trivial⟩⟩) (?_ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ True)
  rotate_left
  · have := (MoveVerdicts.zip a y m).2.2.1 e; cases p : pubE y.1.1; exact .inl rfl; exact .inr (this p)
  refine ⟨⟨by simp [RenOK], by simp⟩, ⟨ag, trivial⟩, ⟨?_, namB h.ok fun f m => ?_⟩, ⟨MoveVerdicts.len a, MoveVerdicts.zip b⟩, fun y m => o _ (List.of_mem_zip m).1, trivial⟩
  · rw [cs _ _ _ (by simp [n]) (by simpa using hb), ← List.map_reverse, List.foldl_map,
      show (fun l z => cstep l (du z)) = cstep by funext l z; unfold cstep bss; rw [(du_inv (on := onA) (C := []) z).2.2.1], ← h.n.2.2.2, List.map_map]; rfl
  · rw [← T] at m; obtain ⟨_, w, m⟩ := List.mem_flatMap.1 m; obtain ⟨u, v, rfl⟩ := List.mem_map.1 w
    obtain ⟨_, _, q⟩ := MoveVerdicts.mem a u v; exact q.2.2.2.1 f (by simpa [bF] using m)
theorem cor_of_decl (mx : g.MAX < 2 ^ 64) (ow : g.own = false) {x} (d : decl g dc x = true) : corBase g dc x = true := (cor_of_declO mx ow d).2 rfl
#print axioms cor_of_declO
#print axioms cor_of_decl
end LedgerRules.Priv.TallyMatch
