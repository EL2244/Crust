import Ml87.Glaze.Groups.Proof.Argument.Lab
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Mirrors` for keys on small groups.
/-! # The game over single draws has the events of world two -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
open Glaze.Game.Argument (each_draws each_unif each_same)
open Glaze.Game.Argument.Mirror (Akin lazy_ro)
variable {Γ : Setting} {α β : Type} {κ : Kind}

/-- The tables of a state. -/
def Lab.tables (s : Lab Γ) : Table₃ Γ × Table₃ Γ := (s.table, s.chal)
namespace Mirror
/-- Answers the seven kinds of calls on the table, and passes reads of challenges on. -/
def plain : (x : Low Γ) → Table₃ Γ → Code₃ Γ (x.Ans × Table₃ Γ)
  | .read z, k => book (reading (ahead z)) k
  | .write z v, k => pure ((), update k z (some v))
  | .fresh, k => (·, k) <$> sample (Common.unif Seed)
  | .top y, k => (fun x => (x, update k y.point (some (y.value x)))) <$> sample (Common.unif Seed)
  | .mark _, k => pure ((), k)
  | .look id l K x, k => (·, k) <$> k.extract id l K x
  | .toil _ t γ, k => (·, k) <$> labour t γ

theorem prim_tables (z : Ora₃ Γ) (s : Lab Γ) : (prim z s).map (fun r => (r.1, r.2.tables)) = pen Γ (.inl z) s.tables := by
  by_cases c : IsChallenge z
  · rw [Lab.tables, pen_challenge c, prim, Lab.full, if_pos c]
    rcases e : s.chal z with _ | v
    · rw [oracle, ro_none _ e]; simp only [Option.elim_none, PMF.map_comp, comp_def, Lab.put, if_pos c, Lab.tables]
    · rw [oracle, ro_some _ e]; simp only [Option.elim_some, PMF.pure_map, Lab.tables]
  · rw [Lab.tables, pen_digest c, prim, Lab.full, if_neg c]
    rcases e : s.table z with _ | v
    · rw [oracle, ro_none _ e]
      by_cases d : IsDigest z <;> simp only [Option.elim_none, PMF.map_comp, comp_def, Lab.put, if_neg c, d, if_true, if_false, Lab.tables]
    · rw [oracle, ro_some _ e]; simp only [Option.elim_some, PMF.pure_map, Lab.tables]
theorem lab_tables (x : Low Γ) (s : Lab Γ) : (lab x s).map (fun r => (r.1, r.2.tables)) = under (oracle Γ) plain x s.tables := by
  cases x with
  | read z =>
    rw [lab, lawWith_abs Lab.tables prim_tables, under, plain, lawWith_book, lawWith_reading, PMF.map_comp]
    exact (PMF.map_id _).symm
  | write | mark => simp only [lab, under, plain, lawWith_pure, PMF.pure_map, Lab.tables]
  | _ => simp only [lab, under, plain, lawWith_map, lawWith_sample, PMF.map_comp, comp_def, Lab.tables]

/-! ## Programs over the table -/
theorem book_skip {z : Ora₃ Γ} (c : IsChallenge z) (p : Code₃ Γ α) (k : Table₃ Γ) : Akin Ora₃.law (book (reading (ora₃ z >>= fun _ => p)) k) (book (reading p) k) := by
  rw [reading_seq, book_bind, book_challenge c, bind_map_left]; exact Akin.drop z (book (reading p) k)
theorem book_ahead (z : Ora₃ Γ) (k : Table₃ Γ) : Akin Ora₃.law (book (reading (ahead z)) k) (book (reading (ora₃ z)) k) := by
  cases z with
  | digest κ b root t => exact book_skip (z := .degree κ b root) trivial _ k
  | matrix t => exact book_skip (z := tested t) trivial _ k
  | mix κ t => exact book_skip (z := tested t) trivial _ k
  | points κ t q n => exact (book_skip (z := tested t) trivial _ k).trans (book_skip (z := .mix κ t) trivial _ k)
  | finish κ t q n v n' =>
    exact (book_skip (z := tested t) trivial _ k).trans ((book_skip (z := .mix κ t) trivial _ k).trans (book_skip (z := .points κ t q n) trivial _ k))
  | _ => exact Akin.refl _
/-- The program reads challenges alone. -/
def Outer (p : Code₃ Γ α) : Prop := ∀ k, book (reading p) k = (·, k) <$> p
theorem Outer.bind {p : Code₃ Γ α} {f : α → Code₃ Γ β} (e : Outer p) (e' : ∀ a, Outer (f a)) : Outer (p >>= f) := fun k => by
  rw [reading_seq, book_bind, e, bind_map_left, map_bind]; exact congrArg _ (funext fun a => e' a k)
theorem Outer.sample (l : PMF α) : Outer (Γ := Γ) (sample l) := fun _ => rfl
theorem outer_grind {W : ℕ} {ask : ℕ → Code₃ Γ (Fin (W + 1) × β)} (h : ∀ n, Outer (ask n)) (tries n) : Outer (grind ask tries n) := by
  induction tries generalizing n with
  | zero => exact (h n).bind fun _ _ => rfl
  | succ tries ih =>
    refine Outer.bind (h n) fun w => ?_
    split_ifs
    exacts [fun _ => rfl, ih _]
theorem outer_labour (t : Start Γ κ) (γ) : Outer (labour t γ) := by
  unfold labour
  generalize 2 ^ 24 = tries
  exact (Outer.sample _).bind fun _ => (outer_grind (fun _ => book_challenge (z := .points ..) trivial) _ _).bind fun _ => (Outer.sample _).bind fun _ =>
    (outer_grind (fun _ => book_challenge (z := .finish ..) trivial) _ _).bind fun _ _ => rfl

/-- The program over single draws acts as the program over the table. -/
def Acts (p : Work Γ α) (p' : Pen Γ α) : Prop := ∀ k, Akin Ora₃.law (p.serve plain k) (book p' k)
namespace Acts
theorem pure (a : α) : Acts (Γ := Γ) (pure a) (pure a) := fun _ => Akin.refl _
theorem bind {p : Work Γ α} {p' : Pen Γ α} {f : α → Work Γ β} {f' : α → Pen Γ β} (e : Acts p p') (e' : ∀ a, Acts (f a) (f' a)) : Acts (p >>= f) (p' >>= f') := fun k => by
  rw [serve_seq, book_bind]; exact (e k).bind fun r => e' r.1 r.2
theorem map {p : Work Γ α} {p' : Pen Γ α} (e : Acts p p') (f : α → β) : Acts (f <$> p) (f <$> p') := bind e fun _ => pure _
theorem same {p : Work Γ α} {p' p'' : Pen Γ α} (e : Acts p p') (e' : p'.Same p'') : Acts p p'' := fun k => (e k).trans (.of_same (e'.serve booking k))
theorem sample (l : PMF α) : Acts (Γ := Γ) (sample l) (sample l) := fun _ => Akin.refl _
theorem each {n : ℕ} {f : Fin n → Work Γ α} {f' : Fin n → Pen Γ α} (e : ∀ j, Acts (f j) (f' j)) : Acts (each n f) (each n f') := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact bind (e 0) fun _ => bind (ih fun j => e j.succ) fun _ => pure _
theorem read (z : Ora₃ Γ) : Acts (low (.read z)) (reading (ora₃ z)) := fun k => by
  rw [low, serve_call]; exact book_ahead z k
theorem reads (p : Code₃ Γ α) : Acts (reads p) (reading p) := by
  induction p using Prog.induction_do with
  | hp a => exact pure a
  | hs β l f ih => exact bind (sample l) ih
  | hc z f ih => rw [reading_seq]; exact bind (read z) ih
theorem write (z : Ora₃ Γ) (v : z.Ans) : Acts (low (.write z v)) (writing z v) := fun _ => Akin.refl _
theorem fresh (n : ℕ) : Acts (Γ := Γ) (Common.each n fun _ => low .fresh) (Common.sample (Common.unif (Fin n → Seed))) := by
  refine same (each (f' := fun _ => Common.sample (Common.unif Seed) >>= Pure.pure) fun _ _ => Akin.refl _) ?_
  refine (each_draws _ fun _ => Pure.pure).trans (.of_eq ?_)
  simp only [each_pure, each_unif, bind_pure]
theorem top (y : Roof Γ) : Acts (low (.top y)) (Common.sample (Common.unif Seed) >>= fun x => (fun _ => x) <$> writing y.point (y.value x)) := fun _ => Akin.refl _
theorem toil (t : Start Γ κ) (γ) : Acts (low (.toil κ t γ)) (reading (labour t γ)) := fun k => by
  rw [low, serve_call, plain, outer_labour]; exact Akin.refl _
end Acts

/-! ## The programs -/
attribute [local irreducible] front growing grind each leafValues solved HashTree.path
theorem acts_blank (b : Name Γ) : Acts (lowBlank κ b) (blank κ b) := (Acts.fresh _).bind fun _ => (Acts.sample _).bind fun _ => (Acts.reads _).map _
/-- One block below the node `u`. -/
def page (b : Name Γ) (K : ℕ) (u : Seed) : Pen Γ Sheaf := do
  let y ← blank .block b; let d ← reading (ora₃ (.digest .block b y.front.tree.top y.front.test))
  let leaves ← sample (Common.unif (Fin K → Seed)); let tree ← reading (growing b K leaves)
  writing (.node b d tree.top) u; pure (y, padWith 0 leaves, tree)
theorem acts_page (b : Name Γ) (K : ℕ) : Acts (lowPage b K) (sample (Common.unif Seed) >>= fun u => (·, u) <$> page b K u) := by
  simp only [lowPage, page, map_bind, map_pure]
  refine Acts.same ?_ (Prog.Same.sample_comm _ _ _).symm
  refine Acts.bind (acts_blank b) fun y => Acts.same ?_ (Prog.Same.sample_comm _ _ _).symm
  refine Acts.bind (Acts.read _) fun d => Acts.same ?_ (Prog.Same.sample_comm _ _ _).symm
  refine Acts.bind (Acts.fresh _) fun leaves => Acts.same ?_ (Prog.Same.sample_comm _ _ _).symm
  exact Acts.bind (Acts.reads _) fun tree k => Akin.refl _
theorem each_pair {Q : Type} {R : Q → Type} {n : ℕ} (f : Fin n → Prog Q R α) (v : Fin n → β) : (each n fun j => (·, v j) <$> f j) = (fun a j => (a j, v j)) <$> each n f := by
  induction n with
  | zero => simp only [each_zero, map_pure]; exact congrArg _ (Subsingleton.elim ..)
  | succ n ih =>
    simp only [each_succ, ih (fun j => f j.succ) fun j => v j.succ, bind_map_left, map_bind, map_pure]
    refine congrArg _ (funext fun a => congrArg _ (funext fun w => congrArg _ (funext fun j => ?_)))
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
theorem pool_ofFn (id : Sid) (i : Party Γ.ρ) (K : ℕ) {B : ℕ} (a : Fin B → Seed) (u : Seed) : fakePool id i K (List.ofFn a, u) = (do
    let pages ← each B fun b => page (id, i, b) K (a b)
    let y ← blank .key (id, i, 0); writing (.digest .key (id, i, 0) y.front.tree.top y.front.test) u
    pure ⟨K, (List.ofFn a, u), padWith none fun b => some (pages b), y⟩) := by
  generalize hl : List.ofFn a = l
  obtain rfl : B = l.length := by rw [← hl, List.length_ofFn]
  obtain rfl : a = fun b => l[b] := funext fun b => by
    have := congrArg (·[b.val]?) hl
    simpa [List.getElem?_ofFn, b.2] using this
  rfl
theorem sample_both {Q γ : Type} {R : Q → Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → Prog Q R γ) :
    (sample (Common.unif (α × β)) >>= f).Same (sample (Common.unif α) >>= fun a => sample (Common.unif β) >>= fun b => f (a, b)) := fun σ h s => by
  simp only [lawWith_sample_seq]
  rw [unif_prod, PMF.bind_bind]; simp only [PMF.bind_map, comp_def]
/-- The strings of an honest pool may be drawn first. -/
theorem acts_pool (id : Sid) (i : Party Γ.ρ) (K B : ℕ) :
    Acts (lowPool id i K B) (sample (Common.unif ((Fin B → Seed) × Seed)) >>= fun x => fakePool id i K (List.ofFn x.1, x.2)) := by
  refine Acts.same (Acts.bind (Acts.each fun b => acts_page (id, i, b) K) fun pages => Acts.bind (acts_blank _) fun y => Acts.bind (Acts.top _) fun _ => Acts.pure _) ?_
  refine (Prog.Same.left (each_draws _ _) _).trans ?_
  simp only [each_unif, each_pair, bind_assoc, bind_map_left, pool_ofFn]
  refine .trans ?_ (sample_both _).symm
  exact .right _ fun a => .trans (.right _ fun pages => (Prog.Same.sample_comm _ _ _).symm) (Prog.Same.sample_comm _ _ _).symm
theorem prove_eq (y : Blank κ) (b : Name Γ) (s) : y.prove b s = (do
    let t : Start Γ κ := ⟨b, y.front.tree.top, y.front.test, s⟩
    let γ ← reading (ora₃ (.mix κ t)); let w ← reading (labour t γ); let γ' ← reading (ora₃ (.degree κ b t.root))
    let shown ← each 16384 fun p => if p ∈ w.2.2.2.2 then do
        let top ← sample (Common.unif (Fin κ.layers → Fin 17 → Score))
        writing (.leaf κ b p (leafValues γ' t.test w.2.1.2 w.2.2.1 p top)) (y.leaves p); pure (some (top, y.front.tree.path 14 p))
      else pure none
    pure ⟨t.root, t.test, w.1, w.2.1.1, w.2.2.1, w.2.2.2.1, shown⟩) := by
  unfold Blank.prove labour
  generalize 2 ^ 24 = tries
  simp only [reading, via_bind, via_sample, via_map, bind_assoc, bind_map_left]
theorem acts_proof (y : Blank κ) (b : Name Γ) (s) : Acts (lowProof y b s) (y.prove b s) := by
  rw [prove_eq, lowProof]
  refine (Acts.read _).bind fun γ => (Acts.toil _ γ).bind fun w => (Acts.read _).bind fun γ' => (Acts.each fun p => ?_).bind fun _ => Acts.pure _
  split_ifs
  · exact (Acts.sample _).bind fun top => (Acts.write _ _).bind fun _ => Acts.pure _
  · exact Acts.pure _
theorem acts_prove (m : Faked) (id : Sid) (i : Party Γ.ρ) (s τ) : Acts (lowProve m id i s τ) (m.prove id i s τ) := by
  unfold lowProve Faked.prove
  dsimp only
  rcases m.page (s.n / m.K) with _ | ⟨y, leaves, tree⟩
  · exact Acts.pure _
  exact (Acts.sample _).bind fun ⟨salt, x⟩ => (Acts.write _ _).bind fun _ => (Acts.sample _).bind fun d => (Acts.write _ _).bind fun _ =>
    (Acts.sample _).bind fun ⟨later, bits⟩ => (acts_proof _ _ _).bind fun _ => Acts.pure _
theorem marks {n : ℕ} (u : Fin n → Seed) (k : Table₃ Γ) : (each n fun b => low (.mark (u b))).serve plain k = pure (fun _ => (), k) := by
  induction n with
  | zero => rw [each_zero]; exact congrArg (fun x => (pure (x, k) : Code₃ Γ _)) (Subsingleton.elim ..)
  | succ n ih => rw [each_succ, serve_seq, low, serve_call, plain, pure_bind, serve_seq, ih, pure_bind]; rfl

/-! ## The uses -/
variable (C : Finset (Party Γ.ρ))
theorem board_accept (id l x) (y : Pulled) (z : Board Γ) : ((board realTest (· ∈ C) none (.bind id l x y.1 y.2) z).bind fun r => board realTest (· ∈ C) none (.accept id l x) r.2) =
    .pure ((), binds z id l x y) := by
  simp only [board, if_true, pure, PMF.pure_bind, binds, update_self, update_idem, Option.or_assoc]
  congr 3
  · funext r
    split_ifs
    · rw [Option.or_assoc]; cases y.1 r.2.2.1 <;> rfl
    · rfl
  · cases y.2 <;> rfl
theorem board_prove (r s radius) (z : Board Γ) : ∃ t, board realTest (· ∈ C) none (.prove r s radius none) z = .pure (t, notes C z r s radius) := by
  simp only [board, Option.mem_def, reduceCtorEq, false_and, exists_false, if_false, true_and]
  by_cases h : ∃ x y, z.bound r = some (some (none, y)) ∧ y.Proves x s radius
  · rw [dif_pos h, notes, if_pos (show Takes C z r s radius from .inl h)]; exact ⟨some 0, PMF.pure_map ..⟩
  · rw [dif_neg h]
    by_cases h' : r.2.1 ∉ C ∧ ∀ i y, z.bound r ≠ some (some (some i, y))
    · rw [if_pos h', notes, if_pos (show Takes C z r s radius from .inr h')]; exact ⟨some 0, rfl⟩
    · rw [if_neg h', notes, if_neg (show ¬ Takes C z r s radius from fun c => c.elim h h')]; exact ⟨none, rfl⟩
theorem board_key (c r s) (z : Board Γ) : board realTest (· ∈ C) c (.proveKey r s) z = .pure (decide (TakesKey C z c r s), ties C z c r s) := by
  rw [board, ties]
  by_cases h : TakesKey C z c r s
  · simp only [if_pos h]; exact congrArg (fun b => PMF.pure (b, _)) (decide_eq_decide.2 Iff.rfl)
  · simp only [if_neg h]; exact congrArg (fun b => PMF.pure (b, _)) (decide_eq_decide.2 Iff.rfl)
theorem akin_use (n : Noted Γ) (x : Use Γ) (g : Ghost Γ) (k : Table₃ Γ) :
    Akin Ora₃.law ((fun r => (r.1.1, r.2, r.1.2)) <$> (runLow C n x g).serve Mirror.plain k) (runTwo C n x (k, g)) := by
  cases x with
  | commit id i K B κ e =>
    have := (acts_pool id i K B k).map fun r => (r.1.listed, r.2, { g with
      faked := update g.faked (id, i) (some (r.1, κ, sheetOf κ e)), board := commits g.board id i r.1.listed κ (sheetOf κ e) })
    refine (Akin.of_eq ?_).trans (this.trans ((Akin.of_eq ?_).trans (.of_same (Prog.Same.sample_map _ _ _).symm)))
    · simp only [runLow, serve_map, Functor.map_map]
    · rw [book_bind, map_bind]
      refine congrArg (Prog.draw _) (funext fun x => ?_)
      show _ <$> book _ k = book _ k >>= _
      simp only [pool_ofFn, book_bind, map_bind, bind_assoc]; rfl
  | accept id l K x =>
    simp only [runLow, runTwo, lowLook, serve_map, serve_seq, marks, pure_bind]
    simp only [low, serve_call, plain, Functor.map_map, pure_bind]
    refine (Akin.refl _).bind fun y => .of_same fun σ h s => ?_
    have := congrArg (PMF.map fun r => (((), k, ({ g with found := finds g.found id l x y.1, board := r.2 } : Ghost Γ)), s)) (board_accept C id l x y g.board)
    simp only [PMF.pure_map, PMF.map_bind] at this
    simp only [comp_def, lawWith_sample_seq, lawWith_pure]
    exact this.symm
  | prove id i c r =>
    rcases e : g.faked (id, i) with _ | ⟨m, κ, y⟩
    · simp only [runLow, runTwo, e, Option.elim_none]; exact .refl _
    simp only [runLow, runTwo, e, Option.elim_some]
    rcases able m y c r with _ | ⟨x, w⟩
    · exact .refl _
    simp only [Option.elim_some, serve_seq, serve_sample, bind_map_left, map_bind]
    refine (Akin.refl _).bind fun τ => ?_
    rcases τ with _ | τ
    · exact .refl _
    · simp only [Option.elim_some, serve_map, Functor.map_map]; exact (acts_prove m id i c.shown τ k).map _
  | verify r c o =>
    simp only [runLow, runTwo, serve_map, Functor.map_map]
    refine (Acts.reads _ k).bind fun y => ?_
    by_cases h : y.1
    · obtain ⟨t, e⟩ := board_prove C r c (radiusFor (g.found r).join c) g.board
      simp only [comp_def, if_pos h, e]
      refine Akin.trans (.of_eq ?_) (.of_same ((Prog.Same.sample_pure _ _).trans (Prog.Same.sample_pure _ _)).symm)
      simp only [decide_eq_true_eq, ne_eq, not_not]
      rfl
    · simp only [comp_def, if_neg h]; exact .refl _
  | proveKey id i c =>
    rcases e : g.faked (id, i) with _ | ⟨m, κ, y⟩
    · simp only [runLow, runTwo, e, Option.elim_none]; exact .refl _
    simp only [runLow, runTwo, e, Option.elim_some, board_key, serve_map, Functor.map_map]
    refine Akin.trans ?_ (.of_same (Prog.Same.sample_pure _ _).symm)
    simp only [decide_eq_true_eq]
    split_ifs
    · exact (((acts_proof m.key (id, i, 0) c).map some) k).map _
    · exact .refl _
  | verifyKey r c π =>
    simp only [runLow, runTwo, board_key, serve_map, Functor.map_map]
    refine (Acts.reads _ k).bind fun y => ?_
    by_cases h : y.1
    · simp only [comp_def, if_pos h]
      refine Akin.trans (.of_eq ?_) (.of_same ((Prog.Same.sample_pure _ _).trans (Prog.Same.sample_pure _ _)).symm)
      simp only [decide_eq_true_eq]
      rfl
    · simp only [comp_def, if_neg h]; exact .refl _
theorem akin_serving (cap : ℕ) (x : Ora₃ Γ ⊕ Use Γ) (s : Noted Γ × Ghost Γ) (k : Table₃ Γ) :
    Akin Ora₃.law ((fun r => (r.1.1, r.1.2.1, r.2, r.1.2.2)) <$> (serving C cap readLow (runLow C) x s).serve Mirror.plain k)
      (serving C cap readTwo (runTwo C) x (s.1, k, s.2)) := by
  rcases x with z | x
  · simp only [serving, readLow, readTwo, serve_map, Functor.map_map]
    exact (Acts.read z k).map _
  · simp only [serving]
    split_ifs
    · refine (Akin.of_eq ?_).trans ((akin_use C s.1 x s.2 k).map _)
      simp only [serve_map, Functor.map_map]
    · exact .refl _
end Mirror
open Mirror

theorem mirrors : Mirrors := fun Γ C cap D => by
  rw [two, chance, ← (Akin.layers (fun s k => (s.1, k, s.2)) (akin_serving C cap) D ({}, {}) fun _ => none).pr, Functor.map_map,
    Env.Pr, Env.law_random, lazy_ro, ← mean_ind_true, mean_map, mean_lawWith_map, mean_lawWith_serve]
  have := lawWith_abs Lab.tables lab_tables (played C cap D) {}
  rw [played, Lab.tables] at this
  rw [← this, mean_map]; rfl

end Glaze.Game.Joined.Argument
