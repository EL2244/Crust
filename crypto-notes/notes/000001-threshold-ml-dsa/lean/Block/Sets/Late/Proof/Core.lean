import Block.Sets.Late.Proof.Books
/-! # The core shows no more than the ideal booked, with releases counted late -/
noncomputable section
namespace Block.Sets.Late
open Common Moulin Classical Function Core
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open Block.Late (Book releases)
open Block.Core (Secrets Public Call wins budget Fair Table Agree unit fix_pure fix_map fix_sample fix_call fix_bind fix_leaves mean_noise_cons Rest noise noise_redraw budget_ne_top budget_init)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
open scoped ENNReal
variable (O : Table) (Q : Caps)

def bothL (x : Call) (z : Joint × BlockSigner.Book) : PMF (x.Reply × Joint × BlockSigner.Book) :=
  (fixed O ((simulate Q x (z.1.p, z.1.n)).serve (booked Q z.1.s) (z.1.box, z.2))).map fun r =>
    (r.1.1, ⟨r.1.2.1, r.1.2.2, z.1.s, r.2.1⟩, r.2.2)
theorem bothL_drop (x : Call) (z) : (bothL O Q x z).map (fun r => (r.1, r.2.1)) = both O Q x z.1 := by
  have := serve_abs (h := booked Q z.1.s) (h' := BlockSigner.answer U.D U.R (Sets.signer Q) z.1.s) Prod.fst
    (fun x s => by rw [booked, Functor.map_map]; exact id_map _) (simulate Q x (z.1.p, z.1.n)) (z.1.box, z.2)
  rw [both, ← this, fix_map, bothL, PMF.map_comp, PMF.map_comp]; rfl
theorem mem_both {x : Call} {z r} (h : r ∈ (bothL O Q x z).support) : (r.1, r.2.1) ∈ (both O Q x z.1).support :=
  bothL_drop O Q x z ▸ (PMF.mem_support_map_iff ..).2 ⟨r, h, rfl⟩
def realL (k : Rest) (σ : (Public × Secrets) × Book) : ℝ≥0∞ := Hop.val (fun x σ => fixed O (answer Q x σ))
  (fun a σ => fixed O (wins a { σ.1.1 with signed := σ.2.answered }) true) k σ
def idealL (k : Rest) (z : Joint × BlockSigner.Book) : ℝ≥0∞ := Hop.val (bothL O Q) (fun a z => fixed O
  (BlockSigner.wins (call <| Oracle.hash ·) .message ⟨some a, z.1.n.guesses⟩ { z.1.box with log := z.2.released }) true) k z
theorem realL_le (k : Rest) (σ) : realL O Q k σ ≤ 1 := mean_le_one _ fun _ => PMF.coe_le_one _ _
theorem realL_ask (x : Call) (k : x.Reply → Rest) (σ K) :
    realL O Q (.ask x k) (σ, K) = mean (real O Q x σ) fun r => realL O Q (k r.1) (r.2, K.note x r.1) := by
  refine (Hop.val_ask ..).trans ?_
  rw [answer, fix_map]; exact mean_map ..
theorem realL_draw {β : Type} (d : PMF β) (k : β → Rest) (σ) :
    realL O Q (.draw d k) σ = mean d fun b => realL O Q (k b) σ := Hop.val_draw ..
theorem idealL_ask (x : Call) (k : x.Reply → Rest) (z) :
    idealL O Q (.ask x k) z = mean (bothL O Q x z) fun r => idealL O Q (k r.1) r.2 := Hop.val_ask ..
theorem idealL_draw {β : Type} (d : PMF β) (k : β → Rest) (z) :
    idealL O Q (.draw d k) z = mean d fun b => idealL O Q (k b) z := Hop.val_draw ..
variable {O Q}
theorem realL_agree (k : Rest) : ∀ K p u u', Agree p u u' → realL O Q k ((p, u), K) = realL O Q k ((p, u'), K) := by
  induction k with
  | ret a => intro K p u u' _; simp only [realL, Hop.val_ret]
  | draw d k ih => intro K p u u' h; simp only [realL_draw, ih _ K p u u' h]
  | ask x k ih =>
    intro K p u u' h
    rw [realL_ask, realL_ask]
    exact (steps x O Q).2.2 p u u' h _ ⟨fun _ => realL_le .., fun a => ih a (K.note x a)⟩
theorem wins_late (a : Bytes × Sig) (J : Joint) (B : BlockSigner.Book) {pk t} (h : J.box.key = some (pk, t)) :
    fixed O (BlockSigner.wins (call <| Oracle.hash ·) .message ⟨some a, J.n.guesses⟩ { J.box with log := B.released }) =
      (fixed O (accepts (call <| Oracle.hash ·) 55 pk a.1 a.2)).map fun ok =>
        decide ((ok ∧ a.1 ∉ B.released.map Prod.fst) ∨ ∃ g ∈ J.n.guesses, IdealSigner.ValidKey pk.A t g) :=
  wins_eq a { J with box := { J.box with log := B.released } } h
theorem found_late (k : Rest) : ∀ (J : Joint) B, J.Facts O Q → J.Found → idealL O Q k (J, B) = 1 := by
  induction k with
  | ret a =>
    rintro J B - ⟨⟨pk, t⟩, hk, g, hg, v⟩
    have e : ∃ g ∈ J.n.guesses, IdealSigner.ValidKey pk.A t g := ⟨g, hg, v⟩
    simp only [idealL, Hop.val_ret, wins_late a J B hk, e, or_true, decide_true]
    rw [show (fun _ : Prop => true) = const _ true from rfl, PMF.map_const, PMF.pure_apply_self]
  | draw d k ih => intro J B F h; simp only [idealL_draw, ih _ J B F h, mean_const]
  | ask x k ih =>
    intro J B F h
    rw [idealL_ask]
    refine (mean_congr _ fun r hr => ?_).trans (mean_const _ 1)
    have hr' := mem_both O Q hr
    exact ih r.1 r.2.1 r.2.2 ((steps x O Q).2.1 J F _ hr').1 (found_stays F h hr')
theorem last_late (a : Bytes × Sig) {J : Joint} (F : J.Facts O Q) {K B} (l : Link J.p K B) (u) :
    realL O Q (.ret a) ((J.p, u), K) ≤ idealL O Q (.ret a) (J, B) := by
  simp only [realL, idealL, Hop.val_ret, wins]
  cases e : J.p.key with
  | none => simp [fix_pure]
  | some k =>
    rw [wins_late a J B (F.key k e)]
    simp only [Option.elim, fix_bind, fix_pure]
    rw [fix_call, PMF.pure_bind, PMF.map, PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun ok => mul_le_mul_right ?_ _
    by_cases h : ok ∧ a.1 ∉ K.answered
    · have : ok ∧ a.1 ∉ B.released.map Prod.fst := ⟨h.1, fun m => let ⟨e, he, q⟩ := List.mem_map.1 m; h.2 (q ▸ l.released e he)⟩
      simp only [comp, decide_eq_true h, decide_eq_true (Or.inl this), le_refl]
    · simp [h]
theorem run_late (k : Rest) : ∀ (J : Joint) K B (l : List ℕ), J.Facts O Q → Link J.p K B → Block.Core.Covers l J.p →
    mean (noise l) (fun ν => mean (unif F) fun χ => realL O Q k ((J.p, J.plus O χ ν), K)) ≤ idealL O Q k (J, B) + budget Q J.p * unit := by
  induction k with
  | ret a => intro J K B l F L _; exact mean_le _ fun _ _ => le_trans (mean_le _ fun _ _ => last_late a F L _) le_self_add
  | draw d k ih =>
    intro J K B l F L c
    simp only [realL_draw, idealL_draw]
    rw [← mean_add_const, mean_congr _ fun ν _ => mean_comm .., mean_comm]
    exact mean_mono _ fun b _ => ih b J K B l F L c
  | ask x k ih =>
    intro J K B l F L c
    have wide : mean (noise l) (fun ν => mean (unif Moulin.F) fun χ => realL O Q (.ask x k) ((J.p, J.plus O χ ν), K)) =
        mean (noise (x.sid :: l)) fun ν => mean (unif Moulin.F) fun χ => realL O Q (.ask x k) ((J.p, J.plus O χ ν), K) := by
      by_cases m : x.sid ∈ l
      · exact (noise_redraw m _).symm
      · rw [mean_noise_cons]
        refine congrArg _ (funext fun ν => ?_)
        simp only [← realL_agree _ _ _ _ _ (agree_unused J _ ν (c _ m) _), mean_const]
    let G (r : x.Reply × Public × Secrets) := realL O Q (k r.1) (r.2, K.note x r.1)
    have fair : Fair G := ⟨fun _ => realL_le .., fun a => realL_agree (k a) (K.note x a)⟩
    rw [wide, mean_noise_cons, idealL_ask]
    refine (mean_mono _ fun ν _ => (le_of_eq ?_).trans ((steps x O Q).1 J F ν G fair)).trans ?_
    · rw [mean_unif_prod (α := Moulin.F), mean_comm]; simp only [realL_ask, G]
    rw [mean_add_const, mean_comm, ← bothL_drop O Q x (J, B), mean_map, ← mean_add_const, ← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    have hr' := mem_both O Q hr
    obtain ⟨F', pay⟩ := (steps x O Q).2.1 J F _ hr'
    by_cases fd : r.2.1.Found
    · simp only [after, if_pos fd, mean_const, show idealL O Q (k r.1) r.2 = 1 from found_late _ _ r.2.2 F' fd]
      exact add_le_add le_rfl (mul_le_mul_left (le_add_self.trans pay) _)
    · have c' : Block.Core.Covers (x.sid :: l) r.2.1.p := fun i hi => by
        rw [List.mem_cons, not_or] at hi
        obtain ⟨a, b⟩ := (both_only hr').1.1 i hi.1
        exact ⟨a.trans (c i hi.2).1, b.trans (c i hi.2).2⟩
      have L' : Link r.2.1.p (K.note x r.1) r.2.2 := by
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact fix_leaves O (link_step Q J.s x L J.n J.box) y hy
      have := ih r.1 r.2.1 _ r.2.2 _ F' L' c'
      rw [mean_noise_cons] at this
      simp only [after, if_neg fd]
      refine (add_le_add ((le_of_eq ?_).trans this) le_rfl).trans ?_
      · exact congrArg _ (funext fun ν => by rw [mean_unif_prod (α := Moulin.F), mean_comm])
      · rw [add_assoc, ← add_mul]; exact add_le_add le_rfl (mul_le_mul_left pay _)

variable (O Q)
abbrev keyedL (x : BlockSigner.Call) (σ : Pair × BlockSigner.State × BlockSigner.Book) :
    Prog Oracle Oracle.Answer (x.Reply × Pair × BlockSigner.State × BlockSigner.Book) :=
  (fun y => (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) <$> BlockSigner.answer U.D U.R (Sets.signer Q) σ.1 x σ.2.1
theorem ideal_late (k : Rest) (J : Joint) (B) :
    fixed O ((((fun r => (⟨some r.1, r.2.2.guesses⟩ : IdealSigner.Output)) <$> k.serve (simulate Q) (J.p, J.n)).serve (keyedL Q)
      (J.s, J.box, B)) >>= fun r => BlockSigner.wins (call <| Oracle.hash ·) .message r.1 { r.2.2.1 with log := r.2.2.2.released }) true =
      idealL O Q k (J, B) := by
  have keyed {α : Type} (p : Boxed α) (s σ) : p.serve (keyedL Q) (s, σ) = (fun r => (r.1, s, r.2)) <$> p.serve (booked Q s) σ :=
    (serve_abs (fun σ => (s, σ)) (fun _ _ => by rw [booked, Functor.map_map]) p σ).symm
  induction k generalizing J B with
  | ret a => rw [idealL, Hop.val_ret]; rfl
  | draw d k ih => rw [idealL_draw]; exact (Hop.bind_true _ _).trans (congrArg _ (funext fun b => ih b J B))
  | ask x k ih =>
    rw [idealL_ask, bothL, mean_map, show (Prog.ask x k).serve (simulate Q) (J.p, J.n) =
      simulate Q x (J.p, J.n) >>= fun r => (k r.1).serve (simulate Q) r.2 from rfl, _root_.map_bind, serve_seq, keyed, LawfulMonad.bind_assoc,
      bind_map_left, fix_bind, Hop.bind_true]
    exact congrArg _ (funext fun r => ih r.1.1 ⟨r.1.2.1, r.1.2.2, J.s, r.2.1⟩ r.2.2)
omit U in
theorem simulated : Simulated := fun Q A room => by
  rw [core, BlockSigner.lateGame, Hop.chance_on, Hop.chance_on, ← budget_init]
  refine toReal_le_add (PMF.apply_ne_top _ _) (budget_ne_top Q) ?_
  have := Hop.lazy_le Oracle.law (Hop.play ((fun s => ((), ((Public.init, (⟨s, default, default, 0⟩ : Secrets)), (⟨fun _ => none, []⟩ : Book)))) <$> sample Stock.key)
      (answer Q) (fun o σ => wins o { σ.1.1 with signed := σ.2.answered }) A)
    (Hop.play ((fun s => ((), s, BlockSigner.State.empty, (⟨fun _ => none, []⟩ : BlockSigner.Book))) <$> sample Stock.key) (keyedL Q)
      (fun o σ => BlockSigner.wins (call <| Oracle.hash ·) .message o { σ.2.1 with log := σ.2.2.released }) (simulator Q A))
    (pure false) 1 (budget Q .init * unit) fun O => by
    rw [Hop.play, Hop.play, fix_bind, fix_bind, Hop.bind_true, Hop.bind_true, fix_map, fix_map, fix_sample, one_mul,
      fix_pure, PMF.pure_apply, if_neg (by simp), add_zero]
    change mean _ _ ≤ mean _ _ + _
    rw [mean_map, mean_map, ← mean_add_const]
    refine mean_mono _ fun s hs => ?_
    refine le_trans (le_of_eq ((Hop.fixed_run O (answer Q) (fun o σ => wins o { σ.1.1 with signed := σ.2.answered }) _ _).trans ?_))
      ((run_late (A ()) (.init s) ⟨fun _ => none, []⟩ ⟨fun _ => none, []⟩ [] (facts_init O Q hs room) ⟨nofun, nofun⟩ fun _ _ => ⟨rfl, rfl⟩).trans
      (add_le_add (ideal_late O Q (A ()) (.init s) _).ge le_rfl))
    have e (χ : F) : realL O Q (A ()) (((Joint.init s).p, (Joint.init s).plus O χ 0), ⟨fun _ => none, []⟩) =
        realL O Q (A ()) (((Joint.init s).p, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩) :=
      realL_agree (A ()) _ _ _ _ ⟨rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    simp only [noise, mean_pure, e, mean_const]
    rfl
  rwa [show lazy Oracle.law (pure false : Prog Oracle Oracle.Answer Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply,
    if_neg (by simp), add_zero, one_mul] at this
end Block.Sets.Late
