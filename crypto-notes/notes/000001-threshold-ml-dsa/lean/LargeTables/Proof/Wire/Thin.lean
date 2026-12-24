import LargeTables.Proof.Wire.ThinInv

/-! # A cover that shows once gives a uniform value with its trace -/
noncomputable section
namespace LargeTables.Wire.Thin
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name)
open MoulinCores (coupled_maps coupled_binds coupled_seq Blur Chal)
open MoulinCores.Wire.Locks (Reads)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Rec R} {M : Mem R} {T T' : Cells R}
attribute [local irreducible] Common.each

/-- Equal results, and the invariant on the record B'. -/
def Sent (C C' : Finset p.Party) (B' : Rec R) {α : Type} (r r' : (α × Mem R) × Cells R) : Prop := r.1 = r'.1 ∧ Inv C C' B' r.1.2.opened r.2 r'.2
theorem law_each {n : ℕ} {β : Type} (μ : Fin n → PMF β) (T : Cells R) : law (each n fun i => sample (μ i)) T = (each n μ).map (·, T) := by
  induction n with
  | zero => unfold each; exact (PMF.pure_map (·, T) _).symm
  | succ n ih =>
    unfold each
    simp only [law, lawWith_seq, lawWith_sample, PMF.bind_map, comp_def, lawWith_pure] at ih ⊢
    simp only [ih, PMF.bind_map, comp_def]
    exact ext_mean fun g => by
      rw [mean_map]
      show _ = mean ((μ 0).bind fun a => (each n fun i => μ i.succ).bind fun v => PMF.pure _) _
      simp only [mean_bind, mean_pure]
theorem opening (F : Fine (R := R) C C') {j v J chals} (h : Inv C C' B M.opened T T') (a : B.Allows C (.send j (.number v) J chals))
    (f : B.Fresh C (.send j (.number v) J chals)) (n : Opens C B j J (.number v)) {α : Type} (x : α) :
    Coupled (Sent C C' (B.sent C j (.number v) J chals)) 1 0
      (lawO C C' (byCovers J chals v >>= fun y => unwrapO C C' J chals v y M >>= fun M => pure (x, M)) T)
      (lawO C C' (byTraces J chals v >>= fun y => unwrapO C C' J chals v y M >>= fun M => pure (x, M)) T') := by
  have b := h.bases _ _ a.2.2.2.2.2.2.1
  have fresh := f n.1
  rw [if_pos n.2] at fresh
  have k := read_fresh (fun i : Fin 16 => i.val < v.list.positions.length) (fun i => (position v i).kit)
    (fun i i' hi hi' e => Fin.ext (kits_apart v b.2.2 hi hi' e))
    (fun i : Fin 16 => given (unif R.long.P) fun y => ((R.long.tr y).val : Long) = (J.numbers chals).getD i 0) (fun i z => z.1 + J.under i (chals.getD i 0))
    (fun i hi => by rw [trace_law F.rings.sizes.2, Sums.numbers_getD J chals (a.2.2.2.2.2.2.2 ▸ hi)]) T
    fun i hi => by_contra fun c => fresh _ (position_mem v hi) (h.used _ c)
  rw [lawO, lawO, via_bind, via_bind (p := byTraces ..), byCovers, byTraces, via_map, via_covers, via_each, law, law, lawWith_seq, lawWith_seq, lawWith_map]
  simp only [via_sample]
  rw [show lawWith (ro Cell.law) _ T' = _ from law_each _ T', PMF.bind_map, PMF.bind_map]
  refine coupled_seq k fun r y e => ?_
  have c : unwrapO C C' J chals v y M = unwrapO C C' J chals v (J.masked chals r.1) M := by
    simp only [unwrapO, numbersOf_congr (J := J) (chals := chals) (C' := C') v (y := y) (y' := J.masked chals r.1) fun i hi => (e.1 i hi).1]
  have i := h.opens a f n (fun i hi => (e.1 i hi).2) e.2
  simp only [comp_def, c]
  exact front C C' (dry_unwrap C C' ..) (opened_unwrap C C' ..) i.near fun M' U U' o k => Coupled.pure ⟨rfl, o ▸ i.move k⟩
theorem unlocking {B' : Rec R} {J : Job R} {chals v} {P : Fin 16 → Prop} (i : Inv C C' B' M.opened T T') (L : List (Fin 16)) {α : Type} (x : α) :
    Coupled (Sent C C' B') 1 0
      (lawO C C' (L.foldlM (fun M n => if P n then unlockO C C' J chals v n M else pure M) M >>= fun M => pure (x, M)) T)
      (lawO C C' (L.foldlM (fun M n => if P n then unlockO C C' J chals v n M else pure M) M >>= fun M => pure (x, M)) T') := by
  refine front C C' (P := fun N : Mem R => N.opened = M.opened) (reads_foldlM (fun N n => ?_) _ _) (leaves_foldlM (fun N n e => ?_) _ rfl) i.near
    fun N _ _ o k => Coupled.pure ⟨rfl, o ▸ i.move k⟩
  · split_ifs
    exacts [dry_unlock C C' _ _ _ _ _, trivial]
  · split_ifs
    exacts [opened_unlock C C' _ _ _ _ _ e, e]
theorem sending (F : Fine (R := R) C C') {j l J chals} (h : Inv C C' B M.opened T T') (a : B.Allows C (.send j l J chals))
    (f : B.Fresh C (.send j l J chals)) : Coupled (Sent C C' (B.sent C j l J chals)) 1 0
      (lawO C C' (lockSend C C' byCovers j l J chals B M) T) (lawO C C' (lockSend C C' byTraces j l J chals B M) T') := by
  unfold lockSend
  refine front C C' (dry_total C ..) (leaves_true _) h.near fun total _ _ _ k => front C C' (dry_sample _) (leaves_true _) k fun u _ _ _ k =>
    front C C' (dry_sample _) (leaves_true _) k fun z _ _ _ k => front C C' (dry_bodies ..) (leaves_true _) k fun b U U' _ k => ?_
  replace h := h.move k
  cases l with
  | number v =>
    dsimp only
    split_ifs with n
    · exact opening (M := M.keep ..) F h a f n _
    · exact Coupled.pure ⟨rfl, h.quiet a n⟩
  | release v =>
    have i := h.quiet a id
    dsimp only
    convert unlocking (M := M.keep j (.release v) _ z) (P := fun n => B.Shows C J chals j v n.val ∧ J.Passes v n) i (List.finRange 16) _
  | _ => exact Coupled.pure ⟨rfl, h.quiet a id⟩
theorem leaves_holds {X : Type} {Y : X → Type} (π : Proof R) (v g y) : Leaves (fun t : Prop => t → π.senders ⊆ v.list.signers.erase g ∧ #π.senders = p.f ∧
    ∀ i : Fin 16, i.val < v.list.positions.length → ((R.long.tr (π.at g y (R.long.slots.a R.base) i)).val : Long) = v.numbers.getD i 0)
    (π.holds (Y := Y) C v g y) := MoulinTables.Wire.Ends.Tally.after _ fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
theorem testing (F : Fine (R := R) C C') {j v π} (h : Inv C C' B M.opened T T') (a : B.Allows C (.test j v π)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ B.Strict (.test j v π) r.1 ∧ Near T r.2 r'.2) 1 0
      (lawO C C' (midTest C C' j v π B M) T) (lawO C C' (recalled C j v π B M) T') := by
  unfold midTest recalled
  split_ifs with c
  · obtain ⟨y, z, e, known, o⟩ := h.opened _ c
    obtain ⟨k₁, k₂, k₃⟩ := h.jobs _ _ e
    obtain ⟨w, read, hw⟩ : ∃ w, law (readSome (fun i : Fin 16 => i.val < v.list.positions.length) fun i => (position v i).kit) T = .pure (w, T) ∧
        ∀ i : Fin 16, i.val < v.list.positions.length → w i = z i := ⟨_, read_known _ _ z T known, fun i hi => if_pos hi⟩
    have same : y.1.numbersOf C' y.2 v (y.1.masked y.2 w) = y.1.numbersOf C' y.2 v (y.1.masked y.2 z) :=
      numbersOf_congr v fun i hi => by simp only [Job.masked, hw i hi]
    replace o : M.opened (numbered v) = some (y.1.numbersOf C' y.2 v (y.1.masked y.2 z)) := o
    rw [o, probed, e]
    simp only [Option.elim_some, if_pos c, lawO, law, via_bind, via_map, via_covers, op, via_call, ans, Probe.check, covers_cells, lawWith_seq, lawWith_map,
      via_ops, forall_const] at read ⊢
    rw [read, PMF.pure_map, PMF.pure_bind]
    simp only [read, PMF.pure_bind, same]
    refine Coupled.map ((same_on (dry_tables _) h.off).mono ?_ le_rfl le_rfl)
    rintro ⟨t, U⟩ ⟨t', U'⟩ ⟨⟨rfl, b, d⟩, s⟩
    refine ⟨rfl, fun k => ⟨c, y, e, ?_⟩, b, fun κ => d _ fun k => k κ rfl⟩
    have w := lawWith_leaves (MoulinTables.Wire.Ends.leaves_via _ (leaves_holds π v j _)) _ _ s k.1
    exact Sums.numbers_of_agrees F.rings.majority F.card ((card_le_card F.sub).trans F.card.le) k₁
      (mem_sdiff.2 ⟨(mem_filter.1 a.2.1).1, h.who _ _ a.1⟩) k₂ k₃ a.2.2.2 (fun i _ => Sums.tr_masked ..) k.2 w.1 w.2.1 w.2.2
  · rw [h.shut _ c]
    exact Coupled.pure ⟨rfl, False.elim, h.near⟩
theorem step (F : Fine (R := R) C C') (x : Post R) (h : Inv C C' B M.opened T T') (a : B.Allows C x) (f : B.Fresh C x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ B.Strict x r.1.1 ∧ r.1.2.1 = B.after C x r.1.1 ∧ Inv C C' r.1.2.1 r.1.2.2.opened r.2 r'.2) 1 0
      (law (flat C C' (midO C C') x (B, M)) T) (law (flat C C' (leanO C C') x (B, M)) T') := by
  unfold flat midO leanO board
  rw [if_pos a, if_pos a]
  cases x with
  | hash z =>
    dsimp only
    rw [← bind_pure_comp]
    refine front C C' ?_ (leaves_true _) h.near fun _ _ _ _ k => Coupled.pure ⟨rfl, trivial, rfl, h.move k⟩
    cases M.set z
    exacts [dry_op trivial, trivial]
  | send j l J chals =>
    simp only [law, via_bind, lawWith_seq]
    refine coupled_seq (sending F h a f) ?_
    rintro ⟨r, U⟩ ⟨r', U'⟩ ⟨rfl, i⟩
    simp only [op, via_call, ans, lawWith_pure, PMF.pure_bind, via_pure]
    exact Coupled.pure ⟨rfl, trivial, rfl, i⟩
  | test j v π =>
    simp only [law, via_map, lawWith_map]
    refine Coupled.map ((testing F h a).mono ?_ le_rfl le_rfl)
    rintro ⟨t, U⟩ ⟨t', U'⟩ ⟨rfl, s, k⟩
    exact ⟨rfl, s, rfl, { h.move k with }⟩
  | «show» j v i k =>
    dsimp only
    rw [← bind_pure_comp]
    exact front C C' (dry_op (x := .probe _ (.key ..)) trivial) (leaves_true _) h.near fun _ _ _ _ k => Coupled.pure ⟨rfl, fun e => e.2 trivial, rfl, h.move k⟩
theorem run (F : Fine (R := R) C C') (D : Env R Prop) (fair : Fair C D B) (h : Inv C C' B M.opened T T') :
    value C C' (midO C C') D (B, M) T ≤ value C C' (leanO C C') D (B, M) T' := by
  induction D generalizing B M T T' with
  | ret a => simp only [value, law, Prog.serve, lawWith, mean_pure]; exact le_rfl
  | draw l k ih =>
    simp only [value, law, Prog.serve, lawWith, mean_bind]
    exact mean_mono l fun b hb => ih b (fair b hb) h
  | ask x k ih =>
    have e (g : Board R) (U) : value C C' g (.ask x k) (B, M) U = mean (law (flat C C' g x (B, M)) U) fun r => value C C' g (k r.1.1) r.1.2 r.2 :=
      mean_lawWith_seq ..
    rw [e, e]
    simpa using step F x h fair.1 fair.2.1 (fun r => value C C' (midO C C') (k r.1.1) r.1.2 r.2) _ (fun _ => mean_ind_le_one _ _) (by
      rintro ⟨⟨r, B', M'⟩, U⟩ ⟨r', U'⟩ ⟨rfl, s, b, i⟩
      obtain rfl : B' = B.after C x r := b
      exact ih r (fair.2.2 r s) i)

theorem _root_.LargeTables.Wire.stepLean : StepLean := fun _ _ C C' D F fair => by
  rw [win_eq, win_eq, value_mid]; exact run F D fair Inv.first

end LargeTables.Wire.Thin
