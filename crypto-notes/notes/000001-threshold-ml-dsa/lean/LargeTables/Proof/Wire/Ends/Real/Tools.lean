import LargeTables.Proof.Wire.Ends.Real.Cells
import LargeTables.Proof.Wire.Ends.Real.MessagesVia
import LargeTables.Proof.Wire.Ends.Wp
import LargeTables.Proof.Signer.Use.Steps

/-! # Tools for the step to the real board -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares)
open MoulinCores (coupled_maps coupled_binds coupled_seq coupled_left)
open MoulinCores.Wire.Pads (ro_eq coupled_and)
open LargeTables.Signer.Using (setMarks_mark leave_mark)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) {α : Type}
attribute [-instance] instDecidableEqSum

/-! ## Cells -/
theorem lift_up (c : OnCells R α) {TX : Tab (XVal R)} {T : Cells R} (h : ∀ c, TX (.inl c) = T c) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ c, r.2 (.inl c) = r'.2 c) ∧ ∀ y, r.2 (.inr y) = TX (.inr y)) 1 0
      (lawWith (ro (xlaw ν)) (up c) TX) (lawWith (ro Cell.law) c T) := by
  rw [up, lawWith_via]
  refine MoulinCores.Sim.run (Rel := fun (U : Tab (XVal R)) (U' : Cells R) => (∀ c, U (.inl c) = U' c) ∧ ∀ y, U (.inr y) = TX (.inr y))
    (fun z U U' k => ?_) c ⟨h, fun _ => rfl⟩
  rw [lawWith_call, ro_eq, ro_eq, k.1 z]
  refine coupled_maps _ fun v _ => ⟨rfl, fun y => ?_, fun y => ?_⟩
  · by_cases e : y = z
    · subst e; simp
    · dsimp only; rw [update_of_ne e, update_of_ne (by simpa using e), k.1 y]
  · dsimp only; rw [update_of_ne (by simp), k.2]
/-- Only cells of the tables have moved. -/
def Off (T T' : Cells R) : Prop := Grows T T' ∧ ∀ c, (∀ z, c ≠ .table z) → T' c = T c
theorem Off.refl (T : Cells R) : Off T T := ⟨.refl _, fun _ _ => rfl⟩
theorem Off.trans {T T' T'' : Cells R} (h : Off T T') (h' : Off T' T'') : Off T T'' := ⟨h.1.trans h'.1, fun c e => (h'.2 c e).trans (h.2 c e)⟩
theorem toCells_off (q : With R Bytes (fun _ => Out) α) (T : Cells R) : ∀ r ∈ (lawWith (ro Cell.law) (toCells g q) T).support, Off T r.2 := by
  rw [toCells, lawWith_via]
  refine lawWith_inv (Inv := Off T) (fun z U k r hr => k.trans ?_) q (.refl T)
  rcases z with z | z
  · rw [mem_lawWith_pure.1 hr]; exact .refl _
  · refine ⟨grows_run _ U r hr, fun c e => ?_⟩
    dsimp only [cell] at hr
    rw [lawWith_call, ro_eq] at hr
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact update_of_ne (e z) ..
/-- Code of the book, whose answers call no table. -/
theorem law_serve {σ : Type} {k : (z : Bytes ⊕ Ask p) → σ → With R Bytes (fun _ => Out) (Two (fun _ => Out) Ask.Reply z × σ)}
    {h : (z : Bytes ⊕ Ask p) → σ → PMF (Two (fun _ => Out) Ask.Reply z × σ)}
    (e : ∀ z s T, lawWith (ro Cell.law) (toCells g (k z s)) T = (h z s).map (·, T)) (c : Code p α) (s : σ) (T : Cells R) :
    lawWith (ro Cell.law) (toCells g (c.serve k s)) T = (lawWith h c s).map (·, T) := by
  induction c using Prog.induction_do generalizing s with
  | hp a => simp only [serve_pure, toCells_pure, lawWith_pure, PMF.pure_map]
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, toCells_bind, toCells_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z f ih => rw [serve_seq, serve_call, toCells_bind, lawWith_seq, e, lawWith_call_seq, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih _ _)
theorem law_hashed (z : Bytes) (T : Cells R) : lawWith (ro Cell.law) (toCells g (hashed z)) T = .pure (g z, T) := by
  rw [toCells, hashed, via_call]; rfl
theorem law_booked (W : Desk R) (x : Call p) (T : Cells R) : lawWith (ro Cell.law) (toCells g (W.booked C Q hashed x)) T =
    (lawWith (half g) (Book.step C Q x W.book) W.shifts).map fun r => ((r.1.1, { W with book := r.1.2, shifts := r.2 }), T) := by
  rw [Desk.booked, toCells_map, lawWith_map, law_serve g (h := half g), PMF.map_comp]
  · rfl
  · intro z s T
    rcases z with z | z
    · rw [toCells_map, lawWith_map, law_hashed, half, PMF.pure_map, PMF.pure_map]
    · cases z with
      | plus κ l i => exact lawWith_sample ..
      | _ => simp only [half, toCells_pure, lawWith_pure, PMF.pure_map]
theorem law_asks (s : Stock R) (x : Call p) (T : Cells R) : lawWith (ro Cell.law) (toCells g (s.asks C Q key x)) T =
    (lawWith (whole g key) (Book.step C Q x s.desk.book) s.vault).map
      fun r => ((r.1.1, { s with desk := { s.desk with book := r.1.2 }, vault := r.2 }), T) := by
  rw [Stock.asks, toCells_map, lawWith_map, law_serve g (h := whole g key), PMF.map_comp]
  · rfl
  · intro z s T
    rcases z with z | z
    · rw [toCells_map, lawWith_map, law_hashed, whole, PMF.pure_map, PMF.pure_map]
    · rw [toCells_sample, lawWith_sample]; rfl

/-! ## The real board at allowed posts -/
section Board
variable {B : Rec R} {M : Mem R}
theorem real_hash (h : M.set = fun _ => none) (z : Hash R) : runOps C C' (realO C C' (.hash z) (B, M)) = (·, B, M) <$> cell (.table (.hash z)) := by
  simp only [realO, board, Rec.Allows, if_true, h, Option.elim, runOps_map]
  exact congrArg _ (runOps_hash ..)
theorem real_send {j l J chals} (h : B.Allows C (.send j l J chals)) : runOps C C' (realO C C' (.send j l J chals) (B, M)) =
    (fun r => (r.1, B.sent C j l J chals, r.2)) <$> runOps C C' (realSend C C' j l J chals B M) := by
  simp only [realO, board, if_pos h, runOps_bind, runOps_pure]
  rw [← bind_pure_comp]
  exact congrArg _ (funext fun r => by erw [runOps_opens]; rfl)
theorem real_show {j v i k} (h : B.Allows C (.show j v i k)) : runOps C C' (realO C C' (.show j v i k) (B, M)) =
    (fun x : R.K => (k = x, B, M)) <$> keyCell ⟨.lock, v, i, j⟩ := by
  simp only [realO, board, if_pos h, runOps_map, false_imp_iff, and_true]
  erw [runOps_probe]
  simp only [Probe.check, Functor.map_map]
end Board

/-! ## What steps of the book keep -/
/-- No new mark, and no new Commit. -/
def Quiet (B B' : Book p) : Prop := (∀ j y, B'.mark j y ≠ none → B.mark j y ≠ none) ∧ B'.committed = B.committed ∧ B.made ⊆ B'.made
theorem Quiet.refl (B : Book p) : Quiet B B := ⟨fun _ _ e => e, rfl, fun _ e => e⟩
theorem Quiet.trans {B B' B'' : Book p} (h : Quiet B B') (h' : Quiet B' B'') : Quiet B B'' :=
  ⟨fun j y e => h.1 j y (h'.1 j y e), h'.2.1.trans h.2.1, h.2.2.trans h'.2.2⟩
theorem quiet_leave (B : Book p) (j n keep) : Quiet B (B.leave j n keep) := ⟨fun l y e => by rw [leave_mark] at e; grind, rfl, fun _ e => e⟩
theorem step_quiet (B : Book p) (x : Call p) (h₁ : ∀ j y, x ≠ .hold j y) (h₂ : ∀ a s, x ≠ .commit a s) : Leaves (fun r => Quiet B r.2) (Book.step C Q x B) := by
  have same := Quiet.refl B
  unfold Book.step
  cases hB : B.key with
  | none =>
    cases x with
    | key => dsimp only; split; exacts [same, leaves_map _ fun _ => same]
    | _ => exact same
  | some k =>
    cases x with
    | hold j y => exact (h₁ j y rfl).elim
    | commit a s => exact (h₂ a s rfl).elim
    | key => exact same
    | nonce | kit | coin => simp only [act]; split; exacts [same, leaves_map _ fun _ => ⟨same.1, rfl, Set.subset_insert ..⟩]
    | plus => exact leaves_map _ fun _ => same
    | take j a w =>
      show Quiet B _; split
      · rename_i e; refine ⟨fun l y u => ?_, rfl, fun _ e => e⟩
        replace u : (B.setMarks j _).mark l y ≠ none := u
        rw [setMarks_mark] at u; grind
      · exact same
    | list j l =>
      simp only [act]; split
      swap; · exact same
      rename_i e
      have q : Quiet B ((B.setMarks j fun y => if y ∈ l.all then some (.listed l.coin) else B.mark j y).send j l.coin { view := { list := l } }) := by
        refine ⟨fun i y u => ?_, rfl, fun _ e => e⟩
        replace u : (B.setMarks j _).mark i y ≠ none := u
        have := e.2.2.2.2.2.1 y
        rw [setMarks_mark] at u; grind
      split; exacts [leaves_map _ fun _ => q, q]
    | number j n t =>
      simp only [act]
      cases B.lists j n with
      | none => exact same
      | some o =>
        simp only [Option.elim]; split
        swap; · exact same
        refine leaves_bind _ fun picks => ?_
        split
        · exact quiet_leave ..
        · cases (B.send j n _).records n with
          | none => exact same
          | some r => dsimp only; split; exacts [leaves_bind _ fun _ => same, same]
    | release j n D c =>
      show Quiet B (Prod.snd _)
      cases B.next j n D c with
      | none => exact same
      | some o =>
        have q : Quiet B (((B.send j n o).records n).elim (B.send j n o) fun r => if (B.send j n o).Agreed C o.view ∧ r.true ∧
            o.view.numbers = r.numbers.map (·.2) then (B.send j n o).note n { r with ready := o.view.sent } else B.send j n o) := by
          cases (B.send j n o).records n with
          | none => exact same
          | some r => dsimp only [Option.elim]; split <;> exact same
        simp only [Option.elim]; split; exacts [q, q.trans (quiet_leave ..)]
    | ask n =>
      simp only [act]
      cases B.records n with
      | none => exact same
      | some r => simp only [Option.elim]; split; · split; exacts [leaves_map _ fun _ => same, same]
                  · exact same
    | reclaim j n i => show Quiet B _; split; exacts [quiet_leave .., same]
    | close j n => exact quiet_leave ..
    | spend j y =>
      show Quiet B _; split
      · exact quiet_leave ..
      · rename_i e; refine ⟨fun l z u => ?_, rfl, fun _ e => e⟩
        rw [setMarks_mark] at u; grind
      · exact same
    | restart j =>
      refine ⟨fun l y u => ?_, rfl, fun _ e => e⟩
      replace u : (B.setMarks j _).mark l y ≠ none := u
      rw [setMarks_mark] at u; grind
theorem still_quiet (B : Book p) (x : Call p) (h₁ : ∀ j y, x ≠ .hold j y) (h₂ : ∀ a s, x ≠ .commit a s) : Quiet B (still C Q B x) := by
  have := step_quiet C Q B x h₁ h₂
  unfold still
  split
  · rename_i e; rw [e] at this; exact this
  · exact .refl B

end LargeTables.Wire.Ends.Real
