import RobustTables.Proof.Passes.Defs
import RobustTables.Proof.Run

/-! # The run for `u` on a nonce and a key of zero, under true words and tallies -/
noncomputable section
namespace RobustTables.Passes.Blanking
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding)
open Firm Firm.Course Run Run.Fold Run.Note
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

section Game
variable (U : Sets p.Party p.f) (N : ℕ) (key : Key)
/-- The host of the game of the run, with these values under the points. -/
def blankHost : (x : Y.Calls C) → X.State × Y.Track × Prop → Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State × Y.Track × Prop) :=
  let play (x : X.Move) (s : X.State) : Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State) := lift (lift (move C U.1 N key x s))
  fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Oracle.Val) (.inl (.inl (.inl z)))))
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> moved Y play x s.1
  | .inr (.inr x), (s, T, broken) => do
    let (r, T, passed) ← running U s.1 (blanked (opened s)) T x
    passed.elim (pure (r, s, T, broken)) fun y => (fun t => (r, t.2, T, broken ∨ Breaks s y.2.1 y.2.2)) <$> play (.pass y.1 y.2.1 y.2.2.first.2) s
/-- A run on the streams `w` and `t`. -/
def blankOn {α : Type} (P : Y.Player C α) (w : (Y.words C).Table) (t : (Y.tallying C).Table) : X.Whole (α × X.State × Y.Track × Prop) :=
  tooled (trueTools w t) (.start _, ()) (P.serve (blankHost U N key) (({}, {}, {}), {}, False))
end Game
variable {β α : Type} {U : Sets p.Party p.f} {N : ℕ} {key : Key} {g : Run.Base X β}

theorem agree {s : X.State} {br : Prop} {P : Pub Y C} (h : Inv key s br P) : Agree Run.blank s.1 s.1 (blanked (opened s)) P :=
  ⟨rfl, rfl, fun j b k => h.kept.crew j b (.inr k), fun b o e => ⟨rfl, fun a ha =>
    ⟨rfl, congrArg Neg.neg (h.reply e ha), by simp only [Front.at', ((h.held b o e).2 a ha).1, Option.getD_some]⟩⟩⟩
theorem one_step (hR : Reads Y C U) (x : Y.Calls C) (a : All Y C β) (h : Inv key a.1.1.1 a.1.2 a.2.1) (ψ) :
    mean (under (machine g) (blankHost U N key) x (trueOf a)) ψ = mean (Fold.whole U Run.blank key N g x a) fun r => ψ (r.1, trueOf r.2) := by
  obtain ⟨⟨⟨s, t⟩, br⟩, P, S⟩ := a
  rcases x with z | x | x
  · rw [whole_hash]
    simp only [under, blankHost, trueOf, mean_map, mean_lawWith_map, law_lift, lawWith_call]
  · rcases moved_cases Y x with ⟨j, b, K, rfl⟩ | ⟨y, f, -, e⟩
    · rw [whole_pass]
      simp only [under, blankHost, trueOf, moved, mean_map, mean_lawWith_map, mean_lawWith_pure]
    · rw [whole_move (e := e)]
      simp only [under, blankHost, trueOf, e, mean_map, mean_lawWith_map, law_lift]
  · rw [whole_turn]
    simp only [under, blankHost, trueOf, mean_map, mean_lawWith_seq]
    refine (running_mean g S hR (agree h) x t _).trans (mean_congr _ fun r _ => ?_)
    rcases r with ⟨⟨r, _ | y⟩, w⟩
    · exact mean_pure _ _
    · simp only [Option.elim, mean_lawWith_map, law_lift, mean_map]
/-- This host over the drawn tools is the inner game on blank values. -/
theorem folded (P : Y.Player C α) (t : β) (φ : α → X.State → β → Prop → ℝ≥0∞) :
    mean (lawWith (machine g) (P.serve (blankHost U N key) (({}, {}, {}), {}, False)) (t, {})) (fun r => φ r.1.1 r.1.2.1 r.2.1 r.2.2.Foul) =
      mean (lawWith (world U Run.blank) (caller U N key g P t) ({}, {})) fun r => φ r.1.1 r.1.2.1.1 r.1.2.1.2 r.2.2.Foul := by
  have hN := noted X C
  have start := inv_start (Y := Y) (key := key) hN g U.1
  rw [mean_lawWith_serve, caller, mean_lawWith_serve]
  exact mean_abs (h := Fold.whole U Run.blank key N g) trueOf (Inv := fun a => Inv key a.1.1.1 a.1.2 a.2.1) (whole_keeps hN) (one_step (by apply reads)) P
    (s := (((({}, {}, {}), t), False), {}, {})) start _

theorem calls_blank {P : Y.Player C α} {o : (Oracle X ⊕ Y.Extra C) ⊕ Y.Tool C → Bool} {o' : Y.Calls C → Bool} {n : ℕ} (hP : Law.Calls o' P n)
    (base : ∀ z, o (.inl (.inl z)) = false) (chain : ∀ z, o (.inl (.inr (.inl z))) = false) (words : ∀ c, o (.inr (.inl c)) = false)
    (h : ∀ x, Covers o (o' (.inr (.inr x))).toNat x) (s) : Law.Calls o (P.serve (blankHost U N key) s) n := by
  have low {β : Type} (c : X.Whole β) (m : ℕ) : (lift (lift c) : Y.Over C (Oracle X) Oracle.Val β).Calls o m :=
    (calls_lift (calls_lift (calls_unmarked c base))).mono (Nat.zero_le _)
  refine law_serve (fun x s => ?_) hP _
  rcases x with z | x | x
  · exact (low _ _).map
  · exact (calls_moved (fun _ _ _ => low _ _) _).map
  · refine (calls_running _ _ _ chain words x (h x)).bind (b := 0) fun r => ?_
    obtain ⟨r, T, _ | y⟩ := r
    · trivial
    · exact (low _ _).map
theorem counted_blank {P : Y.Player C α} {h h' m : ℕ} (c : P.Calls h h' m) : Counted (P.serve (blankHost U N key) (({}, {}, {}), {}, False)) ⟨h', h', m, m, m⟩ := by
  obtain ⟨-, h₂, h₃⟩ := c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
      | refine calls_blank h₂ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => ?_) _
      | refine calls_blank h₃ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => ?_) _
    cases x with
    | ask z => first | exact Bool.toNat_le _ | exact le_rfl
    | reply | root | list => intros _ _ _; first | exact Bool.toNat_le _ | exact Nat.zero_le _ | exact fun _ => Bool.toNat_le _ | exact fun _ => Nat.zero_le _
    | _ => trivial

/-- A bound on complements turns round. -/
theorem turned_round {γ δ : Type} (μ : PMF γ) (μ' : PMF δ) (F : γ → ℝ≥0∞) (F' : δ → ℝ≥0∞) (B : δ → Prop) (e : ℝ≥0∞) (le : ∀ a, F a ≤ 1) (le' : ∀ a, F' a ≤ 1)
    (h : mean μ (fun a => 1 - F a) ≤ mean μ' (fun a => if B a then 1 else 1 - F' a) + e) : mean μ' F' ≤ mean μ F + (mean μ' (fun a => ind (B a)) + e) := by
  have one : mean μ (fun a => 1 - F a) + mean μ F = 1 := by
    rw [← mean_add, mean_congr μ (g' := fun _ => 1) fun a _ => tsub_add_cancel_of_le (le a), mean_const]
  have two : mean μ' (fun a => if B a then 1 else 1 - F' a) + mean μ' F' ≤ 1 + mean μ' (fun a => ind (B a)) := by
    rw [← mean_add, ← mean_const μ' 1, ← mean_add]
    refine mean_mono _ fun a _ => ?_
    rw [mean_const]
    split_ifs with b
    · rw [ind_pos b]; exact add_le_add le_rfl (le' a)
    · rw [tsub_add_cancel_of_le (le' a)]; exact le_self_add
  refine (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 ?_
  calc 1 + mean μ' F' = mean μ (fun a => 1 - F a) + mean μ' F' + mean μ F := by rw [add_right_comm, one]
    _ ≤ mean μ' (fun a => if B a then 1 else 1 - F' a) + e + mean μ' F' + mean μ F := by gcongr
    _ = mean μ' (fun a => if B a then 1 else 1 - F' a) + mean μ' F' + (mean μ F + e) := by ring
    _ ≤ 1 + mean μ' (fun a => ind (B a)) + (mean μ F + e) := by gcongr
    _ = _ := by ring

/-- From the true values to blank values, under true tools on both sides. -/
theorem hop (fit : Fit Y C U) (t : β) (P : Y.Player C α) {h h' m : ℕ} (calls : P.Calls h h' m) (F : α × X.State × β → ℝ≥0∞) (le : ∀ r, F r ≤ 1) :
    mean (lawWith g (ran U N key P) t) (fun r => if r.1.2.2.2 then 1 else F (r.1.1, r.1.2.1, r.2)) ≤
      mean ((wordStreams (Y.words C)).bind fun w₁ => (tallyStreams (Y.tallying C)).bind fun w₂ => lawWith g (blankOn U N key P w₁ w₂) t)
        (fun r => F (r.1.1, r.1.2.1, r.2)) + (.ofReal (Y.price C h' m) + .ofReal (Y.price C h' m)) := by
  have tal : Tallied Y C U := by apply tallied
  have rd : Reads Y C U := by apply reads
  have good := goodStep_of Y C U tal
  have bare := bared_of Y C U good (by apply Run.named) (by apply Run.sums) tal (spanned Y C U) (masked Y C U)
  have back : FoldBlank Y C U := by apply foldBlank_of (noted X C) rd (by apply drawnLaw)
  have a := hosts_of (by apply toolsHop) (counts Y C U) (by apply foldTrue_of (noted X C) rd) (inner_of good (brokenFooled Y C U) (rare Y C U) bare) back
    fit N key g t P calls F le
  have b := congrArg (mean · F) (back _ α N key g P t)
  simp only [mean_map] at b
  have c := folded (U := U) (N := N) (key := key) (g := g) P t fun a s t _ => F (a, s, t)
  have d := folded (U := U) (N := N) (key := key) (g := g) P t fun _ _ _ f => ind f
  have chains := (counts Y C U _ α N key g P t h h' m calls).2.1
  have inv := lawWith_inv (h := world U Run.blank) (Inv := fun s => s.1.Clean → Good U Run.blank s.1 s.2)
    (fun c s hs r hr clean => ((good fit Run.blank).2 c s r hr).2 (hs (((good fit Run.blank).2 c s r hr).1 clean)) clean) (caller U N key g P t) (s := ({}, {}))
    fun _ => (good fit Run.blank).1
  have foul : mean (lawWith (world U Run.blank) (caller U N key g P t) ({}, {})) (fun r => ind r.2.2.Foul) ≤ _ :=
    (mean_mono _ fun r hr => ind_mono fun f => .inl fun clean => (inv r hr clean).fair f).trans (rare Y C U fit Run.blank _ _ _ chains)
  have e := turned_round _ (lawWith (machine g) (P.serve (blankHost U N key) (({}, {}, {}), {}, False)) (t, {}))
    (fun r : (α × X.State × Y.Track × Prop) × β => F (r.1.1, r.1.2.1, r.2)) (fun r => F (r.1.1, r.1.2.1, r.2.1)) (fun r => r.2.2.Foul) _
    (fun _ => le _) (fun _ => le _) (toolsHop fit _ _ _ _ g _ t _ (fun r => 1 - F (r.1.1, r.1.2.1, r.2)) (counted_blank (U := U) (N := N) (key := key) calls) fun _ => tsub_le_self)
  refine a.trans ?_
  rw [← b, ← c, ← add_assoc]
  refine add_le_add (e.trans (add_le_add le_rfl ?_)) le_rfl
  rw [d]
  exact (add_le_add foul le_rfl).trans (price_ge fit.least h' m)

end RobustTables.Passes.Blanking
