import RobustTables.Proof.PassesJoined.Defs
import RobustTables.Proof.Chain.Shown
import RobustTables.Proof.Ahead.Nest

/-! # The run for `u` on a nonce and a key of zero, under true words and tallies -/
noncomputable section
namespace RobustTables.Passes.Onward.Blanking
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding)
open Firm Firm.Course Run
open Run.Fold hiding moved_cases whole whole_hash whole_pass whole_move whole_turn whole_keeps true_step blank_step Inv All trueOf blankOf inv_start
open Run.Note hiding calls_moved calls_host
open RobustTables.Shown (Inv All Holds Parted trueOf moved_cases whole_hash whole_pass whole_move whole_turn whole_keeps holds_start calls_moved)
open RobustTables.Knitting (Bare unpassed_cases)
open RobustTables.Ahead.Nesting (aside_map)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

section Game
variable (U : Sets p.Party p.f) (N : ℕ) (key : Key)
/-- The host of the game of the run, with these values under the points. -/
def blankHost : (x : Y.Calls C) → X.State × Y.Track × Prop → Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State × Y.Track × Prop) :=
  let play (x : X.Move) (s : X.State) : Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State) := lift (lift (move C U.1 N key x s))
  fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Oracle.Val) (.inl (.inl (.inl z)))))
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> shownMoved Y play x s.1
  | .inr (.inr x), (s, T, broken) => do
    let (r, T, passed) ← running U s.1 (blanked (opened s)) T x
    passed.elim (pure (r, s, T, broken)) fun y => (fun t => (r, t.2, T, broken ∨ Breaks s y.2.1 y.2.2)) <$> play (.pass y.1 y.2.1 y.2.2.first.2) s
/-- A run on the streams `w` and `t`. -/
def blankOn {α : Type} (P : Y.Player C α) (w : (Y.words C).Table) (t : (Y.tallying C).Table) : X.Whole (α × X.State × Y.Track × Prop) :=
  tooled (trueTools w t) (.start _, ()) (P.serve (blankHost U N key) (({}, {}, {}), {}, False))
/-- The same host, with the record of attempts that are left out. -/
def cutHost : (x : Y.Calls C) → X.State × Y.Track × Prop × Cut → Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State × Y.Track × Prop × Cut) :=
  let play (x : X.Move) (s : X.State) : Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State) := lift (lift (move C U.1 N key x s))
  fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Oracle.Val) (.inl (.inl (.inl z)))))
  | .inr (.inl x), (s, T, broken, D) => (fun r => (r.1, r.2, T, broken, leaving (Y := Y) (C := C) D (.inr (.inl x)))) <$> shownMoved Y play x s
  | .inr (.inr x), (s, T, broken, D) => do
    let D := leaving D (.inr (.inr x))
    let (r, T, passed) ← running U (unnamed s.1 D) ((blanked (opened s)).less X D) T x
    passed.elim (pure (r, s, T, broken, D)) fun y => (fun t => (r, t.2, T, broken ∨ BreaksRead s D y.2.1 y.2.2, D)) <$> play (.pass y.1 y.2.1 y.2.2.first.2) s
theorem cut_eq {D : Cut} (h : Bare D) (x : Y.Calls C) (s : X.State × Y.Track × Prop) :
    cutHost U N key x (s.1, s.2.1, s.2.2, D) = (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2, leaving D x)) <$> blankHost U N key x s := by
  obtain ⟨s, T, br⟩ := s
  rcases x with z | x | x
  · simp only [cutHost, blankHost, Functor.map_map]; rfl
  · simp only [cutHost, blankHost, Functor.map_map]
  have k := (h.leaving (Y := Y) (C := C) (.inr (.inr x)) nofun).kept (X := X)
  have e₁ : unnamed s.1 (leaving (Y := Y) (C := C) D (.inr (.inr x))) = s.1 := by
    unfold unnamed
    congr 1
    funext y
    split
    · exact if_neg (k _)
    · rfl
  have e₂ (v : Under) : v.less X (leaving (Y := Y) (C := C) D (.inr (.inr x))) = v := by simp only [Under.less, if_neg (k _)]
  have e₃ : BreaksRead (Y := Y) s (leaving (Y := Y) (C := C) D (.inr (.inr x))) = Breaks s := by
    funext b u
    simp only [BreaksRead, Breaks, k, not_false_eq_true, true_and]
  simp only [cutHost, blankHost, e₁, e₂, e₃, _root_.map_bind]
  refine congrArg _ (funext ?_)
  rintro ⟨r, T', _ | y⟩
  · rfl
  · simp only [Option.elim, Functor.map_map]
/-- An adversary that answers the move `pass` itself meets the host with no such record. -/
theorem cut_serve {α : Type} (P : Y.Player C α) (s : X.State × Y.Track × Prop) {D : Cut} (h : Bare D) :
    (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1)) <$> (P.via unpassed).serve (cutHost U N key) (s.1, s.2.1, s.2.2, D) = P.serve (blankHost U N key) s := by
  induction P using Prog.induction_do generalizing s D with
  | hp a => rfl
  | hs γ l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih _ s h]
  | hc x k ih =>
    rw [via_bind, via_call, serve_seq, serve_seq, serve_call, _root_.map_bind]
    rcases unpassed_cases x with ⟨j, b, K, rfl⟩ | ⟨no, e⟩
    · exact ih () s h
    · rw [e, serve_call, cut_eq U N key h, bind_map_left]
      exact congrArg _ (funext fun r => ih r.1 r.2 (h.leaving x no))
end Game
variable {β α : Type} {U : Sets p.Party p.f} {N : ℕ} {key : Key} {g : Run.Base X β}

theorem agree {s : X.State} {br : Prop} {D : Cut} {P : Pub Y C} (h : Inv key s br D P) : Agree Run.blank (unnamed s.1 D) (unnamed s.1 D) ((blanked (opened s)).less X D) P :=
  ⟨rfl, rfl, h.agree_blank.3, h.agree_blank.4⟩
theorem one_step (hX : Parted X) (hR : Reads Y C U) (x : Y.Calls C) (a : All Y C β) (h : Holds key a) (ψ) :
    mean (under (machine g) (cutHost U N key) x (trueOf a)) ψ = mean (Shown.whole U Run.blank key N g x a) fun r => ψ (r.1, trueOf r.2) := by
  obtain ⟨⟨⟨s, t⟩, br, D⟩, P, S⟩ := a
  have h' := h.leave hX x
  rcases x with z | x | x
  · rw [whole_hash]
    simp only [under, cutHost, trueOf, mean_map, mean_lawWith_map, law_lift, lawWith_call]
  · rcases moved_cases Y x with ⟨j, b, K, rfl⟩ | ⟨y, f, -, e⟩
    · rw [whole_pass]
      simp only [under, cutHost, trueOf, shownMoved, mean_map, mean_lawWith_map, mean_lawWith_pure]
    · rw [whole_move (e := e)]
      simp only [under, cutHost, trueOf, e, mean_map, mean_lawWith_map, law_lift]
  · rw [whole_turn]
    simp only [under, cutHost, trueOf, mean_map, mean_lawWith_seq]
    refine (running_mean g S hR (agree h') x t _).trans (mean_congr _ fun r _ => ?_)
    rcases r with ⟨⟨r, _ | y⟩, w⟩
    · exact mean_pure _ _
    · simp only [Option.elim, mean_lawWith_map, law_lift, mean_map]
/-- This host over the drawn tools is the inner game on blank values. -/
theorem folded (hX : Parted X) (P : Y.Player C α) (t : β) (φ : α → X.State → β → Prop → ℝ≥0∞) :
    mean (lawWith (machine g) (P.serve (cutHost U N key) (({}, {}, {}), {}, False, fun _ => none)) (t, {})) (fun r => φ r.1.1 r.1.2.1 r.2.1 r.2.2.Foul) =
      mean (lawWith (world U Run.blank) (Shown.caller U N key g P t) ({}, {})) fun r => φ r.1.1 r.1.2.1.1 r.1.2.1.2 r.2.2.Foul := by
  have hN := Run.noted X C
  have start := holds_start (Y := Y) (key := key) hN g U.1 t
  rw [mean_lawWith_serve, Shown.caller, mean_lawWith_serve]
  exact mean_abs (h := Shown.whole U Run.blank key N g) trueOf (Inv := Holds key) (whole_keeps hX hN) (one_step hX (by apply reads)) P start _

theorem calls_blank {P : Y.Player C α} {o : (Oracle X ⊕ Y.Extra C) ⊕ Y.Tool C → Bool} {o' : Y.Calls C → Bool} {n : ℕ} (hP : Law.Calls o' P n)
    (base : ∀ z, o (.inl (.inl z)) = false) (chain : ∀ z, o (.inl (.inr (.inl z))) = false) (words : ∀ c, o (.inr (.inl c)) = false)
    (h : ∀ x, Covers o (o' (.inr (.inr x))).toNat x) (s) : Law.Calls o (P.serve (cutHost U N key) s) n := by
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
theorem counted_blank {P : Y.Player C α} {h h' m : ℕ} (c : P.Calls h h' m) :
    Run.Counted (P.serve (cutHost U N key) (({}, {}, {}), {}, False, fun _ => none)) ⟨h', h', m, m, m⟩ := by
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

theorem tooled_map {γ τ Z : Type} {V : Z → Type} (h : (x : Y.Tool C) → τ → Y.Below C Z V (x.Reply × τ)) (s : τ) (f : α → γ) (c : Y.Over C Z V α) :
    Course.tooled h s (f <$> c) = f <$> Course.tooled h s c := by
  rw [Course.tooled, Course.tooled, ← aside_map, serve_map, Functor.map_map, Functor.map_map]
/-- From the true values to blank values, under true tools on both sides. -/
theorem hop (hX : Parted X) (fit : Fit Y C U) (t : β) (P₀ : Y.Player C α) {h h' m : ℕ} (calls : Player.Calls (P₀.via unpassed) h h' m) (F : α × X.State × β → ℝ≥0∞) (le : ∀ r, F r ≤ 1) :
    mean (lawWith g (shownRan U N key (P₀.via unpassed)) t) (fun r => if r.1.2.2.2.1 then 1 else F (r.1.1, r.1.2.1, r.2)) ≤
      mean ((wordStreams (Y.words C)).bind fun w₁ => (tallyStreams (Y.tallying C)).bind fun w₂ => lawWith g (blankOn U N key P₀ w₁ w₂) t)
        (fun r => F (r.1.1, r.1.2.1, r.2)) + (.ofReal (Y.price C h' m) + .ofReal (Y.price C h' m)) := by
  have cut := cut_serve U N key P₀ (({}, {}, {}), {}, False) (D := fun _ => none) fun _ _ => nofun
  have drop : mean ((wordStreams (Y.words C)).bind fun w₁ => (tallyStreams (Y.tallying C)).bind fun w₂ => lawWith g (blankOn U N key P₀ w₁ w₂) t) (fun r => F (r.1.1, r.1.2.1, r.2)) =
      mean ((wordStreams (Y.words C)).bind fun w₁ => (tallyStreams (Y.tallying C)).bind fun w₂ => lawWith g (tooled (trueTools w₁ w₂) (.start _, ())
        ((P₀.via unpassed).serve (cutHost U N key) (({}, {}, {}), {}, False, fun _ => none))) t) fun r => F (r.1.1, r.1.2.1, r.2) := by
    simp only [mean_bind, blankOn, ← cut, tooled_map, mean_lawWith_map]
  rw [drop]
  generalize P₀.via unpassed = P at calls ⊢
  have tal : Tallied Y C U := by apply tallied
  have rd : Reads Y C U := by apply reads
  have good := goodStep_of Y C U tal
  have bare := bared_of Y C U good (by apply Run.named) (by apply Run.sums) tal (spanned Y C U) (masked Y C U)
  have back : Shown.FoldBlank Y C U := by apply Shown.foldBlank_of hX (Run.noted X C) rd (by apply drawnLaw)
  have a := Shown.hosts_of (by apply toolsHop) Shown.counts (by apply Shown.foldTrue_of hX (Run.noted X C) rd) (inner_of good (brokenFooled Y C U) (rare Y C U) bare) back
    fit N key g t P calls F le
  have b := congrArg (mean · F) (back _ α N key g P t)
  simp only [mean_map] at b
  have c := folded (U := U) (N := N) (key := key) (g := g) hX P t fun a s t _ => F (a, s, t)
  have d := folded (U := U) (N := N) (key := key) (g := g) hX P t fun _ _ _ f => ind f
  have chains := (Shown.counts (U := U) _ α N key g P t h h' m calls).1
  have inv := lawWith_inv (h := world U Run.blank) (Inv := fun s => s.1.Clean → Good U Run.blank s.1 s.2)
    (fun c s hs r hr clean => ((good fit Run.blank).2 c s r hr).2 (hs (((good fit Run.blank).2 c s r hr).1 clean)) clean) (Shown.caller U N key g P t) (s := ({}, {}))
    fun _ => (good fit Run.blank).1
  have foul : mean (lawWith (world U Run.blank) (Shown.caller U N key g P t) ({}, {})) (fun r => ind r.2.2.Foul) ≤ _ :=
    (mean_mono _ fun r hr => ind_mono fun f => .inl fun clean => (inv r hr clean).fair f).trans (rare Y C U fit Run.blank _ _ _ chains)
  have e := turned_round _ (lawWith (machine g) (P.serve (cutHost U N key) (({}, {}, {}), {}, False, fun _ => none)) (t, {}))
    (fun r : (α × X.State × Y.Track × Prop × Cut) × β => F (r.1.1, r.1.2.1, r.2)) (fun r => F (r.1.1, r.1.2.1, r.2.1)) (fun r => r.2.2.Foul) _
    (fun _ => le _) (fun _ => le _) (toolsHop fit _ _ _ _ g _ t _ (fun r => 1 - F (r.1.1, r.1.2.1, r.2)) (counted_blank (U := U) (N := N) (key := key) calls) fun _ => tsub_le_self)
  refine a.trans ?_
  rw [← b, ← c, ← add_assoc]
  refine add_le_add (e.trans (add_le_add le_rfl ?_)) le_rfl
  rw [d]
  exact (add_le_add foul le_rfl).trans (price_ge fit.least h' m)

end RobustTables.Passes.Onward.Blanking
