import LargeTables.Witness.Controls.EngineStarts

/-! # Controls for the engine: Open with no mask -/
noncomputable section
namespace LargeTables.Witness.Controls
open Finset Function Classical Common SeedEngine LargeTables.Setting LargeTables.Proof
open scoped ENNReal

/-- The distance is at least the chance of an event that the other side never shows. -/
theorem far {α : Type} {p p' : PMF α} {E : α → Prop} {ε : ℝ} (h0 : 0 ≤ ε) (h : mean p (fun a => ind (¬ E a)) ≤ .ofReal ε) (h' : ∀ a ∈ p'.support, ¬ E a) :
    1 - ε ≤ statDist p p' := by
  have := le_statDist p p' {a | E a}
  rw [(PMF.toOuterMeasure_apply_eq_zero_iff p' {a | E a}).2 (Set.disjoint_left.2 h'), ENNReal.toReal_zero, sub_zero, ← compl_compl {a | E a}, toReal_event_compl] at this
  refine le_trans (sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal h0 ((mean_ind p fun a => ¬ E a).symm.trans_le h)) 1) this
theorem mean_real {G : Setting} {X : G.Profile} {α : Type} (A : Prog G.Call (Call.Ans G) α) (φ : α → ℝ≥0∞) {c}
    (h : ∀ t, mean (lawWith (host ∅ X) A ({ parties := { hid := t } }, fun _ => none)) (fun r => φ r.1) ≤ c) : mean ((real ∅ ∅ X).law A) φ ≤ c := by
  rw [Env.mean_law]
  refine mean_le _ fun s hs => ?_
  obtain ⟨t, -, hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hT
  exact h t
theorem given_prog {P : G₁.Program} (h₀ : P.role () false = .stored ()) (h₁ : P.role () true = .kept 2) (h₂ : (P.shape () false).used = univ) (ρ x) :
    P.given default (Store.put (G := G₁) (fun _ _ => none) () () 1) (fun _ _ _ => none) ρ x = some (one₁ ρ x) := by
  cases x
  · rw [Program.given, show P.role ρ false = _ from h₀]; exact (if_pos h₂.symm).trans (congrArg (Option.map (· 0)) stored_one)
  · rw [Program.given, show P.role ρ true = _ from h₁]; rfl
theorem load_small {P : G₁.Program} (h : P.load ≤ 1 / Common.q ^ 11) : 15 * P.load ≤ 1 / 1000 := by norm_num [Common.q] at h ⊢; linarith

def zeros : G₁.Held () → Prop := fun _ => False
theorem pair_inj : Injective fun z : G₁.Row () => ((.inl (convRow z), none) : G₁.A × Option G₁.B) :=
  fun _ _ h => LeftInverse.injective convRow_convRow (Sum.inl.inj (congrArg Prod.fst h))
theorem form_inj : Injective fun x : G₁.Held () × Bool => ((.inr (conv x.1, x.2), none) : G₁.A × Option G₁.B) :=
  fun _ _ h => have := Prod.mk.inj (Sum.inr.inj (congrArg Prod.fst h)); Prod.ext (LeftInverse.injective conv_conv this.1) this.2
theorem shifts_of {P : G₁.Program} (hd : P.draft = fun _ _ => reading zeros) (hl : P.list = 0) (hr : () ∈ P.rings) : P.Shifts ∅ := by
  intro _ d δ _ hw
  refine ⟨fun _ x => (d 0).1 () (conv x), fun k h => absurd (disjoint_empty_right _) h, fun j => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim ..
  rw [hd, hl]
  refine ⟨rfl, fun ρ => ⟨fun x hx => (if_neg not_false).trans (congrArg ((d 0).1 ()) (conv_conv x)), fun t ht => ?_, fun l => l.elim⟩⟩
  cases t with
  | opened t => exact ((extend_one _ _).symm.trans ((hw ()).2.2.2.2.2 hr t 0)).symm
  | prog t => exact t.elim
  | square l => exact l.elim

/-- Laid, where the entries of x₀ and y₀ may lie outside the blocks. -/
def NoMasks {G : Setting} (P : G.Program) (ρ : G.Rg) : Prop := let n := (P.blocks ρ).prod
  P.atX ρ ≠ P.atY ρ ∧ P.lead ρ (P.atX ρ) = none ∧ P.lead ρ (P.atY ρ) = none ∧
  ∀ y z i t, (P.row y z)[i]? = some t → P.entry ρ z i < n ∧ P.entry ρ z i ≠ P.atX ρ ∧ P.entry ρ z i ≠ P.atY ρ ∧
    ∃ t', ((P.lead ρ (P.entry ρ z i)).bind fun z' => (P.row y z'.1)[z'.2]?) = some t' ∧ t'.2.2.2 = t.2.2.2
/-- A value with the stored wire as its right factor. -/
def flipped : Bool → Option (List (G₁.V () × G₁.Pos () × G₁.Term ())) | false => some [(1, (0, ()), .prod ⟨[], 1⟩ ⟨[(1, false)], 0⟩)] | true => none
/-- Two entries in two blocks, and the masks outside. -/
def bare : G₁.Program := { prog (.kept 2) ⟨univ, 0⟩ flipped (reading zeros) 0 with
  blocks _ := [2], entry _ _ i := i, lead _ n := if n < 2 then some (.value false, n) else none, atX _ := 2, atY _ := 3 }
theorem short_bare : Short bare := ⟨rfl, rfl, rfl, fun _ => rfl, le_rfl⟩
theorem row_bare (y) : bare.row (ρ := ()) y (.value false) = [(-K.lane (), 0, y () (.prog true), 1), ((1 : Fq) • K.lane (), 0, 1, y () (.prog false))] := by
  simp [bare, prog, Program.row, flipped, Program.reads, Term.factors, Line.at]
theorem open_bare (y v e ζ d) (hd : d.2.1 () = 0) : bare.openTerm y [v, (.level e, ζ)] d () =
    lag K.node 2 0 (ζ ()).2 • 1 + lag K.node 2 1 (ζ ()).2 • K.right (y () (.prog false)) := by
  have Y (n) (hn : n < 2) (c) : (bare.first () y c).Y n = (((bare.row (ρ := ()) y (.value false))[n]?).map fun t => K.right t.2.2.2).getD 0 := by
    simp only [Program.first]; rw [if_neg (show n ≠ bare.atY () by show n ≠ 3; omega), add_zero, show bare.lead () n = some (.value false, n) from if_pos hn]; rfl
  have r : K.right 1 = 1 := rfl
  simp [Program.openTerm, short_bare.mem, Program.final, show bare.blocks () = [2] from rfl, Program.folded, Kind.fold, sum_range_succ, Y, row_bare, hd, Kind.join,
    Seen.coins, r]
theorem lag_sum (z : K.Λ) : lag K.node 2 0 z + lag K.node 2 1 z = 1 := by
  obtain ⟨u, hu⟩ := K.nodes 0 (by norm_num) 1 (by norm_num) (by norm_num)
  have e : K.node 1 - K.node 0 = (-u : K.Λˣ) := by rw [Units.val_neg, hu]; ring
  rw [lag, lag, show (range 2).erase 0 = {1} by decide, show (range 2).erase 1 = {0} by decide, prod_singleton, prod_singleton, e, ← hu, Ring.inverse_unit,
    Ring.inverse_unit, inv_neg, Units.val_neg]
  linear_combination (-(u⁻¹ : K.Λˣ) : K.Λ) * hu + u.mul_inv
theorem lag_ne (z : K.Λ) (h : ¬ Meets K.node z) : lag K.node 2 0 z ≠ 1 := fun e => by
  have : lag K.node 2 1 z = 0 := by have := lag_sum z; rw [e] at this; simpa using this
  rw [lag, show (range 2).erase 1 = {0} by decide, prod_singleton] at this
  have u : IsUnit (z - K.node 0) := by by_contra n; exact h ⟨0, by norm_num, n⟩
  exact (u.mul (K.nodes 1 (by norm_num) 0 (by norm_num) (by norm_num)).ringInverse).ne_zero this
theorem good_bare : GoodBut bare (fun _ => bare.ValueOk) (NoMasks bare) where
  depth := le_rfl
  wires ρ x := by cases x <;> exact ⟨by simp [bare, prog], fun _ => mem_univ _, by simp [bare, prog]⟩
  values ρ v u h := by
    cases v <;> cases h
    refine ⟨rfl, mem_univ _, (Ring.mem_whole _).2 (by simp), fun v' u' h _ => ?_, fun t m => ?_, nofun⟩
    · cases v' <;> cases h; exact (if_pos rfl).symm
    · cases List.mem_singleton.1 m; simp [Program.Reads, bare, prog, Program.round]
  covers _ t := t.elim
  lifts _ l := l.elim
  checks ρ _ := ⟨by simp [bare], le_rfl, by simp [bare], ⟨by simp [bare], rfl, rfl, fun y z i t h => by
    cases z with
    | value v =>
      cases v
      · have hi : i < 2 := by have := (List.getElem?_eq_some_iff.1 h).1; rwa [show bare.row (ρ := ()) y (.value false) = _ from row_bare y] at this
        exact ⟨hi, by show i ≠ 2; omega, by show i ≠ 3; omega, t, (congrArg (Option.bind · _) (if_pos hi)).trans h, rfl⟩
      · simp [Program.row, bare, prog, flipped] at h
    | guard x g =>
      rw [Program.row, if_pos (.inr (by cases x <;> first | rfl | (rename_i x; first | exact x.elim | (cases x <;> rfl))))] at h; simp at h
    | square l _ => exact l.elim
    | inverse l _ => exact l.elim
    | bits _ l _ _ => exact l.elim
    | further e => exact e.elim⟩, separates_of _ _ pair_inj form_inj (fun _ => rfl) fun _ => rfl⟩
/-- The run up to Open. -/
def toOpen : Prog G₁.Call (Call.Ans G₁) G₁.Sent := opening (Classical.arbitrary _) () () 1 id (fun _ => 0) >>= fun m => backs 3 m >>= pure
theorem toOpen_bound : (⟨0, 6, 1, 1⟩ : Setting.Counts).Bound toOpen := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [toOpen, opening, peek, backs, call, Prog.Calls, bind, Prog.bind, pure, SeedEngine.Setting.Few, Call.taken]
  iterate 3 simp
  intro _ _ _ b _ _ _ _ _
  rcases b with _ | b <;> simp
/-- **Control.** The masks x₀ and y₀ are needed. If they lie outside the blocks, Open shows the folded right factors, and so a stored value. -/
theorem needs_last_masks : ¬ RealizesUnder fun _ P C' η => GoodBut P (fun _ => P.ValueOk) (NoMasks P) ∧ P.Shifts C' ∧ P.load ≤ η := fun h => by
  have ld : bare.load ≤ 1 / Common.q ^ 11 := load_prog (.kept 2) ⟨univ, 0⟩ flipped (reading zeros) 0 fun _ _ => 2
  have := h G₁ ∅ ∅ (fun a => some ⟨bare, fun _ => a⟩) _ ok₁ subset_rfl rfl (fun _ _ e => by
    cases e; exact ⟨good_bare, shifts_of rfl rfl (mem_univ _), ld⟩)
    (by norm_num [Common.q]) _ toOpen _ toOpen_bound
  have g := given_prog (P := bare) rfl rfl rfl
  refine absurd ((far (E := fun m : G₁.Sent => ∃ a y o, m = .form a y o ∧ o () = 1) (ε := 15 * bare.load)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity)) (mean_real _ _ fun t₁ => ?_) fun m hm => ?_).trans (this.trans (bound_small (by norm_num))))
    (by have := load_small ld; linarith)
  · rw [toOpen, mean_lawWith_seq]
    refine mean_le _ fun r hr => ?_
    obtain ⟨t, rid, n, e, hs, hT⟩ := opening_real short_bare (fun _ => rfl) g t₁ r hr
    rw [e]
    refine three_le short_bare hs hT _ _ (fun _ => ind_le_one _) fun s' T' v e ζ now c _ _ _ => ?_
    obtain ⟨y, m, -⟩ := take_form short_bare t rid 0 one₁ _ now n c [v, (.level e, ζ)]
    rw [mean_lawWith_pure]
    refine ind_neg (not_not.2 ⟨_, _, _, m, ?_⟩)
    rw [open_bare _ _ _ _ _ rfl]
    exact (add_smul _ _ (1 : K.Wide)).symm.trans (by rw [lag_sum, one_smul])
  · obtain ⟨t₁, r, hr, rfl⟩ := mem_ideal hm
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨t, rid, n, sl, e, hs⟩ := opening_ideal short_bare (fun _ => rfl) (fun ρ x => by rw [g]; rfl) t₁ x hx
    have lv (k v now c) : (at' bare rid 0 0 k sl v now n c).levels = 4 := rfl
    have stop {k s u} (o : Over s) (hr : r ∈ (lawWith (high ∅ fun a => some ⟨bare, fun _ => a⟩) (backs k .stop) (s, u)).support) :
        ¬ ∃ a y o, r.1 = .form a y o ∧ o () = 1 := by rw [over_backs k o u r hr]; nofun
    rw [bind_pure, e] at hr
    simp only [backs, lawWith_call_seq, PMF.mem_support_bind_iff] at hr
    obtain ⟨r₁, h₁, r₂, h₂, r₃, h₃, hr⟩ := hr
    rcases high_step hs (take_notes short_bare t rid 0 0 sl rid n 0) (by rintro a _ ⟨⟩; exact ⟨rfl, by rw [lv]; simp [at']⟩) _ r₁ h₁ with ⟨_, _, _, ⟨⟩⟩ | ⟨a, _, ⟨⟩, e₁, s₁⟩
    obtain ⟨l, -, hq⟩ := take_level short_bare t rid 0 0 sl a.1 n 0 (.notes fun _ => n, a.2)
    rw [e₁] at h₂
    rcases high_step s₁ hq (by intro a L' k; split_ifs at k; cases k; exact ⟨rfl, by rw [lv]; simp [at']⟩) _ r₂ h₂ with ⟨e₂, o, -⟩ | ⟨b, _, k, e₂, s₂⟩
    · exact stop (k := 1) (u := r₂.2.2) o (by simp only [backs, lawWith_call_seq, PMF.mem_support_bind_iff]; exact ⟨r₃, e₂ ▸ h₃, hr⟩)
    split_ifs at k with m; cases k
    rw [e₂] at h₃
    rcases high_step s₂ (take_echo short_bare t rid 0 0 sl b.1 n 0 _) (by rintro a _ ⟨⟩; exact ⟨rfl, by rw [lv]; simp [at']⟩) _ r₃ h₃ with ⟨_, _, _, ⟨⟩⟩ | ⟨c, _, ⟨⟩, e₃, -⟩
    obtain ⟨y, f, -⟩ := take_form short_bare t rid 0 0 sl b.1 n c [(.notes fun _ => n, a.2), (.level l, b.2)]
    rw [mem_lawWith_pure.1 hr, e₃, f]
    rintro ⟨_, _, _, ⟨⟩, w⟩
    replace w : lag K.node 2 0 (b.2 ()).2 • 1 + lag K.node 2 1 (b.2 ()).2 • K.right 0 = 1 := (open_bare _ _ _ _ _ rfl).symm.trans w
    rw [K.right_zero, smul_zero, add_zero] at w
    have := congrArg (fun z => K.T (K.eps * z)) w
    simp only [K.smul_eq, mul_one, K.T_eps_left, K.T_eps] at this
    exact lag_ne _ m this

end LargeTables.Witness.Controls
