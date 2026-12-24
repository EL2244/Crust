import RobustTools.Proof.BatchToStrictLike
import SeedEngine.Proof.CheckRing
/-! Strict tallies and locks: the counts, the two steps, and the layer as a core that is marked. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues)
open SeedEngine.Setting Extra
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace Strict
variable {G : Setting} [G.Chosen] {E : Extra G} {τ α : Type} {X : G.Profile} {M : G.Program → G.Matching}
  {k : GoalCore E (Ask₁ E) (Ans₁ E) τ} {bad : τ → Prop}

/-! ## Counts -/

/-- The program calls no hash for tallies or locks. -/
abbrev Quiet {β : Type} (p : Prog (Ask₁ E) (Ans₁ E) β) : Prop := p.Calls Sum.isRight 0
variable (k) in
structure Silent : Prop where
  (fix : ∀ a b x, Quiet (k.fix a b x)) (draw : ∀ i x, Quiet (k.draw i x)) (start : ∀ i a b x, Quiet (k.start i a b x))
  (go : ∀ i n x, Quiet (k.go i n x)) (reply : ∀ i n e x, Quiet (k.reply i n e x)) (goal : ∀ r l s i n c u x, Quiet (k.goal r l s i n c u x))
  (finish : ∀ i n x, Quiet (k.finish i n x)) (result : ∀ i n x, Quiet (k.result i n x)) (shows : ∀ r s i n u x, Quiet (k.shows r s i n u x))

theorem Quiet.down {β : Type} {p : Prog (Ask₁ E) (Ans₁ E) β} (h : Quiet p) {o : Acts E → Bool} (ho : ∀ c, o (.inl c) = false) (n : ℕ) :
    (p.via down).Calls o n := by
  induction p with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih =>
    rcases x with c | z
    · refine ⟨by simp [ho], fun r => ?_⟩
      rw [ho]; exact ih r (h.2 r)
    · exact absurd h.1 (by simp)

theorem acts_calls (hk : Silent k) {o : Acts E → Bool} {o' : E.Call → Bool} (h₀ : ∀ c, o (.inl c) = false)
    (h₁ : ∀ z, o (.inr (.inl (.hash z))) → o' (.inl (.inr (.inl z)))) (h₂ : ∀ z, o (.inr (.inr (.hash z))) → o' (.inl (.inr (.inr z))))
    (h₃ : ∀ κ j a y, o (.inr (.inl (.commit κ j a y))) → (∀ i x z, o' (.inr (.start i x z))) ∧ ∀ i n e, o' (.inr (.reply i n e)))
    (h₄ : ∀ κ j ρ, o (.inr (.inl (.root κ j ρ))) → ∀ i n, o' (.inr (.root i n ρ)))
    (h₅ : ∀ κ j l, o (.inr (.inl (.list κ j l))) → ∀ i n, o' (.inr (.list i n l)))
    (h₆ : ∀ b, o (.inr (.inl (.free b))) = false) (h₇ : ∀ κ j, o (.inr (.inl (.give κ j))) = false)
    (h₈ : ∀ x j, o (.inr (.inr (.note x j))) = false) (h₉ : ∀ x j, o (.inr (.inr (.lock x j))) = false)
    (hₐ : ∀ x P y z, o (.inr (.inr (.test x P y z))) → ∀ i n, o' (.inr (.ready i n z)))
    {A : Prog E.Call (Call.Ans E) α} {n : ℕ} (hA : A.Calls o' n) (s : Shade E τ) : (A.serve (acts X k) s).Calls o n := by
  have le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
  have com (s : Shade E τ) (i n c u) {b : Bool} (h : ∀ κ j a y, o (.inr (.inl (.commit κ j a y))) → b) :
      (commitsC X k s i n c u).Calls o b.toNat := by
    simp only [commitsC]
    exact .ite (.bind_le ((hk.goal ..).down h₀ 0) (fun _ => ⟨le (h _ _ _ _), fun _ => trivial⟩) (zero_add _).le) trivial
  have := Prog.Calls.serve (o' := o) (k := 1) (h := acts X k) (fun c s => ?_) hA s
  · simpa only [one_mul] using this
  rw [one_mul]
  rcases c with (z | z | z) | ask
  · exact ⟨by simp [h₀], fun _ => trivial⟩
  · exact ⟨le (h₁ z), fun _ => trivial⟩
  · exact ⟨le (h₂ z), fun _ => trivial⟩
  have run {i n m} {f : Course G → Code E (E.Answer × Shade E τ)} (hf : ∀ u, (f u).Calls o m) :
      ((s.runs i n).elim (pure (Answer.refused, s)) f).Calls o m := by
    cases s.runs i n
    · trivial
    · exact hf _
  cases ask with
  | fix => exact .map ((hk.fix ..).down h₀ _)
  | draw => exact .map ((hk.draw ..).down h₀ _)
  | result => exact .map ((hk.result ..).down h₀ _)
  | start i name priv =>
    refine .bind_le ((hk.start ..).down h₀ 0) (fun ⟨y, x⟩ => ?_) (zero_add _).le
    rcases y with _ | ⟨n, r, rid⟩
    · trivial
    · exact .map (com _ _ _ _ _ fun κ j a y h => (h₃ κ j a y h).1 _ _ _)
  | root => exact run fun u => .ite ⟨le fun h => h₄ _ _ _ h _ _, fun _ => trivial⟩ trivial
  | list =>
    refine run fun u => .ite ⟨le fun h => h₅ _ _ _ h _ _, fun _ => .ite trivial (.ite trivial (.ite ⟨by simp [h₉], fun _ => trivial⟩ ?_))⟩ trivial
    exact .bind_le (.call_zero (h₈ _ _) 0) (fun _ => .bind_le ((hk.go ..).down h₀ 0) (fun _ => .pure _ 0) le_rfl) (Nat.zero_le _)
  | reply =>
    refine run fun u => .ite (.ite trivial (.bind_le ((hk.reply ..).down h₀ 0) (fun ⟨y, x⟩ => ?_) (zero_add _).le)) trivial
    rcases y with _ | ⟨v, _ | w⟩
    · trivial
    · exact .map (com _ _ _ _ _ fun κ j a y h => (h₃ κ j a y h).2 _ _ _)
    · trivial
  | ready => exact run fun u => .ite ⟨le fun h => hₐ _ _ _ _ h _ _, fun _ => .ite (.map ((hk.finish ..).down h₀ _)) trivial⟩ trivial
  | «open» => exact run fun u => .ite ⟨by simp [h₆], fun _ => .map ((hk.shows ..).down h₀ _)⟩ trivial
  | pads => exact run fun u => .ite trivial trivial
  | entry => exact run fun u => .ite ⟨by simp [h₇], fun _ => trivial⟩ trivial

/-! ## The three hosts -/

abbrev tallyHost (E : Extra G) (a : Prop) := under (ro fun _ : E.commits.Hash => unif G.Dg) (Committing.steps (S := E.commits) a)
abbrev latchHost (E : Extra G) (b : Prop) := under (ro fun _ : E.locks.Hash => unif G.Dg) (Locking.steps (S := E.locks) b)
abbrev three (X : G.Profile) (M : G.Program → G.Matching) (a b : Prop) :=
  Lock.beside (peeked X M E.entry) (Lock.beside (tallyHost E a) (latchHost E b))

theorem ro_part {Z Z' D : Type} (ν : PMF D) (e : Z → Z') (he : Injective e) (z : Z) (T : Tab fun _ : Z' => D) :
    (ro (fun _ => ν) (e z) T).map (fun r => (r.1, r.2 ∘ e)) = ro (fun _ => ν) z (T ∘ e) := by
  cases h : T (e z) with
  | some v => rw [ro_some _ h, ro_some _ (show (T ∘ e) z = some v from h), PMF.pure_map]
  | none =>
    rw [ro_none _ h, ro_none _ (show (T ∘ e) z = none from h), PMF.map_comp]
    exact congrArg (PMF.map · ν) (funext fun v => congrArg (v, ·) (update_comp_eq_of_injective T he z _))
theorem ro_rest {Z Z' D : Type} (ν : PMF D) (e : Z → Z') (y : Z') (hy : ∀ z, e z ≠ y) (T : Tab fun _ : Z' => D) :
    ∀ r ∈ (ro (fun _ => ν) y T).support, r.2 ∘ e = T ∘ e := fun r hr => by
  rw [(mem_ro _ hr).1]
  exact update_comp_eq_of_forall_ne _ _ hy

/-- A program over one part of the hash. -/
theorem part_law {Z Y β : Type} (e : Z → E.Hash) (e' : Y → E.Hash) (he : Injective e) (hy : ∀ z y, e' y ≠ e z) (p : Prog Z (fun _ => G.Dg) β)
    (ρ : RS G) (T : Tb₁ E) (φ : β → RS G → (Z → Option G.Dg) → (Y → Option G.Dg) → ℝ≥0∞) :
    mean (lawWith (below X M) (p.via fun z => hash₁ (e z)) (ρ, T)) (fun r => φ r.1 r.2.1 (r.2.2 ∘ e) (r.2.2 ∘ e')) =
      mean (lawWith (ro fun _ => unif G.Dg) p (T ∘ e)) fun r => φ r.1 ρ r.2 (T ∘ e') := by
  induction p using Prog.induction_do generalizing T with
  | hp a => simp only [via_pure, mean_lawWith_pure]
  | hs γ l f ih => simp only [via_bind, via_sample, mean_lawWith_sample_seq, ih]
  | hc z f ih =>
    simp only [via_bind, via_call, hash₁, mean_lawWith_call_seq, below, Lock.beside, mean_map]
    rw [← ro_part _ e he, mean_map]
    refine mean_congr _ fun r hr => ?_
    rw [← ro_rest _ e' _ (hy z) T r hr]
    exact ih r.1 r.2

theorem mean_three (a b : Prop) {β : Type} (p : Code E β) (t l ρ) (T : Tb₁ E) (φ : β → ℝ≥0∞) :
    mean (lawWith (below X M) (p.serve (inner a b) (t, l)) (ρ, T)) (fun r => φ r.1.1) =
      mean (lawWith (three X M a b) p (ρ, (t, T ∘ .inl), (l, T ∘ .inr))) fun r => φ r.1 := by
  rw [mean_lawWith_serve _ _ _ _ _ fun r => φ r.1.1, ← lawWith_abs
    (fun u : (E.commits.State × E.locks.State) × RS G × Tb₁ E => (u.2.1, (u.1.1, u.2.2 ∘ Sum.inl), (u.1.2, u.2.2 ∘ Sum.inr))) ?_ p ((t, l), ρ, T),
    mean_map]
  rintro (c | x | x) ⟨⟨t, l⟩, ρ, T⟩ <;> refine ext_mean fun g => ?_
  · simp only [under, inner, Lock.beside, below, mean_map, mean_lawWith_map, lawWith_call]
  · simp only [under, inner, Lock.beside, mean_map, mean_lawWith_map]
    exact part_law .inl .inr Sum.inl_injective (fun _ _ => nofun) (Committing.steps a x t) ρ T fun y ρ T T' => g (y.1, ρ, (y.2, T), (l, T'))
  · simp only [under, inner, Lock.beside, mean_map, mean_lawWith_map]
    exact part_law .inr .inl Sum.inr_injective (fun _ _ => nofun) (Locking.steps b x l) ρ T fun y ρ T T' => g (y.1, ρ, (t, T'), (y.2, T))

/-- The value of the caller against the three hosts. -/
def value (k : GoalCore E (Ask₁ E) (Ans₁ E) τ) (bad : τ → Prop) (a b : Prop) (A : Prog E.Call (Call.Ans E) α) (g : α → ℝ≥0∞) (x : τ) (ρ : RS G) :
    ℝ≥0∞ := mean (lawWith (three X M a b) (A.serve (acts X k) (shade (Mem.start, x)).1) (ρ, (.start _, fun _ => none), (.start _, fun _ => none)))
      fun r => if bad r.1.2.x then 1 else g r.1.1

theorem value_eq (hk : Marked k bad) (b : Prop) (A : Prog E.Call (Call.Ans E) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (x : τ) (ρ : RS G) :
    mean (lawWith (hostOf X M (k.core X) b) A ((.start, x), ρ, fun _ => none)) (fun r => if bad r.2.1.2 then 1 else g r.1) =
      value (X := X) (M := M) k bad b b A g x ρ := by
  have e : value (X := X) (M := M) k bad b b A g x ρ = mean (lawWith (under (below X M) fun c (s : Side E τ) => served b b (acts X k c s.1) s.2) A
      (shade (Mem.start, x), ρ, fun _ => none)) fun r => if bad r.2.1.1.x then 1 else g r.1 := by
    refine (mean_three b b (A.serve (acts X k) _) (.start _) (.start _) ρ (fun _ => none) fun r => if bad r.2.x then 1 else g r.1).symm.trans ?_
    rw [serve_serve_pair, mean_lawWith_map]
    exact mean_lawWith_serve _ _ _ _ _ fun r : (α × Side E τ) × _ => if bad r.1.2.1.x then 1 else g r.1.1
  have stay (c : E.Call) (s : Side E τ) (h : bad s.1.x) : Leaves (fun r => bad r.2.1.x) (served b b (acts X k c s.1) s.2) :=
    ends_map (ends_serve (acts_stay hk c s.1 h) _ _) fun _ h => h
  rw [e]
  refine le_antisymm (served_le (below X M) (bad := fun s : E.Mem × τ => bad s.2) (bad' := fun s : Side E τ => bad s.1.x)
    (Rel := fun s t => t = shade s) (fun c s t e => e ▸ front_like hk b c s) stay (fun s t e h => e ▸ h) A hg rfl _)
    (served_le (below X M) (bad' := fun s : E.Mem × τ => bad s.2) (bad := fun s : Side E τ => bad s.1.x) (Rel := fun t s => t = shade s)
      (fun c t s e => ?_) (front_stay hk b) (fun t s e h => by subst e; exact h) A hg rfl _)
  subst e
  have := (front_like (X := X) hk b c s).symm
  generalize served b b _ _ = p, Extra.front X _ _ _ b c s = p' at this ⊢
  induction this with
  | ret r => exact .ret ⟨r.1.symm, r.2⟩
  | bad a b => exact .bad a b
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih

theorem commit_counts (hq : Silent k) {A : Prog E.Call (Call.Ans E) α} {N : Extra.Counts} (hN : N.Bound A) (s : Shade E τ) {σ σ' : Type} (h) (h')
    (u : σ × σ') : Committing.Counts.Bound ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩ ((A.serve (acts X k) s).serve (outer₁ h h') u) := by
  obtain ⟨-, n₁, n₂, -, -, n₄, n₅, n₆, n₇, -⟩ := hN
  have no {p : Prop} (h : false = true) : p := nomatch h
  refine ⟨calls_outer₁ _ _ (acts_calls hq (fun _ => rfl) ?_ (fun _ => no) (fun _ _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => no) n₁ _) _,
    calls_outer₁ _ _ (acts_calls hq (fun _ => rfl) ?_ (fun _ => no) (fun _ _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => no) n₂ _) _,
    calls_outer₁ _ _ (acts_calls hq (fun _ => rfl) ?_ (fun _ => no) (fun _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) (fun _ _ _ => no)
      (fun _ _ _ => no) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => no) (n₄.or n₇) _) _,
    calls_outer₁ _ _ (acts_calls hq (fun _ => rfl) ?_ (fun _ => no) (fun _ _ _ _ => no) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => no) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => no) n₅ _) _,
    calls_outer₁ _ _ (acts_calls hq (fun _ => rfl) ?_ (fun _ => no) (fun _ _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ _ _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => no) n₆ _) _⟩
  all_goals intro z; cases z <;> first | exact fun _ => rfl | exact no

theorem lock_counts (hq : Silent k) {A : Prog E.Call (Call.Ans E) α} {N : Extra.Counts} (hN : N.Bound A) (s : Shade E τ) {σ σ' : Type} (h) (h')
    (u : σ × σ') : ((A.serve (acts X k) s).serve (outer₂ h h') u).Calls (fun | .hash _ => true | _ => false) N.latches ∧
      ((A.serve (acts X k) s).serve (outer₂ h h') u).Calls (fun | .test .. => true | _ => false) N.readies := by
  obtain ⟨-, -, -, n₃, -, -, -, -, -, n₈, -⟩ := hN
  have no {p : Prop} (h : false = true) : p := nomatch h
  exact ⟨calls_outer₂ _ _ (acts_calls hq (fun _ => rfl) (fun _ => no) (fun _ _ => rfl) (fun _ _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => no) n₃ _) _,
    calls_outer₂ _ _ (acts_calls hq (fun _ => rfl) (fun _ => no) (fun _ => no) (fun _ _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) n₈ _) _⟩

theorem strict_le (hk : Marked k bad) (hq : Silent k) (A : Prog E.Call (Call.Ans E) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) {N : Extra.Counts}
    (hN : N.Bound A) (x : τ) : worth₁ X M (k.core X) False x bad A g ≤ worth₁ X M (k.core X) True x bad A g +
      (E.commits.bound ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩ + E.locks.bound N.latches N.readies) := by
  rw [worth₁, worth₁, ← mean_add_const]
  refine mean_mono _ fun t _ => ?_
  rw [value_eq hk False A hg, value_eq hk True A hg, ← add_assoc, add_right_comm]
  set ρ : RS G := ((Batch.realFirst t, SeedEngine.Proof.Game.Tape.first), Aux.start)
  let p := A.serve (acts X k) (shade (Mem.start, x)).1
  let φ (r : α × Shade E τ) : ℝ≥0∞ := if bad r.2.x then 1 else g r.1
  have hφ (r) : φ r ≤ 1 := by simp only [φ]; split_ifs; exacts [le_rfl, hg _]
  have e₁ (a : Prop) : mean (E.commits.oracle.law ((p.serve (outer₁ (peeked X M E.entry) (latchHost E False)) (ρ, .start _, fun _ => none)).serve
      (Committing.steps a) (.start _))) (fun r => φ r.1.1) = value (X := X) (M := M) k bad a False A g x ρ := by
    rw [Env.mean_law]
    exact (mean_pure _ _).trans ((mean_lawWith_serve _ _ _ _ _ fun r : (((α × Shade E τ) × _) × _) × _ => φ r.1.1.1).trans
      (mean_outer₁ _ (tallyHost E a) _ p _ _ _ φ))
  have e₂ (b : Prop) : mean (E.locks.oracle.law ((p.serve (outer₂ (peeked X M E.entry) (tallyHost E True)) (ρ, .start _, fun _ => none)).serve
      (Locking.steps b) (.start _))) (fun r => φ r.1.1) = value (X := X) (M := M) k bad True b A g x ρ := by
    rw [Env.mean_law]
    exact (mean_pure _ _).trans ((mean_lawWith_serve _ _ _ _ _ fun r : (((α × Shade E τ) × _) × _) × _ => φ r.1.1.1).trans
      (mean_outer₂ _ _ (latchHost E b) p _ _ _ φ))
  refine (e₁ False).ge.trans ((commits _ _ _ _ _ (commit_counts hq hN _ _ _ _) (fun r : (α × Shade E τ) × _ => φ r.1) fun r => hφ _).trans
    (add_le_add ((e₁ True).le.trans ((e₂ False).ge.trans ?_)) le_rfl))
  rw [← e₂ True]
  have c := lock_counts (X := X) hq hN (shade (Mem.start, x)).1 (peeked X M E.entry) (tallyHost E True) (ρ, .start _, fun _ => none)
  exact locks _ _ _ _ _ _ (c.1.of_le fun a => by cases a <;> simp) (c.2.of_le fun a => by cases a <;> simp) (fun r : (α × Shade E τ) × _ => φ r.1) fun r => hφ _
end Strict
end RobustTools.Proof.Batch
