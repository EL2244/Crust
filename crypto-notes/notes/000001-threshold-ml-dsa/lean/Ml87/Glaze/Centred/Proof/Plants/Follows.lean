import Ml87.Glaze.Centred.Proof.Plants.FollowsStep
-- A copy of `Glaze.Centred.Proof.Plants.Follows` at the constants of ML-DSA-87.
/-! # The game over the ideal service is the caller over the first levels -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Follow
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Serves (Starts wired starts starts_add numbered_eq leaves_map leaves_all leaves_bind)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {test : ℕ → Pair → Prop}

/-! ## The two sides between moves -/
def runsOf (g : Real π D test) : Runs π Γ := fun i run => ((g.state i).1 run).1.map (·, ((g.state i).1 run).2)
abbrev openings (w : Log (scheme₅ π D test)) : Openings Γ := w.events.filterMap Serves.opening
theorem openings_add (w : Log (scheme₅ π D test)) (i run x y notes) : openings (w.add (.step i run x y notes)) = added i (openings w) x y := by
  rcases x with _ | x
  · rfl
  · cases x <;> first | rfl | cases y <;> rfl
variable (C : Finset (Party Γ.ρ)) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32)
structure Whole (g : Real π D test) (T₅ : Tab (Hashes₅ Γ π)) (a : Top π D test × Mach π D R) (t : Safe π Γ R₀ × Outer D R) : Prop where
  log : a.1.1 = g.log
  state : a.1.2 = fun i => (fun run => ((g.state i).1 run).1.map blank, (g.state i).2.1)
  count : ∀ i, (g.state i).2.1.count ≤ starts i g.log
  corrupt : ∀ i, g.log.Corrupt i ↔ i ∈ C
  core : Core C z u (runsOf g) (openings g.log) (seen a.2) t.1
  tie : Tie t.2.2 T₅ t.1.2
  register : a.2.register = g.register
  signed : a.2.signed = g.signed
  stored : a.2.stored = fun i => (g.state i).2.2
variable (R) in
/-- More than `R` lists have all honest coins open. -/
def Lost (g : Real π D test) : Prop := R < #(full C (openings g.log)) ∧ ∀ i, g.log.Corrupt i ↔ i ∈ C
variable {C z u} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ} {X : Fin R → Full Γ} {g : Real π D test} {T₅ : Tab (Hashes₅ Γ π)} {a : Top π D test × Mach π D R}
  {t : Safe π Γ R₀ × Outer D R}
theorem added_mono (i) (O : Openings Γ) (x : Command (types₅ Γ) ⊕ In₅ π Γ) (y) : full C O ⊆ full C (added i O x y) := by
  unfold added; split
  exacts [full_mono _, Subset.rfl]
theorem corrupt_add {w : Log (scheme₅ π D test)} (h : ∀ i, w.Corrupt i ↔ i ∈ C) (i run x y notes) (l) : (w.add (.step i run x y notes)).Corrupt l ↔ l ∈ C := by
  simpa [Log.Corrupt, Log.add] using h l
theorem lost_stays (z : Stock Γ π R₀) (x g) (h : Lost R C g) : Leaves (fun r => Lost R C r.2) (really (D := D) C test n Qr z x g) := by
  cases x with
  | oracle y => exact leaves_map (leaves_all _ fun _ => h)
  | corrupt i => exact h
  | ideal c y => simp only [really]; split <;> [exact leaves_map (leaves_all _ fun _ => h); exact h]
  | step i run y =>
    simp only [really]; split
    · exact leaves_map (leaves_all _ fun r => ⟨h.1.trans_le (card_le_card (openings_add .. ▸ added_mono ..)), corrupt_add h.2 _ _ _ _ _⟩)
    · exact h
theorem Whole.calm (h : Whole C z u g T₅ a t) {T₅' t' m'} (k : Calm t.1.1 T₅' t') (up : Up t t') {reg} (e : seen m' = { seen a.2 with register := reg }) :
    Whole C z u { g with register := reg } T₅' (a.1, m') t' :=
  ⟨h.log, h.state, h.count, h.corrupt, e ▸ h.core.change (fun _ _ _ _ => ⟨rfl, by rw [k.1]⟩) up (k.1 ▸ h.core.owner) (fun _ a => a) (k.1 ▸ h.core.tossed) h.core.once rfl rfl,
    k.2, congrArg Seen.register e, (congrArg Seen.signed e).trans h.signed, (congrArg Seen.stored e).trans h.stored⟩
theorem machine_zero (y m) : machine (D := D) test C U n Qr 0 z X y m = (fun r => (r.1, r.2.after C y r.1)) <$> answer test C U 0 z X y m := if_neg (by simp)
theorem ora_whole (h : Whole C z u g T₅ a t) (y : Ora₅ π Γ.ρ) : Both test C n Qr z u X (rd y) T₅ (machine test C U n Qr 0 z X (.ora y) a.2) t
    fun r r' => r.1 = r'.1.1 ∧ Whole C z u g r.2 (a.1, r'.1.2) r'.2 := by
  rw [machine_zero, answer, Functor.map_map]
  exact (pub_both ⟨rfl, h.tie⟩ y).right fun _ _ e => ⟨e.1.1, h.calm e.2.1 e.2.2 (reg := g.register) ((seen_note y).trans (by rw [← h.register]; rfl))⟩

/-! ## One move -/
variable (test C U n Qr) in
/-- The caller's rules over the machine. -/
def rules (z : Stock Γ π R₀) (X : Fin R → Full Γ) (x : Move (scheme₅ π D test)) (a : Top π D test × Mach π D R) : Code π D R (x.Reply × Top π D test × Mach π D R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ruling R₀ test C n Qr x a.1).serve (machine test C U n Qr 0 z X) a.2
theorem step_pairs (sz : Keys.Sizes Γ.ρ) (lt : Γ.ρ.T < Γ.ρ.N) (h : Whole C z u g T₅ a t) (i run x) :
    Both test C n Qr z u X (really C test n Qr { z with key := u } (.step i run x) g) T₅ (rules test C U n Qr z X (.step i run x) a) t
      (fun r r' => r.1.1 = r'.1.1 ∧ Whole C z u r.1.2 r.2 r'.1.2 r'.2) fun r => Lost R C r.1.2 := by
  obtain ⟨⟨w, st⟩, m⟩ := a
  obtain rfl : w = g.log := h.log
  obtain rfl : st = _ := h.state
  simp only [really, rules, ruling, serve_ite, apply_ite (Functor.map _)]
  refine .ite .rfl (fun ok => ?_) fun _ => .pure ⟨rfl, h⟩
  let c : Scene π D R R₀ := ⟨test, C, U, n, Qr, z, u, X, i, run, update (runsOf g) i (update (runsOf g i) run none), fun i => (g.state i).2.2, ok.1, sz, lt⟩
  let r := ((g.state i).1 run).1
  have start : c.At (openings g.log) (c.Keeps (r.map blank)) (Kept.of r, (((g.state i).1 run).2, (g.state i).2.2), g.register, g.signed) T₅ (seen m) t := by
    refine ⟨(h.core.clear run).1, h.tie, h.register, h.signed, h.stored.trans (update_eq_self ..).symm, fun r' e => ?_⟩
    obtain ⟨r₀, e₀, rfl⟩ := Option.mem_map.1 e
    have : runsOf g i run = some (r₀, ((g.state i).1 run).2) := congrArg (Option.map _) e₀
    exact ⟨rfl, (h.core.clear run).2 _ this, by rw [show r = some r₀ from e₀]; exact h.core.live i run _ this⟩
  have few : Starts x → (g.state i).2.1.count < R₀ := by
    rcases x with (_ | _ | _ | _ | _) | _ <;> first | exact False.elim | exact fun _ => (h.count i).trans_lt ok.2.1
  rw [wired, splits, serve_map, serve_map, serve_map, serve_serve_pair, serve_serve_pair, serve_seq, serve_via, map_bind]
  simp only [Functor.map_map, serve_map, serve_pure, map_pure, serve_call]
  rw [bind_pure_comp]
  refine Pairs.map (lead_leads start _ x few) ?_ fun y e => ⟨openings_add .. ▸ e, corrupt_add h.corrupt _ _ _ _ _⟩
  rintro ⟨⟨⟨y, r', f⟩, K, ⟨S, St⟩, reg, sg⟩, _⟩ ⟨⟨_, m'⟩, t'⟩ ⟨rfl, d, le⟩
  refine ⟨rfl, rfl, funext fun l => ?_, fun l => ?_, corrupt_add h.corrupt _ _ _ _ _, ?_, d.tie, d.register, d.signed, d.stored.trans (funext fun l => ?_)⟩
  · by_cases e : l = i
    · subst e
      simp only [update_self]
      refine Prod.ext (funext fun k => ?_) rfl
      by_cases e : k = run
      · subst e
        simp only [update_self]
        cases r'
        exacts [rfl, congrArg some (d.fact _ rfl).1.symm]
      · simp only [update_of_ne e]
    · simp only [update_of_ne e]
  · rw [starts_add]
    by_cases e : l = i
    · subst e; simpa using le.trans (Nat.add_le_add_right (h.count l) _)
    · simpa [e, Ne.symm e] using h.count l
  · rw [openings_add]
    convert d.core.fill (i := i) run (x := r'.map fun r => (K.fill r, S)) fun y e => by
      obtain ⟨r, e', rfl⟩ := Option.mem_map.1 e
      exact let k := (d.fact r e').2; ⟨k.1, k.2.secrets, k.2.holds, k.2.stage, k.2.rooted⟩
    funext l k
    by_cases e : l = i
    · subst e
      by_cases e : k = run
      · subst e; simp [runsOf, Function.comp_def]
      · simp [runsOf, c, e]
    · simp [runsOf, c, e]
  · by_cases e : l = i <;> simp [e, c]
theorem move_pairs (sz : Keys.Sizes Γ.ρ) (lt : Γ.ρ.T < Γ.ρ.N) (x) (h : Whole C z u g T₅ a t) :
    Both test C n Qr z u X (really C test n Qr { z with key := u } x g) T₅ (rules test C U n Qr z X x a) t
      (fun r r' => r.1.1 = r'.1.1 ∧ Whole C z u r.1.2 r.2 r'.1.2 r'.2) fun r => Lost R C r.1.2 := by
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · simp only [really, rules, ruling, serve_map, serve_call, machine_zero, answer, Functor.map_map]
    exact (hash_both ⟨rfl, h.tie⟩ y).map fun _ _ e => ⟨e.1, h.calm e.2.1 e.2.2 (reg := g.register) (by rw [← h.register]; rfl)⟩
  · simp only [really, rules, ruling, serve_map, serve_call, Functor.map_map]
    exact (ora_whole h y).map fun _ _ e => e
  · exact step_pairs sz lt h i run x
  · exact .pure ⟨rfl, h⟩
  · simp only [really, rules, ruling, serve_ite, apply_ite (Functor.map _), serve_map, serve_call, machine_zero, answer, asking_zero, Functor.map_map, h.register]
    refine .ite .rfl (fun _ => (asks_both ⟨rfl, h.tie⟩ _ _ _).map ?_) fun _ => .pure ⟨rfl, h⟩
    rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, h.calm ⟨rfl, h.tie⟩ (.refl _) (by cases x <;> rfl)⟩

/-! ## The run -/
theorem goal_pairs (h : Whole C z u g T₅ a t) (y : Claimed π Γ) : Both test C n Qr z u X (goal C test R { z with key := u } y g) T₅ (Prog.serve (machine test C U n Qr 0 z X) (do
      let kid ← call (R := Inner.Ans) (.ora (.id y.1)); let A ← call (R := Inner.Ans) (.ora (.matrix y.1.rho))
      if (← call (R := Inner.Ans) (.certified kid y.2.1)) ∧ #(numbered a.1.1) ≤ R ∧
          ∀ i run r, a.1.1.Started i run (.sign r) → (plainRequest r).share = holding ((y.1.rho, A), y.1.t) → r.msg ≠ y.2.2.1 then
        call (R := Inner.Ans) (.close kid y.1 A y.2.2.1 y.2.2.2) else pure False) a.2) t fun r r' => r.1 → r'.1.1 := by
  simp only [goal, serve_seq, serve_call]
  refine (ora_whole h _).bind ?_
  rintro ⟨kid, _⟩ ⟨⟨_, m₁⟩, _⟩ ⟨rfl, h⟩
  refine (ora_whole h _).bind ?_
  rintro ⟨A, T₅⟩ ⟨⟨_, m₂⟩, t⟩ ⟨rfl, h⟩
  simp only [machine_zero, answer, map_pure, pure_bind, serve_ite, serve_call, Nat.zero_le, if_true, Functor.map_map, show m₂.register = _ from h.register,
    show m₂.signed = _ from h.signed, show a.1.1 = _ from h.log]
  split
  next ok =>
    have := Pairs.via (g := ro laws₅) (h := under test C n Qr 0 z u X) (k := fun b : Bytes => call (R := Hashes₅ Γ π) (.inl (.inl (.inl b))))
      (k' := fun b => offer (D := D) (.inl (.inl (.inl b)))) (I := Calm t.1.1) (fun b _ _ k => (hash_both k _).mono fun _ _ e => ⟨e.1, e.2.1⟩)
      (accepts (call (R := fun _ : Bytes => Out)) 75 (Public.pk ((y.1.rho, A), y.1.t)) y.2.2.1 y.2.2.2) ⟨rfl, h.tie⟩
    simp only [via_accepts', via_call] at this
    rw [bind_pure_comp]
    exact this.map fun _ _ e k => e.1 ▸ k.1
  next no => exact .alone (leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ _ k => no k.2)
theorem goal_lost (h : Lost R C g) (z : Stock Γ π R₀) (y) : Leaves (¬ ·) (goal C test R z y g) := by
  have : numbered g.log = full C (openings g.log) := by simp only [numbered_eq, full, h.2]
  have all {β : Type} (p : On₅ π Γ β) := leaves_all (P := fun _ => True) p fun _ => trivial
  exact leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ k => (this ▸ h.1).not_ge k.2.2.1
theorem real_le (sz : Keys.Sizes Γ.ρ) (lt : Γ.ρ.T < Γ.ρ.N) (A : Adversary (scheme₅ π D test) (Claimed π Γ)) :
    mean (lawWith (ro laws₅) (real C test n Qr R A { z with key := u }) fun _ => none) (fun r => ind r.1) ≤
      val (joint (D := D) test C U n Qr 0 0 z u X) early₁ (caller R R₀ test C n Qr A z) (fun r => ind r.1) (start D R z) := by
  refine le_trans ?_ (val_serve _ _ _ (fun r => ind r.1.1) _ _).le
  rw [real, caller, serve_seq, serve_serve_pair, bind_map_left, mean_lawWith_seq, val_seq]
  refine whole (k' := rules test C U n Qr z X) (I := Whole C z u) (Lost := Lost R C) (lost_stays _) (fun x _ _ _ _ h => move_pairs sz lt x h) _ ?_ _ _
    (fun _ => mean_ind_le_one ..) (fun r l => le_antisymm (mean_le _ fun y hy => (ind_neg (lawWith_leaves (goal_lost l _ _) _ y hy)).le) zero_le) ?_
  · have e : openings (⟨(), C.toList.map .corrupt⟩ : Log (scheme₅ π D test)) = [] := by simp [openings, List.filterMap_map, Serves.opening, Function.comp_def]
    exact ⟨rfl, rfl, fun _ => Nat.zero_le _, fun i => by simp [Log.Corrupt], ⟨nofun, nofun, rfl, fun _ e => (e rfl).elim, id, nofun, ∅, empty_subset _, rfl, nofun⟩,
      ⟨fun _ => rfl, fun _ => rfl⟩, rfl, rfl, rfl⟩
  · rintro ⟨⟨y, g⟩, T₅⟩ ⟨⟨_, a⟩, t⟩ ⟨rfl, h⟩
    exact goal_pairs h y _ _ (fun _ => ind_le_one _) (fun _ => False.elim) fun _ _ e => ind_mono e
theorem follows : Follows := fun Γ π D test C U n Qr R R₀ A row lt _ _ _ => by
  have one : chance R R₀ test C U n Qr 0 0 A ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
    val_le _ (fun _ => ind_le_one _) fun _ => ind_le_one _
  refine (served_flat ..).trans_le (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top one) ?_)
  rw [chance, show Env.closed.law (stock Γ π R₀) = Gyre.Links.dist (stock Γ π R₀) from Env.law_fixed ..]
  exact mean_mono _ fun z _ => mean_mono _ fun u _ => le_mean _ fun X _ => real_le (Keys.sizes row) lt A

end Glaze.Game.Generated.Plants.Follow
