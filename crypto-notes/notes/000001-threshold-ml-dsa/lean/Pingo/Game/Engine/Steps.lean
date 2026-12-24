import Pingo.Game.Engine.Vault
/-! What a step of the scheme calls and leaves. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
section Public
variable {pid : Option Dig} {L : Layout Γ} {j : Place Γ}
theorem calm_hash {z : Other Γ} (h : Free (.other z)) : Only (Calm pid) (hash z) := Within.call h
theorem calm_dig {z : Point Γ} (h : Free (.other (.digest z))) : Only (Calm pid) (dig z) := Within.call h
theorem calm_act {x : Act Γ} (h : Calm pid (.inr x)) : Only (Calm pid) (act x) := Within.call h
theorem calm_fips {α : Type} (p : P α) : Only (Calm (Γ := Γ) pid) (fips p) := (Within.any p).via fun _ _ => calm_hash fun _ => nofun
theorem calm_node (p : Dig) (b i q x y) : Only (Calm (Γ := Γ) pid) (nodeOf p b i q x y) := calm_dig fun _ => nofun
attribute [local irreducible] Within every below

theorem calm_roots (p g d) : Within (Calm pid) (fun a => a.2 = .ended ∨ held a.2 = some p) (roots L j p g d) := by
  unfold roots
  refine Within.bind (only_every fun _ => only_ite (only_map (calm_act trivial)) (only_pure _)) fun _ _ => Within.bind
    (only_below fun _ => only_ite (only_bind (only_below fun _ => calm_act trivial) fun _ =>
      only_bind (only_tree (calm_node _ _ _) _ _ _) fun _ => only_pure _) (only_pure _)) fun _ _ => Within.pure ?_
  split_ifs; exacts [.inr rfl, .inl rfl]

variable {x : Pool Γ} {m : Place Γ → Roots Γ} {tr : Dig} {b : Serial} {key : KeyOnly.Public}
theorem calm_commit (y) : Only (Calm pid) (commit L j x tr b y) := by
  unfold commit
  exact only_bind (calm_act trivial) fun _ => only_bind (only_below fun _ => only_bind (calm_hash fun _ => nofun) fun _ =>
    calm_act trivial) fun _ => only_pure _
theorem calm_reveal (mu cm sum y) : Only (Calm pid) (reveal L j x tr b mu cm sum y) := by
  unfold reveal
  split
  · exact only_bind (calm_dig fun _ => nofun) fun _ => only_bind (only_every fun _ => only_ite (only_map (calm_act trivial))
      (only_pure _)) fun _ => only_pure _
  · exact only_ite (only_bind (calm_dig fun _ => nofun) fun _ => only_bind (calm_dig fun _ => nofun) fun _ =>
      only_bind (calm_act trivial) fun _ => only_pure _) (only_pure _)
  · exact only_pure _
theorem calm_score (sd y ct mu cm sum) : Only (Calm (some x.pid)) (score key L j x tr b sd y ct mu cm sum) := by
  unfold score
  exact only_bind (only_every fun _ => calm_dig fun _ => nofun) fun _ => only_ite (only_bind (only_below fun _ =>
    only_bind (only_every fun _ => calm_hash fun _ => nofun) fun _ => only_bind (calm_fips _) fun _ =>
      only_bind (calm_hash fun _ => nofun) fun _ => only_elim (only_pure _) fun _ => only_map (calm_act rfl))
    fun _ => only_pure _) (only_pure _)
theorem calm_proving (k o y ct c own) : Only (Calm (some x.pid)) (proving L j x tr b k o y ct c own) := by
  unfold proving
  exact only_ite (only_bind (calm_hash fun _ => nofun) fun _ => only_bind (calm_act rfl) fun _ => only_elim (only_pure _) fun _ =>
    only_bind (only_path (calm_node _ _ _) _ _ _ _) fun _ => only_pure _) (only_pure _)
theorem calm_checked (k ct c o p π) :
    Within (Calm pid) (fun y => some x.pid = some y.2.name.pid) (checked L j x m tr b k ct c o p π) := by
  unfold checked
  exact Within.bind (calm_dig fun _ => nofun) fun _ _ => Within.bind (only_climb (calm_node _ _ _) _ _ _) fun _ _ =>
    Within.bind (calm_hash fun _ => nofun) fun _ _ => Within.bind (only_oracles (fun _ => id) (free_coins _)) fun _ _ => Within.pure rfl
theorem calm_answer (k pick o π ct) : Only (Calm (some x.pid)) (answer L j x m tr b k pick o π ct) := by
  unfold answer
  exact only_ite (only_bind (calm_hash fun _ => nofun) fun _ => (Within.every fun _ => calm_checked ..).bind fun _ hy => only_ite
    (only_bind (only_oracles (fun _ => id) (free_view _)) fun _ => only_map (calm_act hy)) (only_pure _)) (only_pure _)
theorem calm_blocking (ok y z) : Only (Calm (some x.pid)) (blocking key L j x m tr b ok y z) := by
  unfold blocking
  split
  · exact calm_commit _
  · exact only_elim (only_pure _) fun _ => only_ite (only_bind (calm_fips _) fun _ => calm_reveal ..) (only_pure _)
  · exact calm_score ..
  · exact only_elim (only_pure _) fun _ => calm_proving ..
  · exact only_map (calm_answer ..)
  · exact only_ite (only_map (calm_answer ..)) (only_pure _)
  · exact only_pure _
theorem calm_pooling {y : In Γ} {z : Stage Γ} (h1 : ∀ l ν, y = .coins l → z ≠ .named ν) (h2 : ∀ p, y = .roots → z ≠ .started p) :
    Within (Calm (held z)) (fun a => a.2 = .ended ∨ (held z ≠ none ∧ held a.2 = held z)) (pooling L j y z) := by
  unfold pooling
  split
  · exact (h1 _ _ rfl rfl).elim
  · exact (h2 _ rfl rfl).elim
  · split_ifs
    · exact Within.bind (calm_dig fun _ => nofun) fun _ _ => Within.bind (calm_act trivial) fun _ _ => Within.pure (.inr ⟨nofun, rfl⟩)
    · exact Within.pure (.inl rfl)
  · split_ifs
    · exact Within.bind (calm_dig fun _ => nofun) fun _ _ => Within.pure (.inr ⟨nofun, rfl⟩)
    · exact Within.pure (.inl rfl)
  · exact Within.pure (.inl rfl)
theorem calm_stage {y : In Γ} {z : Stage Γ} (ok) (h1 : ∀ l ν, y = .coins l → z ≠ .named ν) (h2 : ∀ p, y = .roots → z ≠ .started p) :
    Within (Calm (held z)) (fun a => if held z = none then a.2 = if y.block = none then .ended else z
      else a.2 = .ended ∨ held a.2 = held z) (z.step key ok L j y) := by
  cases e : y.block with
  | none =>
    simp only [Stage.step, e, if_true]
    refine (calm_pooling h1 h2).mono (fun _ => id) fun a ha => ?_
    split_ifs with k
    · exact ha.elim id fun ha => (ha.1 k).elim
    · exact ha.imp_right (·.2)
  | some b =>
    cases z <;> simp only [Stage.step, e, held, reduceCtorEq, if_false, if_true]
    case ready =>
      split_ifs
      · exact Within.map (calm_blocking ..) fun _ _ => .inr rfl
      · exact Within.pure (.inr rfl)
    all_goals first | exact Within.pure rfl | exact Within.pure (.inr rfl)
end Public

variable {s : State Γ} {i : Party Γ} {n : ℕ} {L : Layout Γ} {j : Place Γ}

theorem step_within {x : Command (types Γ) ⊕ In Γ} (hx : ¬ Special s i n x) :
    Within (Quiet ((s.desk.pool n).bind (held ·.stage))) (After s n x) (s.step i n x) := by
  have same : ∀ d : Desk Γ, d.pool = s.desk.pool → (∀ y, x = .inr y → s.desk.pool n = none) →
      After s n x (none, { s with desk := d }) := fun d e k =>
    ⟨fun m _ => congrFun e m, fun _ => rfl, fun h => (congrFun e n).trans h, fun L j z h => ⟨z, (congrFun e n).trans h, by
      split_ifs with a c
      · obtain ⟨y, c, -⟩ := c; cases h.symm.trans (k y c)
      · rfl
      · exact .inr rfl⟩⟩
  unfold State.step
  rcases x with t | y
  · cases t with
    | other a =>
      cases a with
      | none => exact same _ rfl nofun
      | some L => simp only [Desk.step]; rw [dif_neg (by exact hx)]; exact same _ rfl nofun
    | sign r => simp only [Desk.step]; split_ifs <;> exact same _ rfl nofun
    | _ => exact same _ rfl nofun
  · simp only [Desk.step]
    cases e : s.desk.pool n with
    | none => exact same _ rfl fun _ _ => e
    | some r =>
      obtain ⟨L, j, z⟩ := r
      refine Within.map ((calm_stage _ (fun l ν a c => hx ?_) fun p a c => hx ?_).serve (fun _ _ h => quiet_vault _ _ h _) _)
        fun a ha => ⟨fun m hm => update_of_ne hm .., nofun, fun k => by simp [e] at k, fun L' j' z' k => ?_⟩
      · subst a c; exact ⟨_, _, _, e⟩
      · subst a c; exact ⟨_, _, _, e⟩
      · cases e.symm.trans k
        exact ⟨_, update_self .., by simpa using ha⟩
theorem step_name (h : Opens i L) : s.step i n (.inl (.other (some L))) =
    (fun ν => (some (.fresh ν), moved s n L h.1.choose (.named ν))) <$> sample (unif Salt) := by
  simp only [State.step, Desk.step]
  rw [dif_pos (by exact h)]
  exact congrArg (Prog.draw _) (funext fun ν => (congrArg (fun v => Prog.ret (some (Said.fresh ν),
    ({ s with desk := s.desk.after n L h.1.choose (.named ν), vault := v } : State Γ))) (update_eq_self n s.vault)))
theorem step_coins {ν : Salt} (h : s.desk.pool n = some ⟨L, j, .named ν⟩) (list : Place Γ → Salt) :
    s.step i n (.inr (.coins list)) = if list j = ν then (do
      let pid ← H (.pool L list); ask (.start pid L); pure (some .done, moved s n L j (.started pid)))
    else pure (none, moved s n L j .ended) := by
  simp only [State.step, Desk.step, h, Option.elim, Stage.step, In.block, pooling]
  split_ifs
  · exact congrArg (Prog.ask _) (funext fun pid => congrArg (Prog.ask _) (funext fun _ =>
      congrArg (fun v => Prog.ret (some Said.done, ({ s with desk := s.desk.after n L j (.started pid), vault := v } : State Γ)))
        (update_eq_self n s.vault)))
  · simp only [serve_pure, map_pure, update_eq_self, moved]
theorem step_roots {pid : Dig} (h : s.desk.pool n = some ⟨L, j, .started pid⟩) : s.step i n (.inr .roots) =
    ask (.result pid L) >>= fun r => r.elim (pure (none, moved s n L j .ended)) (rooting s n L j pid) := by
  simp only [State.step, Desk.step, h, Option.elim, Stage.step, In.block, pooling, act, serve_seq, serve_call, Vault.serve,
    Vault.answer, map_bind, bind_map_left]
  congr 1; funext r
  cases r with
  | none => simp only [serve_pure, map_pure, update_eq_self, moved]
  | some r => rfl
theorem rooting_within (s : State Γ) (n : ℕ) (L : Layout Γ) (j : Place Γ) (pid : Dig) (r : Coins × Dig) :
    Within (Quiet none) (fun a => (∀ m, m ≠ n → a.2.desk.pool m = s.desk.pool m) ∧
      ∃ z, a.2.desk.pool n = some ⟨L, j, z⟩ ∧ (z = .ended ∨ held z = some pid)) (rooting s n L j pid r) :=
  Within.map ((calm_roots _ _ _).serve (fun _ _ h => quiet_vault _ _ h _) _) fun _ ha =>
    ⟨fun _ hm => update_of_ne hm .., _, update_self .., ha⟩
theorem verify_within (p : Public Γ.X) (k m σ) :
    Within (fun z => ∀ x, z ≠ poolAt x) (fun _ => True) ((scheme Γ).verify p k m σ) := by
  have c : ∀ y, Only Free (call (R := Ora.Ans (Γ := Γ)) (.other (.fips y))) := fun _ => Within.call fun _ => nofun
  exact only_map (only_bind (only_bind (only_bind (only_bind (c _) fun _ => only_bind (c _) fun _ => only_pure _) fun _ =>
    only_bind (c _) fun _ => only_pure _) fun _ => only_bind (c _) fun _ => only_pure _) fun _ => only_pure _)
end Pingo.Game.Engine
