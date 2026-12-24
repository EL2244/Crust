import MoulinHelped.Proof.LinkPlaceInv
open Common.Hop
noncomputable section
namespace MoulinHelped.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β γ : Type} {k : Kit G} {g : Fixed} {W W' : Watch G} {z : GameState G} {s s' : HiddenStore G}

theorem rl_map (f : β → γ) (p : Low G β) (σ F) : rl k g (f <$> p) σ F = rl k g p σ fun r => F (f r.1, r.2) :=
  (rl_bind k g p _ σ F).trans (congrArg _ (funext fun _ => rl_pure ..))
theorem rr_map {x} (f : β → γ) (p : Low G β) (σ F) : rr k g x (f <$> p) σ F = rr k g x p σ fun r => F (f r.1, r.2) :=
  (rr_bind k g x p _ σ F).trans (congrArg _ (funext fun _ => rr_pure ..))
theorem rr_bare {x} {y : StepCall G} (h : ¬ y matches .reply .. | .fastSign .. | .fastNext ..) (σ F) :
    rr k g x (bare y) σ F = avg (fixed (go g) (y.answer σ.1)) fun r => F (r.1, r.2, σ.2) := by
  unfold rr bare; rw [serve_one]
  cases y with
  | reply | fastSign | fastNext => simp at h
  | _ => simp only [filled, fixed_map, fixed_onOra, Key.avg_map]
theorem Inv.still (i : Inv W z s) {z'} (f : W'.firsts = W.firsts) (e : W'.seconds = W.seconds) (d : W'.seeded = W.seeded)
    (pd : W'.pads = W.pads ∧ W'.seals = W.seals) (kz : Kept' z z') : Inv W' z' s :=
  i.pass f e pd kz List.prefix_rfl List.prefix_rfl (fun _ _ h => h) i.counted (fun _ m => .inl (d ▸ m)) (d ▸ List.Subset.refl _) fun _ => .inl
theorem leaves_mono {Z : Type} {V : Z → Type} {P P' : β → Prop} {p : Prog Z V β} (h : Leaves P p) (u : ∀ b, P b → P' b) : Leaves P' p := by
  rw [← bind_pure p]; exact leaves_bind h u
theorem goal_bare {x : Vault G} {y : StepCall G} (h : ¬ y matches .reply .. | .fastSign .. | .fastNext ..) (f : y.Reply → x.Reply) (e : ∀ b, x.answer b = f <$> bare y)
    (kept : ∀ z, Leaves (fun r => Kept' z r.2) (y.answer z))
    (same : ∀ (W : Watch G) z s r, (W.note z s x r).firsts = W.firsts ∧ (W.note z s x r).seconds = W.seconds ∧
      (W.note z s x r).seeded = W.seeded ∧ (W.note z s x r).pads = W.pads ∧ (W.note z s x r).seals = W.seals) : Goal k g x := fun W z s s' μ lg i c F F' _ hF => by
  simp only [e, rl_map, rr_map, rl_bare, rr_bare h]
  rw [avg_comm]
  refine avg_le_avg fun r m => ?_
  obtain ⟨a, b, d, pd⟩ := same W z s (f r.1)
  exact hF _ _ (s, s', μ) lg (i.still a b d pd (leaves_fixed _ (kept z) r m)) (c.pass (.of_eq rfl rfl) a b ⟨.of_eq rfl, .of_eq rfl⟩ pd)
theorem goal_after {x : Vault G} {y : OnlineMove G} (f : y.Reply → x.Reply) (e : ∀ b, x.answer b = f <$> bare (.move (.online y)))
    (same : ∀ (W : Watch G) z s r, (W.note z s x r).firsts = W.firsts ∧ (W.note z s x r).seconds = W.seconds ∧
      (W.note z s x r).seeded = W.seeded ∧ (W.note z s x r).pads = W.pads ∧ (W.note z s x r).seals = W.seals) : Goal k g x :=
  goal_bare (y := .move (.online y)) nofun f e (fun z => leaves_mono (move_after y z) fun _ q => .of_eq (by rw [q])) same
theorem goal_sec (y : SecretCall G) (free : y.kept = false) : Goal k g (.sec y free) := fun W z s s' μ lg i c F F' _ hF => by
  refine sim_free labels_ok free s z lg (s, s', μ) ⟨c, rfl⟩ F F' fun b b' t₁ lg₁ ⟨e, c₁, q⟩ => ?_
  subst e
  have f : (W.note z s (.sec y free) b).firsts = W.firsts := by cases y <;> rfl
  have e : (W.note z s (.sec y free) b).seconds = W.seconds := by cases y <;> rfl
  have sl : (W.note z s (.sec y free) b).seals = W.seals := by cases y <;> rfl
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q
  refine hF b z t₁ lg₁ (i.pass f e ⟨rfl, sl⟩ (.of_eq rfl) q3 q4 (fun _ _ h => q1 ▸ h) (q5 i.counted) ?_ ?_ fun _ m => .inl (q2 ▸ m))
    (CoreAt.pass c₁ (i.stable q3 q4) f e ⟨i.pads.stable q3, i.seals.stable q3⟩ ⟨rfl, sl⟩)
  · cases y with
    | seed =>
      intro c m
      refine (List.mem_cons.1 m).symm.imp_right fun w => ?_
      simp only at q6
      rw [w, q6.1, q6.2]; simp
    | _ => exact fun _ => .inl
  · cases y with
    | seed => exact List.subset_cons_self ..
    | _ => exact List.Subset.refl _
theorem goal_next {l : Link G} {r p e} (h : l.runBelow = .inr e) (sh : l.fast = false) : Goal k g (.step l r p) :=
  goal_bare (y := .next e r p) nofun id (fun b => by simp only [Vault.answer, h, sh, Sum.elim_inr, id_map, Bool.false_eq_true, if_false])
    (fun z => leaves_mono (next_world e r p z) fun _ q => .of_eq (by rw [q])) fun W z s r => by simp [Watch.note, shortOf, h, sh]
instance (z : Ora ⊕ Cell) : Countable (Two Ora.Ans Cell.Ans z) := by
  rcases z with z | z
  · cases z <;> infer_instance
  · cases z with
    | pub f => cases f <;> infer_instance
    | _ => infer_instance
theorem good_init (x : Party G → Dig) : Good ((.init, { seeds := x }, {}), {}) (.pure ((.init, { seeds := x }, []), {})) := by
  have no {A : Type} {P : A → Prop} : ∀ a ∈ ([] : List A), P a := fun _ m => (List.not_mem_nil m).elim
  refine ⟨⟨no, ⟨fun _ m => (List.not_mem_nil m).elim, no⟩, no, ⟨no, no⟩, no, no, no, no, fun _ _ q => (by cases q), ⟨no, no, no, no⟩, no, no⟩,
    { seeds := x }, .pure [], {}, rfl, by rw [PMF.pure_map], rfl, fun _ _ => .inl rfl, fun _ _ _ _ q => (by cases q), fun T m J => ?_, fun e _ => ?_,
    fun _ q => (by cases q), fun _ _ q => (by cases q), fun _ _ ⟨_, m, _⟩ => nomatch m⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; simp
  · rw [Free, PMF.pure_bind]; exact PMF.map_const ..
theorem placing_of (h : ∀ (G : Setup) (k : Kit G), k.Ok → ∀ g x, Goal k g x) : Placing := fun G k α last ok B => by
  refine on_le_mix _ Bad Good (fun g F F' hF => ?_) (fun g x σ b r m => ?_) (fun g a σ b => ?_) (fun g a σ ν e => ?_)
    (fun g x σ ν F F' e h0 hF => ?_) B
  · simp only [begin, HiddenStore.first, fixed_map, fixed_sample, Key.avg_map]
    refine avg_mono _ fun x => hF _ _ _ (good_init x)
  · rw [fixed_map, PMF.mem_support_map_iff] at m
    obtain ⟨y, -, rfl⟩ := m
    exact b.imp (fun b => by simp [Watch.note, b]) fun b => by simp [Watch.note, b]
  · rw [fixed_map, map_true]
    exact (congrArg _ (funext fun y => by rcases b with b | b <;> simp [b, indB])).trans (Key.avg_const _ 0)
  · obtain ⟨-, s', μ, W', tw, rfl, -⟩ := e
    simp only [Key.avg_map, Key.avg_const, fixed_map, map_true]
    refine avg_mono _ fun b => ?_
    rw [show W'.misstep = σ.2.misstep by rw [tw]]
    cases b <;> by_cases u : σ.2.misstep = true <;> by_cases v : σ.2.misplaced = true <;> simp [indB, u, v]
  · obtain ⟨i, s', μ, W', tw, rfl, c⟩ := e
    simp only [Key.avg_map, fixed_map]
    exact h G k ok g x σ.2 σ.1.1 σ.1.2.1 s' μ σ.1.2.2 i c _ _ (fun y σ' n => h0 _ _ (by_contra fun b => n (fine b)))
      fun y z₁ t₁ lg₁ i₁ c₁ => (hF y ((z₁, t₁.1, lg₁), _) _ ⟨i₁, _, _, _, tw.note x y, rfl, c₁⟩).trans_eq (Key.avg_map ..)
end MoulinHelped.Linking.Place
