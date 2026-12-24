-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPlaceEasy`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceInv
open Common.Hop MoulinMajority Moulin
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Adaptive.OnBytes.Fast.Link
variable {G : Setup} {β γ : Type} {k : Kit G} {g : Fixed} {W W' : Watch G} {z : Stand G} {s s' : HiddenStore G}

theorem rl_map (f : β → γ) (p : Low G β) (σ F) : rl k g (f <$> p) σ F = rl k g p σ fun r => F (f r.1, r.2) :=
  (rl_bind k g p _ σ F).trans (congrArg _ (funext fun _ => rl_pure ..))
theorem rr_map {x} (f : β → γ) (p : Low G β) (σ F) : rr k g x (f <$> p) σ F = rr k g x p σ fun r => F (f r.1, r.2) :=
  (rr_bind k g x p _ σ F).trans (congrArg _ (funext fun _ => rr_pure ..))
theorem rr_bare {x} {y : StepCall G} (h : ¬ y matches .reply .. | .fall _ | .fastSign .. | .fastNext ..) (σ F) :
    rr k g x (bare y) σ F = avg (fixed (go g) (y.answer σ.1)) fun r => F (r.1, r.2, σ.2) := by
  unfold rr bare; rw [serve_one]
  cases y with
  | reply | fall | fastSign | fastNext => simp at h
  | _ => simp only [filled, fixed_map, fixed_onOra, Key.avg_map]
theorem Inv.still (i : Inv W z s) {z'} (al : Alike W W') (d : W'.seeded = W.seeded) (kz : Stays z z') : Inv W' z' s :=
  i.pass al kz.1 kz.2 List.prefix_rfl List.prefix_rfl (fun _ _ h => h) i.counted (fun _ m => .inl (d ▸ m)) (d ▸ List.Subset.refl _) (fun _ => .inl) ⟨rfl, rfl⟩
theorem CoreAt.still {t z'} (c : CoreAt W z.fallen s t) (al : Alike W W') (kz : Stays z z') : CoreAt W' z'.fallen s t :=
  kz.fallen ▸ c.pass (.of_eq rfl rfl) ⟨.of_eq rfl, .of_eq rfl⟩ (.of_eq rfl) (.of_eq rfl) al
theorem pt_two {l : Link G} {j a b u h p} (e : pt s l j a b u h = some p) (two : p.1 = 2) : u ≠ .online ∧ runOf s l j = some (.inl p.2.1) ∧
    ∃ w, (l.streamId a b u h).input = some w ∧ p = (2, p.2.1, label w.1, encode w.2) := by
  rcases pt_cases e with ⟨-, c, -, rfl⟩ | ⟨n, c, w, r, i, rfl⟩
  exacts [absurd two (show (1 : Fin 4) ≠ 2 by decide), ⟨n, r, w, i, rfl⟩]
theorem seed_name (i : Inv W z s) {y} (hy : y ∈ W.firsts) {n c : ℕ} (m : y.2.2.seeds[n]? = some c) : c ∈ W.seeded ∧ s.names[c]? = some (.inl c) :=
  have := (i.seeds y hy).2.1 (List.mem_of_getElem? m); ⟨this, i.seeded c this⟩
theorem getD_of {A : Type} {m : List A} {n : ℕ} {y d : A} (h : m[n]? = some y) : m.getD n d = y := by
  rw [List.getD_eq_getElem?_getD, h]; rfl
theorem leaves_mono {Z : Type} {V : Z → Type} {P P' : β → Prop} {p : Prog Z V β} (h : Leaves P p) (u : ∀ b, P b → P' b) : Leaves P' p := by
  rw [← bind_pure p]; exact leaves_bind h u
theorem goal_bare {x : Vault G} {y : StepCall G} (h : ¬ y matches .reply .. | .fall _ | .fastSign .. | .fastNext ..) (f : y.Reply → x.Reply) (e : ∀ b, x.answer b = f <$> bare y)
    (kept : ∀ z, Leaves (fun r => Stays z r.2) (y.answer z))
    (same : ∀ (W : Watch G) z s r, Alike W (W.note z s x r) ∧ (W.note z s x r).seeded = W.seeded) : Goal k g x := fun W z s s' μ lg i c F F' _ hF => by
  simp only [e, rl_map, rr_map, rl_bare, rr_bare h]
  rw [avg_comm]
  refine avg_le_avg fun r m => ?_
  obtain ⟨a, d⟩ := same W z s (f r.1)
  have kz := leaves_fixed _ (kept z) r m
  exact hF _ _ (s, s', μ) lg (i.still a d kz) (c.still a kz)
theorem goal_after {x : Vault G} {y : OnlineMove G} (sl : y.Slow) (f : y.Reply → x.Reply) (e : ∀ b, x.answer b = f <$> bare (.move (.online y)))
    (same : ∀ (W : Watch G) z s r, Alike W (W.note z s x r) ∧ (W.note z s x r).seeded = W.seeded) : Goal k g x :=
  goal_bare (y := .move (.online y)) nofun f e (move_after y sl) same
theorem goal_sec (y : SecretCall G) (free : y.kept = false) : Goal k g (.sec y free) := fun W z s s' μ lg i c F F' _ hF => by
  refine sim_free free s z lg (s, s', μ) ⟨c, rfl⟩ F F' fun b b' t₁ lg₁ ⟨e, c₁, q⟩ => ?_
  subst e
  have al : Alike W (W.note z s (.sec y free) b) := by cases y <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨q1, q2, q3, q4, q5, q7, q6⟩ := q
  refine hF b z t₁ lg₁ (i.pass al (.refl z) rfl q3 q4 (fun _ _ h => q1 ▸ h) (q5 i.counted) ?_ ?_ (fun _ m => .inl (q2 ▸ m)) q7)
    (CoreAt.pass c₁ (i.stable q3 q4) ⟨i.pads.stable q3, i.seals.stable q3⟩ (i.seals.stable0 q3) (i.pads.stable0 q3) al)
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
    (next_world e r p) fun W z s r => by simp [Watch.note, shortOf, sentOf, h, sh, Alike]
instance (z : Ora ⊕ Cell) : Countable (Two Ora.Ans Cell.Ans z) := by
  rcases z with z | z
  · cases z <;> infer_instance
  · cases z with
    | pub f => cases f <;> infer_instance
    | _ => infer_instance
theorem good_init (x : Party G → Dig) : Good ((.init, { seeds := x }, {}), {}) (.pure ((.init, { seeds := x }, []), {})) := by
  have no {A : Type} {P : A → Prop} : ∀ a ∈ ([] : List A), P a := fun _ m => (List.not_mem_nil m).elim
  refine ⟨⟨⟨no, no⟩, ⟨fun _ m => (List.not_mem_nil m).elim, no⟩, no, ⟨no, no⟩, no, no, no, no, fun _ _ q => (by cases q),
    fun _ _ ⟨_, q, _⟩ => (by cases q), no, no, ⟨no, no, no, no, no⟩, no, no, no, (fun _ _ ⟨_, m, _⟩ => nomatch m), no, no⟩,
    { seeds := x }, .pure [], {}, rfl, by rw [PMF.pure_map], rfl, fun _ _ => .inl rfl, fun _ _ _ _ q => (by cases q), fun T m J => ?_, fun e _ _ _ => ?_,
    fun _ q => (by cases q), fun _ _ q => (by cases q), labels_owners, fun _ _ ⟨_, m, _⟩ => nomatch m⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; simp
  · rw [Free, PMF.pure_bind]; exact PMF.map_const ..
theorem placing_of (h : ∀ (G : Setup) (k : Kit G), k.Ok → ∀ g x, Goal k g x) : Placing := fun G k α last ok B => by
  refine on_le_mix _ Lost Good (fun g F F' hF => ?_) (fun g x σ b r m => ?_) (fun g a σ b => ?_) (fun g a σ ν e => ?_)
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
      fun y z₁ t₁ lg₁ i₁ c₁ => (hF y ((z₁, t₁.1, lg₁), _) _ ⟨i₁, _, _, _, tw.note c.same x y, rfl, c₁⟩).trans_eq (Key.avg_map ..)
end MoulinHelped.Adaptive.OnBytes.Linking.Place
