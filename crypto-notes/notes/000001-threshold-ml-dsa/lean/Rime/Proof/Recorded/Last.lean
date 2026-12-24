import Rime.Proof.Recorded.Base
import Rime.Proof.Recorded.Spec
open Common.Hop
noncomputable section
namespace Rime.Recorded
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out}
theorem countable_ora (_ : ∀ x, Countable (T.A x)) (z : Ora T) : Countable z.Ans := by
  rcases z with x | _ | _ | _
  · cases x <;> first | infer_instance | (rename_i y; cases y <;> infer_instance)
  all_goals infer_instance
instance [h : ∀ x, Countable (T.A x)] (z : Ora T) : Countable z.Ans := countable_ora h z
instance {ℓ : Line} {W : World ℓ.n} (x : (Open.signer ℓ W).P) : Countable ((Open.signer ℓ W).A x) := by
  cases x <;> infer_instance
instance {ρ : Row} {W : World ρ.n} (x : (Masked.signer ρ W).P) : Countable ((Masked.signer ρ W).A x) := by
  cases x <;> infer_instance

theorem noDraw_pointOf (h : ∀ y, NoDraw (hash y)) (k msg y) : NoDraw (pointOf hash k msg y) := by
  have r (s) : NoDraw (recompute hash k msg s) :=
    noDraw_bind (noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _
  unfold pointOf
  cases Strong.sigDecode y with
  | none => exact noDraw_pure _
  | some s => exact noDraw_bind (noDraw_bind (r s) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _) fun _ =>
      noDraw_bind (r s) fun _ => noDraw_pure _
theorem noDraw_heads (h : ∀ y, NoDraw (hash y)) (l) : NoDraw (heads hash l) := by
  induction l with
  | nil => exact noDraw_pure _
  | cons x l ih => exact noDraw_bind (h x) fun _ => noDraw_bind ih fun _ => noDraw_pure _
theorem noDraw_old (h : ∀ y, NoDraw (hash y)) (c k l ctx M a b) : NoDraw (Rime.verdict T c hash k l ctx M a b) :=
  noDraw_bind (noDraw_pointOf h ..) fun _ => noDraw_bind (noDraw_pointOf h ..) fun _ => noDraw_pure _
theorem noDraw_new (h : ∀ y, NoDraw (hash y)) (N : Notion G) (k l ctx M y) : NoDraw (verdict N hash k l ctx M y) :=
  noDraw_bind (noDraw_pointOf h ..) fun _ => noDraw_bind (noDraw_heads h _) fun _ => noDraw_pure _
theorem head_point {k msg y x} (h : Hop.eval g (pointOf hash k msg y) = some x) : y.take 48 = take 48 (Hop.eval g (hash x)) := by
  unfold pointOf at h
  cases e : Strong.sigDecode y with
  | none => rw [e] at h; cases h
  | some s =>
    have c : s.ct = y.take 48 := by
      (rewrite [Strong.sigDecode_fun] at e; beta_reduce at e)
      split_ifs at e
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
    rw [e] at h
    simp only [Option.elim, verify, eval_bind, eval_pure, Option.ite_none_right_eq_some, Option.some.injEq] at h
    rw [← c, ← h.2]; exact h.1.2
theorem mem_heads {l x c} : (x, c) ∈ Hop.eval g (heads hash l) ↔ x ∈ l ∧ c = take 48 (Hop.eval g (hash x)) := by
  induction l with
  | nil => simp [heads]
  | cons y l ih =>
    simp only [heads, eval_bind, eval_pure, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h, e⟩)
      exacts [⟨.inl rfl, rfl⟩, ⟨.inr h, e⟩]
    · rintro ⟨rfl | h, e⟩
      exacts [.inl ⟨rfl, e⟩, .inr ⟨h, e⟩]
theorem mem_points {l : Log G} {i ct pts k x} (h : (i, .answer ct pts) ∈ l) (h' : (k, x) ∈ pts) : x ∈ points l :=
  List.mem_flatMap.2 ⟨_, h, List.mem_map.2 ⟨_, h', rfl⟩⟩
theorem eval_old {c k l ctx M a b} : Hop.eval g (Rime.verdict T c hash k l ctx M a b) = true ↔ ctx.length < 256 ∧
    ∃ x ∈ Hop.eval g (pointOf hash k (format ctx M) a), match c with
      | .weak => ∀ i S ct, (i, .bind S ct (format ctx M)) ∉ l
      | .released => ¬ T.Released l (format ctx M) x
      | .strong => ¬ T.Released l (format ctx M) x ∨ (a ≠ b ∧ Hop.eval g (pointOf hash k (format ctx M) b) = some x) := by
  cases c <;> simp only [Rime.verdict, eval_bind, eval_pure, decide_eq_true_eq]
theorem eval_new {N : Notion G} {k l ctx M y} : Hop.eval g (verdict N hash k l ctx M y) = true ↔ ctx.length < 256 ∧
    (Hop.eval g (pointOf hash k (format ctx M) y)).isSome ∧
      ¬ (y.take 48 ≠ zero ∧ N l (format ctx M) fun x => (x, y.take 48) ∈ Hop.eval g (heads hash (points l))) := by
  simp only [verdict, eval_bind, eval_pure, decide_eq_true_eq]

def fips (y : Bytes) : X T Out := call (Ora.f y)
def opening (T : Signer G) : X T ((Party G → Option G.W.identity.VK) × State T) := do
  let seed ← sample (unif (Party G → Key))
  let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
  let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
  pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, []⟩)
def ending (v : Group G → Log G → Forgery G → X T Bool) (f : Forgery G) (s : State T) : X T Bool :=
  s.description.elim (pure false) fun p => do (← (check p f.recoveryData).run).elim (pure false) fun g => v g (under s.log g.gid) f
def by' (v : Group G → Log G → Forgery G → X T Bool) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  .on Ora.law (opening T) answer (ending v)
def old (T : Signer G) (c : Win) (g : Group G) (l : Log G) (f : Forgery G) : X T Bool :=
  Rime.verdict T c fips g.pk l f.ctx f.msg f.first f.second
def new (T : Signer G) (N : Notion G) (g : Group G) (l : Log G) (f : Forgery G) : X T Bool := verdict N fips g.pk l f.ctx f.msg f.first
theorem old_eq (c : Win) : Rime.game T c = by' (old T c) := rfl
theorem new_eq (N : Notion G) : game T N = by' (new T N) := rfl
theorem noDraw_H (x : Point G) : NoDraw (H (T := T) x).run := noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem noDraw_test (p : Prop) : NoDraw (test (T := T) p).run := by unfold test; split_ifs <;> trivial
theorem noDraw_check (p : Description G) (r : RecoveryData G) : NoDraw (check (T := T) p r).run :=
  noDraw_optionBind (noDraw_test _) fun _ => noDraw_optionBind (noDraw_H _) fun _ => noDraw_optionBind (noDraw_H _) fun _ =>
    noDraw_optionBind (noDraw_H _) fun _ => noDraw_optionBind
      (noDraw_optionForM fun _ => noDraw_optionBind (noDraw_H _) fun _ => noDraw_test _) fun _ =>
      noDraw_optionBind (noDraw_bind (noDraw_call _) fun _ => noDraw_pure _) fun _ => noDraw_pure _
variable {v v' v'' : Group G → Log G → Forgery G → X T Bool}
theorem noDraw_ending (h : ∀ g l f, NoDraw (v g l f)) (f s) : NoDraw (ending v f s) := by
  unfold ending
  cases s.description with
  | none => exact noDraw_pure _
  | some p => exact noDraw_bind (noDraw_check ..) fun | none => noDraw_pure _ | some _ => h ..
theorem eval_ending (τ : (z : Ora T) → z.Ans) {f s} : Hop.eval τ (ending v f s) = true ↔
    ∃ p ∈ s.description, ∃ g ∈ Hop.eval τ (check p f.recoveryData).run, Hop.eval τ (v g (under s.log g.gid) f) = true := by
  unfold ending
  cases s.description with
  | none => simp
  | some p =>
    simp only [Option.elim, eval_bind, Option.mem_def, Option.some.injEq, exists_eq_left']
    cases Hop.eval τ (check p f.recoveryData).run <;> simp
theorem fips_noDraw (y : Bytes) : NoDraw (fips (T := T) y) := noDraw_call _
theorem by_le [∀ x, Countable (T.A x)] (n : ∀ g l f, NoDraw (v g l f)) (n' : ∀ g l f, NoDraw (v' g l f))
    (h : ∀ τ g l f, Hop.eval τ (v g l f) = true → Hop.eval τ (v' g l f) = true) (A : Attacker T) : (by' v).chance A ≤ (by' v').chance A :=
  last_le₂ _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (noDraw_ending n) (noDraw_ending n')
    (fun τ _ _ _ e => let ⟨p, hp, g, hg, e⟩ := (eval_ending τ).1 e; (eval_ending τ).2 ⟨p, hp, g, hg, h τ _ _ _ e⟩) A
theorem n_old (c : Win) (g l f) : NoDraw (old T c g l f) := noDraw_old fips_noDraw ..
theorem n_new (N : Notion G) (g l f) : NoDraw (new T N g l f) := noDraw_new fips_noDraw ..

theorem honest_member (h : #G.W.C < G.t) (S : SignerSet G) : ∃ j ∈ S.1, Honest j := by
  by_contra k
  have : S.1 ⊆ G.W.C := fun j hj => by_contra fun c => k ⟨j, hj, c⟩
  have := card_le_card this; rw [S.2] at this; omega
theorem weak_le [∀ x, Countable (T.A x)] {N : Notion G} (hN : ∀ l msg has, N l msg has → ∃ i S ct, (i, .bind S ct msg) ∈ l)
    (hT : ∀ l msg x, T.Released l msg x → ∃ i S ct, (i, .bind S ct msg) ∈ l) (A : Attacker T) :
    (Rime.game T .weak).chance A ≤ (game T N).chance A ∧ (Rime.game T .weak).chance A ≤ (Rime.game T .released).chance A := by
  rw [old_eq, old_eq, new_eq]
  refine ⟨by_le (n_old _) (n_new _) (fun τ g l f e => ?_) A, by_le (n_old _) (n_old _) (fun τ g l f e => ?_) A⟩
  · obtain ⟨c, x, hx, w⟩ := (eval_old τ).1 e
    exact (eval_new τ).2 ⟨c, Option.isSome_of_mem hx, fun ⟨_, t⟩ => let ⟨i, S, ct, b⟩ := hN _ _ _ t; w i S ct b⟩
  · obtain ⟨c, x, hx, w⟩ := (eval_old τ).1 e
    exact (eval_old τ).2 ⟨c, x, hx, fun t => let ⟨i, S, ct, b⟩ := hT _ _ _ t; w i S ct b⟩
theorem order : Order := by
  refine ⟨fun ℓ W A few => weak_le ?_ ?_ A, fun ρ W A => weak_le ?_ ?_ A, fun G T A _ => ?_⟩
  · rintro l msg has ⟨S, ct, -, b, -⟩; obtain ⟨j, hj, h⟩ := honest_member (G := Open.setting ℓ W) few S; exact ⟨j, S, ct, b j hj h⟩
  · rintro l msg x ⟨S, ct, -, b, -⟩; obtain ⟨j, hj, h⟩ := honest_member (G := Open.setting ℓ W) few S; exact ⟨j, S, ct, b j hj h⟩
  · rintro l msg has ⟨S, ct, -, ⟨j, b⟩, -⟩; exact ⟨j, S, ct, b⟩
  · rintro l msg x ⟨S, ct, -, ⟨j, b⟩, -⟩; exact ⟨j, S, ct, b⟩
  · rw [old_eq, old_eq]
    exact by_le (n_old _) (n_old _) (fun τ g l f e => let ⟨c, x, hx, w⟩ := (eval_old τ).1 e; (eval_old τ).2 ⟨c, x, hx, .inl w⟩) A
end Rime.Recorded
