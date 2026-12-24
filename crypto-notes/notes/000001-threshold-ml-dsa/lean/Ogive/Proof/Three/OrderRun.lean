import Ogive.Proof.Three.OrderLevel
import Ogive.Proof.Three.TidyShapeStep
import Ogive.Proof.Three.Base
/-! # Code of the clerk whose calls pass the checks, on a fixed table -/
noncomputable section
namespace Ogive.Three.Proof.OrderStep
open Classical Function Common Common.Hop Three.Front
open AllLive.Proof (leaves_bind')
variable {Γ : Setting} {α γ : Type} {g : Table Γ} {s : All Γ}

abbrev books (s : All Γ) : Books Γ := s.2.2.1
abbrev extra (s : All Γ) : Extra Γ := s.2.2.2.1
/-- Each call keeps the order of steps, and each result meets Post. -/
def Obeys (g : Table Γ) : Clerk.Code Γ α → All Γ → (α → All Γ → Prop) → Prop
  | .ret a, s, Post => Post a s
  | .draw _ k, s, Post => ∀ b, Obeys g (k b) s Post
  | .ask x k, s, Post => ((extra s).Fine → Pre (books s) (extra s) x) ∧ ∀ y ∈ (fixed g (host (plain 1) x s)).support, Obeys g (k y.1) y.2 Post
theorem Obeys.bind {c : Clerk.Code Γ α} {f : α → Clerk.Code Γ γ} {P : α → All Γ → Prop} {P' : γ → All Γ → Prop} (h : Obeys g c s P)
    (k : ∀ a s, P a s → Obeys g (f a) s P') : Obeys g (c >>= f) s P' := by
  induction c generalizing s with
  | ret a => exact k a s h
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => exact ⟨h.1, fun y hy => ih y.1 (h.2 y hy)⟩
theorem Obeys.map {c : Clerk.Code Γ α} {f : α → γ} {P : γ → All Γ → Prop} (h : Obeys g c s fun a => P (f a)) : Obeys g (f <$> c) s P := h.bind fun _ _ q => q
theorem Obeys.dead {c : Clerk.Code Γ α} {P : α → All Γ → Prop} (d : ¬ (extra s).Fine) (h : ∀ a, P a s) : Obeys g c s P := by
  induction c with
  | ret a => exact h a
  | draw q c ih => exact ih
  | ask x c ih =>
    refine ⟨fun f => absurd f d, fun y hy => ?_⟩
    rw [host_dead _ x d, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; exact ih _
theorem Obeys.same {c : Clerk.Code Γ α} {P : α → All Γ → Prop} (h : Obeys g c s P) :
    fixed g (c.serve (host (plain 0)) s) = fixed g (c.serve (host (plain 1)) s) := by
  induction c generalizing s with
  | ret a => rfl
  | draw q c ih => exact congrArg q.bind (funext fun b => ih b (h b))
  | ask x c ih =>
    have e : host (plain 0) x s = host (plain 1) x s := by
      unfold host
      rw [show answer (plain 0) s.1 s.2.1 x _ _ = _ from answer_level (v := plain 1) (l := 0) fun f =>
        ⟨fun _ => ⟨nofun, nofun, nofun⟩, fun _ => ⟨fun _ => h.1 f, fun c => absurd c (by decide), fun c => absurd c (by decide)⟩⟩]
      rfl
    show fixed g (host _ x s >>= fun r => (c r.1).serve _ r.2) = fixed g (host _ x s >>= fun r => (c r.1).serve _ r.2)
    rw [e, fixed_bind, fixed_bind]
    exact bind_congr_support _ fun y hy => ih y.1 (h.2 y hy)
/-- μ and d₁ on the table. -/
def nameOn (g : Table Γ) (s : All Γ) (r : Ask .three Γ) (l : List Attempt) : Bytes × Hash :=
  (books s).key.elim ([], 0) fun key => Hop.eval (seenPub g s.2.2.2.2) (naming (.of s.1 key.2) r l)
/-- name changes nothing, and list files the request under the name that name gave. -/
def Named (g : Table Γ) (s : All Γ) : (x : Op Γ) → x.Reply → All Γ → Prop
  | .name r l, y, s' => s' = s ∧ y = nameOn g s r l
  | .list i r l, _, s' => (books s).lists (i, (nameOn g s r l).2) = none ∧ ((books s').lists (i, (nameOn g s r l).2)).isSome
  | _, _, _ => True
theorem noDraw_naming (pk : PK) (r : Ask .three Γ) (l) : NoDraw (naming pk r l) :=
  noDraw_bind (noDraw_digest noDraw_fips _ _) fun _ => noDraw_bind (noDraw_H _) fun _ => trivial
theorem named (x : Op Γ) (t : Tidy (plain 1) (books s) (extra s)) (f : (extra s).Fine) (p : Pre (books s) (extra s) x) :
    ∀ y ∈ (fixed g (host (plain 1) x s)).support, (extra y.2).Fine → Named g s x y.1 y.2 := by
  have ok : Allowed (books s) (extra s) (plain 1).level x := ⟨fun _ => p, fun c => absurd c (by decide), fun c => absurd c (by decide)⟩
  intro y hy fine
  rw [host_eq, fixed_map, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [answer_fine _ _ _ _ _ f, if_pos ok] at hz
  change z ∈ (onG _ _ g _ _).support at hz
  cases x with
  | name r l =>
    simp only [step, onG_map] at hz
    unfold Named nameOn
    cases k : (books s).key <;> rw [show s.2.2.1.key = _ from k] at hz
    · simp only [Option.elim, onG_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hz
      subst hz; exact ⟨rfl, rfl⟩
    · simp only [Option.elim, onG_open _ _ _ _ (noDraw_naming _ _ _), PMF.pure_map, PMF.mem_support_pure_iff] at hz
      subst hz; exact ⟨rfl, rfl⟩
  | list i r l =>
    obtain ⟨P, hP, -⟩ := p
    obtain ⟨key, k⟩ := Option.isSome_iff_exists.1 (t.blocks.pools _ _ hP).2.1
    have seat : ∃ Q, (books s).seat i r.pid = some Q := by unfold Books.seat; rw [show (books s).pools r.pid = some P from hP]; exact ⟨_, rfl⟩
    obtain ⟨Q, q⟩ := seat
    simp only [step, show s.2.2.1.key = _ from k, show s.2.2.1.seat i r.pid = _ from q, list, onG_bind, onG_open _ _ _ _ (noDraw_naming _ _ _),
      PMF.pure_bind] at hz
    unfold Named nameOn
    rw [k]; simp only [Option.elim]
    generalize Hop.eval (seenPub g s.2.2.2.2) (naming (.of s.1 key.2) r l) = D at hz ⊢
    obtain ⟨mu, d⟩ := D
    refine leaves_onG (P := fun y : Both Γ (Fin 3 → Key) => y.2.2.Fine → s.2.2.1.lists (i, d) = none ∧ (y.2.1.lists (i, d)).isSome) _ _ g _ ?_ z hz fine
    refine lv_ite (fun same => lv_ite (fun _ => leaves_bind' fun _ => lv_ite (fun _ => leaves_bind' fun _ => lv_map _ (lv_all ?_ _)) fun _ => lv_map _ (lv_all ?_ _))
      fun _ => lv_map _ (lv_all ?_ _)) fun _ c => (c.1 trivial).elim
    all_goals exact fun _ _ => ⟨same.1, by simp only [update_self, Option.isSome_some]⟩
  | _ => trivial
/-- One call. -/
theorem obeys_ask (td : Tidies) {x : Op Γ} {P : x.Reply → All Γ → Prop} (t : Tidy (plain 1) (books s) (extra s)) (f : (extra s).Fine)
    (p : Pre (books s) (extra s) x) (post : ∀ r s', ((extra s').Fine → Next (plain 1) s.1 s.2.1 (books s) (extra s) x r (books s') (extra s') ∧
      Tidy (plain 1) (books s') (extra s') ∧ Named g s x r s') → P r s') : Obeys g (Clerk.ask x) s P :=
  ⟨fun _ => p, fun y hy => post y.1 y.2 fun f' => ⟨((leaves_fixed g (leaves_host _ (lv_answer ..)) y hy).2.2 f').2.2,
    leaves_fixed g (tidy_host td le_rfl x t) y hy f', named x t f p y hy f'⟩⟩

/-! ## Steps that may refuse -/
/-- Q holds where the step refuses. -/
def Tries (g : Table Γ) (x : OptionT (Clerk.Code Γ) α) (s : All Γ) (Q : All Γ → Prop) (P : α → All Γ → Prop) : Prop :=
  Obeys g x.run s fun o s => o.elim (Q s) (P · s)
variable {Q : All Γ → Prop} {P : α → All Γ → Prop} {P' : γ → All Γ → Prop}
theorem Tries.bind {x : OptionT (Clerk.Code Γ) α} {f : α → OptionT (Clerk.Code Γ) γ} (h : Tries g x s Q P) (k : ∀ a s, P a s → Tries g (f a) s Q P') :
    Tries g (x >>= f) s Q P' := Obeys.bind h fun | none, _, q => q | some a, s, q => k a s q
theorem tries_need {o : Option α} {f : α → OptionT (Clerk.Code Γ) γ} (q : Q s) (k : ∀ a, o = some a → Tries g (f a) s Q P') : Tries g (need o >>= f) s Q P' := by
  cases o; exacts [q, k _ rfl]
theorem tries_test {p : Prop} {f : Unit → OptionT (Clerk.Code Γ) γ} (q : Q s) (k : p → Tries g (f ()) s Q P') : Tries g (test p >>= f) s Q P' :=
  tries_need q fun _ c => k (by by_contra n; simp [n] at c)
theorem tries_pure {a : α} (h : P a s) : Tries g (pure a) s Q P := h
theorem tries_lift {c : Clerk.Code Γ α} (h : Obeys g c s P) : Tries g (OptionT.lift c) s Q P := h.bind fun _ _ q => q
theorem obeys_else {σ : Type} {s₀ : σ} {x : OptionT (Clerk.Code Γ) (α × σ)} {R : σ → All Γ → Prop} (h : Tries g x s (R s₀) fun r => R r.2) :
    Obeys g (orElse s₀ x) s fun r => R r.2 := Obeys.bind h fun | none, _, q => q | some _, _, q => q
end Ogive.Three.Proof.OrderStep
