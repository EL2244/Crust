import Gyre.Async.Proof.Arith.Base3
import Gyre.Async.Proof.Keys.LevelHideBase
open Gyre.Async.Arith Gyre.Async.Circuit Common.Coin
noncomputable section
namespace Gyre.Async.Game.Level
open Gyre.Async.Arith Gyre.Async.Base Classical
variable {α β : Type} (u : Public) (mix mix' : Mix)
attribute [local irreducible] prepare finish unif box told St.step fresh

def isCommit : Ask → Bool := (· matches .commit ..)
def Drawn (g : Many) : Prop := ∀ κ ∈ g.order, (g.blank κ).isSome = true

theorem drawn_put {g : Many} {κ : ℕ} (b : Blank) (h : ∀ κ' ∈ g.order, κ' ≠ κ → (g.blank κ').isSome = true) :
    Drawn (put g κ b) := fun κ' h' => by
  by_cases e : κ' = κ
  · subst e; simp [put]
  · simpa [put, Function.update_of_ne e] using h κ' h' e
theorem begun_eq (new : Prop) (g : Many) (κ : ℕ) (b : Blank) : (begun u new g κ b).count = g.count ∧
    (begun u new g κ b).blank = g.blank ∧ (begun u new g κ b).order = g.order := by
  unfold begun; split <;> exact ⟨rfl, rfl, rfl⟩
theorem entered_eq (g : Many) (κ : ℕ) : (entered g κ).count = g.count ∧ (entered g κ).blank = g.blank ∧
    ∀ κ' ∈ (entered g κ).order, κ' ≠ κ → κ' ∈ g.order := by
  unfold entered; split
  · exact ⟨rfl, rfl, fun κ' h e => (List.mem_append.1 h).resolve_right fun h => e (List.mem_singleton.1 h)⟩
  · exact ⟨rfl, rfl, fun _ h _ => h⟩

theorem leaf_own {x : Ask} {g : Many} {r : x.Reply × Many} (h : Arith.Leaf (own u mix x g) r) :
    r.2.count = g.count + (isCommit x).toNat ∧ (Drawn g → Drawn r.2) := by
  cases x with
  | hash x =>
    obtain ⟨o, -, ho⟩ := leaf_bind.1 (own_hash u mix x g ▸ h)
    rw [leaf_pure.1 ho]; exact ⟨rfl, id⟩
  | commit κ c l x =>
    cases e : mix g.count with
    | none =>
      rw [own_none u mix e] at h
      obtain ⟨o, -, ho⟩ := leaf_bind.1 h
      rw [leaf_pure.1 ho]; exact ⟨rfl, id⟩
    | some p =>
      rw [own_some u mix e] at h
      obtain ⟨o, -, h⟩ := leaf_bind.1 h
      obtain ⟨z, hz, ho⟩ := leaf_bind.1 h
      rw [leaf_pure.1 ho]
      show z.2.count = _ ∧ (_ → Drawn z.2)
      rw [(leaf_get hz).1]
      exact ⟨rfl, fun hg => drawn_put _ fun κ' h' _ => hg κ' h'⟩
  | omega κ =>
    rw [own_omega] at h
    obtain ⟨z, hz, ho⟩ := leaf_bind.1 h
    rw [leaf_pure.1 ho]
    obtain ⟨e1, e2, e3⟩ := begun_eq u (κ ∉ g.order) z.2 κ z.1
    obtain ⟨f1, f2, f3⟩ := entered_eq g κ
    refine ⟨e1.trans (by rw [(leaf_get hz).1]; exact f1), fun hg κ' h' => ?_⟩
    have : Drawn z.2 := by
      rw [(leaf_get hz).1]; exact drawn_put _ fun κ' h' e => f2 ▸ hg κ' (f3 κ' h' e)
    exact e2 ▸ this κ' (e3 ▸ h')
  | tee κ => rw [own_tee] at h; rw [leaf_pure.1 h]; exact ⟨rfl, id⟩
  | step κ i =>
    rw [own_step] at h
    obtain ⟨o, -, ho⟩ := leaf_bind.1 h
    rw [leaf_pure.1 ho]; exact ⟨rfl, id⟩
  | message κ i m =>
    rw [own_message] at h
    cases e : g.known κ with
    | none => rw [e] at h; rw [leaf_pure.1 h]; exact ⟨rfl, id⟩
    | some b =>
      rw [e] at h
      obtain ⟨o, -, ho⟩ := leaf_bind.1 h
      rw [leaf_pure.1 ho]; exact ⟨rfl, id⟩

theorem own_mix {x : Ask} {g : Many} (h : isCommit x = true → mix g.count = mix' g.count) :
    own u mix x g = own u mix' x g := by
  cases x with
  | commit κ c l x =>
    cases e : mix g.count with
    | none => rw [own_none u mix e, own_none u mix' ((h rfl).symm.trans e)]
    | some p => rw [own_some u mix e, own_some u mix' ((h rfl).symm.trans e)]
  | hash x => rw [own_hash, own_hash]
  | omega κ => rw [own_omega, own_omega]
  | tee κ => rw [own_tee, own_tee]
  | step κ i => rw [own_step, own_step]
  | message κ i m => rw [own_message, own_message]

theorem serve_above (p : Prog Ask Ask.Reply α) : ∀ g : Many, (∀ k, g.count ≤ k → mix k = mix' k) →
    p.serve (own u mix) g = p.serve (own u mix') g := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | coin n k ih => exact fun g h => congrArg (Prog.coin n) (funext fun i => ih i g h)
  | ask x k ih =>
    intro g h
    rw [serve_ask, serve_ask, ← own_mix u mix mix' fun _ => h _ le_rfl]
    exact bind_leaf fun r hr => ih r.1 r.2 fun j hj => h j (by have := (leaf_own u mix hr).1; omega)

theorem serve_below (p : Prog Ask Ask.Reply α) : ∀ (m : ℕ) (g : Many), p.Calls isCommit m →
    (∀ k, k < g.count + m → mix k = mix' k) → p.serve (own u mix) g = p.serve (own u mix') g := by
  induction p with
  | ret a => exact fun _ _ _ _ => rfl
  | coin n k ih => exact fun m g hp h => congrArg (Prog.coin n) (funext fun i => ih i m g (hp i) h)
  | ask x k ih =>
    intro m g hp h
    have h1 := hp.1
    rw [serve_ask, serve_ask, ← own_mix u mix mix' fun e => h _ (by rw [e] at h1; exact Nat.lt_add_of_pos_right h1)]
    exact bind_leaf fun r hr => ih r.1 _ r.2 (hp.2 r.1) fun j hj => h j (by have := (leaf_own u mix hr).1; omega)

theorem known_put {g : Many} {κ : ℕ} (h : κ ∉ g.order) (b : Blank) (κ' : ℕ) : (put g κ b).known κ' = g.known κ' := by
  unfold Many.known
  by_cases e : κ' ∈ g.order
  · exact (if_pos e).trans ((Function.update_of_ne (fun e' : κ' = κ => h (e' ▸ e)) ..).trans (if_pos e).symm)
  · exact (if_neg e).trans (if_neg e).symm

theorem early_aside {κ : ℕ} (q : P (β × Many)) (q' : Blank → P (β × Many))
    (h : ∀ b, q' b = q >>= fun r => pure (r.1, put r.2 κ b)) (hq : ∀ r, Arith.Leaf q r → r.2.blank κ = none) :
    Eqv (fresh >>= q') (q >>= fun r => r.2.get κ >>= fun z => pure (r.1, z.2)) := by
  rw [funext h]
  refine (Eqv.comm _ _ _).trans (Eqv.bind_right fun r hr => .of_eq ?_)
  rw [get_none (hq r hr), bind_assoc]
  simp only [pure_bind]

theorem blank_other {g : Many} {κ κ' : ℕ} (h : κ' ≠ κ) {z : Blank × Many} (hz : Arith.Leaf (g.get κ') z) :
    z.2.blank κ = g.blank κ := by
  rw [(leaf_get hz).1]; exact Function.update_of_ne h.symm ..

theorem early_own {g : Many} {κ : ℕ} (hb : g.blank κ = none) (ho : κ ∉ g.order) (x : Ask) :
    Eqv (fresh >>= fun b => own u mix x (put g κ b))
      (own u mix x g >>= fun r => r.2.get κ >>= fun z => pure (r.1, z.2)) := by
  cases x with
  | hash x =>
    refine early_aside _ _ (fun b => by simp only [own_hash, bind_assoc, pure_bind]) fun r hr => ?_
    obtain ⟨o, -, h⟩ := leaf_bind.1 (own_hash u mix x g ▸ hr)
    rw [leaf_pure.1 h]; exact hb
  | tee κ' =>
    refine early_aside _ _ (fun b => by simp only [own_tee, known_put ho, pure_bind]) fun r hr => ?_
    rw [own_tee] at hr; rw [leaf_pure.1 hr]; exact hb
  | step κ' i =>
    refine early_aside _ _ (fun b => by simp only [own_step, bind_assoc, pure_bind]; rfl) fun r hr => ?_
    rw [own_step] at hr
    obtain ⟨o, -, h⟩ := leaf_bind.1 hr
    rw [leaf_pure.1 h]; exact hb
  | message κ' i m =>
    refine early_aside _ _ (fun b => ?_) fun r hr => ?_
    · rw [own_message, own_message, known_put ho]
      cases g.known κ' with
      | none => rfl
      | some b' => simp only [Option.elim_some, bind_assoc, pure_bind]; rfl
    · rw [own_message] at hr
      cases e : g.known κ' with
      | none => rw [e] at hr; rw [leaf_pure.1 hr]; exact hb
      | some b' =>
        rw [e] at hr
        obtain ⟨o, -, h⟩ := leaf_bind.1 hr
        rw [leaf_pure.1 h]; exact hb
  | commit κ' c l x =>
    cases e : mix g.count with
    | none =>
      refine early_aside _ _ (fun b => ?_) fun r hr => ?_
      · rw [own_none u mix e, own_none u mix (g := put g κ b) e, bind_assoc]; rfl
      · rw [own_none u mix e] at hr
        obtain ⟨o, -, h⟩ := leaf_bind.1 hr
        rw [leaf_pure.1 h]; exact hb
    | some p =>
      by_cases hk : κ' = κ
      · subst hk
        have e1 (b) : own u mix (.commit κ' c l x) (put g κ' b) =
            p >>= fun y => pure (padded y (x + l • b.chunk c), put (more g) κ' b) := by
          rw [own_some u mix (g := put g κ' b) e]
          exact bind_congr fun y => by rw [show more (put g κ' b) = put (more g) κ' b from rfl, get_put, pure_bind]
        rw [funext e1, own_some u mix e, get_none (g := more g) hb]
        simp only [bind_assoc, pure_bind, get_put]
        exact Eqv.comm _ _ _
      · refine early_aside _ _ (fun b => ?_) fun r hr => ?_
        · rw [own_some u mix e, own_some u mix (g := put g κ b) e,
            show more (put g κ b) = put (more g) κ b from rfl, get_other _ hk]
          simp only [bind_assoc, pure_bind]
        · rw [own_some u mix e] at hr
          obtain ⟨o, -, h⟩ := leaf_bind.1 hr
          obtain ⟨z, hz, h⟩ := leaf_bind.1 h
          rw [leaf_pure.1 h]; exact (blank_other hk hz).trans hb
  | omega κ' =>
    have e0 (b) : entered (put g κ b) κ' = put (entered g κ') κ b := by
      unfold entered; show (if κ' ∉ g.order then _ else _) = _; split <;> rfl
    have e2 (new : Prop) (g' : Many) (b b') : begun u new (put g' κ b) κ' b' = put (begun u new g' κ' b') κ b := by
      unfold begun; split <;> rfl
    have e3 : (entered g κ').blank κ = none := by rw [(entered_eq g κ').2.1]; exact hb
    by_cases hk : κ' = κ
    · subst hk
      refine .of_eq ?_
      simp only [own_omega, e0, get_put, get_none e3, bind_assoc, pure_bind, e2]
      rfl
    · refine early_aside _ _ (fun b => ?_) fun r hr => ?_
      · simp only [own_omega, e0, get_other _ hk, bind_assoc, pure_bind, e2]
        rfl
      · rw [own_omega] at hr
        obtain ⟨z, hz, h⟩ := leaf_bind.1 hr
        rw [leaf_pure.1 h]
        exact (congrFun (begun_eq u _ z.2 κ' z.1).2.1 κ).trans ((blank_other hk hz).trans e3)
end Gyre.Async.Game.Level
