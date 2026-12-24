import Rime.Correctness.Proof.Steps
import Common.Tools.Prog
/-! # The values of an honest session on one table -/
noncomputable section
namespace Rime.Correctness
open Classical Finset Function Common Common.Hop Shared.Games Rime.Model Rime.Masked
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept maskOf sampleInBall w1Encode take steerAt muAt
variable {ρ : Row} {W : World ρ.n} {α β : Type} {τ : (z : Ora (Model.signer ρ W)) → z.Ans} {B : Stop → Prop}

/-! ## Sessions that may stop -/
/-- Each outcome is a stop for a reason in B, or a value in Q. -/
def Upto (τ : (z : Ora (Model.signer ρ W)) → z.Ans) (B : Stop → Prop) (p : Run ρ W α) (Q : α → Prop) : Prop :=
  ∀ o, May τ p.run o → (∃ w, o = .error w ∧ B w) ∨ ∃ a, o = .ok a ∧ Q a
theorem upto_bind {p : Run ρ W α} {f : α → Run ρ W β} {P Q} (h : Upto τ B p P) (h' : ∀ a, P a → Upto τ B (f a) Q) :
    Upto τ B (p >>= f) Q := by
  intro o e
  obtain ⟨r, a, b⟩ := (may_bind (p := p.run)).1 e
  rcases h r a with ⟨w, rfl, u⟩ | ⟨x, rfl, m⟩
  · exact .inl ⟨w, may_pure.1 b, u⟩
  · exact h' x m o b
theorem upto_pure {a : α} {Q : α → Prop} (h : Q a) : Upto τ B (pure a) Q := fun _ e => .inr ⟨a, may_pure.1 e, h⟩
theorem upto_throw {w} {Q : α → Prop} (h : B w) : Upto τ B (throw w) Q := fun _ e => .inl ⟨w, may_pure.1 e, h⟩
theorem upto_each : ∀ {n : ℕ} {f : Fin n → Run ρ W α} {Q : Fin n → α → Prop}, (∀ i, Upto τ B (f i) (Q i)) →
    Upto τ B (each n f) fun v => ∀ i, Q i (v i)
  | 0, _, _, _ => upto_pure fun i => i.elim0
  | _ + 1, _, _, h => upto_bind (h 0) fun _ a => upto_bind (upto_each fun i => h i.succ) fun _ b => upto_pure (Fin.cases a b)
theorem upto_lift {q : X (Model.signer ρ W) α} {Q : α → Prop} (h : ∀ a, May τ q a → Q a) : Upto τ B (ExceptT.lift q) Q := fun _ e =>
  let ⟨a, b, c⟩ := (may_bind (p := q)).1 e; .inr ⟨a, may_pure.1 c, h a b⟩
variable {x : Input ρ W}
theorem may_step {i} {q : Share (Model.setting ρ W) → Z ρ W α} {o} : May τ (step x i q) o ↔ May (hand τ (x.a i)) (q (x.a i).toShare) o := by
  rw [May, step, fixed_hand]; rfl
theorem upto_ask {σ : Type} [Inhabited β] [Inhabited σ] {why q} {Q : Fin ρ.n → β × σ → Prop} (h : ∀ i ∈ x.S.1, ∀ o,
    May (hand τ (x.a i)) (q i (x.a i).toShare) o → (o.1 = none ∧ B why) ∨ ∃ b, o.1 = some b ∧ Q i (b, o.2)) :
    Upto τ B (ask x why q) fun r => ∀ i, i ∈ x.S.1 → Q i (r i) :=
  upto_each (Q := fun i r => i ∈ x.S.1 → Q i r) fun i => by
    split
    · next a =>
      refine upto_bind (upto_lift fun o e => h i a o (may_step.1 e)) fun o u => ?_
      rcases u with ⟨e, u⟩ | ⟨b, e, u⟩ <;> rw [e]
      exacts [upto_throw u, upto_pure fun _ => u]
    · next a => exact upto_pure fun u => (a u).elim

/-! ## Up to the picks -/
variable (x)
/-- The hash of FIPS 204 on the table of x. -/
abbrev Input.φ (y : Bytes) : Out := x.τ (.f y)
/-- The values of party i's Commit. -/
abbrev Input.v (i : Fin ρ.n) : Values ρ := vals x.τ x.g (x.a i) (x.hd i) (x.salt i)
/-- The opened sum of the cells of the nonces y. -/
def openedAt (y : Fin ρ.n → Pair) : Vec 6 Fq := openSum ρ.t (∑ i ∈ x.S.1, (cellOf (Common.image x.g.A (y i))).wrap)
/-- The model's pick on the opened sum w. -/
def pickAt (w : Vec 6 Fq) : Option Pick := steerAt x.φ x.g.A x.g.key ρ.hidden (muAt x.φ x.g.pk (format x.ctx x.msg)) w
/-- The reasons for a stop. -/
def Why : Stop → Prop
  | .commit => ∃ i ∈ x.S.1, ∃ k, (x.v i).nonce k = none
  | .pick => ∀ k, pickAt x (openedAt x fun i => ((x.v i).nonce k).getD 0) = none
  | .later => False
/-- The values after Reveal. -/
structure Open (o : Opened ρ W) : Prop where
  nonce : ∀ i ∈ x.S.1, ∀ k, (x.v i).nonce k = some (o.nonce i k)
  steer : ∀ k, o.steer k = let w := openedAt x (o.nonce · k)
    (w, (pickAt x w).bind (complete (cells x.g.A ρ.hidden w) (muAt x.φ x.g.pk (format x.ctx x.msg))))
  picked : ∃ k, (o.steer k).2.isSome
  next : ∀ i ∈ x.S.1, (o.kept i).1.offered (o.next i)
  kept : ∃ c : Session ρ W, c.S = x.S ∧ c.mu = muAt x.φ x.g.pk (format x.ctx x.msg) ∧
    (∀ k, openSum ρ.t (c.sum k - ∑ j ∈ x.S.1, (x.v j).pad k) = (o.steer k).1) ∧
    (∀ j ∈ x.S.1, x.τ (.s (.commit x.g.gid j (o.sd j))) = (c.commits j, (x.v j).pad)) ∧ ∀ i ∈ x.S.1,
    (o.kept i).1.revealed (x.hd i) = some (x.v i, c) ∧ (o.kept i).2 = [.bind x.S c.ssid (format x.ctx x.msg)]
variable {x}
theorem steered_eq (g S m sum sd) : eval τ (steered g S m sum sd) = fun k =>
    let w := openSum ρ.t (sum k - ∑ j ∈ S.1, Prod.snd (τ (.s (.commit g.gid j (sd j)))) k)
    (w, (steerAt (fun y => τ (.f y)) g.A g.key ρ.hidden (muAt (fun y => τ (.f y)) g.pk m) w).bind
      (complete (cells g.A ρ.hidden w) (muAt (fun y => τ (.f y)) g.pk m))) := by
  have h (y) : eval τ (hash y) = τ (.f y) := rfl
  simp only [steered, eval_bind, eval_each, eval_map, eval_call, eval_digest h, eval_steer h]
theorem nd_steered (g : Group (Model.setting ρ W)) (S m sum sd) : NoDraw (steered g S m sum sd) :=
  noDraw_bind (nd_digest (fun _ => noDraw_call _) _ _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_call _) fun _ =>
    noDraw_each fun _ => noDraw_map _ (nd_steer (fun _ => noDraw_call _) _ _ _ _ _)
theorem opening_upto : Upto x.τ (Why x) (opening x) (Open x) := by
  have me (i) : (x.a i).i = i := (x.agreed.2 i).1
  refine upto_bind (upto_ask (Q := fun i r => r.1.1 = (x.v i).commit ∧
    (r.1.2.1 = fun k => (cellOf (Common.image x.g.A (((x.v i).nonce k).getD 0))).wrap + (x.v i).pad k) ∧
    (∀ k, ((x.v i).nonce k).isSome) ∧ r.2.1.committed (x.hd i) = some (x.v i) ∧ r.2.1.offered r.1.2.2) fun i a o e =>
      (commit_may (x.offered i a) e).imp (fun u => ⟨u.1, i, a, u.2⟩) fun ⟨_, e₁, e₂⟩ => ⟨_, e₁, rfl, rfl, e₂⟩) fun o₁ h₁ => ?_
  let c := content x.τ x.g x.S (fun j => (o₁ j).1.1) (∑ j ∈ x.S.1, (o₁ j).1.2.1) (format x.ctx x.msg)
  refine upto_bind (upto_ask (Q := fun i r => r.1 = (x.v i).sd ∧ r.2.1.revealed (x.hd i) = some (x.v i, c) ∧
    r.2.2 = [.bind x.S c.ssid (format x.ctx x.msg)] ∧ r.2.1.offered = (o₁ i).2.1.offered) fun i a o e =>
      let ⟨e₁, e₂⟩ := reveal_may (h₁ i a).2.2.2.1 ((me i).symm ▸ a) x.short ((me i).symm ▸ (h₁ i a).1) e
      .inr ⟨_, e₁, rfl, e₂⟩) fun o₂ h₂ => ?_
  have opens (j) (a : j ∈ x.S.1) : x.τ (.s (.commit x.g.gid j (o₂ j).1)) = ((o₁ j).1.1, (x.v j).pad) := by
    have := vals_commit x.τ x.g (x.a j) (x.hd j) (x.salt j)
    rw [me j] at this
    rw [(h₂ j a).1, (h₁ j a).1]; exact this
  have sum (k) : openSum ρ.t ((∑ j ∈ x.S.1, (o₁ j).1.2.1) k - ∑ j ∈ x.S.1, (x.v j).pad k) =
      openedAt x fun i => ((x.v i).nonce k).getD 0 := by
    rw [openedAt, Finset.sum_apply, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun j a => by rw [(h₁ j a).2.1]; exact add_sub_cancel_right ..)
  refine upto_bind (upto_lift (Q := fun st => ∀ k, st k = let w := openedAt x fun i => ((x.v i).nonce k).getD 0
    (w, (pickAt x w).bind (complete (cells x.g.A ρ.hidden w) (muAt x.φ x.g.pk (format x.ctx x.msg))))) fun st e k => ?_) fun st h₃ => ?_
  · rw [(may_sure (nd_steered _ _ _ _ _)).1 e, steered_eq, ← sum k,
      sum_congr rfl fun j a => show (x.v j).pad k = Prod.snd (x.τ (.s (.commit x.g.gid j (o₂ j).1))) k by rw [opens j a]]
    rfl
  split
  · next picked =>
    have same (k) : (openedAt x fun i => (((o₁ i).2.1.committed (x.hd i)).bind (·.nonce k)).getD 0) =
        openedAt x fun i => ((x.v i).nonce k).getD 0 := congrArg (openSum ρ.t) (sum_congr rfl fun i a => by simp only [(h₁ i a).2.2.2.1, Option.bind_some])
    refine upto_pure ⟨fun i a k => ?_, fun k => by rw [same]; exact h₃ k, picked, fun i a => (h₂ i a).2.2.2 ▸ (h₁ i a).2.2.2.2,
      c, rfl, rfl, fun k => (sum k).trans (congrArg Prod.fst (h₃ k)).symm, opens, fun i a => ⟨(h₂ i a).2.1, (h₂ i a).2.2.1⟩⟩
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((h₁ i a).2.2.1 k)
    simp only [(h₁ i a).2.2.2.1, Option.bind_some, e, Option.getD_some]
  · next u =>
    refine upto_throw fun k => ?_
    by_contra p
    obtain ⟨y, p⟩ := Option.ne_none_iff_exists'.1 p
    obtain ⟨j, -, -, e⟩ := pick_facts p
    exact u ⟨k, by rw [h₃ k]; dsimp only; rw [p, Option.bind_some, e]; rfl⟩

/-! ## Sign in suite 1 -/
theorem sign_eval {g : Group (Model.setting ρ W)} {a : Held (Model.setting ρ W)} {s : Store ρ W} {hd v c sd}
    {pad : Fin ρ.n → Wraps ρ} {pk : Fin ρ.K → Option Pick} (e : s.revealed hd = some (v, c))
    (t : ∀ j ∈ c.S.1, τ (.s (.commit g.gid j (sd j))) = (c.commits j, pad j))
    (p : ∀ k, steerAt (fun y => τ (.f y)) g.A g.key ρ.hidden c.mu (openSum ρ.t (c.sum k - ∑ j ∈ c.S.1, pad j k)) = pk k)
    (n : ∃ k, (pk k).isSome) :
    let lb : Dig := τ (.s (.challenges c.ssid fun k => (pk k).elim (List.replicate 48 0) (·.ctilde)))
    let z (k) := (pk k).bind fun y => eval (hand τ a) (share a.toShare c.S v lb k y.c)
    let o := eval (hand τ a) (session g a.toShare (.sign hd sd) s)
    o.1 = some z ∧ o.2.2 = [.answer c.ssid ((List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (pk k).map (k, ·.point))] ∧
      o.2.1.offered = s.offered := by
  intro lb z
  have e₁ : eval (hand τ a) (each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)) =
      fun j => (c.commits j, if j ∈ c.S.1 then pad j else 0) := by
    rw [eval_each]; funext j; split
    · next m => exact t j m
    · rfl
  have e₂ : eval (hand τ a) (picks g fips c (∑ j, if j ∈ c.S.1 then pad j else 0)) = pk := by
    rw [sum_ite_mem, univ_inter, picks, eval_each]; funext k
    rw [eval_steer (φ := fun y => τ (.f y)) fun _ => rfl, ← p, Finset.sum_apply]
  have e₃ : eval (hand τ a) (each ρ.K fun k => (pk k).elim (pure none) fun y => share a.toShare c.S v lb k y.c) = z := by
    rw [eval_each]; funext k; simp only [z]; cases pk k <;> rfl
  simp only [session, e, eval_bind]
  erw [e₁]
  rw [if_pos (by exact fun _ => rfl), eval_bind]
  erw [e₂]
  rw [if_pos n, eval_bind, eval_bind]
  erw [e₃]
  exact ⟨rfl, rfl, rfl⟩
variable (x) in
/-- The values at the end of a session of suite 1. -/
structure Closed (r : Result ρ W) : Prop extends Open x r.toOpened where
  flag : ∀ i k, r.flag i k = (r.z i k).isSome
  last : ∀ i ∈ x.S.1, (r.last i).1.offered (r.next i)
  signed : ∃ ssid lb, ∀ i ∈ x.S.1, (r.kept i).2 = [.bind x.S ssid (format x.ctx x.msg)] ∧
    (∀ k, r.z i k = (pickAt x (r.steer k).1).bind fun y => eval (hand x.τ (x.a i)) (share (x.a i).toShare x.S (x.v i) lb k y.c)) ∧
    (r.last i).2 = [.answer ssid ((List.finRange ρ.K).filterMap fun k => (r.z i k).bind fun _ => (pickAt x (r.steer k).1).map (k, ·.point))]
theorem closing_upto {o : Opened ρ W} (h : Open x o) : Upto x.τ B (closing x false o) (Closed x) := by
  obtain ⟨c, cS, cm, sum, t, kept⟩ := h.kept
  let pk (k) := pickAt x (o.steer k).1
  have n : ∃ k, (pk k).isSome := h.picked.imp fun k u => by
    rw [h.steer k] at u
    simp only [pk]; rw [h.steer k]
    exact Option.isSome_of_isSome_bind u
  let lb : Dig := x.τ (.s (.challenges c.ssid fun k => (pk k).elim (List.replicate 48 0) (·.ctilde)))
  rw [closing, if_neg (by simp)]
  refine upto_bind (upto_ask (Q := fun i r => (r.1 = fun k => (pk k).bind fun y => eval (hand x.τ (x.a i))
      (share (x.a i).toShare x.S (x.v i) lb k y.c)) ∧
    r.2.2 = [.answer c.ssid ((List.finRange ρ.K).filterMap fun k => (r.1 k).bind fun _ => (pk k).map (k, ·.point))] ∧
    r.2.1.offered = (o.kept i).1.offered) fun i a r e => ?_) fun o₃ h₃ => upto_pure ⟨h, fun _ _ => rfl,
      fun i a => (h₃ i a).2.2 ▸ h.next i a, c.ssid, lb, fun i a => ⟨(kept i a).2, congrFun (h₃ i a).1, (h₃ i a).2.1⟩⟩
  rw [may_sure (nd_sign _ _ _)] at e
  have := sign_eval (τ := x.τ) (g := x.g) (a := x.a i) (sd := o.sd) (pk := pk) (pad := fun j => (x.v j).pad) (kept i a).1 (cS ▸ t)
    (fun k => by rw [cS, sum, cm]; rfl) n
  rw [cS] at this
  exact .inr ⟨_, e ▸ this.1, rfl, e ▸ this.2.1, e ▸ this.2.2⟩
theorem whole_upto : Upto x.τ (Why x) (whole x false) (Closed x) := upto_bind opening_upto fun _ h => closing_upto h

/-! ## Accept bits first -/
theorem responds : Responds := by
  intro ρ W τ g a hd sd s f want e l
  have := sign_pair (g := g) (s := s) a.toShare (hand τ a) hd sd f
  rw [fixed_hand, fixed_hand, fixed_eval _ (by exact noDraw_bind (nd_signStep _ _ _ _) fun _ => noDraw_bind (nd_respond _ _ _ _) fun _ => trivial),
    fixed_eval _ (noDraw_map _ (nd_sign _ _ _)), eval_bind, eval_bind, eval_pure, eval_map, this.1, this.2.2 want l (.inl e)]
theorem eval_eachRun [Inhabited α] {why : Stop} : ∀ {n : ℕ} {f : Fin n → Run ρ W α} {v : Fin n → Option α},
    (∀ i, eval τ (f i).run = (v i).elim (.error why) .ok) →
    eval τ (each n f).run = if ∀ i, (v i).isSome then .ok fun i => (v i).getD default else .error why
  | 0, _, _, _ => by rw [if_pos fun i => i.elim0]; exact congrArg Except.ok (Subsingleton.elim _ _)
  | n + 1, f, v, h => by
    refine (eval_bind τ (f 0).run _).trans ?_
    rw [h 0]
    simp only [Fin.forall_fin_succ]
    cases e : v 0 with
    | none => rw [if_neg (by simp)]; rfl
    | some a =>
      refine (eval_bind τ (each n fun i => f i.succ).run _).trans ?_
      rw [eval_eachRun (v := fun i => v i.succ) fun i => h i.succ]
      by_cases u : ∀ i : Fin n, (v i.succ).isSome
      · rw [if_pos u, if_pos ⟨rfl, u⟩]
        exact congrArg Except.ok (funext fun i => Fin.cases (by rw [e]; rfl) (fun _ => rfl) i)
      · rw [if_neg u, if_neg fun q => u q.2]; rfl
theorem nd_eachRun : ∀ {n : ℕ} {f : Fin n → Run ρ W α}, (∀ i, NoDraw (f i).run) → NoDraw (each n f).run
  | 0, _, _ => trivial
  | n + 1, f, h => noDraw_bind (p := (f 0).run) (h 0) fun
    | .ok _ => noDraw_bind (p := (each n fun i => f i.succ).run) (nd_eachRun fun i => h i.succ) fun | .ok _ => trivial | .error _ => trivial
    | .error _ => trivial
section
variable {σ : Type} [Inhabited β] [Inhabited σ] {why : Stop}
  {q : Fin ρ.n → Share (Model.setting ρ W) → Z ρ W (Option β × σ)}
theorem nd_ask (h : ∀ i a, NoDraw (q i a)) : NoDraw (ask x why q).run := nd_eachRun fun i => by
  split
  · refine noDraw_bind (noDraw_map _ (noDraw_via (h ..) fun z => by cases z <;> first | exact noDraw_call _ | trivial)) fun o => ?_
    rcases o with _ | ⟨_ | _, _⟩ <;> trivial
  · trivial
theorem eval_asked {o : Fin ρ.n → Option β × σ} (ho : ∀ i, eval (hand τ (x.a i)) (q i (x.a i).toShare) = o i) :
    eval τ (ask x why q).run = if ∀ i ∈ x.S.1, (o i).1.isSome then
      .ok fun i => if i ∈ x.S.1 then ((o i).1.getD default, (o i).2) else default else .error why := by
  rw [ask, eval_eachRun (v := fun i => if i ∈ x.S.1 then (o i).1.map (·, (o i).2) else some default) fun i => ?_]
  · have c : (∀ i, (if i ∈ x.S.1 then (o i).1.map (·, (o i).2) else some default).isSome) ↔ ∀ i ∈ x.S.1, (o i).1.isSome :=
      forall_congr' fun i => by split <;> simp [*]
    simp only [c]
    split
    · next u =>
      refine congrArg Except.ok (funext fun i => ?_)
      split
      · next a => obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (u i a); rw [e]; rfl
      · rfl
    · rfl
  · split
    · have e : eval τ (ExceptT.lift (step x i (q i)) : Run ρ W _).run = .ok (o i) := by
        rw [← ho]
        have h : (fun z => eval τ ((x.a i).answer (T := Model.signer ρ W) z)) = hand τ (x.a i) := funext fun z => by cases z <;> rfl
        exact (eval_map ..).trans (congrArg Except.ok ((eval_via ..).trans (by rw [h])))
      refine (eval_bind τ (ExceptT.lift (step x i (q i)) : Run ρ W _).run _).trans ?_
      rw [e]
      rcases o i with ⟨_ | _, _⟩ <;> rfl
    · rfl
end
theorem four {K : ℕ} (P : Fin K → Prop) : #{k | firstFour P k} ≤ 4 := by
  by_contra l
  obtain ⟨k, a, top⟩ := exists_max_image ({k | firstFour P k} : Finset (Fin K)) id (card_pos.1 (by omega))
  have u := (of_decide_eq_true (mem_filter.1 a).2).2
  have := card_le_card (s := (({k | firstFour P k} : Finset (Fin K))).erase k) (t := {j | j < k ∧ P j}) fun j b =>
    mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (top j (mem_erase.1 b).2) (mem_erase.1 b).1,
      (of_decide_eq_true (mem_filter.1 (mem_erase.1 b).2).2).1⟩
  rw [card_erase_of_mem a] at this
  omega
theorem closing_same (o : Opened ρ W) : fixed x.τ (closing x true o).run = fixed x.τ (cut x <$> closing x false o).run := by
  have tail {α β : Type} {p : Run ρ W α} {f : α → Run ρ W β} (a : NoDraw p.run) (b : ∀ y, NoDraw (f y).run) :
      NoDraw (p >>= f).run := noDraw_bind (p := p.run) a fun | .ok y => b y | .error _ => trivial
  have step {α β : Type} (p : Run ρ W α) (f : α → Run ρ W β) : eval x.τ (p >>= f).run =
      match eval x.τ p.run with | .ok y => eval x.τ (f y).run | .error b => .error b :=
    (eval_bind x.τ p.run _).trans (by cases eval x.τ p.run <;> rfl)
  obtain ⟨A, hA⟩ : ∃ A : Fin ρ.n → _, ∀ i, Hop.eval (hand x.τ (x.a i)) (Flags.signStep x.g (x.a i).toShare (x.hd i) o.sd
    (o.kept i).1 (x.flagged i)) = A i := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin ρ.n → Option (Fin ρ.K → Option (Vec 5 Fq)) × Store ρ W × List (Note (Model.setting ρ W)), ∀ i,
    Hop.eval (hand x.τ (x.a i)) (session x.g (x.a i).toShare (.sign (x.hd i) o.sd) (o.kept i).1) = D i :=
    ⟨_, fun _ => rfl⟩
  have pair (i) := sign_pair (g := x.g) (s := (o.kept i).1) (x.a i).toShare (hand x.τ (x.a i)) (x.hd i) o.sd (x.flagged i)
  simp only [hA, hD] at pair
  rw [closing, closing, if_pos rfl, if_neg (by simp), _root_.map_bind,
    fixed_eval _ (tail (nd_ask fun _ _ => nd_signStep _ _ _ _) fun _ => tail (nd_ask fun _ _ => nd_respond _ _ _ _) fun _ => by trivial),
    fixed_eval _ (by exact tail (nd_ask fun _ _ => nd_sign _ _ _) fun _ => trivial), step, step, eval_asked hA, eval_asked hD]
  simp only [fun i => (pair i).1, Option.isSome_map]
  split_ifs with u
  swap
  · rfl
  dsimp only
  rw [step, eval_asked fun _ => rfl, if_pos fun i a => by rw [if_pos a, (pair i).2.2 _ (four _) (.inr (u i a)), Option.isSome_map]; exact u i a]
  refine congrArg (fun r => PMF.pure (Except.ok r)) ?_
  have fl (i) : (if i ∈ x.S.1 then ((Option.map (fun z k => Option.isSome (z k)) (D i).1).getD default, (A i).2) else default).1 =
      fun k => Option.isSome ((if i ∈ x.S.1 then ((D i).1.getD default, (D i).2) else default).1 k) := by
    split
    · next a => obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (u i a); rw [e]; rfl
    · rfl
  simp only [cut, fl, Result.mk.injEq, true_and]
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · split
    · next a =>
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (u i a)
      simp only [(pair i).2.2 _ (four _) (.inr (u i a)), e, Option.map_some, Option.getD_some]
    · funext k; exact (ite_self _).symm
  · split
    · exact (pair i).2.1
    · rfl
theorem same : Same := fun _ _ x => by
  rw [whole, whole, _root_.map_bind]
  refine (fixed_bind (opening x).run _).trans ((congrArg _ (funext fun o => ?_)).trans (fixed_bind (opening x).run _).symm)
  cases o with
  | error b => rfl
  | ok o => exact closing_same o
/-- The outcomes with accept bits first are the outcomes of suite 1, cut. -/
theorem gives_first {o} : Gives x true o ↔ ∃ o', Gives x false o' ∧ o = cut x <$> o' := by
  rw [Gives, same]
  refine (may_bind (p := (whole x false).run)).trans (exists_congr fun o' => and_congr_right fun _ => ?_)
  cases o' <;> exact may_pure
end Rime.Correctness
