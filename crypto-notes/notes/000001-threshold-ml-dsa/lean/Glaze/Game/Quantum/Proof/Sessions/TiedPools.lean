import Glaze.Game.Quantum.Proof.Sessions.TiedDefs
import Glaze.Game.Proof.Sessions.StepsReal
import Glaze.Game.Proof.Sessions.StepsLoops
/-! # The check on both sides -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Sess (update_on update_off coupled_left coupled_bind coupled_same)

/-- Answers that are never read. -/
def unread : (x : Bytes ⊕ Ora Γ) → Hashes Γ x | .inl _ => 0 | .inr z => z.law.support_nonempty.some
/-- The distribution of an answer of the check, with its next state. -/
def chk (c : Option (Party Γ.ρ)) (x : Ask Γ) (z : Sess.Pools Γ) : PMF (x.Ans × Sess.Pools Γ) := fixed unread (check c x z)
theorem law_idle {Q α σ : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (hp : Runs (fun _ => False) P p)
    (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (G : (x : Q) → R x) : lawWith h p s = (fixed G p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, ih _ (hp _)]
  | ask x k ih => exact hp.1.elim
theorem mem_fixed {Q α : Type} {R : Q → Type} {ok : Q → Prop} {P : α → Prop} {p : Prog Q R α} (hp : Runs ok P p) (G : (x : Q) → R x) :
    ∀ r ∈ (fixed G p).support, P r := by
  induction p with
  | ret a => intro r hr; rwa [(PMF.mem_support_pure_iff ..).1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) r hb
  | ask x k ih => exact ih _ (hp.2 _)
/-- The check under any host. -/
theorem law_check {σ : Type} (h : (x : Bytes ⊕ Ora Γ) → σ → PMF (Hashes Γ x × σ)) (c x z) (s : σ) :
    lawWith h (check c x z) s = (chk c x z).map (·, s) := law_idle (Sess.runs_check c x z) h s _
theorem law_checked {σ : Type} (h : (x : Desk Γ ⊕ Bytes) → σ → PMF (Two Desk.Ans (fun _ => Out) x × σ)) (c x z) (s : σ) :
    lawWith h (checked c x z) s = (chk c x z).map (·, s) := by rw [checked, lawWith_via, law_check]
variable (F : Ctx Γ)
theorem leftIn_ask (c x) (u : LSt Γ) : leftIn F (.ask c x) u = (chk c x u.1.pools).map fun r => (r.1, ⟨u.1.vault, r.2⟩, u.2) := by
  simp only [leftIn, under, parties, lawWith_map, law_checked, PMF.map_comp]; rfl
theorem rightIn_ask (c x) (v : RSt Γ) :
    rightIn F (.ask c x) v = (chk c x v.1.1.pools).map fun r => (r.1, (⟨v.1.1.vault, r.2⟩, v.1.2), v.2) := by
  simp only [rightIn, under, watched, Sess.real, lawWith_map, law_check, PMF.map_comp]; rfl

/-! ## What a call keeps -/
/-- What is set in a pool stays. -/
structure Kept (p p' : Pool Γ) : Prop where
  set : p'.set = p.set
  blocks : p'.blocks = p.blocks
  tag : p.tag ≠ none → p'.tag = p.tag
  entries : ∀ l, p.entries l ≠ none → p'.entries l = p.entries l
  twists : ∀ n, p.twists n ≠ none → p'.twists n = p.twists n
  shares : ∀ n, p.shares n ≠ none → p'.shares n = p.shares n
theorem Kept.refl (p : Pool Γ) : Kept p p := ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Kept.trans {p p' p'' : Pool Γ} (h : Kept p p') (h' : Kept p' p'') : Kept p p'' :=
  ⟨h'.set.trans h.set, h'.blocks.trans h.blocks, fun e => (h'.tag ((h.tag e).trans_ne e)).trans (h.tag e),
    fun l e => (h'.entries l ((h.entries l e).trans_ne e)).trans (h.entries l e),
    fun l e => (h'.twists l ((h.twists l e).trans_ne e)).trans (h.twists l e),
    fun l e => (h'.shares l ((h.shares l e).trans_ne e)).trans (h.shares l e)⟩
def Grow (z z' : Sess.Pools Γ) : Prop := ∀ id p, z id = some p → ∃ p', z' id = some p' ∧ Kept p p'
theorem Grow.refl (z : Sess.Pools Γ) : Grow z z := fun _ p h => ⟨p, h, .refl p⟩
theorem Grow.trans {z z' z'' : Sess.Pools Γ} (h : Grow z z') (h' : Grow z' z'') : Grow z z'' := fun id p e =>
  let ⟨p', e', k⟩ := h id p e; let ⟨p'', e'', k'⟩ := h' id p' e'; ⟨p'', e'', k.trans k'⟩
/-- A change of both checks in which nothing is proved. -/
structure Calm (z z' z₁ z₁' : Sess.Pools Γ) : Prop where
  level : Level z₁ z₁'
  grow : Grow z' z₁'
  left : pv z₁ = pv z
  right : pv z₁' = pv z'
variable {z z' z₁ z₁' : Sess.Pools Γ}
theorem Calm.refl (h : Level z z') : Calm z z' z z' := ⟨h, .refl _, rfl, rfl⟩
theorem Calm.trans {z₂ z₂'} (h : Calm z z' z₁ z₁') (h' : Calm z₁ z₁' z₂ z₂') : Calm z z' z₂ z₂' :=
  ⟨h'.level, h.grow.trans h'.grow, h'.left.trans h.left, h'.right.trans h.right⟩
theorem Level.refl (z : Sess.Pools Γ) : Level z z := fun _ => rfl
theorem Level.symm (h : Level z z') : Level z' z := fun id => (h id).symm
theorem Level.trans {z''} (h : Level z z') (h' : Level z' z'') : Level z z'' := fun id => (h id).trans (h' id)
theorem Level.cases (h : Level z z') (id : B32) :
    z id = none ∧ z' id = none ∨ ∃ p q, z id = some p ∧ z' id = some { p with proved := q } := by
  have e := h id
  rcases a : z id with _ | p <;> rcases b : z' id with _ | p' <;> simp only [a, b, Option.map, reduceCtorEq] at e
  · exact .inl ⟨rfl, rfl⟩
  · refine .inr ⟨p, p'.proved, rfl, congrArg some ?_⟩
    cases p; cases p'; cases e; rfl
theorem Level.tag (h : Level z z') (id : B32) : (z id).bind (·.tag) = (z' id).bind (·.tag) := by
  rcases h.cases id with ⟨a, b⟩ | ⟨p, q, a, b⟩ <;> rw [a, b]; rfl
theorem Level.put (h : Level z z') (id : B32) (p : Pool Γ) (q) : Level (update z id (some p)) (update z' id (some { p with proved := q })) :=
  fun id' => by
    by_cases e : id' = id
    · subst e; rw [update_self, update_self]; rfl
    · rw [update_of_ne e, update_of_ne e]; exact h id'
theorem Grow.put {id : B32} {p' : Pool Γ} (h : ∀ p, z id = some p → Kept p p') : Grow z (update z id (some p')) := fun id' p e => by
  by_cases c : id' = id
  · subst c; exact ⟨p', update_self .., h p e⟩
  · exact ⟨p, (update_of_ne c ..).trans e, .refl p⟩
theorem pv_put (z : Sess.Pools Γ) (id : B32) (p : Pool Γ) (x) : pv (update z id (some p)) x = if x.1 = id then p.proved x.2 else pv z x := by
  split_ifs with e
  · rw [pv, e, update_self]; rfl
  · rw [pv, update_of_ne e]; rfl
theorem pv_same {id : B32} {p : Pool Γ} (h : ∀ y, p.proved y = pv z (id, y)) : pv (update z id (some p)) = pv z := funext fun x => by
  rw [pv_put]; split_ifs with e
  · rw [h, ← e]
  · rfl
theorem pv_proved {id : B32} {p : Pool Γ} {q : Claimed Γ → Option ℤ} (h : ∀ y, q y = pv z (id, y)) {y r} {_ : DecidableEq (Claimed Γ)}
    {_ : DecidableEq (B32 × Claimed Γ)} (e : p.proved = update q y (some r)) : pv (update z id (some p)) = update (pv z) (id, y) (some r) :=
  funext fun x => by
    rw [pv_put, e]
    by_cases c : x = (id, y)
    · subst c; rw [if_pos rfl, update_on, update_on]
    · rw [update_off c]; split_ifs with e
      · rw [update_off fun a => c (Prod.ext e a), h, ← e]
      · rfl
theorem Holds.grow {id n l c o r} (h : Holds z id n l c o r) (g : Grow z z') : Holds z' id n l c o r := by
  obtain ⟨q, hq, ⟨a1, a2, a3⟩, w, hw, E, hE, e, he, ok⟩ := h
  obtain ⟨q', hq', k⟩ := g id q hq
  refine ⟨q', hq', ⟨(k.tag a1).trans_ne a1, k.set ▸ a2, k.blocks ▸ a3⟩, w, (k.twists n (hw ▸ nofun)).trans hw, E,
    (k.shares n (hE ▸ nofun)).trans hE, e, ?_, ok⟩
  rwa [k.entries l fun c => by rw [c] at he; cases he]

/-! ## One call -/
/-- One call on a pool of the check. -/
abbrev srv (p : Pool Γ) (c : Option (Party Γ.ρ)) (x : Ask Γ) : Sess.OnHashes Γ (x.Ans × Pool Γ) :=
  p.serve (sample (Common.unif _)) (fun _ _ => sample (indep fun _ => Γ.R.twist)) (fun p => sample (sharing p.set)) c x
theorem chk_eq (c x) (z : Sess.Pools Γ) : chk c x z = (poolFor z x).elim (.pure (x.refuse, z)) fun p =>
    (fixed unread (srv p c x)).map fun r => (r.1, update z x.pool (some r.2)) := by
  rw [chk, check]; cases poolFor z x
  · rfl
  · exact fixed_map ..
theorem runs_drawn {Q ι β : Type} {R : Q → Type} {ok : Q → Prop} (t : ι → Option β) (n : ι) (p : PMF β) :
    Runs (R := R) ok (fun r => r.2 n = some r.1 ∧ ∀ m, t m ≠ none → r.2 m = t m) (cell t n (sample p)) := by
  unfold cell
  rcases e : t n with _ | v
  · exact fun v => ⟨by dsimp only; exact update_on, fun m hm => by dsimp only; exact update_off fun c : m = n => hm (c ▸ e)⟩
  · exact ⟨e, fun _ _ => rfl⟩
/-- The calls that neither write nor read a proved statement. -/
def Calmly (c : Option (Party Γ.ρ)) : Ask Γ → Prop | .check .. => False | .prove .. => c = none | _ => True
theorem srv_calm {c x} (hx : Calmly c x) (p : Pool Γ) (q) :
    srv { p with proved := q } c x = (fun r => (r.1, { r.2 with proved := q })) <$> srv p c x := by
  rcases c with _ | i <;> cases x <;> simp only [Calmly, reduceCtorEq] at hx <;> simp only [srv, Pool.serve]
  all_goals first | rfl | (split_ifs <;> first | rfl | (simp only [Functor.map_map]))
theorem srv_kept {c x} (hx : Calmly c x) (p : Pool Γ) : Runs (fun _ => False) (fun r => Kept p r.2 ∧ r.2.proved = p.proved) (srv p c x) := by
  rcases c with _ | i <;> cases x <;> simp only [Calmly, reduceCtorEq] at hx <;> simp only [srv, Pool.serve]
  all_goals first
    | exact ⟨.refl p, rfl⟩
    | exact Runs.ite (fun h _ => ⟨⟨rfl, rfl, fun e => absurd h.1 e, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩) fun _ => ⟨.refl p, rfl⟩
    | exact Runs.ite (fun _ => Runs.map ((runs_drawn p.twists _ _).mono (fun _ h => h) fun r h =>
        ⟨⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, h.2, fun _ _ => rfl⟩, rfl⟩)) fun _ => ⟨.refl p, rfl⟩
    | exact Runs.ite (fun _ => Runs.map ((runs_drawn p.shares _ _).mono (fun _ h => h) fun r h =>
        ⟨⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, h.2⟩, rfl⟩)) fun _ => ⟨.refl p, rfl⟩
    | refine Runs.pure ?_
  · split_ifs
    · exact ⟨⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
    · exact ⟨.refl p, rfl⟩
  · split_ifs with h
    · exact ⟨⟨rfl, rfl, fun _ => rfl, fun l e => update_off fun c => e (c ▸ h.2), fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
    · exact ⟨.refl p, rfl⟩
theorem Level.poolFor (h : Level z z') (x : Ask Γ) : poolFor z x = none ∧ poolFor z' x = none ∨ ∃ p q, poolFor z x = some p ∧
    poolFor z' x = some { p with proved := q } ∧ (∀ y, p.proved y = pv z (x.pool, y)) ∧ (∀ y, q y = pv z' (x.pool, y)) ∧
    ∀ p', z' x.pool = some p' → p' = { p with proved := q } := by
  rcases h.cases x.pool with ⟨a, b⟩ | ⟨p, q, a, b⟩
  · cases x
    case join id S B =>
      dsimp only [Ask.pool] at a b
      simp only [Game.poolFor, a, b, Option.none_or, Ask.pool, pv, Option.bind_none]
      split_ifs
      · exact .inr ⟨_, fun _ => none, rfl, rfl, fun _ => rfl, fun _ => rfl, nofun⟩
      · exact .inl ⟨rfl, rfl⟩
    all_goals exact .inl ⟨a, b⟩
  · refine .inr ⟨p, q, ?_, ?_, fun y => by rw [pv, a]; rfl, fun y => by rw [pv, b]; rfl, fun p' e => Option.some.inj (e.symm.trans b)⟩
    · cases x <;> first | exact a | exact (congrArg (Option.or · _) a).trans (Option.some_or ..)
    · cases x <;> first | exact b | exact (congrArg (Option.or · _) b).trans (Option.some_or ..)
/-- A call that touches no proved statement gives one answer on both sides. -/
theorem chk_calm (h : Level z z') {c x} (hx : Calmly c x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Calm z z' r.2 r'.2) 1 0 (chk c x z) (chk c x z') := by
  rw [chk_eq, chk_eq]
  rcases h.poolFor x with ⟨a, b⟩ | ⟨p, q, a, b, h1, h2, h3⟩ <;> rw [a, b]
  · exact Coupled.pure ⟨rfl, .refl h⟩
  rw [Option.elim_some, Option.elim_some, srv_calm hx p q, fixed_map, PMF.map_comp]
  refine Coupled.map ((coupled_left (Coupled.refl _) (mem_fixed (srv_kept hx p) unread)).mono ?_ le_rfl le_rfl)
  rintro r _ ⟨rfl, k, e⟩
  refine ⟨rfl, h.put _ _ _, Grow.put fun p' e' => ?_, pv_same fun y => by rw [e, h1], pv_same h2⟩
  rw [h3 p' e']; exact ⟨k.set, k.blocks, k.tag, k.entries, k.twists, k.shares⟩
theorem chk_tag (c id) (z : Sess.Pools Γ) : chk c (.tag id) z = .pure ((z id).bind (·.tag), z) := by
  rw [chk_eq]; rcases e : z id with _ | p <;> simp only [poolFor, Ask.pool, e, Option.elim]
  · rfl
  · have : srv p c (.tag id) = pure (p.tag, p) := by cases c <;> rfl
    rw [this, fixed_pure, PMF.pure_map, ← e, update_eq_self, e]; rfl
theorem chk_check (c id x) (z : Sess.Pools Γ) : chk c (.check id x) z = .pure (decide (pv z (id, x) ≠ none), z) := by
  rw [chk_eq]; rcases e : z id with _ | p <;> simp only [poolFor, Ask.pool, e, Option.elim, pv]
  · simp [Ask.refuse]
  · have : srv p c (.check id x) = pure (decide (p.proved x ≠ none), p) := by cases c <;> rfl
    rw [this, fixed_pure, PMF.pure_map, ← e, update_eq_self, e]; rfl
/-- A tossed pool gives the twists of each of its attempts. -/
theorem chk_twist (c) {id n q} (hq : z id = some q) (ht : q.tag ≠ none) (hn : n < q.blocks * Γ.ρ.K) :
    ∀ r ∈ (chk c (.twist id n) z).support, r.1 ≠ none := by
  rw [chk_eq]; simp only [poolFor, Ask.pool, hq, Option.elim]
  have : srv q c (.twist id n) = (fun r => (some r.1, { q with twists := r.2 })) <$> cell q.twists n (sample (indep fun _ => Γ.R.twist)) := by
    cases c <;> exact if_pos ⟨ht, hn⟩
  rw [this, fixed_map, PMF.map_comp]
  intro r hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact nofun
/-- A call to join that is taken leaves a pool with the number of blocks that it names. -/
theorem chk_join (i id S B) (z : Sess.Pools Γ) :
    ∀ r ∈ (chk (some i) (.join id S B) z).support, r.1 = true → ∃ q, r.2 id = some q ∧ q.blocks = B := by
  rw [chk_eq]
  rcases poolFor z (.join id S B) with _ | p <;> intro r hr e
  · rw [(PMF.mem_support_pure_iff ..).1 hr] at e; cases e
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨y.2, update_self .., ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    split_ifs at e ⊢ with c
    exact c.2.1

/-! ## Proofs -/
/-- The twists and the shares that a proof reads. -/
def bothCells (p : Pool Γ) (n : ℕ) : Sess.OnHashes Γ (((Party Γ.ρ → Twist Γ.R) × (ℕ → Option (Party Γ.ρ → Twist Γ.R))) ×
    (Party Γ.ρ → Score) × (ℕ → Option (Party Γ.ρ → Score))) := do
  let w ← cell p.twists n (sample (indep fun _ => Γ.R.twist)); let E ← cell p.shares n (sample (sharing p.set)); pure (w, E)
theorem runs_both (p : Pool Γ) (n : ℕ) : Runs (fun _ => False) (fun y => (y.1.2 n = some y.1.1 ∧ ∀ m, p.twists m ≠ none → y.1.2 m = p.twists m) ∧
    y.2.2 n = some y.2.1 ∧ ∀ m, p.shares m ≠ none → y.2.2 m = p.shares m) (bothCells p n) :=
  (runs_drawn ..).bind fun _ h => (runs_drawn ..).bind fun _ h' => ⟨h, h'⟩
theorem srv_prove (p : Pool Γ) (l id n ct c o r) : srv p (some l) (.prove id n ct c o r) =
    if p.tag ≠ none ∧ l ∈ p.set ∧ n < p.blocks * Γ.ρ.K then (fun y =>
      let ok := ∃ e ∈ (p.entries l).bind (· n), e.Proves Γ.ρ (y.1.1 l) c r (o - y.2.1 l)
      (decide ok, { p with twists := y.1.2, shares := y.2.2, proved := if ok then update p.proved (n, l, ct, c, o) (some r) else p.proved })) <$>
      bothCells p n else pure (false, p) := by
  simp only [srv, Pool.serve, bothCells]
  split_ifs
  · rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun w => ?_)
    rw [LawfulMonad.bind_assoc]; rfl
  · rfl
/-- One proof under two contents. -/
theorem chk_prove (h : Level z z') (l id n ct ct' c o r) : Coupled (fun y y' => y.1 = y'.1 ∧ Level y.2 y'.2 ∧ Grow z' y'.2 ∧
      pv y.2 = (if y.1 = true then update (pv z) (id, n, l, ct, c, o) (some r) else pv z) ∧
      pv y'.2 = (if y.1 = true then update (pv z') (id, n, l, ct', c, o) (some r) else pv z') ∧ (y.1 = true → Holds y'.2 id n l c o r)) 1 0
    (chk (some l) (.prove id n ct c o r) z) (chk (some l) (.prove id n ct' c o r) z') := by
  rw [chk_eq, chk_eq]
  rcases h.poolFor (.prove id n ct c o r) with ⟨a, b⟩ | ⟨p, q, a, b, h1, h2, h3⟩
  · rw [a, show poolFor z' (.prove id n ct' c o r) = none from b]
    exact Coupled.pure ⟨rfl, h, .refl _, rfl, rfl, nofun⟩
  rw [a, show poolFor z' (.prove id n ct' c o r) = some _ from b, Option.elim_some, Option.elim_some, srv_prove, srv_prove]
  dsimp only [Ask.pool] at h1 h2 h3 ⊢
  split_ifs with g
  · rw [fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((coupled_left (Coupled.refl _) (mem_fixed (runs_both p n) unread)).mono ?_ le_rfl le_rfl)
    rintro y _ ⟨rfl, k, k'⟩
    dsimp only [comp_apply]
    refine ⟨rfl, h.put _ _ _, Grow.put fun p' e' => ?_, ?_, ?_, fun ok => ⟨_, update_self .., g, _, k.1, _, k'.1, of_decide_eq_true ok⟩⟩
    · rw [h3 p' e']; exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, k.2, k'.2⟩
    · simp only [decide_eq_true_eq]; split_ifs with ok
      exacts [pv_proved h1 rfl, pv_same h1]
    · simp only [decide_eq_true_eq]; split_ifs with ok
      exacts [pv_proved h2 rfl, pv_same h2]
  · rw [fixed_pure, fixed_pure, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, h.put _ _ _, Grow.put fun p' e' => h3 p' e' ▸ .refl _, pv_same h1, pv_same h2, nofun⟩
/-- A proof that was taken is taken again under any content. -/
theorem chk_again {id n l c o r} (h : Holds z id n l c o r) (ct : Dig) : ∃ z₁, chk (some l) (.prove id n ct c o r) z = .pure (true, z₁) ∧
    Level z z₁ ∧ Grow z z₁ ∧ pv z₁ = update (pv z) (id, n, l, ct, c, o) (some r) := by
  obtain ⟨q, hq, g, w, hw, E, hE, ok⟩ := h
  refine ⟨update z id (some { q with proved := update q.proved (n, l, ct, c, o) (some r) }), ?_, ?_,
    Grow.put fun p e => Option.mem_unique hq e ▸ ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    pv_proved (q := q.proved) (fun y => by rw [pv, show z id = some q from hq]; rfl) rfl⟩
  · rw [chk_eq, show poolFor z (.prove id n ct c o r) = some q from hq, Option.elim_some, srv_prove, if_pos g]
    simp only [bothCells, cell, show q.twists n = some w from hw, show q.shares n = some E from hE, Option.elim_some, pure_bind, map_pure,
      fixed_pure, PMF.pure_map, ok, decide_true, if_true]; rfl
  · have := (Level.refl z).put id q (update q.proved (n, l, ct, c, o) (some r))
    rwa [← show z id = some q from hq, update_eq_self] at this

/-! ## Frames -/
variable {F} {N : Notes Γ} {led : Party Γ.ρ → Ledger Γ} {u : LSt Γ} {v : RSt Γ}
theorem Backed.grow {l} {R : Sess.Real Γ} (h : Backed F l R) (g : Grow R.pools z') : Backed F l ⟨R.vault, z'⟩ := fun i id p e =>
  let ⟨a, ⟨q, hq, b, c⟩, d⟩ := h i id p e; let ⟨q', hq', k⟩ := g id q hq
  ⟨a, ⟨q', hq', k.blocks.trans b, fun t => (k.tag (c t)).trans_ne (c t)⟩, d⟩
/-- New pools, and new notes on proofs. -/
theorem Good.repool (H : Good F N led u v) {pr} (g : Grow v.1.1.pools z₁') (h : Proofs F N.twin N.spare pr z₁ z₁') :
    Good F { N with proved := pr } led (⟨u.1.vault, z₁⟩, u.2) ((⟨v.1.1.vault, z₁'⟩, v.1.2), v.2) :=
  ⟨H.key, H.pair, H.lone, H.keys, H.vault, H.ledger, H.backed.grow g, h, H.seeds, H.contents, H.masks⟩
theorem Proofs.calm {tw spare pr} (H : Proofs F tw spare pr z z') (h : Calm z z' z₁ z₁') : Proofs F tw spare pr z₁ z₁' :=
  ⟨h.level, h.left ▸ H.noted, fun id n l ct c o r e => (H.holds id n l ct c o r e).grow h.grow, h.right ▸ H.corrupt,
    h.left ▸ h.right ▸ H.left, h.left ▸ h.right ▸ H.right⟩
theorem Good.calm (H : Good F N led u v) (h : Calm u.1.pools v.1.1.pools z₁ z₁') :
    Good F N led (⟨u.1.vault, z₁⟩, u.2) ((⟨v.1.1.vault, z₁'⟩, v.1.2), v.2) := H.repool h.grow (H.proofs.calm h)

/-! ## Operations that only call the check -/
/-- The check as the host of party `i`. -/
def askHost (i : Party Γ.ρ) : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Sess.Pools Γ → PMF (Two (Hashes Γ) Ask.Ans x × Sess.Pools Γ)
  | .inl y, z => .pure (unread y, z)
  | .inr x, z => chk (some i) x z
theorem law_asks {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {i : Party Γ.ρ}
    {lk : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Sess.Pools Γ → Prog Q R (Two (Hashes Γ) Ask.Ans x × Sess.Pools Γ)} {s : σ}
    (e : ∀ x z, lawWith h (lk (.inr x) z) s = (chk (some i) x z).map (·, s)) {P : α → Prop} {p : Calls Γ α}
    (hp : Runs (·.isRight) P p) (z : Sess.Pools Γ) : lawWith h (p.serve lk z) s = (lawWith (askHost i) p z).map (·, s) := by
  induction p generalizing z with
  | ret a => exact (PMF.pure_map (·, s) (a, z)).symm
  | draw l k ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih _ (hp _)]
  | ask x k ih =>
    rcases x with x | x
    · exact absurd hp.1 Bool.false_ne_true
    · rw [Prog.serve, ← Prog.bind_eq, lawWith_seq, e, PMF.bind_map, lawWith, PMF.map_bind]
      exact congrArg _ (funext fun r => ih _ (hp.2 _) _)
/-- The operations whose code calls the check alone. -/
def AskOp : Op Γ → Prop | .join .. | .tag _ | .score .. | .prove .. | .check .. => True | _ => False
theorem runs_askOp {x : Op Γ} (hx : AskOp x) (k i V) : Runs (·.isRight) (fun _ => True) (operate k i x V) := by
  cases x with
  | tag | prove | check => exact ⟨rfl, fun _ => trivial⟩
  | join id S B =>
    exact Runs.call_bind rfl fun _ => Runs.ite (fun _ => Runs.sample_bind fun _ => Runs.ite (fun _ => ⟨rfl, fun _ => trivial⟩)
      fun _ => trivial) fun _ => trivial
  | score id S n c =>
    refine Runs.call_bind rfl fun E => ?_
    split
    · exact fun _ => trivial
    · trivial
  | _ => exact hx.elim
variable (F)
theorem left_asks (i) {x : Op Γ} (hx : AskOp x) (u : LSt Γ) : leftOp F i x u =
    (lawWith (askHost i) (operate F.k i x (u.1.vault i)) u.1.pools).map fun r => (r.1.1, ⟨update u.1.vault i r.1.2, r.2⟩, u.2) := by
  have e : parties F.U.1 F.k (.act i x) u.1 = (fun r => (r.1.1, ⟨update u.1.vault i r.1.2, r.2⟩)) <$> (operate F.k i x (u.1.vault i)).serve (fun
      | .inl (.inl y), z => (·, z) <$> hash y | .inl (.inr y), z => (·, z) <$> desk (.look y) | .inr x, z => checked (some i) x z) u.1.pools := by
    cases x <;> first | exact hx.elim | rfl
  rw [leftOp, leftIn, under, e, lawWith_map, law_asks (i := i) (fun x z => law_checked ..) (runs_askOp hx ..), PMF.map_comp, PMF.map_comp]; rfl
theorem right_asks (i) {x : Op Γ} (hx : AskOp x) (v : RSt Γ) : rightOp F i x v =
    (lawWith (askHost i) (operate F.k i x (v.1.1.vault i)) v.1.1.pools).map fun r => (r.1.1, (⟨update v.1.1.vault i r.1.2, r.2⟩,
      v.1.2.note F.U v.1.1 ⟨update v.1.1.vault i r.1.2, r.2⟩ (.act i x) r.1.1), v.2) := by
  rw [rightOp, rightIn, under, watched, Sess.real, lawWith_map, lawWith_map,
    law_asks (i := i) (fun x z => law_check ..) (runs_askOp hx ..), PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem left_tag (i id) (u : LSt Γ) : leftOp F i (.tag id) u = .pure ((u.1.pools id).bind (·.tag), u) := by
  simp only [left_asks F i (x := .tag id) trivial, operate, ask, lawWith_map, lawWith_call, askHost, chk_tag, PMF.pure_map, update_eq_self]
theorem right_tag (i id) (v : RSt Γ) : rightOp F i (.tag id) v = .pure ((v.1.1.pools id).bind (·.tag), v) := by
  simp only [right_asks F i (x := .tag id) trivial, operate, ask, lawWith_map, lawWith_call, askHost, chk_tag, PMF.pure_map, update_eq_self]; rfl
theorem left_check (i id x) (u : LSt Γ) : leftOp F i (.check id x) u = .pure (decide (pv u.1.pools (id, x) ≠ none), u) := by
  simp only [left_asks F i (x := .check id x) trivial, operate, ask, lawWith_map, lawWith_call, askHost, chk_check, PMF.pure_map, update_eq_self]
theorem right_check (i id x) (v : RSt Γ) : rightOp F i (.check id x) v = .pure (decide (pv v.1.1.pools (id, x) ≠ none), v) := by
  simp only [right_asks F i (x := .check id x) trivial, operate, ask, lawWith_map, lawWith_call, askHost, chk_check, PMF.pure_map,
    update_eq_self]; rfl
theorem left_prove (i id n ct c o) (u : LSt Γ) : leftOp F i (.prove id n ct c o) u =
    (chk (some i) (.prove id n ct c o (((u.1.vault i).drawn (id, n)).elim 0 (·.1.1))) u.1.pools).map fun r => (r.1, ⟨u.1.vault, r.2⟩, u.2) := by
  simp only [left_asks F i (x := .prove id n ct c o) trivial, operate, ask, lawWith_map, lawWith_call, askHost, PMF.map_comp, comp_def,
    update_eq_self]
theorem right_prove (i id n ct c o) (v : RSt Γ) : rightOp F i (.prove id n ct c o) v =
    (chk (some i) (.prove id n ct c o (((v.1.1.vault i).drawn (id, n)).elim 0 (·.1.1))) v.1.1.pools).map fun r =>
      (r.1, (⟨v.1.1.vault, r.2⟩, v.1.2.halt (if r.1 = false then some (.fail i) else none)), v.2) := by
  simp only [right_asks F i (x := .prove id n ct c o) trivial, operate, ask, lawWith_map, lawWith_call, askHost, PMF.map_comp, comp_def,
    update_eq_self]; rfl
variable {F}
/-- A score is the same draw on both sides. -/
theorem score_tied (H : Good F N led u v) (i id S n c) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Good F N led r.2 r'.2 ∧ r.2.2 = u.2 ∧ r'.2.1.2 = v.1.2 ∧ r'.2.2 = v.2) 1 0
      (leftOp F i (.score id S n c) u) (rightOp F i (.score id S n c) v) := by
  rw [left_asks F i (x := .score id S n c) trivial, right_asks F i (x := .score id S n c) trivial]
  refine Coupled.map (Coupled.mono (Rel := fun r r' => r.1.1 = r'.1.1 ∧ r.1.2 = u.1.vault i ∧ r'.1.2 = v.1.1.vault i ∧
    Calm u.1.pools v.1.1.pools r.2 r'.2) ?_ (fun r r' ⟨a, b, c, d⟩ => ?_) le_rfl le_rfl)
  · simp only [operate, ask, lawWith_call_seq, askHost]
    refine coupled_bind (chk_calm H.proofs.level (x := .share id n) trivial) ?_
    rintro ⟨E, z₁⟩ ⟨_, z₁'⟩ ⟨rfl, k⟩
    have e := H.vault i
    rw [show (u.1.vault i).listed = (v.1.1.vault i).listed by rw [e], show (u.1.vault i).drawn = (v.1.1.vault i).drawn by rw [e],
      show (u.1.vault i).key = (v.1.1.vault i).key by rw [e]]
    dsimp only
    split
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ e => ⟨by subst e; rfl, rfl, rfl, k⟩) le_rfl le_rfl)
    · exact Coupled.pure ⟨rfl, rfl, rfl, k⟩
  · refine ⟨a, ?_, rfl, rfl, rfl⟩
    rw [b, c, update_eq_self, update_eq_self]; exact H.calm d

end Glaze.Game.Quantum.Sessions.Pairing
