import Ml87.Glaze.Centred.Proof.Service.Game
import Ml87.Glaze.Centred.Proof.Service.Kem
import Ml87.Glaze.Common.Tools.OracleTable
-- A copy of `Glaze.Centred.Proof.Plants.FollowsReal` at the constants of ML-DSA-87.
/-! # The client over the ideal service, written flat -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Follow
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (dist dist_pure dist_bind dist_map dist_sample dist_each closed_self via_closed closed_serve pr_closed)
open Serves
open Common.Subgaussian (pi)
open scoped ENNReal

section General
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type}
/-- The calls of the first family go to a host with no calls, and the others pass. -/
def beneath (h : (x : Q) → σ → Prog Empty Nil (R x × σ)) : (y : Q ⊕ Z) → σ → Prog Z V (Two R V y × σ)
  | .inl x, s => closed (h x s) | .inr z, s => (·, s) <$> call z
theorem dist_aside_serve (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Empty Nil (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    dist (Prod.fst <$> (aside ν p).serve h s) = (Env.random ν).law (Prod.fst <$> p.serve (beneath h) s) := by
  rw [Env.law_random, aside]
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction p using Prog.induction_do generalizing T s with
  | hp a => rfl
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind, dist_bind, dist_sample, ih]; rfl
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind, dist_bind, ih]
    cases x with
    | inl x =>
      simp only [keeps, beneath, serve_map, serve_call, dist_map, PMF.bind_map]
      exact ((((closed_same (h x s)).left _).lazy_eq ν T).trans rfl).symm
    | inr z =>
      simp only [keeps, beneath, bind_map_left]
      show _ = lazy ν (.ask z _) T
      rw [lazy]
      cases T z with
      | some v => exact PMF.pure_bind _ _
      | none => simp only [serve_map, serve_sample, dist_map, dist_sample, PMF.bind_map, Functor.map_map]; rfl
theorem passed_beneath (h : (x : Q) → σ → Prog Empty Nil (R x × σ)) (p : Prog Z V α) (s : σ) :
    (p.via fun z => call (R := Two R V) (.inr z)).serve (beneath h) s = (·, s) <$> p := by
  simp only [serve_via, serve_call, beneath, serve_still, via_self]
theorem serve_each_pure {Q' : Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} {s : σ}
    (e : ∀ i, (f i).serve h s = pure (v i, s)) : (each n f).serve h s = pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun a => Prog.ret (a, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each_succ, serve_seq, e, pure_bind, ih (v := fun i => v i.succ) fun i => e i.succ, serve_pure]
    exact congrArg (fun a => Prog.ret (a, s)) (Fin.cons_self_tail v)
theorem serve_register {Γ : Setting} {π : Primitives} {Q' : Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (bad c) (x : Ask₅ Γ π) (z) (s : σ) :
    (register bad c x z).serve h s = (·, s) <$> register bad c x z := by
  cases x with
  | coins x y => simp only [register, serve_map, serve_sample, Functor.map_map]
  | _ => rfl
end General

variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R₀ : ℕ} (C : Finset (Party Γ.ρ))
abbrev Texts (Γ : Setting) := List (Party Γ.ρ × Bytes)
abbrev On₅ (π : Primitives) (Γ : Setting) := Prog (Hash₅ Γ π) (Hashes₅ Γ π)
/-- How the calls of the honest party `i` are answered. -/
def lower (z : Stock Γ π R₀) (i : Party Γ.ρ) : (y : (Hash₅ Γ π ⊕ Ask₅ Γ π) ⊕ Crypt Γ π) → Register Γ π × Texts Γ →
    On₅ π Γ (Two (Two (Hashes₅ Γ π) Ask₅.Ans) Crypt.Ans y × Register Γ π × Texts Γ)
  | .inl (.inl y), s => (·, s) <$> call y
  | .inl (.inr x), s => (fun r => (r.1, r.2, s.2)) <$> register (· ∈ C) (some i) x s.1
  | .inr (.sign m), s => (·, s.1, (i, m) :: s.2) <$> closed (π.sig.sign (z.id i).2 m)
  | .inr (.verify l vk m t), s => pure (if l ∈ C then π.checks vk m t else π.checks (z.id l).1 m t ∧ (l, m) ∈ s.2, s)
  | .inr (.encaps k l ek), s => (·, s) <$> if h : l ∉ C ∧ k < R₀ then
      let y := z.link (⟨k, h.2⟩, i, l); pure (if i = l then y else (y.1, (z.listed C True l y.1).getD y.2)) else closed (π.kem.encaps ek)
  | .inr (.decaps c), s => pure ((z.listed C True i c).getD (π.opens (z.kem i).2 c), s)
variable (π D) in
structure Real (test : ℕ → Pair → Prop) where
  (log : Log (scheme₅ π D test)) (state : Party Γ.ρ → Serves.Kept π D) (register : Register Γ π) (signed : Texts Γ)
variable (test : ℕ → Pair → Prop) (n : Numbers) (Qr R : ℕ)
/-- The rules for a step. -/
def Admits (R₀ : ℕ) (w : Log (scheme₅ π D test)) (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ π Γ) : Prop :=
  i ∉ C ∧ (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
def really (z : Stock Γ π R₀) : (x : Move (scheme₅ π D test)) → Real π D test → On₅ π Γ (x.Reply × Real π D test)
  | .oracle y, g => (·, g) <$> call y
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, { g with register := r.2 })) <$> register (· ∈ C) c x g.register else pure (none, g)
  | .step i run x, g => if Admits C test n Qr R₀ g.log i run x then
      (fun r => (some r.1.1, ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2.1, r.2.2⟩)) <$>
        (wired True True i test run x (g.state i)).serve (lower C z i) (g.register, g.signed)
    else pure (none, g)
/-- The goal, as the client reads it. -/
def goal (z : Stock Γ π R₀) (a : Claimed π Γ) (g : Real π D test) : On₅ π Γ Prop := do
  let kid ← call (R := Hashes₅ Γ π) (.inr (.id a.1)); let A ← call (R := Hashes₅ Γ π) (.inr (.matrix a.1.rho))
  pure ((← accepts (fun b => call (R := Hashes₅ Γ π) (.inl (.inl (.inl b)))) 75 (Public.pk ((a.1.rho, A), a.1.t)) a.2.2.1 a.2.2.2) ∧
    (∀ l, if l ∈ C then π.checks (g.register.keys l).1 (text kid l) (a.2.1 l) else π.checks (z.id l).1 (text kid l) (a.2.1 l) ∧ (l, text kid l) ∈ g.signed) ∧
    #(numbered g.log) ≤ R ∧ ∀ i run r, g.log.Started i run (.sign r) → (plainRequest r).share = holding ((a.1.rho, A), a.1.t) → r.msg ≠ a.2.2.1)
variable (A : Adversary (scheme₅ π D test) (Claimed π Γ))
def real (z : Stock Γ π R₀) : On₅ π Γ Prop :=
  (A ((), fun i => if i ∈ C then some (((z.id i).2, (z.kem i).2), fun _ => (none, {}), {}, fun _ => none) else none)).serve (really C test n Qr z)
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => (none, {}), {}, fun _ => none), { keys := z.public }, []⟩ >>= fun r => goal C test R z r.1 r.2

/-! ## The steps -/
/-- The ideal service, with the oracles passed on. -/
def ideal (z : Stock Γ π R₀) : (y : Service Γ π R₀ ⊕ Hash₅ Γ π) → Texts Γ → On₅ π Γ (Two Service.Reply (Hashes₅ Γ π) y × Texts Γ) := beneath (z.serve C True)
/-- Two stocks with the same honest keys and the same encapsulations to them. -/
structure Agree (z z' : Stock Γ π R₀) : Prop where
  (id : ∀ i ∉ C, z'.id i = z.id i) (kem : ∀ i ∉ C, z'.kem i = z.kem i) (link : ∀ x, x.2.2 ∉ C → z'.link x = z.link x) (key : z'.key = z.key)
variable {C test} {z z' : Stock Γ π R₀} {list : Party Γ.ρ → π.sig.PK × π.kem.EK → π.sig.PK × π.kem.EK}
theorem Agree.listed (a : Agree C z z') {l} (hl : l ∉ C) (c) : z'.listed C True l c = z.listed C True l c := by
  unfold Stock.listed
  rw [a.key]; congr 2; funext x
  by_cases e : x.2.2 = l
  · rw [a.link x (e ▸ hl)]
  · simp only [e, false_and, and_false]
theorem check_eq (a : Agree C z z') (l vk m s b) : (checkBy (R₀ := R₀) C asked l vk m s).serve (ideal C z) b =
    pure (if l ∈ C then π.checks vk m s else π.checks (z'.id l).1 m s ∧ (l, m) ∈ b, b) := by
  unfold checkBy; split
  · rfl
  next c => simp only [serve_call, ideal, beneath, Stock.serve, serving, a.id l c, c, not_false_eq_true, true_and, true_imp_iff]; rfl
theorem crypt_eq (a : Agree C z z') {i} (hi : i ∉ C) (c : Crypt Γ π) (g : Register Γ π) (b) :
    (fun r => (r.1, g, r.2)) <$> (byService C asked i c).serve (ideal C z) b = lower C z' i (.inr c) (g, b) := by
  cases c with
  | sign m => simp only [byService, serve_call, ideal, beneath, Stock.serve, serving, if_neg hi, lower, closed_self]; simp only [closed, via_map, Functor.map_map, a.id i hi]
  | verify l vk m s => simp only [byService, check_eq a, lower, map_pure]
  | encaps k l ek =>
    simp only [byService, lower]; split
    next c => simp only [serve_call, ideal, beneath, Stock.serve, serving, hi, c.1, false_or, a.link (⟨k, c.2⟩, i, l) c.1, a.listed c.1]; rfl
    next => simp only [closed_serve, Functor.map_map]
  | decaps c =>
    simp only [byService, serve_call, ideal, beneath, Stock.serve, serving, if_neg hi, lower, a.listed hi, a.kem i hi]
    cases z.listed C True i c <;> rfl
theorem step_eq (a : Agree C z z') {i} (hi : i ∉ C) (run x s g b) :
    (((remote D R₀ test C list).step i run x () s).serve ((remote D R₀ test C list).link (· ∈ C) i) g).serve (ideal C z) b =
      (fun r => (((r.1.1, s.1, r.1.2), r.2.1), r.2.2)) <$> (wired True True i test run x s.2).serve (lower C z' i) (g, b) := by
  rw [step_host, serve_map, serve_serve_pair]
  simp only [Functor.map_map]
  congr 2
  funext y u
  rcases y with (h | y) | c
  · simp only [Serves.host, serve_map, serve_call, ideal, beneath, Functor.map_map, lower]
  · simp only [Serves.host, serve_register, Functor.map_map, lower]
  · simp only [Serves.host, serve_map, Functor.map_map]; exact crypt_eq a hi c u.1 u.2

/-! ## The run -/
def flat (u : Config (remote D R₀ test C list) × Texts Γ) : Real π D test := ⟨logOf u.1.log, fun i => (u.1.state i).2, u.1.shared, u.2⟩
variable (C) in
/-- The flat game, with the empty draw of each step. -/
def slow (z : Stock Γ π R₀) : (x : Move (scheme₅ π D test)) → Real π D test → On₅ π Γ (x.Reply × Real π D test)
  | .step i run x, g => if Admits C test n Qr R₀ g.log i run x then sample (pure ()) >>= fun _ => really C test n Qr z (.step i run x) g else pure (none, g)
  | x, g => really C test n Qr z x g
theorem slow_same (x : Move (scheme₅ π D test)) (g) : (slow C n Qr z x g).Same (really C test n Qr z x g) := by
  cases x with
  | step i run x =>
    simp only [slow]; split
    · exact .sample_const _ _
    next k => exact .of_eq (by simp only [really, if_neg k])
  | _ => exact .of_eq rfl
theorem really_keeps (x : Move (scheme₅ π D test)) (g : Real π D test) (h : ∀ i, g.log.Corrupt i ↔ i ∈ C) :
    Leaves (fun r => ∀ i, r.2.log.Corrupt i ↔ i ∈ C) (slow C n Qr z x g) := by
  cases x with
  | oracle y => exact leaves_map (leaves_all _ fun _ => h)
  | corrupt i => exact h
  | ideal c y =>
    simp only [slow, really]; split
    · exact leaves_map (leaves_all _ fun _ => h)
    · exact h
  | step i run y =>
    simp only [slow, really]; split
    · exact fun _ => leaves_map (leaves_all _ fun _ l => by simpa [Log.Corrupt, Log.add] using h l)
    · exact h
theorem answer_flat (a : Agree C z z') (x : Move (scheme₅ π D test)) (u : Config (remote D R₀ test C list) × Texts Γ) (h : ∀ i, (flat u).log.Corrupt i ↔ i ∈ C) :
    (fun r => (r.1, flat r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> ((relayed R₀ test C list x).serve
      (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).answer u.1).serve (ideal C z) u.2) = slow C n Qr z' x (flat u) := by
  have e : u.1.log.Corrupt = (· ∈ C) := funext fun i => propext (by rw [← corrupt_logOf]; exact h i)
  cases x with
  | oracle y => simp only [relayed, serve_call, Model.answer, serve_map, ideal, beneath, Functor.map_map, slow, really]
  | corrupt i => simp only [relayed, serve_call, Model.answer, modelOn, Model.static, false_and, if_false]; rfl
  | ideal c y =>
    simp only [relayed, serve_call, Model.answer, e, slow, really]; split
    · simp only [serve_map, serve_register, Functor.map_map]; rfl
    · rfl
  | step i run y =>
    have adm : Admits C test n Qr R₀ (flat u).log i run y ↔ i ∉ C ∧ (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).allows u.1.log i run y ∧
        (y.isLeft → ∀ t, ¬ u.1.log.Started i run t) := by simp only [Admits, flat, allows_logOf, started_logOf]
    simp only [relayed, serve_call, Model.answer, e, slow, really]
    by_cases k : Admits C test n Qr R₀ (flat u).log i run y
    · rw [if_pos (adm.1 k), if_pos k, if_pos k]
      simp only [serve_seq, serve_sample, bind_map_left, map_bind]
      refine congrArg _ (funext fun v => ?_)
      erw [step_eq a k.1]
      simp only [bind_map_left, serve_pure, map_pure, bind_pure_comp, Functor.map_map]
      congr 1; funext r
      simp only [flat]
      congr 2
      funext l
      by_cases c : l = i
      · subst c; simp
      · simp [c]
    · rw [if_neg fun c => k (adm.2 c), if_neg k]; rfl
theorem goal_flat (a : Agree C z z') (y : Claimed π Γ) (u : Config (remote D R₀ test C list) × Texts Γ) :
    Prod.fst <$> (forgedOn (checkBy C asked) R y u.1).serve (ideal C z) u.2 = goal C test R z' y (flat u) := by
  obtain ⟨x, sigs, M, σ⟩ := y
  have e (k) : accepts (fun b => passed (π := π) (Γ := Γ) R₀ (.inl (.inl (.inl b)))) 75 k M σ =
      (accepts (fun b => call (R := Hashes₅ Γ π) (.inl (.inl (.inl b)))) 75 k M σ).via (passed R₀) := by
    simp only [via_accepts', via_call]
  simp only [forgedOn, serve_seq, serve_each_pure fun l => check_eq a l _ _ _ _, pure_bind, e, goal, flat, numbered_logOf, started_logOf, serve_call,
    show ∀ y b, ideal C z (.inr y) b = (·, b) <$> call y from fun _ _ => rfl, bind_map_left, map_bind]
  refine congrArg _ (funext fun kid => congrArg _ (funext fun a => ?_))
  erw [passed_beneath]
  simp only [bind_map_left, serve_pure, map_bind, map_pure]
theorem played_same (a : Agree C z z') {id : Party Γ.ρ → π.sig.PK × π.sig.SK} {kem : Party Γ.ρ → π.kem.EK × π.kem.DK}
    (hi : ∀ i ∈ C, z'.id i = id i) (hk : ∀ i ∈ C, z'.kem i = kem i) :
    let y := (((), fun i => (((id i).2, (kem i).2), fun _ => (none, {}), {}, fun _ => none),
      { keys i := if i ∈ C then ((id i).1, (kem i).1) else z.public i }) : Unit × (Party Γ.ρ → (scheme₅ π D test).State) × Register Γ π)
    ((A ((), fun i => if i ∈ C then some (y.2.1 i) else none)).serve (fun x (u : Config (remote D R₀ test C fun i k => if i ∈ C then k else z.public i) × Texts Γ) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((relayed R₀ test C _ x).serve (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).answer u.1).serve (ideal C z) u.2)
      (⟨⟨(), C.toList.map .corrupt⟩, y.2.1, y.2.2⟩, []) >>= fun r => Prod.fst <$> (forgedOn (checkBy C asked) R r.1 r.2.1).serve (ideal C z) r.2.2).Same
    (real C test n Qr R A z') := by
  intro y
  rw [serve_abs_inv flat (I := fun g => ∀ i, g.log.Corrupt i ↔ i ∈ C) (answer_flat n Qr a) (really_keeps n Qr)
    (f' := fun r => goal C test R z' r.1 r.2) (fun y u _ => goal_flat R a y u) _ (fun i => by simp [flat, logOf, Log.Corrupt])]
  have e₁ : (fun i => if i ∈ C then some (y.2.1 i) else none) =
      fun i => if i ∈ C then some (((z'.id i).2, (z'.kem i).2), fun _ => (none, {}), {}, fun _ => none) else none := by
    funext i
    by_cases c : i ∈ C
    · simp only [if_pos c, hi i c, hk i c, y]
    · simp only [if_neg c]
  have e₂ : y.2.2 = { keys := z'.public } := by
    simp only [y]; congr 1; funext i
    by_cases c : i ∈ C
    · simp only [if_pos c, Stock.public, hi i c, hk i c]
    · simp only [if_neg c, Stock.public, a.id i c, a.kem i c]
  rw [e₁, e₂]
  refine ((Prog.Same.serve_host (A _) (slow_same n Qr) _).left _).trans (.of_eq ?_)
  simp only [flat, logOf, List.map_map]; rfl
theorem client_flat (z : Stock Γ π R₀) : Prod.fst <$> ((modelOn D test True True (passed R₀) (fun i _ => byService C asked i) (fun i k => if i ∈ C then k else z.public i)
      R₀ n.Qa n.Qs Qr).game C (forgedOn (checkBy C asked) R) fun x => (A x).via (relayed R₀ test C _)).serve (ideal C z) [] = (do
    let id ← closed (each _ fun _ => π.sig.keygen); let kem ← closed (each _ fun _ => π.kem.keygen)
    let y := (((), fun i => (((id i).2, (kem i).2), fun _ => (none, {}), {}, fun _ => none),
      { keys i := if i ∈ C then ((id i).1, (kem i).1) else z.public i }) : Unit × (Party Γ.ρ → (scheme₅ π D test).State) × Register Γ π)
    (A ((), fun i => if i ∈ C then some (y.2.1 i) else none)).serve (fun x (u : Config (remote D R₀ test C fun i k => if i ∈ C then k else z.public i) × Texts Γ) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((relayed R₀ test C _ x).serve (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).answer u.1).serve (ideal C z) u.2)
      (⟨⟨(), C.toList.map .corrupt⟩, y.2.1, y.2.2⟩, []) >>= fun r => Prod.fst <$> (forgedOn (checkBy C asked) R r.1 r.2.1).serve (ideal C z) r.2.2) := by
  have cl {β : Type} (p : Prog Empty Nil β) : (each Γ.ρ.N fun _ => (closed p : OnService Γ π R₀ β)) = closed (each _ fun _ => p) := by
    simp only [closed, via_each]
  simp only [Model.game, Model.play, bind_assoc, pure_bind, cl, serve_seq, closed_serve, bind_map_left, map_bind, serve_via]
  refine congrArg _ (funext fun id => congrArg _ (funext fun kem => ?_))
  rw [serve_serve_pair, bind_map_left]
/-- The chance over the ideal service is that of the flat game, with the uniform keys drawn again. -/
theorem served_flat : served C True (client R₀ C n Qr R A) = (mean (dist (stock Γ π R₀)) fun z => mean (Common.unif _) fun u =>
    mean (lawWith (ro laws₅) (real C test n Qr R A { z with key := u }) fun _ => none) fun r => ind r.1).toReal := by
  let F (z : Stock Γ π R₀) := mean (lawWith (ro laws₅) (real C test n Qr R A z) fun _ => none) fun r => ind r.1
  have draw {β : Type} (p : Prog Empty Nil β) (f : β → On₅ π Γ Prop) :
      (Env.random laws₅).law (closed p >>= f) = (dist p).bind fun a => (Env.random laws₅).law (f a) :=
    (((closed_same p).left f).env_law _).trans (Env.law_sample_seq ..)
  rw [served, pr_closed, dist_bind, mean_bind]
  refine congrArg _ ?_
  let merge (z : Stock Γ π R₀) (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK) (link : Link Γ R₀ → Capsule π) :
      Stock Γ π R₀ := ⟨fun i => if i ∈ C then id i else z.id i, fun i => if i ∈ C then kem i else z.kem i, fun x => if x.2.2 ∈ C then link x else z.link x, z.key⟩
  have step (z : Stock Γ π R₀) : mean (dist (Prod.fst <$> (client R₀ C n Qr R A z.public).serve (z.serve C True) [])) ind =
      mean (each _ fun _ => dist π.sig.keygen) fun id => mean (each _ fun _ => dist π.kem.keygen) fun kem =>
        mean (pi fun x : Link Γ R₀ => dist (π.kem.encaps (if x.2.2 ∈ C then kem x.2.2 else z.kem x.2.2).1)) fun link => F (merge z id kem link) := by
    rw [client_eq, dist_aside_serve]
    erw [client_flat]
    simp only [draw, mean_bind, dist_each]
    refine congrArg _ (funext fun id => congrArg _ (funext fun kem => (mean_const ..).symm.trans (congrArg _ (funext fun link => ?_))))
    rw [Env.mean_law]
    refine (mean_pure _ _).trans ?_
    exact congrArg (mean · _) (played_same n Qr R A (z' := merge z id kem link) ⟨fun i c => if_neg c, fun i c => if_neg c, fun x c => if_neg c, rfl⟩
      (fun i c => if_pos c) (fun i c => if_pos c) _ _ _)
  simp only [step]
  simp only [stock, dist_bind, mean_bind, dist_pure, mean_pure, dist_sample, dist_each, dist_across, mean_const]
  let G (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK) :=
    mean (pi fun x : Link Γ R₀ => dist (π.kem.encaps (kem x.2.2).1)) fun link => mean (Common.unif (Link Γ R₀ → Shared32)) fun u => F ⟨id, kem, link, u⟩
  have inner (id kem id' kem') : (mean (pi fun x : Link Γ R₀ => dist (π.kem.encaps (kem x.2.2).1)) fun link => mean (Common.unif (Link Γ R₀ → Shared32)) fun u =>
      mean (pi fun x : Link Γ R₀ => dist (π.kem.encaps (if x.2.2 ∈ C then kem' x.2.2 else kem x.2.2).1)) fun link' => F (merge ⟨id, kem, link, u⟩ id' kem' link')) =
      G (fun i => if i ∈ C then id' i else id i) fun i => if i ∈ C then kem' i else kem i := by
    have e : (fun x : Link Γ R₀ => dist (π.kem.encaps (if x.2.2 ∈ C then kem' x.2.2 else kem x.2.2).1)) = fun x : Link Γ R₀ => if x.2.2 ∈ C then
        dist (π.kem.encaps (if x.2.2 ∈ C then kem' x.2.2 else kem x.2.2).1) else dist (π.kem.encaps (kem x.2.2).1) := by
      funext x; split <;> rfl
    simp only [G]
    conv_rhs => rw [e, mean_pi_merge, mean_comm]
    exact congrArg _ (funext fun link => mean_comm ..)
  calc _ = mean (each _ fun _ => dist π.sig.keygen) fun id => mean (each _ fun _ => dist π.sig.keygen) fun id' =>
        mean (each _ fun _ => dist π.kem.keygen) fun kem => mean (each _ fun _ => dist π.kem.keygen) fun kem' =>
          G (fun i => if i ∈ C then id' i else id i) fun i => if i ∈ C then kem' i else kem i := by
        refine congrArg _ (funext fun id => ?_)
        simp only [← inner, mean_comm (Common.unif (Link Γ R₀ → Shared32)) (each _ fun _ => dist π.sig.keygen),
          mean_comm (Common.unif (Link Γ R₀ → Shared32)) (each _ fun _ => dist π.kem.keygen)]
        refine Eq.trans (congrArg _ (funext fun kem => ?_)) (mean_comm _ _ _)
        refine (mean_comm _ _ _).trans (congrArg _ (funext fun id' => mean_comm _ _ _))
    _ = _ := by
        have mix {β : Type} (p : PMF β) (g : (Party Γ.ρ → β) → ℝ≥0∞) : (mean (each _ fun _ => p) fun u => mean (each _ fun _ => p) fun v =>
            g fun i => if i ∈ C then v i else u i) = mean (each _ fun _ => p) g := by convert mean_each_mix (fun _ => p) (· ∈ C) g
        exact (congrArg _ (funext fun a => congrArg _ (funext fun b => mix _ (G _)))).trans
          (mix _ fun i => mean (each _ fun _ => dist π.kem.keygen) (G i))

end Glaze.Game.Generated.Plants.Follow
